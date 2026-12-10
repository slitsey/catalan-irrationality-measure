module

public import CatalanCore.Uniform.Content.Generic.Eval.ClosedEvalLog
public import CatalanCore.Uniform.Content.Generic.Eval.Horner

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.Eval

/-- An odd integer scale with at least the requested binary precision. -/
def closedOddScale (r : ℕ) : ℕ := 2 ^ (r + 1) + 1

theorem closedOddScale_pos (r : ℕ) : 0 < closedOddScale r := by
  unfold closedOddScale
  positivity

theorem closedOddScale_ge (r : ℕ) : 2 ^ r ≤ closedOddScale r := by
  unfold closedOddScale
  rw [pow_succ]
  omega

def Iv.tickWidth (I : Iv) : ℝ := (I.hi : ℝ) - I.lo

theorem Iv.tickWidth_add (I J : Iv) : (I.add J).tickWidth = I.tickWidth + J.tickWidth := by
  unfold Iv.add Iv.tickWidth
  push_cast
  ring

theorem Iv.tickWidth_neg (I : Iv) : I.neg.tickWidth = I.tickWidth := by
  unfold Iv.neg Iv.tickWidth
  push_cast
  ring

theorem Iv.tickWidth_mulN (I : Iv) (n : ℕ) : (I.mulN n).tickWidth = (n : ℝ) * I.tickWidth := by
  unfold Iv.mulN Iv.tickWidth
  push_cast
  ring

theorem Iv.tickWidth_divN (I : Iv) {d : ℕ} (hd : 0 < d) :
    (I.divN d).tickWidth ≤ I.tickWidth / (d : ℝ) + 2 := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hlo := (ediv_floor I.lo (d : ℤ) hd').2
  have hhi := (ediv_floor (-I.hi) (d : ℤ) hd').2
  unfold Iv.divN Iv.tickWidth fdiv cdiv
  push_cast at hlo hhi ⊢
  rw [neg_div] at hhi
  rw [sub_div]
  linarith only [hlo, hhi]

/-- Multiply by a signed integer without rational normalization. -/
def Iv.mulSigned (I : Iv) (a : ℤ) : Iv :=
  if 0 ≤ a then ⟨I.lo * a, I.hi * a⟩ else ⟨I.hi * a, I.lo * a⟩

theorem Iv.enc_mulSigned {T : ℕ} {I : Iv} {x : ℝ} (h : EncT T I x) (a : ℤ) :
    EncT T (I.mulSigned a) ((a : ℝ) * x) := by
  have he : (a : ℝ) * x * (T : ℝ) = (x * (T : ℝ)) * (a : ℝ) := by ring
  unfold EncT Iv.mulSigned
  rw [he]
  split
  · rename_i ha
    have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
    push_cast
    exact ⟨mul_le_mul_of_nonneg_right h.1 ha', mul_le_mul_of_nonneg_right h.2 ha'⟩
  · rename_i ha
    have ha' : (a : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge ha
    push_cast
    exact ⟨mul_le_mul_of_nonpos_right h.2 ha', mul_le_mul_of_nonpos_right h.1 ha'⟩

theorem Iv.tickWidth_mulSigned (I : Iv) (a : ℤ) :
    (I.mulSigned a).tickWidth = |(a : ℝ)| * I.tickWidth := by
  unfold Iv.mulSigned Iv.tickWidth
  split
  · rename_i ha
    rw [abs_of_nonneg (by exact_mod_cast ha)]
    push_cast
    ring
  · rename_i ha
    rw [abs_of_nonpos (by exact_mod_cast le_of_not_ge ha)]
    push_cast
    ring

/-- Fixed-point multiplication by an exact coefficient. The hot loop divides integers. -/
def Iv.mulRat (I : Iv) (q : ℚ) : Iv := (I.mulSigned q.num).divN q.den

theorem Iv.enc_mulRat {T : ℕ} {I : Iv} {x : ℝ} (h : EncT T I x) (q : ℚ) :
    EncT T (I.mulRat q) ((q : ℝ) * x) := by
  have h' := enc_divN (Iv.enc_mulSigned h q.num) q.den_pos
  have he : (q.num : ℝ) * x / (q.den : ℝ) = (q : ℝ) * x := by
    rw [Rat.cast_def]
    ring
  rw [he] at h'
  exact h'

theorem Iv.tickWidth_mulRat (I : Iv) (q : ℚ) :
    (I.mulRat q).tickWidth ≤ |(q : ℝ)| * I.tickWidth + 2 := by
  have h := (I.mulSigned q.num).tickWidth_divN q.den_pos
  rw [Iv.tickWidth_mulSigned] at h
  unfold Iv.mulRat
  rw [Rat.cast_def, abs_div, abs_of_pos (show (0 : ℝ) < (q.den : ℝ) from Nat.cast_pos.mpr q.den_pos)]
  convert h using 1 <;> ring

/-- Convert a rational endpoint to an interval of integer ticks. -/
def closedFixedPoint (T : ℕ) (q : ℚ) : Iv :=
  let a := q.num * (T : ℤ)
  ⟨fdiv a q.den, cdiv a q.den⟩

theorem closedFixedPoint_sound (T : ℕ) (q : ℚ) : EncT T (closedFixedPoint T q) (q : ℝ) := by
  let a := q.num * (T : ℤ)
  have he : (a : ℝ) / (q.den : ℝ) = (q : ℝ) * (T : ℝ) := by
    dsimp [a]
    push_cast
    rw [Rat.cast_def]
    ring
  change (fdiv a q.den : ℝ) ≤ (q : ℝ) * (T : ℝ) ∧
    (q : ℝ) * (T : ℝ) ≤ (cdiv a q.den : ℝ)
  rw [← he]
  exact ⟨fdiv_le_div q.den_pos le_rfl, div_le_cdiv q.den_pos le_rfl⟩

theorem closedFixedPoint_width (T : ℕ) (q : ℚ) : (closedFixedPoint T q).tickWidth ≤ 2 := by
  let a := q.num * (T : ℤ)
  have hd : 0 < (q.den : ℤ) := by exact_mod_cast q.den_pos
  have hl := (ediv_floor a (q.den : ℤ) hd).2
  have hh := (ediv_floor (-a) (q.den : ℤ) hd).2
  change (cdiv a q.den : ℝ) - (fdiv a q.den : ℝ) ≤ _
  unfold cdiv fdiv
  push_cast at hl hh ⊢
  rw [neg_div] at hh
  linarith only [hl, hh]

def closedFromFixed (T : ℕ) (I : Iv) : ClosedInterval :=
  ((I.lo : ℚ) / T, (I.hi : ℚ) / T)

theorem closedFromFixed_sound {T : ℕ} (hT : 0 < T) {I : Iv} {x : ℝ}
    (h : EncT T I x) : (closedFromFixed T I).Has x := by
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  unfold ClosedInterval.Has closedFromFixed
  push_cast
  exact ⟨(div_le_iff₀ hT').mpr h.1, (le_div_iff₀ hT').mpr h.2⟩

def ClosedInterval.width (I : ClosedInterval) : ℝ := (I.2 : ℝ) - I.1

theorem closedFromFixed_width (T : ℕ) (I : Iv) :
    (closedFromFixed T I).width = I.tickWidth / (T : ℝ) := by
  unfold ClosedInterval.width closedFromFixed Iv.tickWidth
  push_cast
  ring

/-- A single structural traversal of the precomputed coefficient row. -/
def closedFixedHorner (x : ℚ) : List Iv → Iv
  | [] => ⟨0, 0⟩
  | a :: as => a.add ((closedFixedHorner x as).mulRat x)

noncomputable def closedRealHorner (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | a :: as => a + x * closedRealHorner x as

theorem closedFixedHorner_sound {T : ℕ} (x : ℚ) {cs : List Iv} {rs : List ℝ}
    (h : List.Forall₂ (EncT T) cs rs) :
    EncT T (closedFixedHorner x cs) (closedRealHorner (x : ℝ) rs) := by
  induction h with
  | nil => simp [closedFixedHorner, closedRealHorner, EncT]
  | cons hv _ ih => exact enc_add hv (Iv.enc_mulRat ih x)

theorem closedFixedHorner_width (x : ℚ) (hx : |(x : ℝ)| ≤ 1 / 2)
    (W : ℝ) (hW : 0 ≤ W) {cs : List Iv} (hw : ∀ c ∈ cs, c.tickWidth ≤ W) :
    (closedFixedHorner x cs).tickWidth ≤ 2 * W + 4 := by
  induction cs with
  | nil => simp only [closedFixedHorner, Iv.tickWidth, Int.cast_zero, sub_self]; linarith
  | cons a as ih =>
    have htail := ih (fun c hc ↦ hw c (List.mem_cons_of_mem _ hc))
    have hhead := hw a (List.mem_cons_self ..)
    have hmul := (closedFixedHorner x as).tickWidth_mulRat x
    have htail' := mul_le_mul_of_nonneg_left htail (abs_nonneg (x : ℝ))
    have hx' := mul_le_mul_of_nonneg_right hx (show 0 ≤ 2 * W + 4 by linarith)
    rw [closedFixedHorner, Iv.tickWidth_add]
    linarith only [hhead, hmul, htail', hx']

end CatalanCore.Uniform.Content.Generic.Eval
