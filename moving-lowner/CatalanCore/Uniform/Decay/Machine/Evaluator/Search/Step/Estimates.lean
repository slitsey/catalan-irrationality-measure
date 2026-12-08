module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Step.Sound

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Search.StepAux

open StartAux Set

private theorem product_bound (z v : ℂ) (q : Gaussian) {D : ℝ}
    (hz : z = toC q) (hv : ‖v‖ ≤ D) : ‖z * v‖ ≤ (abs1 q : ℝ) * D := by
  subst z
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (norm_toC_le_abs1 _) ((norm_nonneg _).trans hv))

private theorem value_bound {n : ℕ} (P : List (Term n)) {lo hi : Fin n → ℚ}
    (hbox : ∀ k, lo k ≤ hi k) {a b : ℚ} (ha : 0 ≤ a) (c : Gaussian)
    {t : ℝ} (ht : t ∈ uIcc (a : ℝ) b) :
    ‖polyVal P (fun k => (StartAux.midpoint lo hi k : ℝ)) t (toC c)‖ ≤
      ((abs1 (eval P (StartAux.midpoint lo hi) a c) + dev P lo hi a |b-a| (abs1 c) 0 : ℚ) : ℝ) := by
  have hd := constant_displacement P hbox ha ht (c := c)
  have hn := norm_toC_le_abs1 (eval P (StartAux.midpoint lo hi) a c)
  have htriangle := norm_add_le
    (polyVal P (fun k => (StartAux.midpoint lo hi k : ℝ)) t (toC c) -
      toC (eval P (StartAux.midpoint lo hi) a c))
    (toC (eval P (StartAux.midpoint lo hi) a c))
  rw [sub_add_cancel] at htriangle
  rw [Rat.cast_add]
  linarith

private theorem slope_bound {n : ℕ} (P : List (Term n)) {lo hi : Fin n → ℚ}
    (hbox : ∀ k, lo k ≤ hi k) {a b : ℚ} (ha : 0 ≤ a) (c q : Gaussian)
    {t : ℝ} (ht : t ∈ uIcc (a : ℝ) b) :
    ‖1 - toC q * polyVal P (fun k => (StartAux.midpoint lo hi k : ℝ)) t (toC c)‖ ≤
      ((abs1 (sub (1,0) (mul q (eval P (StartAux.midpoint lo hi) a c))) +
        abs1 q * dev P lo hi a |b-a| (abs1 c) 0 : ℚ) : ℝ) := by
  let U := polyVal P (fun k => (StartAux.midpoint lo hi k : ℝ)) t (toC c)
  let V := toC (eval P (StartAux.midpoint lo hi) a c)
  have hd : ‖U - V‖ ≤ (dev P lo hi a |b-a| (abs1 c) 0 : ℝ) :=
    constant_displacement P hbox ha ht
  have hn := norm_toC_le_abs1 (sub (1,0) (mul q (eval P (StartAux.midpoint lo hi) a c)))
  have hprod := product_bound (toC q) (U - V) q rfl hd
  have heq : 1 - toC q * U = (1 - toC q * V) - toC q * (U - V) := by ring
  rw [Rat.cast_add, Rat.cast_mul, heq]
  have htriangle := norm_sub_le (1 - toC q * V) (toC q * (U - V))
  have hone : toC (1,0) = 1 := by apply Complex.ext <;> simp [toC]
  simp only [toC_sub, toC_mul, hone] at hn
  exact htriangle.trans (add_le_add hn hprod)

private theorem error_bound {n : ℕ} (N D : List (Term n)) {lo hi : Fin n → ℚ}
    (hbox : ∀ k, lo k ≤ hi k) {a b : ℚ} (ha : 0 ≤ a) (c g : Gaussian)
    {t : ℝ} (ht : t ∈ uIcc (a : ℝ) b) :
    ‖polyVal N (fun k => (StartAux.midpoint lo hi k : ℝ)) t (toC c) -
      toC g * polyVal D (fun k => (StartAux.midpoint lo hi k : ℝ)) t (toC c)‖ ≤
      ((abs1 (sub (eval N (StartAux.midpoint lo hi) a c)
        (mul g (eval D (StartAux.midpoint lo hi) a c))) +
        dev N lo hi a |b-a| (abs1 c) 0 +
        abs1 g * dev D lo hi a |b-a| (abs1 c) 0 : ℚ) : ℝ) := by
  let Nt := polyVal N (fun k => (StartAux.midpoint lo hi k : ℝ)) t (toC c)
  let Dt := polyVal D (fun k => (StartAux.midpoint lo hi k : ℝ)) t (toC c)
  let Na := toC (eval N (StartAux.midpoint lo hi) a c)
  let Da := toC (eval D (StartAux.midpoint lo hi) a c)
  have hn : ‖Nt - Na‖ ≤ (dev N lo hi a |b-a| (abs1 c) 0 : ℝ) := constant_displacement N hbox ha ht
  have hd : ‖Dt - Da‖ ≤ (dev D lo hi a |b-a| (abs1 c) 0 : ℝ) := constant_displacement D hbox ha ht
  have he := norm_toC_le_abs1 (sub (eval N (StartAux.midpoint lo hi) a c)
    (mul g (eval D (StartAux.midpoint lo hi) a c)))
  simp only [toC_sub, toC_mul] at he
  have hprod := product_bound (toC g) (Dt - Da) g rfl hd
  have heq : Nt - toC g * Dt = ((Na - toC g * Da) + (Nt - Na)) - toC g * (Dt - Da) := by ring
  rw [Rat.cast_add, Rat.cast_add, Rat.cast_mul, heq]
  exact (norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add he hn)) hprod)

private theorem denominator_bound {n : ℕ} (D : List (Term n)) {lo hi : Fin n → ℚ}
    (hbox : ∀ k, lo k ≤ hi k) {a b : ℚ} (ha : 0 ≤ a) (c : Gaussian)
    {t : ℝ} (ht : t ∈ uIcc (a : ℝ) b) :
    ((absM (eval D (StartAux.midpoint lo hi) a c) - dev D lo hi a |b-a| (abs1 c) 0 : ℚ) : ℝ) ≤
      ‖polyVal D (fun k => (StartAux.midpoint lo hi k : ℝ)) t (toC c)‖ := by
  have hd := constant_displacement D hbox ha ht (c := c)
  have hn := absM_le_norm_toC (eval D (StartAux.midpoint lo hi) a c)
  have hdiff := norm_sub_norm_le (toC (eval D (StartAux.midpoint lo hi) a c))
    (polyVal D (fun k => (StartAux.midpoint lo hi k : ℝ)) t (toC c))
  rw [norm_sub_rev] at hdiff
  rw [Rat.cast_sub]
  linarith

/-- Every candidate admitted by the rational tests makes a sound constant piece. -/
theorem candidate_sound {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ}
    {p : Params} {a b : ℚ} {w c q g : Gaussian}
    (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (hc : Accept A lo hi p w (candidate A lo hi a b c q g)) :
    (⟨c, scale (b-a) g⟩ : Step).Sound A lo hi p a b w := by
  have hbox := hc.1
  apply constant_sound (d := candidate A lo hi a b c q g) ha hb rfl rfl
  · intro t ht
    exact slope_bound (derivY A.P) hbox ha.1.le c q ht
  · intro t ht
    exact value_bound A.P hbox ha.1.le c ht
  · intro t ht
    exact error_bound A.num A.den hbox ha.1.le c g ht
  · intro t ht
    exact denominator_bound A.den hbox ha.1.le c ht
  · exact hc

/-- Soundness of the actual executable fallback. -/
theorem run_sound {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ}
    {p : Params} {a b : ℚ} {w : Gaussian} {s : Step}
    (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (hs : run A lo hi p a b w = some s) : s.Sound A lo hi p a b w := by
  unfold run at hs
  cases hd : data A lo hi a b w with
  | none => simp [hd] at hs
  | some d =>
    simp only [hd, Option.bind_eq_bind, Option.bind_some] at hs
    split at hs
    next hc =>
      have heq : (⟨d.c, scale (b-a) d.g⟩ : Step) = s := Option.some.inj hs
      subst s
      unfold data at hd
      dsimp only at hd
      split at hd
      · simp at hd
      · split at hd
        · simp at hd
        · simp only [Option.some.injEq] at hd
          subst d
          exact candidate_sound ha hb hc
    next hc => simp at hs

#print axioms candidate_sound
#print axioms run_sound

end CatalanCore.Uniform.Decay.Machine.Search.StepAux



