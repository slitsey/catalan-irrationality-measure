module

public import CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic.Frame
public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineJointRead
public import CatalanCore.Uniform.Content.Generic.UR.LownerAffinePoly
import all CatalanCore.Uniform.Content.Generic.UR.LownerJointMoments

/-!
# N1: the four-way side classifier of the symbolic window read

The symbolic read is `lownerAffineJointRead` (the ℤ[T] fraction-free driver) on the frame
`affineRawWindowFrame` of `PlaneSymbolic/Frame.lean`.  Each side of the read is classified into
four generic shapes: `zero`, `level` (a rational function in lowest integer content), `infinity`
(all masses zero, some moment nonzero) and `free`.  The moment test uses numerators only.
-/

@[expose] public section

set_option autoImplicit false
set_option Elab.async false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic

open HOL LownerAffinePoly

/-- Generic shape of one side of a symbolic window read (over ℚ(T)). A level is kept as
numerator/denominator coefficient lists; two levels are equal iff `productsEqual`. -/
inductive PlaneSymShape where
  | zero
  | level (num den : LownerAffinePoly)
  | infinity
  | free
  deriving DecidableEq

structure PlaneSymSide where
  length : ℕ
  early : ℕ
  shape : PlaneSymShape
  deriving DecidableEq

/-- Integer content of a coefficient list (structural fold). -/
def planeIntContent (xs : List ℤ) : ℕ := xs.foldl (fun g x => Nat.gcd g x.natAbs) 0

/-- Divide a level's numerator and denominator by their joint integer content. -/
def planeLevelNormal (num den : LownerAffinePoly) : LownerAffinePoly × LownerAffinePoly :=
  let g : ℤ := (planeIntContent (num ++ den) : ℤ)
  if g = 0 then (num, den) else (num.map (· / g), den.map (· / g))

private theorem planeIntContent_dvd_aux (xs : List ℤ) (acc : ℕ) :
    (∀ x ∈ xs, xs.foldl (fun g x => Nat.gcd g x.natAbs) acc ∣ x.natAbs) ∧
      xs.foldl (fun g x => Nat.gcd g x.natAbs) acc ∣ acc := by
  induction xs generalizing acc with
  | nil => exact ⟨by simp, by simp⟩
  | cons a as ih =>
    obtain ⟨h1, h2⟩ := ih (Nat.gcd acc a.natAbs)
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (h2.trans (Nat.gcd_dvd_right _ _))
      · exact h1 x hx
    · exact h2.trans (Nat.gcd_dvd_left _ _)

theorem planeIntContent_dvd (xs : List ℤ) (x : ℤ) (hx : x ∈ xs) :
    (planeIntContent xs : ℤ) ∣ x := by
  have := (planeIntContent_dvd_aux xs 0).1 x hx
  exact Int.natCast_dvd.mpr this

private theorem denote_map_div (g : ℤ) (l : List ℤ) (h : ∀ x ∈ l, g ∣ x) :
    denote (l.map (· / g)) * Polynomial.C g = denote l := by
  induction l with
  | nil => simp [denote]
  | cons a as ih =>
    have ha : g ∣ a := h a (List.mem_cons_self)
    have has : ∀ x ∈ as, g ∣ x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ih' := ih has
    obtain ⟨k, hk⟩ := ha
    simp only [List.map_cons, denote]
    rw [← ih']
    by_cases hg : g = 0
    · subst hg
      simp only [zero_mul, mul_zero, Polynomial.C_0, add_zero] at hk ⊢
      subst hk
      simp
    · have : a / g = k := by rw [hk]; exact Int.mul_ediv_cancel_left k hg
      rw [this, hk]
      simp only [Polynomial.C_mul]
      ring

theorem planeLevelNormal_ratio (num den : LownerAffinePoly) :
    denote (planeLevelNormal num den).1 * denote den =
      denote num * denote (planeLevelNormal num den).2 := by
  unfold planeLevelNormal
  by_cases hg : ((planeIntContent (num ++ den) : ℕ) : ℤ) = 0
  · simp only [hg, ↓reduceIte]
  · simp only [hg, ↓reduceIte]
    set g : ℤ := ((planeIntContent (num ++ den) : ℕ) : ℤ)
    have hn := denote_map_div g num (fun x hx =>
      planeIntContent_dvd _ x (List.mem_append_left _ hx))
    have hd := denote_map_div g den (fun x hx =>
      planeIntContent_dvd _ x (List.mem_append_right _ hx))
    have hC : Polynomial.C g ≠ 0 := by simpa using hg
    apply mul_right_cancel₀ hC
    calc denote (num.map (· / g)) * denote den * Polynomial.C g
        = denote (num.map (· / g)) * (denote (den.map (· / g)) * Polynomial.C g) * Polynomial.C g := by
          rw [hd]
      _ = (denote (num.map (· / g)) * Polynomial.C g) * denote (den.map (· / g)) * Polynomial.C g := by ring
      _ = denote num * denote (den.map (· / g)) * Polynomial.C g := by rw [hn]

theorem planeLevelNormal_den_ne (num den : LownerAffinePoly) (h : trim den ≠ []) :
    trim (planeLevelNormal num den).2 ≠ [] := by
  unfold planeLevelNormal
  by_cases hg : ((planeIntContent (num ++ den) : ℕ) : ℤ) = 0
  · simpa only [hg, ↓reduceIte] using h
  · simp only [hg, ↓reduceIte]
    intro hz
    apply h
    have hd := denote_map_div ((planeIntContent (num ++ den) : ℕ) : ℤ) den
      (fun x hx => planeIntContent_dvd _ x (List.mem_append_right _ hx))
    rw [← denote_zero_iff] at hz ⊢
    rw [← hd, hz, zero_mul]

/-- The shape of one side from its tagged symbolic moments `(tag, (mass, moment))`. -/
def planeSymShape (ts : List AffineTaggedMoments) : PlaneSymShape :=
  match ts.find? (fun t => t.2.1 != 0) with
  | none => if ts.all (fun t => t.2.2 == 0) then .zero else .infinity
  | some t =>
    if ts.all (fun s => productsEqual s.2.2.1 t.2.1.1 t.2.2.1 s.2.1.1) then
      let z := planeLevelNormal t.2.2.1 t.2.1.1
      .level z.1 z.2
    else .free

def planeSymSide (ts : List AffineTaggedMoments) (early : ℕ) : PlaneSymSide :=
  ⟨ts.length, early, planeSymShape ts⟩

theorem forceDigit_eq {β : Type} (d : AffineDigit) (next : AffineDigit → β) :
    forceDigit d next = next d := by
  rcases d with ⟨⟨a, b⟩, ⟨c, e⟩⟩
  simp [forceDigit, forceInt_eq]

def forceDigits {β : Type} : List AffineDigit → (List AffineDigit → β) → β
  | [], next => next []
  | d :: ds, next => forceDigit d fun d =>
    forceDigits ds fun tail => next (d :: tail)

theorem forceDigits_eq {β : Type} (ds : List AffineDigit) (next : List AffineDigit → β) :
    forceDigits ds next = next ds := by
  induction ds generalizing next with
  | nil => rfl
  | cons d ds ih => simp only [forceDigits, forceDigit_eq, ih]

/-- `affineWindowRead` (UR/LownerAffineFormula) verbatim, with `planeSymSide` in place of
`affineSide` in its last line. -/
def planeSymWindowRead (n d : ℕ) (sources : List (List AffineDigit))
    (key : LownerArmReadKey) : Option (PlaneSymSide × PlaneSymSide) :=
  let bounds : LownerLabelBounds := ⟨key.lower, key.upper⟩
  let offsets := sources.zip key.offsets
  let digits := (List.range key.upper).map fun j =>
    offsets.foldl (fun total (digitsAt, offset) =>
      total.plus (digitsAt[min n ((j : ℤ) + offset).toNat]?.getD AffineDigit.zero)) AffineDigit.zero
  forceDigits digits fun digits => do
    let digit (j : ℕ) := digits[j]?.getD AffineDigit.zero
    let rows := bounds.labels 0
    let cols := bounds.labels 1
    let load j := (Normal.ofList [(d : ℤ)], normalAffine (digit j).value)
    let entry (i j : ℕ) :=
      if i = j then normalAffine (digit i).derivative
      else
        let v := subCoeffs (digit j).value (digit i).value
        let k := (j : ℤ) - (i : ℤ)
        normalAffine (v.1 / k, v.2 / k)
    let frame : LownerJointFrame Normal :=
      ⟨cols.map load, rows.map fun i => ⟨load i, cols.map (entry i)⟩⟩
    let early (rs cs : List ℕ) :=
      (cs.filter fun j => j < key.earlyStop && rs.all (fun i => entry i j == 0)).length
    let (c, r) ← lownerAffineJointRead frame
    pure (planeSymSide c (early rows cols), planeSymSide r (early cols rows))

theorem affine_zip_fold (a : LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) (j : ℕ) (ts : List AffineTerm) (z : AffineDigit) :
    ((ts.map (affinePrefix a.geometry.periods (affineDigitScale a) (affineWeightDenominator a.terms))).zip
      (ts.map fun t =>
        (if w.cutBelow t.label then (1 : ℤ) else 0) - i.floors[t.label]?.getD 0)).foldl
      (fun total (digitsAt, offset) =>
        total.plus (digitsAt[min a.geometry.periods ((j : ℤ) + offset).toNat]?.getD AffineDigit.zero)) z =
    ts.foldl (fun total t => total.plus (affineWindowTermDigit a i w j t)) z := by
  induction ts generalizing z with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons, List.map_cons, List.zip_cons_cons, List.foldl_cons, List.foldl_cons]
    have he : (j : ℤ) + ((if w.cutBelow t.label then (1 : ℤ) else 0) - i.floors[t.label]?.getD 0) =
        (j : ℤ) - i.floors[t.label]?.getD 0 + (if w.cutBelow t.label then (1 : ℤ) else 0) := by ring
    dsimp only
    rw [he, ih]
    rfl

/-- The classified symbolic read is the classification of the ℤ[T] read of the symbolic window
frame, with the original early-axis test.  Proof: that of `affineWindowRead_exact`. -/
theorem planeSymWindowRead_exact (a : LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) :
    let b := armCountedWindowBounds i w
    planeSymWindowRead a.geometry.periods (affineDigitScale a * affineWeightDenominator a.terms)
      (a.terms.map (affinePrefix a.geometry.periods (affineDigitScale a) (affineWeightDenominator a.terms)))
      (affineWindowKeyAt a i w) =
      (lownerAffineJointRead (affineRawWindowFrame a i w)).map (fun (c, r) =>
        (planeSymSide c (affineRawWindowEarly a i w (b.labels 0) (b.labels 1)),
          planeSymSide r (affineRawWindowEarly a i w (b.labels 1) (b.labels 0)))) := by
  dsimp only
  unfold planeSymWindowRead
  rw [forceDigits_eq]
  let b := armCountedWindowBounds i w
  let raw := (List.range b.upper).map (affineWindowDigitAt a i w)
  have hRaw :
      ((List.range (affineWindowKeyAt a i w).upper).map fun j =>
        ((a.terms.map (affinePrefix a.geometry.periods (affineDigitScale a)
          (affineWeightDenominator a.terms))).zip (affineWindowKeyAt a i w).offsets).foldl
          (fun total (digitsAt, offset) =>
            total.plus (digitsAt[min a.geometry.periods ((j : ℤ) + offset).toNat]?.getD AffineDigit.zero))
          AffineDigit.zero) = raw := by
    have hU : (affineWindowKeyAt a i w).upper = b.upper := rfl
    rw [hU]
    apply List.map_congr_left
    intro j _
    simpa only [affineWindowKeyAt, affineWindowKey, List.map_map, Function.comp_def, affineWindowDigitAt]
      using affine_zip_fold a i w j a.terms AffineDigit.zero
  simp only [hRaw]
  have hd (j : ℕ) : raw[j]?.getD AffineDigit.zero = affineRawWindowDigit a i w j := by
    change raw[j]?.getD AffineDigit.zero = if j < b.upper then affineWindowDigitAt a i w j else AffineDigit.zero
    by_cases hj : j < b.upper
    · have hj' : j < (List.range b.upper).length := by simpa only [List.length_range] using hj
      rw [show raw[j]? = some (affineWindowDigitAt a i w j) from by
        simp only [raw, List.getElem?_map, List.getElem?_eq_getElem hj', List.getElem_range, Option.map_some]]
      simp only [hj, ite_true, Option.getD_some]
    · rw [show raw[j]? = none from by
        apply List.getElem?_eq_none
        simpa only [raw, List.length_map, List.length_range] using Nat.le_of_not_gt hj]
      simp only [hj, ite_false, Option.getD_none]
  simp only [hd]
  change (do
    let (c, r) ← lownerAffineJointRead (affineRawWindowFrame a i w)
    pure (planeSymSide c (affineRawWindowEarly a i w (b.labels 0) (b.labels 1)),
      planeSymSide r (affineRawWindowEarly a i w (b.labels 1) (b.labels 0)))) = _
  cases lownerAffineJointRead (affineRawWindowFrame a i w) <;> rfl

#print axioms planeSymWindowRead_exact
#print axioms planeLevelNormal_ratio
#print axioms planeLevelNormal_den_ne

end CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic
