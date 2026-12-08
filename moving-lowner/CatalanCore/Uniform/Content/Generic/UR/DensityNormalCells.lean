module

public import CatalanCore.Uniform.Content.Generic.UR.DensityNorm
public import CatalanCore.Uniform.Content.Generic.UR.DensityGlobal

@[expose] public section

/-! Real normaliser density and structural cells of the bounded-search density. -/

set_option autoImplicit false

open Set Finset

namespace CatalanCore.Uniform.Content.Generic.UR

/-- On a cell with floor (m), one normaliser point has these affine coefficients. -/
def normDensityForm (H : ℚ) (np : NormPoint) (m : ℤ) : Form :=
  match np.kind with
  | .fact => ⟨np.c * m, 0⟩
  | .basis => ⟨np.c / np.N * ((m : ℚ) * normDensityPos H np),
      -(np.c / np.N * ((m : ℚ) * ((m : ℚ) + 1) / 2))⟩
  | .basisEndpoint => ⟨np.c / 2 * ((m : ℚ) * normDensityPos H np),
      -(np.c / 2 * ((m : ℚ) * ((m : ℚ) + 1) / 2))⟩

/-- The real normaliser density evaluates each normaliser floor at the given point. -/
noncomputable def normDensityReal (P : PointForm) (x : ℝ) : ℝ :=
  (P.norm.map fun np =>
    (normDensityForm P.H np ⌊(normDensityPos P.H np : ℝ) / x⌋).evalR x).sum

theorem normDensityReal_cast (P : PointForm) (x : ℚ) :
    normDensityReal P (x : ℝ) = (((P.norm.map (normDensityTerm P.H x)).sum : ℚ) : ℝ) := by
  unfold normDensityReal
  push_cast
  congr 1
  rw [List.map_map]
  refine List.map_congr_left fun np _ => ?_
  have hq : ⌊(normDensityPos P.H np : ℝ) / (x : ℝ)⌋ = qT (normDensityPos P.H np) x := by
    rw [← Rat.cast_div, Rat.floor_cast]
    rfl
  have hf : ∀ f : Form, f.evalR (x : ℝ) = (f.eval x : ℚ) := by
    intro f
    simp [Form.evalR, Form.eval]
  rw [hq, hf]
  simp only [Function.comp_apply]
  apply congrArg (fun z : ℚ => (z : ℝ))
  cases hk : np.kind <;> simp only [normDensityForm, normDensityTerm, hk, Form.eval, Fint] <;> ring

/-- A node-family carrier for the normaliser breakpoints. Its thresholds record
the positions in the factorial arguments. -/
def normCarrier (P : PointForm) : NodeFamily :=
  { segments := P.norm.map fun np => ⟨normDensityPos P.H np, 0, 0⟩ }

lemma normCarrier_mem (P : PointForm) {np : NormPoint} (hnp : np ∈ P.norm) :
    normDensityPos P.H np ∈ (normCarrier P).thresholdSet :=
  (normCarrier P).lo_mem_thresholdSet (s := ⟨normDensityPos P.H np, 0, 0⟩) (List.mem_map_of_mem hnp)

/-- The normaliser is rational affine on any open interval free of its structural breaks. -/
theorem normDensityReal_affine (P : PointForm) {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r)
    (hfree : ∀ b ∈ (normCarrier P).breaks, (b : ℝ) ∉ Ioo l r) :
    ∃ A B : ℚ, ∀ x ∈ Ioo l r, normDensityReal P x = (A : ℝ) + (B : ℝ) * x := by
  let x₀ := (l + r) / 2
  have hx₀ : x₀ ∈ Ioo l r := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  let f (np : NormPoint) := normDensityForm P.H np ⌊(normDensityPos P.H np : ℝ) / x₀⌋
  refine ⟨(P.norm.map fun np => (f np).u).sum, (P.norm.map fun np => (f np).v).sum, fun x hx => ?_⟩
  have hq := qvecR_eq_of_free (G := normCarrier P) hl hfree hx hx₀
  unfold normDensityReal
  have hm : (P.norm.map fun np =>
      (normDensityForm P.H np ⌊(normDensityPos P.H np : ℝ) / x⌋).evalR x) =
      P.norm.map (fun np => (f np).evalR x) := by
    refine List.map_congr_left fun np hnp => ?_
    have hnp' := congrFun hq ⟨normDensityPos P.H np, normCarrier_mem P hnp⟩
    simp only [qvecR] at hnp'
    simp only [f, hnp']
  rw [hm]
  generalize P.norm = xs
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    simp only [Form.evalR]
    push_cast
    ring

/-- Structural breakpoints of the density, including integer points to bound every
structural interval on the right. -/
def densityStructuralBreaks (F : NodeFamily) (P : PointForm) : Set ℚ :=
  F.rowFam.breaks ∪ (normCarrier P).breaks ∪ Set.range (fun k : ℕ => (k : ℚ))

/-- Only finitely many structural breaks meet a positive compact window. -/
lemma densityStructuralBreaks_finite (F : NodeFamily) (P : PointForm)
    {lo : ℚ} (hlo : 0 < lo) (hi : ℚ) :
    (densityStructuralBreaks F P ∩ Icc lo hi).Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt hi
  have hnat : (Set.range (fun k : ℕ => (k : ℚ)) ∩ Icc lo hi).Finite := by
    refine ((Finset.finite_toSet (range N)).image (fun k : ℕ => (k : ℚ))).subset ?_
    rintro _ ⟨⟨k, rfl⟩, _, hk⟩
    have hk' : (k : ℚ) < N := hk.trans_lt hN
    exact ⟨k, Finset.mem_range.mpr (by exact_mod_cast hk'), rfl⟩
  unfold densityStructuralBreaks
  rw [Set.union_inter_distrib_right, Set.union_inter_distrib_right]
  exact ((F.rowFam.breaks_finite hlo hi).union ((normCarrier P).breaks_finite hlo hi)).union hnat

/-- The bounded-search count model with the normaliser added. -/
noncomputable def normalisedLadderFrom (F : NodeFamily) (P : PointForm)
    (lo hi : QVec F.rowFam → ℤ) (N : QVec F.rowFam → ℝ → ℤ → ℝ) (x : ℝ) : ℝ :=
  keyLadderFrom F.rowFam (max P.H 0) lo hi N x + normDensityReal P x

/-- The ordinary-class density before selecting the floor-vector cut functions. -/
noncomputable def normalisedKeyDensity (F : NodeFamily) (P : PointForm)
    (lo hi : QVec F.rowFam → ℤ) (size : QVec F.rowFam → ℕ) (x : ℝ) : ℝ :=
  normalisedLadderFrom F P lo hi (fun q => keyDensityCount F q (size q)) x

/-- Extend the row and normaliser breakpoints by finitely many points and
refine each structural interval by the crossings of its affine alternatives. -/
noncomputable def densityStructural_cellData (F : NodeFamily) (P : PointForm)
    (extra : Finset ℚ) (φ : ℝ → ℝ)
    (hlocal : ∀ l r : ℝ, 0 ≤ l → l < r →
      (∀ b ∈ F.rowFam.breaks, (b : ℝ) ∉ Ioo l r) →
      (∀ b ∈ (normCarrier P).breaks, (b : ℝ) ∉ Ioo l r) →
      (∀ b ∈ extra, (b : ℝ) ∉ Ioo l r) →
      ∃ S : Finset (ℚ × ℚ), ∃ hS : S.Nonempty, ∀ x ∈ Ioo l r,
        φ x = (PMModel.mk l r S hS).ev x) : CellData φ := by
  let castQ := fun q : ℚ => (q : ℝ)
  let Bs := castQ '' (densityStructuralBreaks F P ∪ (extra : Set ℚ))
  have hrat : ∀ b ∈ Bs, ∃ q : ℚ, (q : ℝ) = b := by
    rintro b ⟨q, _, rfl⟩
    exact ⟨q, rfl⟩
  have hfin : ∀ a b : ℝ, 0 < a → (Bs ∩ Icc a b).Finite := by
    intro a b ha
    obtain ⟨a', ha'₀, haa'⟩ := exists_rat_btwn ha
    obtain ⟨b', hb'⟩ := exists_rat_gt b
    have ha'Q : (0 : ℚ) < a' := by exact_mod_cast ha'₀
    have hfinQ : ((densityStructuralBreaks F P ∪ (extra : Set ℚ)) ∩ Icc a' b').Finite := by
      rw [Set.union_inter_distrib_right]
      exact (densityStructuralBreaks_finite F P ha'Q b').union
        ((Finset.finite_toSet extra).inter_of_left _)
    refine (hfinQ.image castQ).subset ?_
    rintro _ ⟨⟨q, hq, rfl⟩, haq, hqb⟩
    have ha'q : (a' : ℝ) ≤ (q : ℝ) := haa'.le.trans haq
    have hqb' : (q : ℝ) ≤ b' := hqb.trans hb'.le
    exact ⟨q, ⟨hq, by exact_mod_cast ha'q, by exact_mod_cast hqb'⟩, rfl⟩
  have habove : ∀ x : ℝ, 0 < x → ∃ b ∈ Bs, x < b := by
    intro x _
    obtain ⟨n, hn⟩ := exists_nat_gt x
    refine ⟨n, ⟨(n : ℚ), Or.inl (Or.inr ⟨n, rfl⟩), by simp [castQ]⟩, hn⟩
  apply (PMData.ofLocal Bs hrat hfin habove ?_).cellData
  intro l r hl hlr hfree
  have hnorm : ∀ b ∈ (normCarrier P).breaks, (b : ℝ) ∉ Ioo l r :=
    fun b hb => hfree (b : ℝ) ⟨b, Or.inl (Or.inl (Or.inr hb)), rfl⟩
  have hrow : ∀ b ∈ F.rowFam.breaks, (b : ℝ) ∉ Ioo l r :=
    fun b hb => hfree (b : ℝ) ⟨b, Or.inl (Or.inl (Or.inl hb)), rfl⟩
  have hextra : ∀ b ∈ extra, (b : ℝ) ∉ Ioo l r :=
    fun b hb => hfree (b : ℝ) ⟨b, Or.inr hb, rfl⟩
  exact hlocal l r hl hlr hrow hnorm hextra

/-- Cell decomposition for a count model with finitely many additional structural
breaks. The matrix target and point-form normaliser may have separate scales. -/
noncomputable def keyLadderFrom_norm_cellData (F : NodeFamily) (P : PointForm) (H : ℚ)
    (lo hi : QVec F.rowFam → ℤ) (N : QVec F.rowFam → ℝ → ℤ → ℝ) (extra : Finset ℚ)
    (hcut : ∀ q, lo q ≤ hi q)
    (hN : ∀ l r : ℝ, 0 ≤ l → l < r →
      (∀ b ∈ F.rowFam.breaks, (b : ℝ) ∉ Ioo l r) →
      (∀ b ∈ extra, (b : ℝ) ∉ Ioo l r) →
      ∀ q, ∃ A B : ℤ → ℚ, ∀ w x, x ∈ Ioo l r → N q x w = (A w : ℝ) + (B w : ℝ) * x) :
    CellData (fun x => keyLadderFrom F.rowFam H lo hi N x + normDensityReal P x) := by
  apply densityStructural_cellData F P extra
  intro l r hl hlr hrow hnorm hextra
  obtain ⟨A, B, hAB⟩ := normDensityReal_affine P hl hlr hnorm
  obtain ⟨S, hS, he⟩ := keyLadderFrom_local F.rowFam H lo hi N hl hlr hrow hcut
    (hN l r hl hlr hrow hextra) A B
  exact ⟨S, hS, fun x hx => by simpa only [hAB x hx] using he x hx⟩

/-- Cell decomposition at the rounded sum-design target. -/
noncomputable def normalisedLadderFrom_cellData (F : NodeFamily) (P : PointForm)
    (lo hi : QVec F.rowFam → ℤ) (N : QVec F.rowFam → ℝ → ℤ → ℝ) (extra : Finset ℚ)
    (hcut : ∀ q, lo q ≤ hi q)
    (hN : ∀ l r : ℝ, 0 ≤ l → l < r →
      (∀ b ∈ F.rowFam.breaks, (b : ℝ) ∉ Ioo l r) →
      (∀ b ∈ extra, (b : ℝ) ∉ Ioo l r) →
      ∀ q, ∃ A B : ℤ → ℚ, ∀ w x, x ∈ Ioo l r → N q x w = (A w : ℝ) + (B w : ℝ) * x) :
    CellData (normalisedLadderFrom F P lo hi N) :=
  keyLadderFrom_norm_cellData F P (max P.H 0) lo hi N extra hcut hN

/-- The ordinary bounded-search ladder and normaliser on the positive axis. -/
noncomputable def keyLadderDensity_cellData (F : NodeFamily) (P : PointForm)
    (lo hi : QVec F.rowFam → ℤ) (size : QVec F.rowFam → ℕ) (hcut : ∀ q, lo q ≤ hi q) :
    CellData (normalisedKeyDensity F P lo hi size) :=
  normalisedLadderFrom_cellData F P lo hi (fun q => keyDensityCount F q (size q)) ∅ hcut
    (fun _ _ hl hlr hfree _ q => keyDensityCount_affine F q (size q) hl hlr hfree)

end CatalanCore.Uniform.Content.Generic.UR
