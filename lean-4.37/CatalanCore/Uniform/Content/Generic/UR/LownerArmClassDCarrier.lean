module

public import CatalanCore.Uniform.Content.Generic.UR.LownerArmClassDCarrierRead
public import CatalanCore.Uniform.Decay.Class.ClassDLownerStep

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.ClassD

open Filter Finset
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Content.Shape CatalanCore.Uniform.Content.Wire
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR

/-- The fixed mode used by the ordinary periodic carrier. All modes remain
available in the content theorem that bounds its members. -/
def armCarrierMode (D : TranslatedArmDesign) : TranslatedArmMode :=
  D.modes.headD ⟨0, []⟩

theorem armCarrierMode_mem {D : TranslatedArmDesign} (h : D.Covers) :
    armCarrierMode D ∈ D.modes := by
  rcases hm : D.modes with _ | ⟨m, ms⟩
  · exact (h.2.2.1 hm).elim
  · simp [armCarrierMode, hm]

/-- The recorded physical strides are even and make the suffix and all
moving heads integral. This preserves the existing periodic geometry at
exactly the descriptor's scale. -/
structure ArmCarrierLattice (D : TranslatedArmDesign) : Prop where
  even : 2 ∣ D.stride
  suffix_eq : armModeRankSuffix (armCarrierMode D) * (D.stride : ℚ) =
    (armModeSuffixAt (armCarrierMode D) D.stride : ℚ)
  move_eq : ∀ t ∈ D.collectedTerms,
    armModeRankMove (armCarrierMode D) t.1 * (D.stride : ℚ) =
      (armModeMoveAt (armCarrierMode D) D.stride t.1 : ℚ)

instance (D : TranslatedArmDesign) : Decidable (ArmCarrierLattice D) :=
  decidable_of_iff
    (2 ∣ D.stride ∧
      armModeRankSuffix (armCarrierMode D) * (D.stride : ℚ) =
        (armModeSuffixAt (armCarrierMode D) D.stride : ℚ) ∧
      ∀ t ∈ D.collectedTerms, armModeRankMove (armCarrierMode D) t.1 * (D.stride : ℚ) =
        (armModeMoveAt (armCarrierMode D) D.stride t.1 : ℚ))
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.even, h.suffix_eq, h.move_eq⟩⟩

abbrev armCarrierTerm (D : TranslatedArmDesign) (j : Fin D.collectedTerms.length) :
    ℚ × ℕ × ℚ :=
  D.collectedTerms[j.val]'j.isLt

theorem armCarrierTerm_mem (D : TranslatedArmDesign) (j : Fin D.collectedTerms.length) :
    armCarrierTerm D j ∈ D.collectedTerms :=
  List.getElem_mem _

private theorem armCarrier_scale_mul (D : TranslatedArmDesign) (r k : ℕ) (v : ℚ)
    (h : v * (D.stride : ℚ) = (k : ℚ)) :
    v * (↑(D.stride * r) : ℚ) = (↑(k * r) : ℚ) := by
  push_cast
  rw [← mul_assoc, h]

theorem armCarrierSuffix_pos {D : TranslatedArmDesign} (h : D.Covers) :
    0 < 2 * armModeRankSuffix (armCarrierMode D) := by
  have hm := h.2.2.2.2.2 _ (armCarrierMode_mem h)
  unfold armModeRankSuffix
  exact mul_pos (by norm_num) (div_pos hm.1 (by linarith [hm.2.1]))

/-- The physical pole has the descriptor's collected weight and the exact
moving head of the fixed mode. -/
def armCarrierPole (D : TranslatedArmDesign) (h : D.Covers)
    (j : Fin D.collectedTerms.length) : ClassDPole where
  offset := (armCarrierTerm D j).1
  offset_pos := (h.2.2.2.1 _ (armCarrierTerm_mem D j)).1
  offset_le := (h.2.2.2.1 _ (armCarrierTerm_mem D j)).2.1
  order := (armCarrierTerm D j).2.1
  order_pos := (h.2.2.2.1 _ (armCarrierTerm_mem D j)).2.2.1
  weight := (armCarrierTerm D j).2.2
  head := fun r => armModeMoveAt (armCarrierMode D) (D.stride * r) (armCarrierTerm D j).1
  headRate := armModeRankMove (armCarrierMode D) (armCarrierTerm D j).1
  headError := 0

/-- Apply the existing Class D rational carrier construction to the
descriptor's pole table, including its unshifted centre. -/
noncomputable def armRationalCarrier (D : TranslatedArmDesign) (h : D.Covers)
    (L : ArmCarrierLattice D) : ClassDRationalDesign where
  centre := ∑ j, ∑' k : ℕ, ((armCarrierPole D h j).diagonalTerm k : ℝ)
  stride := D.stride
  stride_pos := h.1
  depth := fun _ => D.depth
  depthBound := D.depth
  depth_le := Eventually.of_forall fun _ => le_rfl
  geometry := fun r => (altGeom (2 * armModeRankSuffix (armCarrierMode D))
    (armCarrierSuffix_pos h)).geometry (D.stride * r)
  value := fun r i => ∑ j, ∑ k ∈ range i, (armCarrierPole D h j).increment r k
  diagonal := fun r i => ∑ j, ∑ k ∈ range (i + (armCarrierPole D h j).head r),
    (armCarrierPole D h j).diagonalTerm k
  poleCount := D.collectedTerms.length
  pole := armCarrierPole D h
  blocks := altGeom (2 * armModeRankSuffix (armCarrierMode D)) (armCarrierSuffix_pos h)
  geometry_eq := fun _ => rfl
  pole_balance := by
    have hb := h.2.2.2.2.1
    have hl : (D.collectedTerms.map fun t => if t.2.1 = 1 then t.2.2 else 0).sum =
        ((D.collectedTerms.filter fun t => t.2.1 == 1).map fun t => t.2.2).sum := by
      generalize D.collectedTerms = l
      induction l with
      | nil => rfl
      | cons t l ih => by_cases ht : t.2.1 = 1 <;> simp [ht, ih]
    rw [← hl, ← List.ofFn_getElem_eq_map, List.sum_ofFn] at hb
    exact hb
  head_close := by
    intro r j
    have hmove := armCarrier_scale_mul D r _ _
      (L.move_eq _ (armCarrierTerm_mem D j))
    have hhead : (armCarrierPole D h j).head r =
        armModeMoveAt (armCarrierMode D) D.stride (armCarrierTerm D j).1 * r := by
      change ⌊armModeRankMove (armCarrierMode D) (armCarrierTerm D j).1 *
        (↑(D.stride * r) : ℚ)⌋₊ = _
      rw [hmove, Nat.floor_natCast]
    have hh : ((armCarrierPole D h j).head r : ℚ) =
        (armCarrierPole D h j).headRate * (↑(D.stride * r) : ℚ) := by
      rw [hhead]
      exact hmove.symm
    have hr : ((armCarrierPole D h j).head r : ℝ) =
        ((armCarrierPole D h j).headRate : ℝ) * (↑(D.stride * r) : ℝ) := by
      exact_mod_cast hh
    rw [hr, sub_self, abs_zero]
    exact le_rfl
  value_eq := fun _ _ => rfl
  diagonal_eq := fun _ _ => rfl
  centre_eq := rfl

noncomputable abbrev armClassDCarrier (D : TranslatedArmDesign) (h : D.Covers) (L : ArmCarrierLattice D) :
    ClassDDesign :=
  (armRationalCarrier D h L).toClassDDesign

theorem armClassDCarrier_common (D : TranslatedArmDesign) (h : D.Covers)
    (L : ArmCarrierLattice D) (r : ℕ) :
    ((armClassDCarrier D h L).geometry r).C = range (D.stride * r) :=
  altGeom_C _ _ _

private theorem armCarrierGeometry_even {D : TranslatedArmDesign}
    (L : ArmCarrierLattice D) (r : ℕ) : (D.stride * r) % 2 = 0 :=
  Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left L.even r)

private theorem armClassDCarrier_suffix (D : TranslatedArmDesign) (h : D.Covers)
    (L : ArmCarrierLattice D) (r : ℕ) :
    ((armClassDCarrier D h L).geometry r).k =
      armModeSuffixAt (armCarrierMode D) (D.stride * r) := by
  let c := 2 * armModeRankSuffix (armCarrierMode D)
  let hc := armCarrierSuffix_pos h
  let n := D.stride * r
  let k := armModeSuffixAt (armCarrierMode D) D.stride * r
  have he := armCarrierGeometry_even L r
  have hinj : Function.Injective (fun i : ℕ => n + 2 * i) := by
    intro a b hab
    change n + 2 * a = n + 2 * b at hab
    omega
  have hs := armCarrier_scale_mul D r _ _ L.suffix_eq
  have hs₁ : c * (n : ℚ) / 2 = (k : ℚ) := by
    dsimp [c, n, k] at *
    linarith only [hs]
  have hs₂ : (c * (n : ℚ) - 1) / 2 = (k : ℚ) - 1 / 2 := by linarith only [hs₁]
  have hf : armModeSuffixAt (armCarrierMode D) (D.stride * r) = k := by
    unfold armModeSuffixAt
    rw [hs, Nat.floor_natCast]
  have hc₁ : ⌈(k : ℚ) - 1 / 2⌉₊ = k := by
    by_cases hk : k = 0
    · simp [hk]
    · apply (Nat.ceil_eq_iff hk).mpr
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk), Nat.cast_one]
      constructor <;> linarith
  change ((altGeom c hc).geometry n).X'.card = _
  rw [altGeom_X _ _ he, Finset.card_image_of_injective _ hinj, Finset.card_range,
    altGeom_borderSize _ _ he, hs₁, hs₂, Nat.ceil_natCast, hc₁, min_self, hf]

private theorem armCarrierShape (D : TranslatedArmDesign) (h : D.Covers)
    (L : ArmCarrierLattice D) (r : ℕ) :
    HybShape (armRationalCarrier D h L).blocks (D.stride * r) :=
  altGeom_hybShape _ _ (armCarrierGeometry_even L r)

private theorem armCarrier_increment (D : TranslatedArmDesign) (h : D.Covers) (r a : ℕ) :
    (RatData.ofTerms (armModeTermsAt D (armCarrierMode D) (D.stride * r)) : RatData ℚ).r a =
      ∑ j, (armCarrierPole D h j).increment r a := by
  simp only [RatData.r, RatData.ofTerms, armModeTermsAt, Polynomial.eval_zero, add_zero, List.map_map]
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  let p := armCarrierPole D h j
  change p.weight * (((a : ℚ) + (p.offset + (p.head r : ℚ))) ^ p.order)⁻¹ = p.increment r a
  rw [ClassDPole.increment, Nat.cast_add, div_eq_mul_inv]
  rw [show (a : ℚ) + (p.offset + (p.head r : ℚ)) = (a : ℚ) + (p.head r : ℚ) + p.offset by ring]

private theorem armCarrier_derivative (D : TranslatedArmDesign) (h : D.Covers) (r a : ℕ) :
    (RatData.ofTerms (armModeTermsAt D (armCarrierMode D) (D.stride * r)) : RatData ℚ).dr a =
      -∑ j, (armCarrierPole D h j).diagonalTerm (a + (armCarrierPole D h j).head r) := by
  simp only [RatData.dr, RatData.ofTerms, armModeTermsAt, Polynomial.derivative_zero,
    Polynomial.eval_zero, add_zero, List.map_map]
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let p := armCarrierPole D h j
  change -((p.order : ℚ) * p.weight) *
    (((a : ℚ) + (p.offset + (p.head r : ℚ))) ^ (p.order + 1))⁻¹ =
    -p.diagonalTerm (a + p.head r)
  rw [ClassDPole.diagonalTerm, Nat.cast_add, div_eq_mul_inv, neg_mul]
  rw [show (a : ℚ) + (p.offset + (p.head r : ℚ)) = (a : ℚ) + (p.head r : ℚ) + p.offset by ring]

private theorem map_range_sum (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem armCarrier_offset (D : TranslatedArmDesign) (h : D.Covers) (r : ℕ) :
    armModeOffsetAt D (armCarrierMode D) (D.stride * r) =
      ∑ j, ∑ k ∈ range ((armCarrierPole D h j).head r), (armCarrierPole D h j).diagonalTerm k := by
  unfold armModeOffsetAt
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  let p := armCarrierPole D h j
  change (p.order : ℚ) * p.weight *
      (((List.range (p.head r)).flatMap fun a : ℕ => [((a : ℕ) : ℚ)]).map
        fun k : ℚ => ((p.offset + k) ^ (p.order + 1))⁻¹).sum =
      ∑ k ∈ range (p.head r), p.diagonalTerm k
  have hmap : ((List.range (p.head r)).flatMap fun a : ℕ => [((a : ℕ) : ℚ)]) =
      (List.range (p.head r)).map fun a : ℕ => ((a : ℕ) : ℚ) :=
    List.flatMap_pure_eq_map _ _
  rw [hmap, List.map_map, map_range_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [ClassDPole.diagonalTerm, div_eq_mul_inv, add_comm]

private theorem armCarrier_prefix (D : TranslatedArmDesign) (h : D.Covers)
    (L : ArmCarrierLattice D) (r a : ℕ) :
    (RatData.ofTerms (armModeTermsAt D (armCarrierMode D) (D.stride * r)) : RatData ℚ).f a =
      (armClassDCarrier D h L).value r a := by
  rw [RatData.f, (armRationalCarrier D h L).value_eq, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => armCarrier_increment D h r k

private theorem armCarrier_diagonal (D : TranslatedArmDesign) (h : D.Covers)
    (L : ArmCarrierLattice D) (r a : ℕ) :
    -armModeOffsetAt D (armCarrierMode D) (D.stride * r) +
      (RatData.ofTerms (armModeTermsAt D (armCarrierMode D) (D.stride * r)) : RatData ℚ).dsum a =
        -(armClassDCarrier D h L).diagonal r a := by
  rw [armCarrier_offset D h, RatData.dsum, (armRationalCarrier D h L).diagonal_eq]
  simp only [armCarrier_derivative D h, Finset.sum_neg_distrib]
  rw [Finset.sum_comm, ← neg_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.add_comm a, Finset.sum_range_add]
  congr 1
  exact Finset.sum_congr rfl fun k _ =>
    congrArg (armCarrierPole D h j).diagonalTerm (Nat.add_comm _ _)

/-- Every positive member of the constructed carrier is the same
recentered determinant used by the signed content estimate. -/
noncomputable def armClassDCarrier_binding (D : TranslatedArmDesign) (h : D.Covers)
    (L : ArmCarrierLattice D) : ClassDArmBinding D (armClassDCarrier D h L) where
  stride_eq := rfl
  common_eq := armClassDCarrier_common D h L
  depth_le := fun _ => le_rfl
  mode := fun _ => armCarrierMode D
  mode_mem := fun _ _ => armCarrierMode_mem h
  polynomial_eq := by
    intro i _
    exact classD_arm_polynomial_eq _ (armClassDCarrier_common D h L) D (armCarrierMode D) i
      (armClassDCarrier_suffix D h L _) (armCarrierShape D h L _).xs_eq
      (armCarrierShape D h L _).ys_eq (armCarrier_prefix D h L i.1) (armCarrier_diagonal D h L i.1)

private theorem nodup_erase_keys {α : Type*} [DecidableEq α] (l : List α) :
    l.eraseDups.Nodup := by
  cases l with
  | nil => simp
  | cons a l =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, nodup_erase_keys _⟩
    simp [List.mem_eraseDups]
termination_by l.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem armCarrier_keys_nodup (D : TranslatedArmDesign) :
    (D.collectedTerms.map fun t => (t.1, t.2.1)).Nodup := by
  let keys := (D.terms.map fun t => (t.1, t.2.1)).eraseDups
  let term (k : ℚ × ℕ) := (k.1, k.2, D.toCauchy.netCoeff k.1 k.2)
  change (((keys.map term).filter fun t => t.2.2 != 0).map fun t => (t.1, t.2.1)).Nodup
  rw [List.filter_map, List.map_map]
  change (List.map (fun k : ℚ × ℕ => (k.1, k.2)) (keys.filter _)).Nodup
  have hi : (fun k : ℚ × ℕ => (k.1, k.2)) = id := by
    funext k
    cases k
    rfl
  rw [hi, List.map_id]
  exact (show keys.Nodup from nodup_erase_keys _).filter _

/-- The carrier has precisely the distinct nonzero collected poles. Orders
at the same offset inherit a single translated head from the descriptor. -/
theorem armCarrier_stepPoleCover (D : TranslatedArmDesign) (h : D.Covers) (L : ArmCarrierLattice D) :
    (armRationalCarrier D h L).StepPoleCover where
  nonzero j := by
    let t := armCarrierTerm D j
    exact ((D.mem_collectedTerms_iff t.1 t.2.1 t.2.2).mp (armCarrierTerm_mem D j)).2.2
  distinct := by
    intro j k hjk
    let keys := D.collectedTerms.map fun t => (t.1, t.2.1)
    have hn : keys.Nodup := armCarrier_keys_nodup D
    have hj : j.val < keys.length := by
      simp only [keys, List.length_map]
      exact j.isLt
    have hk : k.val < keys.length := by
      simp only [keys, List.length_map]
      exact k.isLt
    change ((armCarrierTerm D j).1, (armCarrierTerm D j).2.1) =
      ((armCarrierTerm D k).1, (armCarrierTerm D k).2.1) at hjk
    apply Fin.ext
    apply (hn.getElem_inj_iff (hi := hj) (hj := hk)).mp
    simpa only [keys, List.getElem_map, armCarrierTerm] using hjk
  head_eq j k hj r := by
    change (armCarrierTerm D j).1 = (armCarrierTerm D k).1 at hj
    change armModeMoveAt (armCarrierMode D) (D.stride * r) (armCarrierTerm D j).1 =
      armModeMoveAt (armCarrierMode D) (D.stride * r) (armCarrierTerm D k).1
    rw [hj]

/-- The existing rational-carrier N02 theorem at the descriptor's depth. -/
noncomputable def armClassDCarrier_step (D : TranslatedArmDesign) (h : D.Covers)
    (L : ArmCarrierLattice D)
    (hl : 2 ≤ (armRationalCarrier D h L).effectiveStepDegree)
    (hu : (armRationalCarrier D h L).effectiveStepDegree / 2 ≤ D.depth) :
    (armClassDCarrier D h L).LownerStep :=
  (armRationalCarrier D h L).lownerStep_of_rational (armCarrier_stepPoleCover D h L)
    hl _ (armCarrierSuffix_pos h) rfl L.even (Eventually.of_forall fun _ => hu)

#print axioms armCarrier_stepPoleCover
#print axioms armClassDCarrier_step

#print axioms armRationalCarrier
#print axioms armClassDCarrier_binding

end CatalanCore.Uniform.ClassD
