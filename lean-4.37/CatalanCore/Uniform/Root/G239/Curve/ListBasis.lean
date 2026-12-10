module

public import CatalanCore.Uniform.Root.G239.Curve.ListPolynomialSound

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.ListPolynomial

theorem basisCheck_sound (es : List ℕ) (lo mass : ℤ) (n D d : ℕ)
    (C R : List ℤ) (weights : List ℕ) (S : ℤ)
    (hS : 0<S) (hD : 1≤D) (hC : C.length=n) (hR : R.length=n)
    (checked : basisCheck es lo mass n D d (powerTable C d) (powerTable R d)
      ((List.range (D+1)).map (fun k => S^k)) weights=true) :
    ((lo : ℝ)/(S : ℝ) ≤ monomial es (C.map (fun (c : ℤ) => (c : ℝ)/(S : ℝ))) ∧
      monomial es (C.map (fun (c : ℤ) => (c : ℝ)/(S : ℝ))) ≤ ((lo : ℝ)+1)/(S : ℝ)) ∧
      mass=(weightedDegree es weights : ℤ)*integerMonomial es R := by
  simp only [basisCheck,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.all_eq_true,and_assoc] at checked
  obtain ⟨hlen,he,hdegree,hl,hu,hm⟩ := checked
  have hc : es.length=C.length := hlen.trans hC.symm
  have hr : es.length=R.length := hlen.trans hR.symm
  have hidx : D-1<D+1 := by omega
  rw [power_entry S (D+1) (D-1) hidx] at hl hu
  have hv := homogeneousTerm_sound es C S D d (ne_of_gt hS) hc he hdegree
  have hs : (0 : ℝ)<(S : ℝ) := by exact_mod_cast hS
  have hp : (0 : ℝ)<(S : ℝ)^(D-1) := pow_pos hs _
  have hpow : (S : ℝ)^D = (S : ℝ)*(S : ℝ)^(D-1) := by
    rw [← pow_succ',Nat.sub_add_cancel hD]
  have hl' : (lo : ℝ)*(S : ℝ)^(D-1) ≤
      (homogeneousTerm 1 es (powerTable C d)
        ((List.range (D+1)).map (fun k => S^k)) D : ℝ) := by exact_mod_cast hl
  have hu' : (homogeneousTerm 1 es (powerTable C d)
        ((List.range (D+1)).map (fun k => S^k)) D : ℝ) ≤
      ((lo : ℝ)+1)*(S : ℝ)^(D-1) := by exact_mod_cast hu
  rw [hv,hpow] at hl' hu'
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply (div_le_iff₀ hs).mpr
    apply (mul_le_mul_iff_left₀ hp).mp
    nlinarith
  · apply (le_div_iff₀ hs).mpr
    apply (mul_le_mul_iff_left₀ hp).mp
    nlinarith
  · simpa only [productPowers_powerTable es R d hr he] using hm

theorem linearValue_scale (a : List ℤ) (xs : List ℝ) (S : ℝ) :
    linearValue a (xs.map (fun (x : ℝ) => S*x)) = S*linearValue a xs := by
  induction a generalizing xs with
  | nil => simp [linearValue]
  | cons c a ih =>
    cases xs with
    | nil => simp [linearValue]
    | cons x xs =>
      simp only [List.map_cons,linearValue,ih]
      ring

theorem denseBounds_scaled (a lower : List ℤ) (xs : List ℝ) (S : ℝ) (hS : 0<S)
    (hb : List.Forall₂ (fun (b : ℤ) (x : ℝ) => (b : ℝ)≤x ∧ x≤(b : ℝ)+1)
      lower (xs.map (fun (x : ℝ) => S*x))) :
    ((denseBounds a lower).1 : ℝ)/S ≤ linearValue a xs ∧
      linearValue a xs ≤ ((denseBounds a lower).2 : ℝ)/S := by
  have he := denseBounds_sound a lower _ hb
  rw [linearValue_scale] at he
  constructor
  · apply (div_le_iff₀ hS).mpr
    nlinarith [he.1]
  · apply (le_div_iff₀ hS).mpr
    nlinarith [he.2]

#print axioms basisCheck_sound
#print axioms linearValue_scale
#print axioms denseBounds_scaled

end CatalanCore.Uniform.Root.G239.Curve.ListPolynomial
