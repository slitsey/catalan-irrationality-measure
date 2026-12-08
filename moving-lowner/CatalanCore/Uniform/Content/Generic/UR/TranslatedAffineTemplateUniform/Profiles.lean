module
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.Projective
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.Windows
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.Projective
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.Windows
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL

private structure AUSideModel (A : TranslatedArmAffineDesign) (side : ℚ → LownerArmSide) where
  r : ℕ
  c : ℕ
  B : Matrix (Fin r) (Fin c) (Polynomial ℚ)
  m : Fin c → Polynomial ℚ
  v : Fin c → Polynomial ℚ
  hB : au_minors B⊆au_minorPool A
  hm : au_minors (au_append B m)⊆au_minorPool A
  hv : au_minors (au_append B v)⊆au_minorPool A
  meaning : ∀ t, t∉translatedAffineExceptionalSlopes A →
    ∃ (d : ℕ) (e : (Fin d → ℚ) ≃ₗ[ℚ] (B.map (Polynomial.evalRingHom t)).mulVecLin.ker),
      (side t).moments=lownerJointKernelMomentsField (B.map (Polynomial.evalRingHom t))
        (fun j => ((m j).eval t,(v j).eval t)) e

private theorem au_side_eq_of_moments (s : LownerArmSide) (xs : List (ℚ × ℚ))
    (h : s.moments=xs) : s=⟨xs,s.early⟩ := by
  cases s
  cases h
  rfl

private theorem au_model_level {A : TranslatedArmAffineDesign} {side : ℚ → LownerArmSide}
    (s : AUSideModel A side) (t t0 : ℚ) (ht : t∉translatedAffineExceptionalSlopes A)
    (ht0 : t0∉translatedAffineExceptionalSlopes A) :
    (side t).level=(side t0).level.map (au_projectiveMap A t t0) := by
  obtain ⟨d,e,he⟩ := s.meaning t ht
  obtain ⟨d0,e0,he0⟩ := s.meaning t0 ht0
  rw [au_side_eq_of_moments (side t) _ he,au_side_eq_of_moments (side t0) _ he0]
  exact au_projective_side_level A s.B s.m s.v s.hB s.hm s.hv t t0 ht ht0 e e0 _ _

private theorem au_model_fraction {A : TranslatedArmAffineDesign} {side : ℚ → LownerArmSide}
    (s : AUSideModel A side) (t z : ℚ) (ht : t∉translatedAffineExceptionalSlopes A)
    (hz : (side t).level=some z) : ∃ f : AUFraction A, au_fractionEval t f=z := by
  obtain ⟨d,e,he⟩ := s.meaning t ht
  rw [au_side_eq_of_moments (side t) _ he] at hz
  exact au_side_fraction A s.B s.m s.v s.hm s.hv t z e _ hz

private theorem au_model_held {A : TranslatedArmAffineDesign} {side : ℚ → LownerArmSide}
    (s : AUSideModel A side) (t t0 : ℚ) (ht : t∉translatedAffineExceptionalSlopes A)
    (ht0 : t0∉translatedAffineExceptionalSlopes A) (f : AUFraction A) :
    (side t).held (au_fractionEval t f)=(side t0).held (au_fractionEval t0 f) := by
  obtain ⟨d,e,he⟩ := s.meaning t ht
  obtain ⟨d0,e0,he0⟩ := s.meaning t0 ht0
  rw [au_side_eq_of_moments (side t) _ he,au_side_eq_of_moments (side t0) _ he0]
  exact au_side_held_transport A s.B s.m s.v s.hB s.hm s.hv f.p f.q f.hp f.hq f.hn
    t t0 ht ht0 e e0 _ _

private theorem au_model_length {A : TranslatedArmAffineDesign} {side : ℚ → LownerArmSide}
    (s : AUSideModel A side) (t t0 : ℚ) (ht : t∉translatedAffineExceptionalSlopes A)
    (ht0 : t0∉translatedAffineExceptionalSlopes A) :
    (side t).moments.length=(side t0).moments.length := by
  obtain ⟨d,e,he⟩ := s.meaning t ht
  obtain ⟨d0,e0,he0⟩ := s.meaning t0 ht0
  rw [he,he0,lownerJointKernelMoments_lengthField,lownerJointKernelMoments_lengthField]
  have hd : Module.finrank ℚ (s.B.map (Polynomial.evalRingHom t)).mulVecLin.ker=d := by
    simpa using e.finrank_eq.symm
  have hd0 : Module.finrank ℚ (s.B.map (Polynomial.evalRingHom t0)).mulVecLin.ker=d0 := by
    simpa using e0.finrank_eq.symm
  have h := (s.B.map (Polynomial.evalRingHom t)).mulVecLin.finrank_range_add_finrank_ker
  have h0 := (s.B.map (Polynomial.evalRingHom t0)).mulVecLin.finrank_range_add_finrank_ker
  simp only [Matrix.finrank_range_mulVecLin,hd,hd0,Module.finrank_pi_fintype,
    Module.finrank_self,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h h0
  have hr := au_matrix_rank A s.B s.hB t t0 ht ht0
  omega

private theorem au_levelInf_iff (s : LownerArmSide) :
    s.levelInf=true ↔ (∀ m∈s.moments,m.1=0) ∧ ∃ m∈s.moments,m.2≠0 := by
  unfold LownerArmSide.levelInf
  rw [Bool.and_eq_true,List.all_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨h1,⟨a,b⟩,hm,h2⟩
    exact ⟨fun ⟨a',b'⟩ hm' => beq_iff_eq.mp (h1 (a',b') hm'),⟨a,b⟩,hm,bne_iff_ne.mp h2⟩
  · rintro ⟨h1,⟨a,b⟩,hm,h2⟩
    exact ⟨fun ⟨a',b'⟩ hm' => beq_iff_eq.mpr (h1 (a',b') hm'),⟨a,b⟩,hm,bne_iff_ne.mpr h2⟩

open Classical in
private theorem au_heldInf_eq (s : LownerArmSide) :
    s.heldInf=s.moments.length-(if ∃ m∈s.moments,m.1≠0 then 1 else 0) := by
  unfold LownerArmSide.heldInf
  refine congrArg _ (if_congr ?_ rfl rfl)
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨a,b⟩,hm,h⟩
    exact ⟨⟨a,b⟩,hm,bne_iff_ne.mp h⟩
  · rintro ⟨⟨a,b⟩,hm,h⟩
    exact ⟨⟨a,b⟩,hm,bne_iff_ne.mpr h⟩

private theorem au_side_levelInf_rank {r c d : ℕ} (B : Matrix (Fin r) (Fin c) ℚ)
    (load : Fin c → ℚ × ℚ) (e : (Fin d → ℚ) ≃ₗ[ℚ] B.mulVecLin.ker) :
    ((∀ m∈lownerJointKernelMomentsField B load e,m.1=0) ∧
      ∃ m∈lownerJointKernelMomentsField B load e,m.2≠0) ↔
    (au_append B (fun j => (load j).1)).rank=B.rank ∧
      (au_append B (fun j => (load j).2)).rank≠B.rank := by
  have h1 := au_side_mass_rank B load e
  have h2 := au_side_all_rank B load 0 e
  simp only [au_augment_as_append,zero_mul,sub_zero] at h1 h2
  constructor
  · rintro ⟨hA,hN⟩
    refine ⟨?_,?_⟩
    · by_contra hne
      obtain ⟨m,hm,hm1⟩ := h1.mpr hne
      exact hm1 (hA m hm)
    · intro heq
      obtain ⟨m,hm,hm2⟩ := hN
      exact hm2 (h2.mpr heq m hm)
  · rintro ⟨hr1,hr2⟩
    refine ⟨fun m hm => ?_,?_⟩
    · by_contra hm1
      exact (h1.mp ⟨m,hm,hm1⟩) hr1
    · by_contra hN
      push_neg at hN
      exact hr2 (h2.mp hN)

private theorem au_model_levelInf {A : TranslatedArmAffineDesign} {side : ℚ → LownerArmSide}
    (s : AUSideModel A side) (t t0 : ℚ) (ht : t∉translatedAffineExceptionalSlopes A)
    (ht0 : t0∉translatedAffineExceptionalSlopes A) :
    (side t).levelInf=(side t0).levelInf := by
  obtain ⟨d,e,he⟩ := s.meaning t ht
  obtain ⟨d0,e0,he0⟩ := s.meaning t0 ht0
  have hbase := au_matrix_rank A s.B s.hB t t0 ht ht0
  have hm := au_matrix_rank A (au_append s.B s.m) s.hm t t0 ht ht0
  have hv := au_matrix_rank A (au_append s.B s.v) s.hv t t0 ht ht0
  rw [au_append_eval,au_append_eval] at hm hv
  apply Bool.eq_iff_iff.mpr
  rw [au_levelInf_iff,au_levelInf_iff,he,he0,au_side_levelInf_rank _ _ e,
    au_side_levelInf_rank _ _ e0]
  simp only [hm,hv,hbase]

private theorem au_model_heldInf {A : TranslatedArmAffineDesign} {side : ℚ → LownerArmSide}
    (s : AUSideModel A side) (t t0 : ℚ) (ht : t∉translatedAffineExceptionalSlopes A)
    (ht0 : t0∉translatedAffineExceptionalSlopes A) :
    (side t).heldInf=(side t0).heldInf := by
  classical
  obtain ⟨d,e,he⟩ := s.meaning t ht
  obtain ⟨d0,e0,he0⟩ := s.meaning t0 ht0
  have hlen := au_model_length s t t0 ht ht0
  have hbase := au_matrix_rank A s.B s.hB t t0 ht ht0
  have hm := au_matrix_rank A (au_append s.B s.m) s.hm t t0 ht ht0
  rw [au_append_eval,au_append_eval] at hm
  have m1 := au_side_mass_rank (s.B.map (Polynomial.evalRingHom t))
    (fun j => ((s.m j).eval t,(s.v j).eval t)) e
  have m0 := au_side_mass_rank (s.B.map (Polynomial.evalRingHom t0))
    (fun j => ((s.m j).eval t0,(s.v j).eval t0)) e0
  simp only [au_augment_as_append,zero_mul,sub_zero] at m1 m0
  have hP : (∃ x∈(side t).moments,x.1≠0) ↔ ∃ x∈(side t0).moments,x.1≠0 := by
    rw [he,he0,m1,m0,hm,hbase]
  rw [au_heldInf_eq,au_heldInf_eq,hlen]
  exact congrArg _ (if_congr hP rfl rfl)

#print axioms au_model_level
#print axioms au_model_held
#print axioms au_model_length
#print axioms au_model_levelInf
#print axioms au_model_heldInf
end CatalanCore.Uniform.Content.Generic.UR
