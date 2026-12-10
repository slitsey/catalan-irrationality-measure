module
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL

private structure AUFraction (A : TranslatedArmAffineDesign) where
  p : Polynomial ℚ
  q : Polynomial ℚ
  hp : p∈au_minorPool A
  hq : q∈au_minorPool A
  hn : q≠0

private noncomputable def au_fractionEval {A : TranslatedArmAffineDesign}
    (t : ℚ) (f : AUFraction A) : ℚ := f.p.eval t/f.q.eval t

private noncomputable def au_projectiveMap (A : TranslatedArmAffineDesign)
    (t t0 z : ℚ) : ℚ := by
  classical
  exact if z=0 then 0 else
    if h : ∃ f : AUFraction A, au_fractionEval t0 f=z then
      au_fractionEval t (Classical.choose h) else z

private theorem au_projectiveMap_zero (A : TranslatedArmAffineDesign) (t t0 : ℚ) :
    au_projectiveMap A t t0 0=0 := by simp [au_projectiveMap]

private theorem au_projectiveMap_fraction (A : TranslatedArmAffineDesign)
    (t t0 : ℚ) (ht : t∉translatedAffineExceptionalSlopes A)
    (ht0 : t0∉translatedAffineExceptionalSlopes A) (f : AUFraction A) :
    au_projectiveMap A t t0 (au_fractionEval t0 f)=au_fractionEval t f := by
  unfold au_projectiveMap
  split_ifs with hz hf
  · exact ((au_ratio_zero_iff A f.p f.q f.hp f.hq f.hn t t0 ht ht0).mpr hz).symm
  · let g : AUFraction A := Classical.choose hf
    have hg : au_fractionEval t0 g=au_fractionEval t0 f := Classical.choose_spec hf
    exact (au_ratios_eq_iff A g.p f.p g.q f.q g.hp f.hp g.hq f.hq
      g.hn f.hn t t0 ht ht0).mpr hg
  · exact False.elim (hf ⟨f,rfl⟩)

private theorem au_projectiveMap_eq_iff (A : TranslatedArmAffineDesign)
    (t t0 : ℚ) (ht : t∉translatedAffineExceptionalSlopes A)
    (ht0 : t0∉translatedAffineExceptionalSlopes A) (f g : AUFraction A) :
    au_fractionEval t0 f=au_fractionEval t0 g ↔
      au_projectiveMap A t t0 (au_fractionEval t0 f)=
        au_projectiveMap A t t0 (au_fractionEval t0 g) := by
  rw [au_projectiveMap_fraction A t t0 ht ht0,au_projectiveMap_fraction A t t0 ht ht0]
  exact (au_ratios_eq_iff A f.p g.p f.q g.q f.hp g.hp f.hq g.hq
    f.hn g.hn t t0 ht ht0).symm

private theorem au_side_fraction (A : TranslatedArmAffineDesign)
    {r c d : ℕ} (B : Matrix (Fin r) (Fin c) (Polynomial ℚ))
    (m v : Fin c → Polynomial ℚ)
    (hm : au_minors (au_append B m)⊆au_minorPool A)
    (hv : au_minors (au_append B v)⊆au_minorPool A)
    (t z : ℚ)
    (e : (Fin d → ℚ) ≃ₗ[ℚ] (B.map (Polynomial.evalRingHom t)).mulVecLin.ker)
    (early : ℕ)
    (hl : (⟨lownerJointKernelMomentsField (B.map (Polynomial.evalRingHom t))
      (fun j => ((m j).eval t,(v j).eval t)) e,early⟩ : LownerArmSide).level=some z) :
    ∃ f : AUFraction A, au_fractionEval t f=z := by
  have hr := (au_side_level_rank _ _ z e early).mp hl
  simp only [au_augment_as_append,zero_mul,sub_zero] at hr
  obtain ⟨p,q,hp,hq,hn,hz⟩ := au_level_representation A B m v hm hv t z hr.1 hr.2
  exact ⟨⟨p,q,hp,hq,hn⟩,hz.symm⟩

private theorem au_projective_side_level (A : TranslatedArmAffineDesign)
    {r c d d0 : ℕ} (B : Matrix (Fin r) (Fin c) (Polynomial ℚ))
    (m v : Fin c → Polynomial ℚ) (hB : au_minors B⊆au_minorPool A)
    (hm : au_minors (au_append B m)⊆au_minorPool A)
    (hv : au_minors (au_append B v)⊆au_minorPool A)
    (t t0 : ℚ) (ht : t∉translatedAffineExceptionalSlopes A)
    (ht0 : t0∉translatedAffineExceptionalSlopes A)
    (e : (Fin d → ℚ) ≃ₗ[ℚ] (B.map (Polynomial.evalRingHom t)).mulVecLin.ker)
    (e0 : (Fin d0 → ℚ) ≃ₗ[ℚ] (B.map (Polynomial.evalRingHom t0)).mulVecLin.ker)
    (early early0 : ℕ) :
    (⟨lownerJointKernelMomentsField (B.map (Polynomial.evalRingHom t))
      (fun j => ((m j).eval t,(v j).eval t)) e,early⟩ : LownerArmSide).level=
    ((⟨lownerJointKernelMomentsField (B.map (Polynomial.evalRingHom t0))
      (fun j => ((m j).eval t0,(v j).eval t0)) e0,early0⟩ : LownerArmSide).level).map
      (au_projectiveMap A t t0) := by
  let s : LownerArmSide := ⟨lownerJointKernelMomentsField (B.map (Polynomial.evalRingHom t))
    (fun j => ((m j).eval t,(v j).eval t)) e,early⟩
  let s0 : LownerArmSide := ⟨lownerJointKernelMomentsField (B.map (Polynomial.evalRingHom t0))
    (fun j => ((m j).eval t0,(v j).eval t0)) e0,early0⟩
  change s.level=s0.level.map (au_projectiveMap A t t0)
  cases h0 : s0.level with
  | none =>
    simp only [Option.map_none]
    cases hs : s.level with
    | none => rfl
    | some z =>
      obtain ⟨f,hf⟩ := au_side_fraction A B m v hm hv t z e early hs
      have hs' : s.level=some (au_fractionEval t f) := hf.symm ▸ hs
      have he := (au_side_level_transport A B m v hB hm hv f.p f.q f.hp f.hq f.hn
        t t0 ht ht0 e e0 early early0).mp hs'
      change s0.level=some (au_fractionEval t0 f) at he
      rw [h0] at he
      contradiction
  | some z =>
    obtain ⟨f,hf⟩ := au_side_fraction A B m v hm hv t0 z e0 early0 h0
    have h0' : s0.level=some (au_fractionEval t0 f) := hf.symm ▸ h0
    have he := (au_side_level_transport A B m v hB hm hv f.p f.q f.hp f.hq f.hn
      t t0 ht ht0 e e0 early early0).mpr h0'
    change s.level=some (au_fractionEval t f) at he
    rw [he]
    simp only [Option.map_some]
    rw [← hf,au_projectiveMap_fraction A t t0 ht ht0]

#print axioms au_projective_side_level
#print axioms au_projectiveMap_fraction
#print axioms au_projectiveMap_eq_iff
end CatalanCore.Uniform.Content.Generic.UR
