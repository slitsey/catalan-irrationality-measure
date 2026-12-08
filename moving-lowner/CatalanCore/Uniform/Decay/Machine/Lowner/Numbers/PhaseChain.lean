module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.PhaseChainSound

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.PhaseChain

open Complex Set Filter Topology Polynomial CoverAux Band
open CatalanCore.Uniform.Decay.Class
open Numbers.NamedPoints
variable {D : ClassDRationalDesign}

theorem interval_positive (n : NumbersAlgebra D) {iv : ℝ × ℝ} (hi : iv∈n.intervals) : iv.1 < iv.2 := by
  rw [n.interval_layout] at hi
  rcases List.mem_append.mp hi with ho | hp
  · by_cases hb : n.oldBand=true
    · have he : iv=n.old := by simpa only [hb,ite_true,List.mem_singleton] using ho
      exact he ▸ n.old_simple hb
    · simp [hb] at ho
  · by_cases hb : n.openedProbe=true
    · have he : iv=n.probe := by simpa only [hb,ite_true,List.mem_singleton] using hp
      exact he ▸ n.probe_open hb
    · simp [hb] at hp

theorem pointDensityCode_eq (n : NumbersAlgebra D) {x : ℝ} {k : ℤ}
    (hx : x∈baseUncharged n.data) (hk : (rawPhase n.data n.phase x).im=labelValue k) :
    prospectiveDensity n.data n.phase n.J x=pointDensityCode n x k := by
  rw [prospectiveDensity_eq n.data n.phase n.J hx]
  dsimp only [rawDensity]
  rw [hk]
  dsimp only [sideFactor,labelValue,pointDensityCode]
  split_ifs <;> field_simp [ne_of_gt Real.pi_pos] <;> ring

theorem closed_strip (n : NumbersAlgebra D) {iv : ℝ × ℝ} (hi : iv∈n.intervals) {k : ℤ}
    (hs : (Claim.band iv k).Holds n) : ∀ x∈Icc iv.1 iv.2,
      (k : ℝ)*Real.pi≤(rawPhase n.data n.phase x).im ∧
        (rawPhase n.data n.phase x).im≤((k : ℝ)+1)*Real.pi := by
  have hc := Complex.continuous_im.comp_continuousOn
    ((rawPhase_continuousOn n.data n.admissible n.phase_spec.1.continuousOn n.phase_spec.2.1).mono
      (n.certificate.closed_uncharged n.admissible n.endpoints_uncharged hi))
  have hlo := nonnegative_closed_of_positive (interval_positive n hi)
    (hc.sub continuousOn_const) (f := fun x => (rawPhase n.data n.phase x).im-(k : ℝ)*Real.pi)
    (fun x hx => sub_pos.mpr (hs x hx).1)
  have hhi := nonnegative_closed_of_positive (interval_positive n hi)
    (continuousOn_const.sub hc) (f := fun x => ((k : ℝ)+1)*Real.pi-(rawPhase n.data n.phase x).im)
    (fun x hx => sub_pos.mpr (hs x hx).2)
  intro x hx
  exact ⟨sub_nonneg.mp (hlo x hx),sub_nonneg.mp (hhi x hx)⟩

theorem band_density_of_codes (n : NumbersAlgebra D) {iv : ℝ × ℝ} (hi : iv∈n.intervals) {k : ℤ}
    (hs : (Claim.band iv k).Holds n) (hlo : 0≤bandDensityCode n iv k)
    (hhi : 0≤bandDensityCode n iv (k+1)) : ∀ x∈Icc iv.1 iv.2,
      0≤rawDensity n.data n.phase (1+nodeDensity n.data.e iv.1) (bandFactor n.J iv) x := by
  intro x hx
  have hb := closed_strip n hi hs x hx
  have hl : (k : ℝ)≤(rawPhase n.data n.phase x).im/Real.pi :=
    (le_div_iff₀ Real.pi_pos).mpr hb.1
  have hh : (rawPhase n.data n.phase x).im/Real.pi≤(k : ℝ)+1 :=
    (div_le_iff₀ Real.pi_pos).mpr hb.2
  have heq : rawDensity n.data n.phase (1+nodeDensity n.data.e iv.1) (bandFactor n.J iv) x =
      1+nodeDensity n.data.e iv.1+(if n.J ≤ iv.1 then -1 else 1)*
        ((rawPhase n.data n.phase x).im/Real.pi) := by
    dsimp only [rawDensity,bandFactor]
    split_ifs <;> simp only [div_eq_mul_inv] <;> ring
  rw [heq]
  dsimp only [bandDensityCode] at hlo hhi
  push_cast at hhi
  by_cases hj : n.J ≤ iv.1
  · simp only [if_pos hj,neg_one_mul] at hlo hhi ⊢
    linarith
  · simp only [if_neg hj,one_mul] at hlo hhi ⊢
    linarith

theorem fields_of_certificate (n : NumbersAlgebra D) (hm : n.phaseValue=(Real.pi : ℂ)*I)
    (hc : Certificate n) : Fields n := by
  have hband : ∀ iv∈n.intervals, ∀ x∈Icc iv.1 iv.2,
      0≤rawDensity n.data n.phase (1+nodeDensity n.data.e iv.1) (bandFactor n.J iv) x := by
    intro iv hi
    obtain ⟨k,hk,hl,hr⟩ := hc.bands iv hi
    exact band_density_of_codes n hi (hk.sound n hm) hl hr
  have hN := N_negative_E_roots_empty n.data hc.e_ge_one
    (negative_shifted_ray hc.taylor_identity hc.taylor_enclosed hc.taylor_negative)
  refine ⟨?_,?_,?_,?_,?_,hN,?_⟩
  · intro hb
    obtain ⟨k,hk,hcase⟩ := hc.marking hb
    have hlt := n.old_simple hb
    have hmid : (n.old.1+n.old.2)/2∈Ioo n.old.1 n.old.2 := by constructor <;> linarith
    have hs := hk.sound n hm ((n.old.1+n.old.2)/2) hmid
    rcases hcase with ⟨hkneg,hJ⟩ | ⟨hkpos,hJ⟩
    · have hk1 : (k : ℝ)+1≤0 := by exact_mod_cast (show k+1≤0 by omega)
      have hneg := hs.2.trans_le (mul_nonpos_of_nonpos_of_nonneg hk1 Real.pi_pos.le)
      apply mul_pos_of_neg_of_neg hneg
      rw [hJ]
      linarith
    · have hk0 : 0≤(k : ℝ) := by exact_mod_cast hkpos
      have hpos := (mul_nonneg hk0 Real.pi_pos.le).trans_lt hs.1
      apply mul_pos hpos
      rw [hJ]
      linarith
  · intro iv hi
    obtain ⟨k,l,hk,hl,hpk,hpl⟩ := hc.endpoints iv hi
    have hu := n.certificate.closed_uncharged n.admissible n.endpoints_uncharged hi
    constructor
    · rw [pointDensityCode_eq n (hu (left_mem_Icc.mpr (n.interval_order iv hi))) (hk.sound n hm)]
      exact hpk
    · rw [pointDensityCode_eq n (hu (right_mem_Icc.mpr (n.interval_order iv hi))) (hl.sound n hm)]
      exact hpl
  · intro iv hi
    exact ⟨hband iv hi iv.1 (left_mem_Icc.mpr (n.interval_order iv hi)),
      hband iv hi iv.2 (right_mem_Icc.mpr (n.interval_order iv hi))⟩
  · intro iv hi x _ hx
    exact hband iv hi x (Ioo_subset_Icc_self hx)
  · intro p hp
    obtain ⟨k,hk,q,hq,hcode⟩ := hc.gaps p hp
    have hv := hk.sound n hm
    let r := gapRepresentative n.data n.certificate n.J p
    have hr : r∈gapCell n.data n.certificate n.J p := gapRepresentative_mem n.data n.certificate n.J hp
    have hqpos : 0≤prospectiveDensity n.data n.phase n.J q := by
      rw [pointDensityCode_eq n hq.2.1 (hv q hq)]
      exact hcode
    have he := gapCell_coefficients n.data n.certificate n.J hr hq
    rw [prospectiveDensity_eq n.data n.phase n.J hq.2.1] at hqpos
    rw [prospectiveDensity_eq n.data n.phase n.J hr.2.1]
    simpa only [rawDensity,he.1,he.2,hv r hr,hv q hq] using hqpos
  · simp only [realTracePoints,hN,Finset.union_empty]

#print axioms fields_of_certificate

end CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.PhaseChain

namespace CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra

open Complex
open CatalanCore.Uniform.Decay.Class

theorem phase_fields {D : ClassDRationalDesign} (n : NumbersAlgebra D)
    (hm : n.phaseValue=(Real.pi : ℂ)*I) (hc : PhaseChain.Certificate n) : PhaseChain.Fields n :=
  PhaseChain.fields_of_certificate n hm hc

#print axioms phase_fields

end CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra
