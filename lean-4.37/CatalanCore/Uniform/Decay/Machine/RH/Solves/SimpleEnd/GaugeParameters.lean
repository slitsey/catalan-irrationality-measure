module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.GaugeContinuity
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.CompactInverse
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.EndDisc

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

def circleParameters : Set (ℂ × ℂ) := {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1}

theorem circleParameters_compact : IsCompact circleParameters := by
  convert (isCompact_sphere (0 : ℂ) 1).prod (isCompact_sphere (0 : ℂ) 1) using 1
  ext p
  simp [circleParameters,Metric.mem_sphere,dist_zero_right]

def physicalGauge (P : Parameters) (k : Fin 6) (o : Offset P) (parity : Fin 2)
    (i : Fin 4) (q : (ℂ × ℂ) × ℂ) : Mat2 :=
  let w := physicalBandWeight P o parity q.1.2 q.2 k
  let d₀ := endpointD k P o 0 q.2
  let d₁ := endpointD k P o 1 q.2
  ![upperGauge k q.1.1 w d₀ d₁,lowerGauge k q.1.1 w d₀ d₁,
    spectatorUpper q.1.1 k,spectatorLower q.1.1 k] i

theorem physicalGauge_continuousOn {P : Parameters} {k : Fin 6} {K : Set ℂ}
    (hK : ∀ z ∈ K, ScalarPoint P k z) (o : Offset P) (parity : Fin 2) (i : Fin 4) :
    ContinuousOn (physicalGauge P k o parity i) (circleParameters ×ˢ K) := by
  have hκ : ContinuousOn (fun q : (ℂ × ℂ) × ℂ => q.1.1) (circleParameters ×ˢ K) := by fun_prop
  have ht : ContinuousOn (fun q : (ℂ × ℂ) × ℂ => q.1.2) (circleParameters ×ˢ K) := by fun_prop
  have hκ0 : ∀ q ∈ circleParameters ×ˢ K, q.1.1 ≠ 0 := by
    intro q hq he
    have hh := hq.1.1
    simp [he] at hh
  have hb : ContinuousOn (fun z => physicalBandWeight P o parity 1 z k) K :=
    fun z hz => ((hK z hz).base_weight o parity).1.continuousAt.continuousWithinAt
  have hf : ContinuousOn (fun q : (ℂ × ℂ) × ℂ => weightFactor k q.1.2) (circleParameters ×ˢ K) := by
    unfold weightFactor
    split_ifs
    · exact ht
    · exact continuousOn_const
  have hw : ContinuousOn (fun q : (ℂ × ℂ) × ℂ => physicalBandWeight P o parity q.1.2 q.2 k)
      (circleParameters ×ˢ K) := by
    have hh := hf.mul (hb.comp continuous_snd.continuousOn (fun q hq => hq.2))
    exact hh.congr (fun q _ => physicalBandWeight_factor P o parity q.1.2 q.2 k)
  have hd (a : Fin 2) : ContinuousOn (fun q : (ℂ × ℂ) × ℂ => endpointD k P o a q.2)
      (circleParameters ×ˢ K) :=
    (show ContinuousOn (endpointD k P o a) K from
      fun z hz => ((hK z hz).offset_weight o a).1.continuousAt.continuousWithinAt).comp
      continuous_snd.continuousOn (fun q hq => hq.2)
  obtain ⟨hu,hl⟩ := endpoint_gauge_continuousOn k hκ hw (hd 0) (hd 1) hκ0
  obtain ⟨hbu,hbl⟩ := spectator_continuousOn k hκ hκ0
  fin_cases i <;> dsimp [physicalGauge]
  · exact hu
  · exact hl
  · exact hbu
  · exact hbl

theorem physicalGauge_unit {P : Parameters} {k : Fin 6} {K : Set ℂ}
    (hK : ∀ z ∈ K, ScalarPoint P k z) (o : Offset P) (parity : Fin 2) (i : Fin 4)
    {p : ℂ × ℂ} (hp : p ∈ circleParameters) {z : ℂ} (hz : z ∈ K) :
    IsUnit (physicalGauge P k o parity i (p,z)) := by
  have hκ : p.1 ≠ 0 := by intro h; have hh := hp.1; simp [h] at hh
  have ht : p.2 ≠ 0 := by intro h; have hh := hp.2; simp [h] at hh
  have hs := hK z hz
  obtain ⟨hu,hl⟩ := endpoint_gauge_unit k hκ (hs.actual_weight o parity ht).2
    (hs.offset_weight o 0).2 (hs.offset_weight o 1).2
  obtain ⟨hbu,hbl⟩ := spectator_unit k hκ
  fin_cases i <;> dsimp [physicalGauge]
  · exact hu
  · exact hl
  · exact hbu
  · exact hbl

theorem physicalGauge_bounds {P : Parameters} {k : Fin 6} {K : Set ℂ}
    (hcompact : IsCompact K) (hK : ∀ z ∈ K, ScalarPoint P k z) :
    ∃ B > (0 : ℝ), ∀ o parity i, ∀ p ∈ circleParameters, ∀ z ∈ K,
      ‖physicalGauge P k o parity i (p,z)‖ ≤ B ∧ ‖(physicalGauge P k o parity i (p,z))⁻¹‖ ≤ B := by
  classical
  have hh (v : Offset P × Fin 2 × Fin 4) := compact_matrix_inverse_bounds
    circleParameters_compact hcompact (physicalGauge_continuousOn hK v.1 v.2.1 v.2.2)
    (fun _ hp _ hz => physicalGauge_unit hK v.1 v.2.1 v.2.2 hp hz)
  choose A hA ha using hh
  let B := 1+∑ v, A v
  have hb (v : Offset P × Fin 2 × Fin 4) : A v ≤ B :=
    (Finset.single_le_sum (fun i _ => hA i) (Finset.mem_univ v)).trans
      (by dsimp [B]; linarith)
  have hsum : 0 ≤ ∑ v, A v := Finset.sum_nonneg (fun v _ => hA v)
  refine ⟨B,by dsimp [B]; linarith,?_⟩
  intro o parity i p hp z hz
  obtain ⟨hu,hi⟩ := ha (o,parity,i) p hp z hz
  exact ⟨hu.trans (hb _),hi.trans (hb _)⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

