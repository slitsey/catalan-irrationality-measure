module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseTable
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase
open Set Band NumbersAlgebra.PhaseChain
open CatalanCore.Uniform.Decay.Class
variable {D : ClassDRationalDesign}

theorem band_range_value {v : ℕ} (f : AlgebraicFamily v) (n : NumbersAlgebra D)
    {x : Fin v→ℝ} (hm : Matches f n x) (old : Bool) :
    ((bandLeft f old).eval x,(bandRight f old).eval x)=(if old then n.old else n.probe) := by
  cases old <;> simp [bandLeft,bandRight,hm.old,hm.probe,CoordinateLayout.old,CoordinateLayout.probe]

theorem band_cut_facts {v : ℕ} (f : AlgebraicFamily v) (n : NumbersAlgebra D)
    {x : Fin v→ℝ} (hm : Matches f n x) (old : Bool) (a : ℤ) (up top : Bool) (t : ℝ)
    (hb : (if old then f.coordinates.oldBand else f.coordinates.openedProbe)=true)
    (ht : t∈Ioo ((bandLeft f old).eval x) ((bandRight f old).eval x))
    (hs : if up then 0< algebraicSine n.data a t else algebraicSine n.data a t<0)
    (hp : if top then algebraicParity n.data (stripLower a up) ((bandRight f old).eval x)<0
      else 0< algebraicParity n.data (stripLower a up) ((bandRight f old).eval x)) :
    CutFacts n ((bandLeft f old).eval x,(bandRight f old).eval x)
      ((Block.band old a up top 0 [] [] []).event f) := by
  have hv := band_range_value f n hm old
  have hj : n.J=if f.coordinates.selectedRight then n.old.2 else n.old.1 := by
    rw [hm.J,CoordinateLayout.J,hm.old]
  have hnl : nodeDensity n.data.e n.old.1=0 := by
    have h0 : ¬0< n.old.1 := by linarith [n.old_order,n.old_negative]
    have h1 : ¬1< n.old.1 := by linarith [n.old_order,n.old_negative]
    simp [nodeDensity,h0,h1]
  have hnr : nodeDensity n.data.e n.old.2=0 := by
    have h0 : ¬0< n.old.2 := by linarith [n.old_negative]
    have h1 : ¬1< n.old.2 := by linarith [n.old_negative]
    simp [nodeDensity,h0,h1]
  have hpl : nodeDensity n.data.e n.probe.1=1 := by
    have h1 : n.probe.1<1 := n.probe_order.2.1.trans_lt n.probe_order.2.2
    simp [nodeDensity,n.probe_order.1,h1]
  have hpr : nodeDensity n.data.e n.probe.2=1 := by
    have h0 : 0< n.probe.2 := n.probe_order.1.trans_le n.probe_order.2.1
    simp [nodeDensity,h0,n.probe_order.2.2]
  have hne : n.probe≠n.old := by
    intro h
    have hh := congrArg Prod.fst h
    linarith [n.probe_order.1,n.old_order,n.old_negative]
  have hJneg : n.J<0 := by
    cases hsel : f.coordinates.selectedRight <;> simp [hsel] at hj <;>
      linarith [n.old_order,n.old_negative]
  cases old with
  | false =>
    have hb' : n.openedProbe=true := hm.openedProbe.trans hb
    have hi : n.probe∈n.intervals := by simp [n.interval_layout,hb']
    have hpair : ((bandLeft f false).eval x,(bandRight f false).eval x)=n.probe := by simpa using hv
    have hl := congrArg Prod.fst hpair
    have hr := congrArg Prod.snd hpair
    dsimp only at hl hr
    simp only [Block.event,Bool.false_eq_true,ite_false,Bool.not_false,Bool.true_or,
      Bool.false_and] 
    refine CutFacts.band a up top 2 true 2 2 false false false f.coordinates.selectedRight t
      (by simpa only [hpair] using hi) ht hs hp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · norm_num [hl,hpl]
    · have hh : n.J≤(bandLeft f false).eval x := by rw [hl]; linarith [n.probe_order.1]
      simp [hh]
    · norm_num [hl,hpl]
    · norm_num [hr,hpr]
    · have hh : ¬(bandLeft f false).eval x< n.J := by rw [hl]; linarith [n.probe_order.1]
      simp [hh]
    · have hh : ¬(bandRight f false).eval x< n.J := by rw [hr]; linarith [n.probe_order.1,n.probe_order.2.1]
      simp [hh]
    · simp [hpair,hne]
    · simp
  | true =>
    have hb' : n.oldBand=true := hm.oldBand.trans hb
    have hi : n.old∈n.intervals := by simp [n.interval_layout,hb']
    have hpair : ((bandLeft f true).eval x,(bandRight f true).eval x)=n.old := by simpa using hv
    have hl := congrArg Prod.fst hpair
    have hr := congrArg Prod.snd hpair
    dsimp only at hl hr
    have hlt := n.old_simple hb'
    simp only [Block.event,Bool.true_eq,ite_true,Bool.not_true,Bool.false_or,Bool.true_and]
    refine CutFacts.band a up top 1 (!f.coordinates.selectedRight) 1 1 f.coordinates.selectedRight false
      true f.coordinates.selectedRight t (by simpa only [hpair] using hi) ht hs hp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [hl,hnl]
    · cases hsel : f.coordinates.selectedRight <;> simp [hsel] at hj ⊢ <;>
        simp [hl,hj,not_le.mpr hlt]
    · simp [hl,hnl]
    · simp [hr,hnr]
    · cases hsel : f.coordinates.selectedRight <;> simp [hsel] at hj ⊢ <;> simp [hl,hj,hlt]
    · cases hsel : f.coordinates.selectedRight <;> simp [hsel] at hj <;> simp [hr,hj,not_lt.mpr n.old_order]
    · simp [hb',hpair]
    · intro _
      cases hsel : f.coordinates.selectedRight <;> simp [hsel] at hj ⊢ <;> simpa [hl,hr] using hj

#print axioms band_cut_facts
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase




