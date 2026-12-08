module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Deficit.Geometry
public import CatalanCore.Uniform.Decay.Machine.Gas.Curve

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Decay.Confluent

/-- Source: the coset-index argument of EP.slot_sum_le (TrialH4), specialized to plain sites.
It is independent of the value of the field being summed. -/
theorem plain_slot_sum {ep : EP} (pt : ℕ → ℝ) (n : ℕ) (k : Fin ep.nSp)
    (hjet : ∀ cs ∈ (ep.species k).cosets, cs.jetOrd = 0) (F : Site → ℝ) :
    ∑ t ∈ slotSites (ep.sites pt n k) (ep.confSites pt n k), F t.1 =
      ∑ c : Fin (ep.species k).cosets.length,
        ∑ q ∈ ((ep.species k).cosets.get c).sites pt n, F ((((q : ℝ) : ℂ),c.val,0)) := by
  classical
  have hfilter : ((List.finRange (ep.species k).cosets.length).toFinset.filter fun c =>
      ((ep.species k).cosets.get c).jetOrd = 1) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro c hc
    rw [hjet _ (List.get_mem _ _)]
    norm_num
  have hconf : ep.confSites pt n k = ∅ := by
    unfold EP.confSites
    rw [hfilter]
    simp
  have hslots : ∑ t ∈ slotSites (ep.sites pt n k) (ep.confSites pt n k), F t.1 =
      ∑ s ∈ ep.sites pt n k, F s := by
    unfold slotSites
    rw [Finset.sum_filter,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro s hs
    simp [Fintype.sum_bool,hconf]
  have hsites : ep.sites pt n k = Finset.univ.biUnion fun c : Fin (ep.species k).cosets.length =>
      (((ep.species k).cosets.get c).sites pt n).image fun q : ℚ => ((((q : ℝ) : ℂ),c.val,0)) := by
    unfold EP.sites
    rw [List.toFinset_finRange]
  rw [hslots,hsites,Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro c hc
    rw [Finset.sum_image]
    intro q hq q' hq' he
    simpa using he
  · intro c hc c' hc' hne
    apply Finset.disjoint_left.mpr
    intro s hs hs'
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨q',hq',he⟩ := Finset.mem_image.mp hs'
    exact hne (Fin.ext (by simpa using (congrArg (fun s : Site => s.2.1) he).symm))

#print axioms plain_slot_sum
end CatalanCore.Uniform.Decay.Machine.Lowner


