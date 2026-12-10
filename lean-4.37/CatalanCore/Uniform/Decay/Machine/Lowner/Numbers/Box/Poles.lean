module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Family

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open Complex Polynomial CoverAux Integrals

 theorem poles_eval_nonzero (hs : List (ℝ×ℕ)) {x : ℝ} (hx : x≠0)
    (hh : ∀h∈hs,x≠h.1) : CoverAux.eval (poles hs) (x : ℂ)≠0 := by
  rw [eval_poles]
  apply mul_ne_zero (Complex.ofReal_ne_zero.mpr hx)
  apply List.prod_ne_zero
  intro ha
  obtain ⟨h,hmem,heq⟩ := List.mem_map.mp ha
  exact (pow_ne_zero h.2 (sub_ne_zero.mpr (fun he=>hh h hmem (by exact_mod_cast he)))) heq

 theorem allPoles_nodup_of_regular_nodes (d : Data) (h1 : d.P.eval 1≠0)
    (he : d.P.eval d.e≠0) (hne : (1 : ℝ)≠d.e) : (allPoles d).Nodup := by
  classical
  unfold allPoles
  apply List.Nodup.append (Finset.nodup_toList _) (by simp [hne])
  intro x hx hh
  have hr : x∈d.P.roots := Multiset.mem_toFinset.mp (Finset.mem_toList.mp hx)
  have hz : d.P.eval x=0 := Polynomial.isRoot_of_mem_roots hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl
  · exact h1 hz
  · exact he hz

 theorem endpoint_uncharged_of_factors (d : Data)
    (h : ∀r∈d.roots,r≠0 ∧ r≠1 ∧ r≠d.e ∧ ∀p∈d.heads,r≠p.1) :
    ∀r∈d.roots,CoverAux.eval d.P (r : ℂ)≠0 ∧ r≠1 ∧ r≠d.e := by
  intro r hr
  obtain ⟨h0,h1,he,hp⟩ := h r hr
  exact ⟨poles_eval_nonzero d.heads h0 hp,h1,he⟩

#print axioms allPoles_nodup_of_regular_nodes
#print axioms endpoint_uncharged_of_factors
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box

