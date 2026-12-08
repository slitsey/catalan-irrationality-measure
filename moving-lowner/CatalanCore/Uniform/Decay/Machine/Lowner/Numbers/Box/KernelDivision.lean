module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.KernelRaw
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Format
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open SolveAux Polynomial Complex DivisionLists CoverAux Integrals KernelAux
open scoped BigOperators
namespace KernelAux
 theorem divideMonic_quotient_of_product {n : ℕ} (p d : CoefficientPolynomial n) (x : Fin n→ℝ)
    (k : ℕ) (hd : (interpret d x).Monic) (hdeg : (interpret d x).natDegree=k)
    (Q : Polynomial ℂ) (he : interpret p x=interpret d x*Q) :
    interpret (CoefficientPolynomial.divideMonic p d k).1 x=Q := by
  have hcoef : (interpret d x).coeff k=1 := by rw [←hdeg]; exact hd.coeff_natDegree
  have habove : ∀i, k < i → (interpret d x).coeff i=0 := by
    intro i hi
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hi := divideMonic_identity d k p x hcoef habove
  have hr : (interpret (CoefficientPolynomial.divideMonic p d k).2 x).degree<(k : WithBot ℕ) := by
    apply (degree_lt_iff_coeff_zero _ k).mpr
    intro i hi
    apply interpret_coeff_above
    exact (List.length_take_le _ _).trans hi
  have hu := (div_modByMonic_unique (f:=interpret p x) (g:=interpret d x)
    (interpret (CoefficientPolynomial.divideMonic p d k).1 x)
    (interpret (CoefficientPolynomial.divideMonic p d k).2 x) hd
    ⟨by linear_combination -hi,by simpa [degree_eq_natDegree hd.ne_zero,hdeg] using hr⟩).1
  rw [he,mul_divByMonic_cancel_left Q hd] at hu
  exact hu.symm
end KernelAux
namespace GeometryMatches
variable {g : GeometryFormat} {f : AlgebraicFamily g.unknownCount} (h : GeometryMatches g f)
include h
 theorem canceledCritical_degree (x : Fin g.unknownCount→ℝ) (ha : (f.data x).Admissible)
    (hN : (f.data x).N.natDegree≤(f.data x).P.natDegree+1)
    (hΔ : ((f.data x).N^2-(f.data x).E).natDegree≤2*(f.data x).P.natDegree-2)
    (hheads : ∀p∈g.heads,0<p.2) :
    ((canceledCritical (f.data x)).map (algebraMap ℝ ℂ)).natDegree≤g.kernelDegree := by
  have hk := (Polynomial.natDegree_map_le (f:=algebraMap ℝ ℂ) (p:=canceledCritical (f.data x))).trans
    (canceledCritical_natDegree (f.data x) ha hN hΔ)
  have hcard : (distinctPoles (f.data x)).card=g.simpleHeads.length := by
    rw [h.distinctPoles_image x ha hheads,Finset.card_image_of_injective _ Rat.cast_injective]
    exact List.toFinset_card_of_nodup (List.nodup_dedup (0::g.heads.map Prod.fst))
  have ho : (if g.oldBand then (List.finRange g.oldCount).map g.oldIndex else []).length=
      (if g.oldBand then 2 else 0) := by
    split_ifs with hb
    · rw [List.length_map,List.length_finRange]
      simp [GeometryFormat.oldCount,hb]
    · rfl
  have hp : (if g.openedProbe then (List.finRange g.probeCount).map g.probeIndex else []).length=
      (if g.openedProbe then 2 else 0) := by
    split_ifs with hb
    · rw [List.length_map,List.length_finRange]
      simp [GeometryFormat.probeCount,GeometryFormat.probeBit,hb]
    · rfl
  have hlen : g.branchIndices.length=(if g.oldBand then 2 else 0)+(if g.openedProbe then 2 else 0) := by
    change ((if g.oldBand then (List.finRange g.oldCount).map g.oldIndex else [])++
      (if g.openedProbe then (List.finRange g.probeCount).map g.probeIndex else [])).length=_
    rw [List.length_append,ho,hp]
  have hr : (f.data x).roots.length/2=g.bandBit+g.probeBit := by
    rw [h.roots_value,List.length_map,hlen]
    cases hb : g.oldBand <;> cases hp : g.openedProbe <;>
      simp [GeometryFormat.bandBit,GeometryFormat.probeBit,hb,hp]
  simpa [hcard,hr,GeometryFormat.kernelDegree,Nat.add_assoc] using hk
 theorem kernel_polynomial (x : Fin g.unknownCount→ℝ) (ha : (f.data x).Admissible)
    (hN : (f.data x).N.natDegree≤(f.data x).P.natDegree+1)
    (hΔ : ((f.data x).N^2-(f.data x).E).natDegree≤2*(f.data x).P.natDegree-2)
    (hheads : ∀p∈g.heads,0<p.2) :
    interpret g.kernel x=(canceledCritical (f.data x)).map (algebraMap ℝ ℂ) := by
  let K := (canceledCritical (f.data x)).map (algebraMap ℝ ℂ)
  let raw := (g.rawDifferential g.N).take (g.fullHDegree+g.kernelDegree+1)
  have hk : K.natDegree≤g.kernelDegree := h.canceledCritical_degree x ha hN hΔ hheads
  have hH := geometry_H_monic_degree g x
  have hraw : interpret raw x=interpret g.H x*K := by
    rw [show raw=(g.rawDifferential g.N).take (g.fullHDegree+g.kernelDegree+1) from rfl,
      interpret_take,h.rawDifferential_eq x ha hheads]
    intro j hj
    rw [h.rawDifferential_eq x ha hheads]
    change (interpret g.H x*K).coeff j=0
    apply coeff_eq_zero_of_natDegree_lt
    have hd := natDegree_mul_le (p:=interpret g.H x) (q:=K)
    rw [hH.2] at hd
    omega
  have hq := divideMonic_quotient_of_product raw g.H x g.fullHDegree hH.1 hH.2 K hraw
  change interpret ((CoefficientPolynomial.divideMonic raw g.H g.fullHDegree).1.take (g.kernelDegree+1)) x=K
  rw [interpret_take,hq]
  intro j hj
  rw [hq]
  exact coeff_eq_zero_of_natDegree_lt (by omega)
end GeometryMatches
 theorem BoxFormat.kernel_polynomial {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (B : BoxFormat D) (lo hi : Fin B.dimension→ℚ) (x : Fin B.dimension→ℝ)
    (hx : InBox lo hi x) (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (ha : B.algebraCheck lo hi=true) (hheads : ∀p∈B.geometry.heads,0<p.2) :
    interpret B.geometry.kernel x=(canceledCritical (B.family.data x)).map (algebraMap ℝ ℂ) := by
  have had : (B.family.data x).Admissible := (B.algebra lo hi x hx hrows ha).admissible
  have hdeg := (B.family.algebraCheck_sound lo hi hx (B.algebraCheck_components lo hi ha).2.2).2.1
  exact B.agreement.kernel_polynomial x had (B.family.N_degree x hdeg)
    (B.family.discriminant_degree x had hdeg) hheads
#print axioms GeometryMatches.kernel_polynomial
#print axioms BoxFormat.kernel_polynomial
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
