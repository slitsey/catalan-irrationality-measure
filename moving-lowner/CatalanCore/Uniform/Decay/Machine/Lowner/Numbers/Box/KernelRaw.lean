module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.KernelPoleLists
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseManifest
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open SolveAux Polynomial Complex DivisionLists CoverAux Integrals
open KernelAux
open scoped BigOperators
namespace GeometryMatches
variable {g : GeometryFormat} {f : AlgebraicFamily g.unknownCount} (h : GeometryMatches g f)
include h
 theorem N_polynomial (x : Fin g.unknownCount→ℝ) :
    interpret g.N x=((f.data x).N).map (algebraMap ℝ ℂ) := by
  apply Polynomial.funext
  intro z
  exact (interpret_eval g.N x z).trans (h.numerator_value x z).symm
 theorem H_polynomial (x : Fin g.unknownCount→ℝ) :
    interpret g.H x=((f.data x).H).map (algebraMap ℝ ℂ) := by
  apply Polynomial.funext
  intro z
  exact (interpret_eval g.H x z).trans (h.H_value x z).symm
 theorem P_polynomial (x : Fin g.unknownCount→ℝ) :
    rationalPolynomial g.polePolynomial=((f.data x).P).map (algebraMap ℝ ℂ) := by
  apply Polynomial.funext
  intro z
  exact (rationalPolynomial_eval _ z).trans (h.pole_value x z).symm
 theorem heads_positive (hheads : ∀p∈g.heads,0<p.2) (x : Fin g.unknownCount→ℝ) :
    ∀p∈(f.data x).heads,0<p.2 := by
  change ∀p∈f.heads.map (fun p=>((p.1 : ℝ),p.2)),0<p.2
  rw [h.heads]
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact hheads q hq
 theorem distinctPoles_image (x : Fin g.unknownCount→ℝ) (ha : (f.data x).Admissible)
    (hheads : ∀p∈g.heads,0<p.2) :
    distinctPoles (f.data x)=(simpleSet g).image (fun b : ℚ=>(b : ℝ)) := by
  ext r
  rw [distinctPoles,Multiset.mem_toFinset,Phase.P_root_iff _ ha (h.heads_positive hheads x)]
  constructor
  · rintro (rfl | ⟨p,hp,hr⟩)
    · exact Finset.mem_image.mpr ⟨0,simpleSet_zero g,by simp⟩
    · change p∈f.heads.map (fun p=>((p.1 : ℝ),p.2)) at hp
      rw [h.heads] at hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact Finset.mem_image.mpr ⟨q.1,simpleSet_head g q hq,hr.symm⟩
  · rintro hr
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hr
    have hb' : b=0 ∨ ∃q∈g.heads,q.1=b := by
      simpa only [simpleSet,GeometryFormat.simpleHeads,List.mem_toFinset,List.mem_dedup,
        List.mem_cons,List.mem_map] using hb
    rcases hb' with rfl | ⟨q,hq,hqb⟩
    · left; simp
    · right
      refine ⟨((q.1 : ℝ),q.2),?_,?_⟩
      · change ((q.1 : ℝ),q.2)∈f.heads.map (fun p=>((p.1 : ℝ),p.2))
        rw [h.heads]
        exact List.mem_map.mpr ⟨q,hq,rfl⟩
      · change (b : ℝ)=(q.1 : ℝ)
        exact_mod_cast hqb.symm
 theorem simplePole_polynomial (x : Fin g.unknownCount→ℝ) (ha : (f.data x).Admissible)
    (hheads : ∀p∈g.heads,0<p.2) :
    rationalPolynomial g.simplePole=(simplePolePolynomial (f.data x)).map (algebraMap ℝ ℂ) := by
  rw [rationalPolynomial_simplePole,simplePolePolynomial,h.distinctPoles_image x ha hheads,
    Finset.prod_image (Rat.cast_injective.injOn : Set.InjOn (fun b : ℚ=>(b : ℝ)) (simpleSet g))]
  rw [Polynomial.map_prod]
  simp [simpleProduct]
 theorem E_polynomial (x : Fin g.unknownCount→ℝ) :
    ((f.data x).E).map (algebraMap ℝ ℂ)=
      (rationalPolynomial g.polePolynomial)^2*rationalPolynomial g.nodePolynomial := by
  have hn : rationalPolynomial g.nodePolynomial=(X-1)*(X-C (g.e : ℂ)) := by
    simp [GeometryFormat.nodePolynomial,rationalPolynomial,ofCoeffList_cons]
    ring
  rw [hn,h.P_polynomial x]
  simp only [Data.E,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C]
  have he : (f.data x).e=(g.e : ℝ) := by change (f.endpoint : ℝ)=(g.e : ℝ); rw [h.endpoint]
  rw [he]
  norm_cast
  norm_num only [Polynomial.C_1]
  ring
end GeometryMatches
namespace KernelAux
 theorem rawDifferential_polynomial (g : GeometryFormat) (x : Fin g.unknownCount→ℝ) :
    interpret (g.rawDifferential g.N) x=
      2*rationalPolynomial g.simplePole*rationalPolynomial g.nodePolynomial*(interpret g.N x).derivative-
      interpret g.N x*(2*rationalPolynomial g.logarithmicNumerator*rationalPolynomial g.nodePolynomial+
        rationalPolynomial g.simplePole*(rationalPolynomial g.nodePolynomial).derivative) := by
  simp only [GeometryFormat.rawDifferential,interpret_sub,interpret_scale,interpret_mul,
    interpret_add,interpret_zDerivative,interpret_embed,ComplexScalar.eval_constant]
  norm_num only [Rat.cast_zero,Rat.cast_ofNat,zero_mul,add_zero]
  simp only [map_ofNat]
  ring
end KernelAux
namespace GeometryMatches
variable {g : GeometryFormat} {f : AlgebraicFamily g.unknownCount} (h : GeometryMatches g f)
include h
 theorem rawDifferential_eq (x : Fin g.unknownCount→ℝ) (ha : (f.data x).Admissible)
    (hheads : ∀p∈g.heads,0<p.2) :
    interpret (g.rawDifferential g.N) x=
      interpret g.H x*(canceledCritical (f.data x)).map (algebraMap ℝ ℂ) := by
  let T := (poleCancellation (f.data x)).map (algebraMap ℝ ℂ)
  let P := rationalPolynomial g.polePolynomial
  let S := rationalPolynomial g.simplePole
  let L := rationalPolynomial g.logarithmicNumerator
  let B := rationalPolynomial g.nodePolynomial
  let N := interpret g.N x
  have hP : P≠0 := by rw [show P=rationalPolynomial g.polePolynomial from rfl,h.P_polynomial x]; exact ((data_poles_monic _).map _).ne_zero
  have hT : T≠0 := ((poleCancellation_monic _).map _).ne_zero
  have hTS : T*S=P^2 := by
    have he := congrArg (Polynomial.map (algebraMap ℝ ℂ)) (poleCancellation_product (f.data x))
    simpa only [Polynomial.map_mul,Polynomial.map_pow,←h.simplePole_polynomial x ha hheads,←h.P_polynomial x] using he
  have hLP : L*P=S*P.derivative := rationalPolynomial_log_identity g
  have hTL : T*L=P*P.derivative := by
    apply mul_left_cancel₀ hP
    calc
      P*(T*L)=T*(L*P) := by ring
      _ = T*(S*P.derivative) := by rw [hLP]
      _ = (T*S)*P.derivative := by ring
      _ = P*(P*P.derivative) := by rw [hTS]; ring
  have hc0 : poleCancellation (f.data x)*((f.data x).H*canceledCritical (f.data x))=
      2*(f.data x).E*(f.data x).N.derivative-(f.data x).N*(f.data x).E.derivative := by
    calc
      _ = (f.data x).H*(poleCancellation (f.data x)*canceledCritical (f.data x)) := by ring
      _ = _ := by rw [canceledCritical_identity (f.data x) ha,cancel_H_polynomial _ ha]
  have hc := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hc0
  simp only [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_ofNat,←Polynomial.derivative_map,
    ←h.N_polynomial x,←h.H_polynomial x,h.E_polynomial x] at hc
  apply mul_left_cancel₀ hT
  rw [rawDifferential_polynomial]
  change T*(2*S*B*N.derivative-N*(2*L*B+S*B.derivative))=T*(interpret g.H x*(canceledCritical (f.data x)).map (algebraMap ℝ ℂ))
  rw [hc]
  change _=2*(P^2*B)*N.derivative-N*(P^2*B).derivative
  simp only [derivative_mul,derivative_pow]
  norm_num only [Nat.reduceSub,Nat.cast_ofNat,pow_one,C_ofNat]
  linear_combination (2*B*N.derivative-N*B.derivative)*hTS-2*N*B*hTL
#print axioms rawDifferential_eq
end GeometryMatches
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
