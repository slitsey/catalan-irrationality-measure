module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndpointGaps
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.EndpointSyntax
open Lowner Lowner.Numbers.Box SolveAux Band
open CatalanCore.Uniform.Decay.Class

def bandCodes {n : ℕ} {D : ClassDRationalDesign} {leaves : List (ValueLeaf n)} {J : Scalar n}
    (c : EndpointCode D leaves J) : List (GapCode n (leaves.length+1)) :=
  List.ofFn (fun i : Fin c.bandCount => ⟨(c.points (c.bandLo i)).q,(c.points (c.bandHi i)).q,c.bandBase i⟩)

def expectedBandCodes {n m : ℕ} (f : AlgebraicFamily n) : List (GapCode n m) :=
  if f.coordinates.openedProbe then [⟨f.coordinates.probeLeft,f.coordinates.probeR,.const 3⟩] else []

def bandsCheck {n : ℕ} {D : ClassDRationalDesign} {leaves : List (ValueLeaf n)} {J : Scalar n}
    (f : AlgebraicFamily n) (c : EndpointCode D leaves J) : Bool :=
  listCheck GapCode.check (bandCodes c) (expectedBandCodes f)

noncomputable def bandValue {n m : ℕ} {D : ClassDRationalDesign} (N : Numbers D)
    (x : Fin n → ℝ) (v : Fin m → ℝ) (z : GapCode n m) : Energy.BandBlock :=
  ⟨z.lo.eval x,z.hi.eval x,z.weight.value x v,N.physicalU (z.lo.eval x)⟩

theorem bands_sound {n : ℕ} {D : ClassDRationalDesign} {leaves : List (ValueLeaf n)} {J : Scalar n}
    (f : AlgebraicFamily n) (c : EndpointCode D leaves J) (N : Numbers D) (x : Fin n → ℝ)
    (hm : Phase.Matches f N.toNumbersAlgebra x) (hc : bandsCheck f c=true)
    (v : Fin (leaves.length+1) → ℝ) :
    N.bands=(if N.oldBand then
      [⟨N.old.1,N.old.2,1+2*nodeDensity N.data.e N.old.1,N.physicalU N.old.1⟩] else [])++
      List.ofFn (fun i : Fin c.bandCount =>
        (⟨(c.points (c.bandLo i)).q.eval x,(c.points (c.bandHi i)).q.eval x,
          (c.bandBase i).value x v,N.physicalU ((c.points (c.bandLo i)).q.eval x)⟩:Energy.BandBlock)) := by
  have he := listCheck_eq GapCode.check GapCode.check_eq (bandCodes c) (expectedBandCodes f) hc
  have hmap := congrArg (List.map (bandValue N x v)) he
  have hp : ((if N.openedProbe then [N.probe] else []).map
      (fun iv : ℝ×ℝ => (⟨iv.1,iv.2,1+2*nodeDensity N.data.e iv.1,N.physicalU iv.1⟩:Energy.BandBlock))) =
      (expectedBandCodes f).map (bandValue N x v) := by
    have hnode : nodeDensity N.data.e N.probe.1=1 := by
      have hreg : 0 < N.probe.1 ∧ N.probe.1 < 1 :=
        ⟨N.probe_order.1,N.probe_order.2.1.trans_lt N.probe_order.2.2⟩
      simp only [nodeDensity,if_pos hreg]
    rw [hm.openedProbe]
    cases hb : f.coordinates.openedProbe with
    | false => simp [expectedBandCodes,hb]
    | true =>
      simp only [hb,ite_true,List.map_cons,List.map_nil]
      rw [hnode]
      simp [expectedBandCodes,hb,bandValue,hm.probe,CoordinateLayout.probe,
        Scalar.eval,Expr.value] <;> norm_num
  rw [Numbers.bands,N.interval_layout,List.map_append,hp,←hmap]
  have hold : (if N.oldBand then [N.old] else []).map
      (fun iv : ℝ×ℝ => (⟨iv.1,iv.2,1+2*nodeDensity N.data.e iv.1,N.physicalU iv.1⟩:Energy.BandBlock)) =
      (if N.oldBand then [⟨N.old.1,N.old.2,1+2*nodeDensity N.data.e N.old.1,N.physicalU N.old.1⟩] else []) := by
    cases N.oldBand <;> rfl
  rw [hold]
  simp only [bandCodes,List.map_ofFn,Function.comp_def,bandValue]
#print axioms bands_sound
end CatalanCore.Uniform.Decay.Machine.Direct.EndpointSyntax
