module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseBandMetadata
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase
open Set Polynomial CoverAux Band SolveAux NumbersAlgebra.PhaseChain
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
variable {D : ClassDRationalDesign}

theorem Block.check_sound {v : ℕ} (b : Block v) (f : AlgebraicFamily v) (n : NumbersAlgebra D)
    (lo hi : Fin v→ℚ) {x : Fin v→ℝ} (hx : InBox lo hi x) (hm : Matches f n x)
    (hc : b.check f lo hi=true) :
    CutFacts n (((b.range f).1).eval x,((b.range f).2).eval x) (b.event f) := by
  have ha : (f.data x).Admissible := hm.data ▸ n.admissible
  cases b with
  | charge a m pole R rs =>
    have hh : factorCheck f a m R=true ∧ Signs.chargeCheck f (.const a) rs pole lo hi=true := by
      simpa only [Block.check,Bool.and_eq_true] using hc
    have hE := factorCheck_sound f a m R x hh.1
    have hs := Signs.chargeCheck_sound f (.const a) rs pole lo hi hx ha hh.2
    have hrs : Signs.rootCheck (.const a) f.coordinates.rootExpressions rs lo hi=true := by
      have hh' : Signs.rootCheck (.const a) f.coordinates.rootExpressions rs lo hi=true ∧
          Signs.scalarCheck (Signs.signRelation pole) (Signs.chargeExpression f (.const a) rs) lo hi=true := by
        simpa only [Signs.chargeCheck,Bool.and_eq_true] using hh.2
      exact hh'.1
    have hr := Signs.rootCheck_sound (.const a) f.coordinates.rootExpressions rs lo hi hx hrs
    rw [f.coordinates.rootExpressions_value] at hr
    have hn : ∀ r∈n.data.roots,(a : ℝ)≠r := by
      rw [hm.data]
      exact hr.ne
    simpa only [Block.range,Block.event,Scalar.eval,Expr.value] using
      (CutFacts.charge (n:=n) (iv:=((a : ℝ),(a : ℝ))) m pole (qPolynomial R) rfl hn
        (by simpa only [hm.data] using hE.1) (hE.2) (by simpa only [hm.data,Signs.SignHolds,Scalar.eval,Expr.value] using hs))
  | ordinary a ns =>
    have hh : Signs.rootCheck a [.const 1,.const f.endpoint] ns lo hi=true ∧
        Signs.scalarCheck .nonzero (Signs.pExpression f a) lo hi=true := by
      simpa only [Block.check,Bool.and_eq_true] using hc
    have hr := Signs.rootCheck_sound a [.const 1,.const f.endpoint] ns lo hi hx hh.1
    have hnodes : Signs.RootOrder (a.eval x) [1,n.data.e] ns := by
      simpa only [List.map_cons,List.map_nil,Scalar.eval,Expr.value,Rat.cast_one,hm.data,AlgebraicFamily.data] using hr
    have hP := Signs.scalarCheck_sound .nonzero (Signs.pExpression f a) lo hi hx hh.2
    rw [Signs.pExpression_value] at hP
    have hP' : n.data.P.eval (a.eval x)≠0 := by simpa only [hm.data,Relation.Holds] using hP
    apply CutFacts.ordinary rfl
    refine ⟨?_,hnodes.ne 1 (by simp),hnodes.ne n.data.e (by simp)⟩
    rw [eval_real]
    exact_mod_cast hP'
  | band old a up top t rs ns es =>
    have hh : (((((if old then f.coordinates.oldBand else f.coordinates.openedProbe)=true ∧
        Signs.scalarCheck .positive (.add (.const t) (.neg (bandLeft f old))) lo hi=true) ∧
        Signs.scalarCheck .positive (.add (bandRight f old) (.const (-t))) lo hi=true) ∧
        Signs.sineCheck f (.const t) rs ns a up lo hi=true) ∧
        Signs.parityCheck f (bandRight f old) es (stripLower a up) (!top) lo hi=true) := by
      simpa only [Block.check,Bool.and_eq_true] using hc
    have hb := hh.1.1.1.1
    have hl := Signs.scalarCheck_sound .positive _ lo hi hx hh.1.1.1.2
    have hr := Signs.scalarCheck_sound .positive _ lo hi hx hh.1.1.2
    have hl' : (bandLeft f old).eval x<(t : ℝ) := by
      change 0<(t : ℝ)+ -(bandLeft f old).eval x at hl
      linarith
    have hr' : (t : ℝ)<(bandRight f old).eval x := by
      have hh' : 0<(bandRight f old).eval x+ -(t : ℝ) := by
        simpa [Relation.Holds,Scalar.eval,Expr.value] using hr
      linarith
    have hiv : ((bandLeft f old).eval x,(bandRight f old).eval x)∈n.intervals := by
      rw [band_range_value f n hm]
      cases old with
      | false => have hb' : n.openedProbe=true := hm.openedProbe.trans hb
                 simp [n.interval_layout,hb']
      | true => have hb' : n.oldBand=true := hm.oldBand.trans hb
                simp [n.interval_layout,hb']
    have hend : (bandRight f old).eval x∈(f.data x).roots := by
      rw [← hm.data]
      exact (n.certificate.endpoint_roots hiv).2
    have hs := Signs.sineCheck_sound f (.const t) rs ns a up lo hi hx ha hh.1.2
    have hp := (Signs.parityCheck_sound f (bandRight f old) es (stripLower a up) (!top)
      lo hi hx ha hend hh.2).2
    have hp' : if top then algebraicParity n.data (stripLower a up) ((bandRight f old).eval x)<0
        else 0< algebraicParity n.data (stripLower a up) ((bandRight f old).eval x) := by
      cases top <;> simpa [Signs.SignHolds,hm.data] using hp
    exact band_cut_facts f n hm old a up top t hb ⟨hl',hr'⟩ (by simpa only [hm.data,Signs.SignHolds,Scalar.eval,Expr.value] using hs) hp'

#print axioms Block.check_sound
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase





