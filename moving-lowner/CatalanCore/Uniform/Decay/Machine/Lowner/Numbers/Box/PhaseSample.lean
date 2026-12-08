module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseTable

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase

open SolveAux Band
open CatalanCore.Uniform.Decay.CurveSign

theorem GapSample.check_sound {v : ℕ} (f : AlgebraicFamily v) (q : GapSample)
    (lo hi : Fin v→ℚ) {x : Fin v→ℝ} (hx : InBox lo hi x) (he : 1≤ f.endpoint)
    (hc : q.check f lo hi=true) :
    ((q.region.baseline : ℚ) : ℝ)=1+nodeDensity (f.endpoint : ℝ) (q.point : ℝ) ∧
      (if q.left then (1 : ℝ) else -1)=(if (q.point : ℝ)< f.coordinates.J x then 1 else -1) := by
  unfold GapSample.check at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hr,hs⟩ := hc
  constructor
  · have he' : (1 : ℝ)≤ f.endpoint := by exact_mod_cast he
    cases hreg : q.region with
    | left =>
      simp only [hreg] at hr
      have hv := Signs.scalarCheck_sound .positive _ lo hi hx hr
      change 0< -(q.point : ℝ) at hv
      have h0 : ¬0<(q.point : ℝ) := by linarith
      have h1 : ¬1<(q.point : ℝ) := by linarith
      simp [hreg,Region.baseline,nodeDensity,h0,h1]
    | unit =>
      simp only [hreg,Bool.and_eq_true] at hr
      have hl := Signs.scalarCheck_sound .positive _ lo hi hx hr.1
      have hh := Signs.scalarCheck_sound .positive _ lo hi hx hr.2
      change 0<(q.point : ℝ) at hl
      have hh' : 0<1+ -(q.point : ℝ) := by simpa [Relation.Holds,Scalar.eval,Expr.value] using hh
      have hq1 : (q.point : ℝ)<1 := by linarith
      norm_num [hreg,Region.baseline,nodeDensity,hl,hq1]
    | node =>
      simp only [hreg,Bool.and_eq_true] at hr
      have hl := Signs.scalarCheck_sound .positive _ lo hi hx hr.1
      have hh := Signs.scalarCheck_sound .positive _ lo hi hx hr.2
      have hl' : 0<(q.point : ℝ)+ -1 := by simpa [Relation.Holds,Scalar.eval,Expr.value] using hl
      change 0<(f.endpoint : ℝ)+ -(q.point : ℝ) at hh
      have hq1 : 1<(q.point : ℝ) := by linarith
      have hqe : (q.point : ℝ)< f.endpoint := by linarith
      have hn : ¬(q.point : ℝ)<1 := by linarith
      norm_num [hreg,Region.baseline,nodeDensity,hn,hq1,hqe]
    | right =>
      simp only [hreg] at hr
      have hv := Signs.scalarCheck_sound .positive _ lo hi hx hr
      have hv' : 0<(q.point : ℝ)+ -(f.endpoint : ℝ) := by simpa [Relation.Holds,Scalar.eval,Expr.value] using hv
      have hn1 : ¬(q.point : ℝ)<1 := by linarith
      have hne : ¬(q.point : ℝ)< f.endpoint := by linarith
      simp [hreg,Region.baseline,nodeDensity,hn1,hne]
  · cases hleft : q.left with
    | false =>
      simp only [hleft,Bool.false_eq_true,ite_false] at hs ⊢
      have hv := Signs.scalarCheck_sound .positive _ lo hi hx hs
      change 0<(q.point : ℝ)+ -(junctionExpression f).eval x at hv
      rw [junctionExpression_value] at hv
      have hn : ¬(q.point : ℝ)< f.coordinates.J x := by linarith
      rw [if_neg hn]
    | true =>
      simp only [hleft,ite_true] at hs ⊢
      have hv := Signs.scalarCheck_sound .positive _ lo hi hx hs
      change 0<(junctionExpression f).eval x+ -(q.point : ℝ) at hv
      rw [junctionExpression_value] at hv
      have hn : (q.point : ℝ)< f.coordinates.J x := by linarith
      rw [if_pos hn]

#print axioms GapSample.check_sound

end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase




