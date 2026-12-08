module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.SimpleRoots
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.BranchMidpoint
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.PolynomialDifferential

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux

open Set Filter Metric
open scoped Topology

/-- A continuous midpoint marking selects the jointly smooth simple-root family along
an interior path. Only continuity along each individual path is assumed at the input. -/
theorem regular_root_family_contDiffAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    (Φ Py : (X × ℝ) × ℂ → ℂ) (hΦ : ContDiff ℝ 1 Φ) (hPy : Continuous Py)
    (hd : ∀ q : (X × ℝ) × ℂ, HasDerivAt (fun z => Φ (q.1,z)) (Py q) q.2)
    (Y : X → ℝ → ℂ) (x0 : X) {t0 : ℝ} (ht0 : t0 ∈ Ioo (0 : ℝ) 1)
    (hmid : ContinuousAt (fun x => Y x (1/2)) x0)
    (hy : ∀ᶠ x in 𝓝 x0, ContinuousOn (Y x) (Ioo 0 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, Φ ((x,t),Y x t) = 0 ∧ Py ((x,t),Y x t) ≠ 0) :
    ContDiffAt ℝ 1 (fun p : X × ℝ => Y p.1 p.2) (x0,t0) := by
  let a : ℝ := min t0 (1/2)/2
  let b : ℝ := (max t0 (1/2)+1)/2
  let K : Set ℝ := Icc a b
  have hmin : 0 < min t0 (1/2) := lt_min ht0.1 (by norm_num)
  have hmax : max t0 (1/2) < 1 := max_lt ht0.2 (by norm_num)
  have ha0 : 0 < a := half_pos hmin
  have hb1 : b < 1 := by dsimp [b]; linarith
  have hat : a < t0 := by dsimp [a]; linarith [min_le_left t0 (1/2)]
  have hah : a < 1/2 := by dsimp [a]; linarith [min_le_right t0 (1/2)]
  have htb : t0 < b := by dsimp [b]; linarith [le_max_left t0 (1/2)]
  have hhb : 1/2 < b := by dsimp [b]; linarith [le_max_right t0 (1/2)]
  have hKt : t0 ∈ K := ⟨hat.le,htb.le⟩
  have hKh : (1/2 : ℝ) ∈ K := ⟨hah.le,hhb.le⟩
  have hKsub : K ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨ha0.trans_le ht.1, ht.2.trans_lt hb1⟩
  have hy0 := hy.self_of_nhds
  let M : Set (X × ℝ) := {x0} ×ˢ K
  let r : X × ℝ → ℂ := fun p => Y x0 p.2
  have hM : IsCompact M := isCompact_singleton.prod isCompact_Icc
  have hr : ContinuousOn r M :=
    (hy0.1.mono hKsub).comp continuous_snd.continuousOn (fun p hp => hp.2)
  have hroot : ∀ p ∈ M, Φ (p,r p) = 0 := by
    intro p hp
    have hx : p.1 = x0 := hp.1
    simpa only [r, ← hx] using (hy0.2 p.2 (hKsub hp.2)).1
  have hsimple : ∀ p ∈ M, Py (p,r p) ≠ 0 := by
    intro p hp
    have hx : p.1 = x0 := hp.1
    simpa only [r, ← hx] using (hy0.2 p.2 (hKsub hp.2)).2
  obtain ⟨W,Z,hWo,hMW,hZe,hZroot,hZ⟩ := stable_root_section Φ Py hΦ hPy hd hM hr hroot hsimple
  obtain ⟨U,V,hUo,hVo,hxU,hKV,hUV⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hWo hMW
  have hx0U : x0 ∈ U := hxU (by simp)
  have hMhalf : (x0,(1/2 : ℝ)) ∈ M := ⟨by simp,hKh⟩
  have hZhalf : Z (x0,(1/2 : ℝ)) = Y x0 (1/2) := hZe _ hMhalf
  have hZmid : ContinuousAt (fun x => Z (x,(1/2 : ℝ))) x0 := by
    have hc := (hZ _ (hMW hMhalf)).contDiffAt (hWo.mem_nhds (hMW hMhalf))
    have hp : ContinuousAt (fun x : X => (x,(1/2 : ℝ))) x0 :=
      continuous_id.continuousAt.prodMk continuousAt_const
    exact ContinuousAt.comp (f := fun x : X => (x,(1/2 : ℝ))) hc.continuousAt hp
  obtain ⟨δ,hδ,huniq⟩ := simple_root_near_unique (fun p z => Φ (p,z)) (fun p z => Py (p,z))
    hPy.continuousAt (fun p z => hd (p,z)) (hy0.2 (1/2) (by norm_num)).2
  have hmidEq : ∀ᶠ x in 𝓝 x0, x ∈ U ∧
      (ContinuousOn (Y x) (Ioo 0 1) ∧ ∀ t ∈ Ioo (0 : ℝ) 1,
        Φ ((x,t),Y x t) = 0 ∧ Py ((x,t),Y x t) ≠ 0) ∧ Y x (1/2) = Z (x,1/2) := by
    have hp := (continuous_id.prodMk (continuous_const : Continuous (fun _ : X => (1/2 : ℝ)))).continuousAt.eventually
      (Metric.ball_mem_nhds (x0,(1/2 : ℝ)) hδ)
    have hy' := hmid.eventually (Metric.ball_mem_nhds (Y x0 (1/2)) hδ)
    have hz' := hZmid.eventually (Metric.ball_mem_nhds (Z (x0,(1/2 : ℝ))) hδ)
    filter_upwards [hy,hUo.mem_nhds hx0U,hp,hy',hz'] with x hyx hx hpx hyx' hzx'
    refine ⟨hx,hyx,?_⟩
    exact huniq (x,(1/2 : ℝ)) hpx (Y x (1/2)) (Z (x,1/2)) hyx' (by simpa only [Metric.mem_ball,hZhalf] using hzx')
      (hyx.2 (1/2) (by norm_num)).1 (hZroot _ (hUV ⟨hx,hKV hKh⟩)).1
  have hsections : ∀ x, x ∈ U → ContinuousOn (Y x) (Ioo 0 1) →
      (∀ t ∈ Ioo (0 : ℝ) 1, Φ ((x,t),Y x t) = 0 ∧ Py ((x,t),Y x t) ≠ 0) →
      Y x (1/2) = Z (x,1/2) → EqOn (Y x) (fun t => Z (x,t)) K := by
    intro x hx hyx hrootx hseed
    apply simple_root_sections_eq isPreconnected_Icc (fun t z => Φ ((x,t),z)) (fun t z => Py ((x,t),z))
      (hPy.comp (by fun_prop)) (fun t z => hd ((x,t),z)) (hyx.mono hKsub)
      (hZ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => hUV ⟨hx,hKV ht⟩))
      (fun t ht => (hrootx t (hKsub ht)).1) (fun t ht => (hZroot _ (hUV ⟨hx,hKV ht⟩)).1)
      (fun t ht => (hrootx t (hKsub ht)).2) hKh hseed
  have heq : (fun p : X × ℝ => Y p.1 p.2) =ᶠ[𝓝 (x0,t0)] Z := by
    filter_upwards [continuous_fst.continuousAt.eventually hmidEq,
      continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds ⟨hat,htb⟩)] with p hp ht
    exact hsections p.1 hp.1 hp.2.1.1 hp.2.1.2 hp.2.2 ⟨ht.1.le,ht.2.le⟩
  have hMt : (x0,t0) ∈ M := ⟨by simp,hKt⟩
  exact ((hZ _ (hMW hMt)).contDiffAt (hWo.mem_nhds (hMW hMt))).congr_of_eventuallyEq heq

/-- Every marked CurveIntegral branch is jointly smooth at interior path points. -/
theorem branch_family_contDiffAt {n : ℕ} (A : CurveIntegral n) (Y : (Fin n → ℝ) → ℝ → ℂ)
    (x : Fin n → ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hy : ∀ᶠ u in 𝓝 x, A.IsBranch u (Y u)) :
    ContDiffAt ℝ 1 (fun p : (Fin n → ℝ) × ℝ => Y p.1 p.2) (x,t) := by
  apply regular_root_family_contDiffAt
    (fun q => polyVal A.P q.1.1 q.1.2 q.2) (fun q => polyVal (derivY A.P) q.1.1 q.1.2 q.2)
    (PolynomialCode.contDiff_polyVal A.P) (PolynomialCode.contDiff_polyVal (derivY A.P)).continuous
    (fun q => hasDerivAt_polyVal A.P q.1.1 q.1.2 q.2) Y x ht (branch_midpoint_continuousAt A Y x hy)
  filter_upwards [hy] with u hu
  refine ⟨hu.1,fun s hs => ⟨(hu.2.1 s hs).1,?_⟩⟩
  rw [← (hasDerivAt_polyVal A.P u s (Y u s)).deriv]
  exact (hu.2.1 s hs).2.1

#print axioms branch_family_contDiffAt

end CatalanCore.Uniform.Decay.Machine.SolveAux
