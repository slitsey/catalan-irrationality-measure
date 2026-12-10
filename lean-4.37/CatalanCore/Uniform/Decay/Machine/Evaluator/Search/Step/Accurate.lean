module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Step.Success
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start.Analytic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.Search
open Set Metric Filter Topology
open StartAux

private theorem continuous_poly_value {n : ℕ} (P : List (Term n)) :
    Continuous (fun v : (Fin n → ℝ) × ℝ × ℂ => polyVal P v.1 v.2.1 v.2.2) := by
  induction P with
  | nil => simp [polyVal]; fun_prop
  | cons m P ih =>
    simp only [polyVal, List.map_cons, List.sum_cons] at ih ⊢
    fun_prop

private theorem continuous_majorant {n : ℕ} (P : List (Term n)) :
    Continuous (fun v : (Fin n → ℝ) × ℝ × ℝ => absVal P v.1 v.2.1 v.2.2) := by
  induction P with
  | nil => simp [absVal]; fun_prop
  | cons m P ih =>
    simp only [absVal, List.map_cons, List.sum_cons] at ih ⊢
    fun_prop

private def l1 (z : ℂ) : ℝ := |z.re| + |z.im|
private def lm (z : ℂ) : ℝ := max |z.re| |z.im|

private theorem l1_cont : Continuous l1 := by unfold l1; fun_prop
private theorem lm_cont : Continuous lm := by unfold lm; fun_prop
private theorem l1_le (z : ℂ) : l1 z ≤ 2 * ‖z‖ := by
  have hr := Complex.abs_re_le_norm z
  have hi := Complex.abs_im_le_norm z
  unfold l1
  linarith
private theorem lm_pos {z : ℂ} (hz : z ≠ 0) : 0 < lm z := by
  by_contra hn
  have hr : z.re = 0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans (le_of_not_gt hn)) (abs_nonneg _))
  have hi : z.im = 0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans (le_of_not_gt hn)) (abs_nonneg _))
  exact hz (Complex.ext hr hi)

/-- A compact collection of strict tests holds throughout one uniform metric neighborhood. -/
private theorem compact_tests {α : Type*} [PseudoMetricSpace α] {K : Set α}
    (hK : IsCompact K) {P : α → Prop} (hP : ∀ z ∈ K, ∀ᶠ w in 𝓝 z, P w) :
    ∃ r > (0 : ℝ), ∀ z ∈ K, ∀ w, dist w z ≤ r → P w := by
  have hsub : K ⊆ interior {w | P w} := fun z hz => mem_interior_iff_mem_nhds.mpr (hP z hz)
  obtain ⟨r, hr, h⟩ := hK.exists_cthickening_subset_open isOpen_interior hsub
  refine ⟨r, hr, fun z hz w hw => interior_subset (h ?_)⟩
  exact mem_cthickening_of_dist_le w z r K hz hw

private theorem newton_error {g g' : ℂ → ℂ} {z w : ℂ} {r k : ℝ}
    (hr : 0 ≤ r) (hk : 0 ≤ k) (hd : ∀ u, HasDerivAt g (g' u) u)
    (hz : g z = 0) (hw : ‖w - z‖ ≤ r)
    (hsl : ∀ u, ‖u - z‖ ≤ r → ‖1 - (g' w)⁻¹ * g' u‖ ≤ k) :
    ‖w - g w / g' w - z‖ ≤ k * r := by
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => ((hasDerivAt_id u).sub ((hd u).const_mul ((g' w)⁻¹))).hasDerivWithinAt)
    (fun u hu => hsl u (by simpa only [mem_closedBall, dist_eq_norm] using hu))
    (convex_closedBall z r)
    (show z ∈ closedBall z r by simpa)
    (show w ∈ closedBall z r by simpa only [mem_closedBall, dist_eq_norm] using hw)
  have he' : ‖(w - (g' w)⁻¹ * g w) - (z - (g' w)⁻¹ * g z)‖ ≤ k * ‖w - z‖ := he
  rw [hz, mul_zero, sub_zero] at he'
  simpa only [div_eq_mul_inv, mul_comm] using he'.trans (mul_le_mul_of_nonneg_left hw hk)

private theorem uniform_newton {n : ℕ} {A : CurveIntegral n} {x : Fin n → ℝ}
    {y : ℝ → ℂ} (hy : A.IsBranch x y) {η k : ℝ} (hη : 0 < η) (hk : 0 < k) :
    ∃ r₀ > (0 : ℝ), ∀ t ∈ Icc η (1 - η), ∀ r : ℝ, 0 ≤ r → r ≤ r₀ →
      ∀ w : ℂ, ‖w - y t‖ ≤ r → polyVal (derivY A.P) x t w ≠ 0 ∧
      ‖w - polyVal A.P x t w / polyVal (derivY A.P) x t w - y t‖ ≤ k * r := by
  let K := Icc η (1 - η)
  have hsub : K ⊆ Ioo (0 : ℝ) 1 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hY := hy.1.mono hsub
  have hmap : ContinuousOn (fun t : ℝ => (t, y t, y t)) K :=
    continuousOn_id.prodMk (hY.prodMk hY)
  have hK : IsCompact ((fun t : ℝ => (t, y t, y t)) '' K) :=
    isCompact_Icc.image_of_continuousOn hmap
  let F : ℝ × ℂ × ℂ → ℂ := fun v => polyVal (derivY A.P) x v.1 v.2.1
  let G : ℝ × ℂ × ℂ → ℂ := fun v => polyVal (derivY A.P) x v.1 v.2.2
  have hF : Continuous F := (continuous_poly_value (derivY A.P)).comp
    (continuous_const.prodMk (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  have hG : Continuous G := (continuous_poly_value (derivY A.P)).comp
    (continuous_const.prodMk (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  obtain ⟨r₀, hr₀, hgood⟩ := compact_tests hK (P := fun v => F v ≠ 0 ∧ ‖1 - (F v)⁻¹ * G v‖ < k) (by
    rintro v ⟨t, ht, rfl⟩
    have hn : F (t, y t, y t) ≠ 0 := by
      dsimp [F]
      rw [← (hasDerivAt_polyVal A.P x t (y t)).deriv]
      exact (hy.2.1 t (hsub ht)).2.1
    have hc : ContinuousAt (fun v => ‖1 - (F v)⁻¹ * G v‖) (t, y t, y t) :=
      (continuousAt_const.sub ((hF.continuousAt.inv₀ hn).mul hG.continuousAt)).norm
    have hlt : ‖1 - (F (t, y t, y t))⁻¹ * G (t, y t, y t)‖ < k := by
      change ‖1 - (F (t, y t, y t))⁻¹ * F (t, y t, y t)‖ < k
      simpa [inv_mul_cancel₀ hn] using hk
    filter_upwards [hF.continuousAt.eventually_ne hn, hc.eventually_lt continuousAt_const hlt] with u hu hu'
    exact ⟨hu, hu'⟩)
  refine ⟨r₀, hr₀, ?_⟩
  intro t ht r hr hrr w hw
  have htube (u : ℂ) (hu : ‖u - y t‖ ≤ r) :
      F (t, w, u) ≠ 0 ∧ ‖1 - (F (t, w, u))⁻¹ * G (t, w, u)‖ < k := by
    apply hgood (t, y t, y t) (mem_image_of_mem _ ht) (t, w, u)
    rw [Prod.dist_eq, Prod.dist_eq, dist_self]
    exact max_le hr₀.le (max_le (by simpa only [dist_eq_norm] using hw.trans hrr)
      (by simpa only [dist_eq_norm] using hu.trans hrr))
  refine ⟨(htube w hw).1, ?_⟩
  apply newton_error hr hk.le (fun u => hasDerivAt_polyVal A.P x t u)
    (hy.2.1 t (hsub ht)).1 hw
  exact fun u hu => (htube u hu).2.le

private abbrev Input (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ) × ℝ × ℝ × ℂ
private def midR {n : ℕ} (v : Input n) : Fin n → ℝ := fun j => (v.1 j + v.2.1 j) / 2
private def widthR {n : ℕ} (v : Input n) : Fin n → ℝ := fun j => (v.2.1 j - v.1 j) / 2
private def devR {n : ℕ} (P : List (Term n)) (v : Input n) (T dT W dW : ℝ) :=
  absVal P (fun j => |midR v j| + widthR v j) (T+dT) (W+dW) -
    absVal P (fun j => |midR v j|) T W
private def valueR {n : ℕ} (P : List (Term n)) (v : Input n) (w : ℂ) :=
  polyVal P (midR v) v.2.2.1 w
private def centerR {n : ℕ} (A : CurveIntegral n) (v : Input n) :=
  v.2.2.2.2 - valueR A.P v v.2.2.2.2 / valueR (derivY A.P) v v.2.2.2.2
private def slopeR {n : ℕ} (A : CurveIntegral n) (v : Input n) := valueR (derivY A.P) v (centerR A v)
private def denomR {n : ℕ} (A : CurveIntegral n) (v : Input n) := valueR A.den v (centerR A v)
private def qR {n : ℕ} (A : CurveIntegral n) (v : Input n) := (slopeR A v)⁻¹
private def gR {n : ℕ} (A : CurveIntegral n) (v : Input n) := valueR A.num v (centerR A v) / denomR A v
private def resR {n : ℕ} (A : CurveIntegral n) (v : Input n) :=
  l1 (valueR A.P v (centerR A v)) + devR A.P v v.2.2.1 |v.2.2.2.1-v.2.2.1| (l1 (centerR A v)) 0
private def errR {n : ℕ} (A : CurveIntegral n) (v : Input n) :=
  l1 (valueR A.num v (centerR A v) - gR A v * denomR A v) +
    devR A.num v v.2.2.1 |v.2.2.2.1-v.2.2.1| (l1 (centerR A v)) 0 +
    l1 (gR A v) * devR A.den v v.2.2.1 |v.2.2.2.1-v.2.2.1| (l1 (centerR A v)) 0
private def kapR {n : ℕ} (A : CurveIntegral n) (v : Input n) :=
  lm (denomR A v) - devR A.den v v.2.2.1 |v.2.2.2.1-v.2.2.1| (l1 (centerR A v)) 0
private def slR {n : ℕ} (A : CurveIntegral n) (v : Input n) :=
  l1 (1 - qR A v * slopeR A v) + l1 (qR A v) *
    devR (derivY A.P) v v.2.2.1 |v.2.2.2.1-v.2.2.1| (l1 (centerR A v)) 0

private def StrictTests {n : ℕ} (A : CurveIntegral n) (ρ ε : ℝ) (v : Input n) : Prop :=
  valueR (derivY A.P) v v.2.2.2.2 ≠ 0 ∧ slopeR A v ≠ 0 ∧ denomR A v ≠ 0 ∧
  slR A v < 1 / 16 ∧
  l1 (qR A v) * devR (derivY A.P) v 1 0 (l1 (centerR A v)) (5*ρ) < 1 / 16 ∧
  8 / 7 * l1 (qR A v) * (resR A v + devR A.P v 1 0 (l1 (centerR A v)) 0) < ρ ∧
  devR A.den v 1 0 (l1 (centerR A v)) ρ < kapR A v ∧
  errR A v + devR A.num v 1 0 (l1 (centerR A v)) ρ +
    l1 (gR A v) * devR A.den v 1 0 (l1 (centerR A v)) ρ <
      ε * (kapR A v - devR A.den v 1 0 (l1 (centerR A v)) ρ) ∧
  l1 (v.2.2.2.2 - centerR A v) + ρ < 5*ρ

@[fun_prop] private theorem continuousAt_value {α : Type*} [TopologicalSpace α] {n : ℕ}
    (P : List (Term n)) {x : α → Fin n → ℝ} {t : α → ℝ} {w : α → ℂ} {a : α}
    (hx : ContinuousAt x a) (ht : ContinuousAt t a) (hw : ContinuousAt w a) :
    ContinuousAt (fun u => polyVal P (x u) (t u) (w u)) a :=
by
  have ho : ContinuousAt (fun v : (Fin n → ℝ) × ℝ × ℂ => polyVal P v.1 v.2.1 v.2.2)
      (x a, t a, w a) := (continuous_poly_value P).continuousAt
  have hi : ContinuousAt (fun u => (x u, t u, w u)) a := hx.prodMk (ht.prodMk hw)
  exact ho.comp (f := fun u => (x u, t u, w u)) hi

@[fun_prop] private theorem continuousAt_majorant {α : Type*} [TopologicalSpace α] {n : ℕ}
    (P : List (Term n)) {x : α → Fin n → ℝ} {t w : α → ℝ} {a : α}
    (hx : ContinuousAt x a) (ht : ContinuousAt t a) (hw : ContinuousAt w a) :
    ContinuousAt (fun u => absVal P (x u) (t u) (w u)) a :=
by
  have ho : ContinuousAt (fun v : (Fin n → ℝ) × ℝ × ℝ => absVal P v.1 v.2.1 v.2.2)
      (x a, t a, w a) := (continuous_majorant P).continuousAt
  have hi : ContinuousAt (fun u => (x u, t u, w u)) a := hx.prodMk (ht.prodMk hw)
  exact ho.comp (f := fun u => (x u, t u, w u)) hi

@[fun_prop] private theorem midR_cont {n : ℕ} : Continuous (midR (n := n)) := by unfold midR; fun_prop
@[fun_prop] private theorem widthR_cont {n : ℕ} : Continuous (widthR (n := n)) := by unfold widthR; fun_prop
attribute [fun_prop] l1_cont lm_cont

private theorem valueR_cont {n : ℕ} (P : List (Term n)) {w : Input n → ℂ} {v : Input n}
    (hw : ContinuousAt w v) : ContinuousAt (fun u => valueR P u (w u)) v := by
  unfold valueR
  fun_prop

private theorem devR_cont {n : ℕ} (P : List (Term n)) {T dT W dW : Input n → ℝ} {v : Input n}
    (hT : ContinuousAt T v) (hdT : ContinuousAt dT v) (hW : ContinuousAt W v) (hdW : ContinuousAt dW v) :
    ContinuousAt (fun u => devR P u (T u) (dT u) (W u) (dW u)) v := by
  unfold devR
  fun_prop

private theorem centerR_cont {n : ℕ} {A : CurveIntegral n} {v : Input n}
    (h : valueR (derivY A.P) v v.2.2.2.2 ≠ 0) : ContinuousAt (centerR A) v := by
  unfold centerR
  exact (by fun_prop : ContinuousAt (fun u : Input n => u.2.2.2.2) v).sub
    ((valueR_cont A.P (by fun_prop)).div (valueR_cont (derivY A.P) (by fun_prop)) h)

set_option maxHeartbeats 600000 in
private theorem strictTests_eventually {n : ℕ} {A : CurveIntegral n} {ρ ε : ℝ} {v : Input n}
    (hv : StrictTests A ρ ε v) : ∀ᶠ u in 𝓝 v, StrictTests A ρ ε u := by
  rcases hv with ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
  have hc := centerR_cont h₀
  have hs : ContinuousAt (slopeR A) v := valueR_cont (derivY A.P) hc
  have hd : ContinuousAt (denomR A) v := valueR_cont A.den hc
  have hq : ContinuousAt (qR A) v := hs.inv₀ h₁
  have hg : ContinuousAt (gR A) v := (valueR_cont A.num hc).div hd h₂
  have hres : ContinuousAt (resR A) v := by
    unfold resR
    exact (l1_cont.continuousAt.comp (valueR_cont A.P hc)).add
      (devR_cont A.P (by fun_prop) (by fun_prop) (l1_cont.continuousAt.comp hc) continuousAt_const)
  have herr : ContinuousAt (errR A) v := by
    unfold errR
    exact ((l1_cont.continuousAt.comp ((valueR_cont A.num hc).sub (hg.mul hd))).add
      (devR_cont A.num (by fun_prop) (by fun_prop) (l1_cont.continuousAt.comp hc) continuousAt_const)).add
      ((l1_cont.continuousAt.comp hg).mul (devR_cont A.den (by fun_prop) (by fun_prop)
        (l1_cont.continuousAt.comp hc) continuousAt_const))
  have hkap : ContinuousAt (kapR A) v :=
    (lm_cont.continuousAt.comp hd).sub (devR_cont A.den (by fun_prop) (by fun_prop)
      (l1_cont.continuousAt.comp hc) continuousAt_const)
  have hsl : ContinuousAt (slR A) v := by
    unfold slR
    exact (l1_cont.continuousAt.comp (continuousAt_const.sub (hq.mul hs))).add
      ((l1_cont.continuousAt.comp hq).mul (devR_cont (derivY A.P) (by fun_prop) (by fun_prop)
        (l1_cont.continuousAt.comp hc) continuousAt_const))
  have hdv (P : List (Term n)) (r : ℝ) :
      ContinuousAt (fun u => devR P u 1 0 (l1 (centerR A u)) r) v :=
    devR_cont P continuousAt_const continuousAt_const (l1_cont.continuousAt.comp hc) continuousAt_const
  have h4c : ContinuousAt (fun u => l1 (qR A u) * devR (derivY A.P) u 1 0 (l1 (centerR A u)) (5*ρ)) v :=
    (l1_cont.continuousAt.comp hq).mul (hdv (derivY A.P) (5*ρ))
  have h5c : ContinuousAt (fun u => 8/7 * l1 (qR A u) * (resR A u + devR A.P u 1 0 (l1 (centerR A u)) 0)) v :=
    (continuousAt_const.mul (l1_cont.continuousAt.comp hq)).mul (hres.add (hdv A.P 0))
  have h7lc : ContinuousAt (fun u => errR A u + devR A.num u 1 0 (l1 (centerR A u)) ρ +
      l1 (gR A u) * devR A.den u 1 0 (l1 (centerR A u)) ρ) v :=
    (herr.add (hdv A.num ρ)).add ((l1_cont.continuousAt.comp hg).mul (hdv A.den ρ))
  have h7rc : ContinuousAt (fun u => ε * (kapR A u - devR A.den u 1 0 (l1 (centerR A u)) ρ)) v :=
    continuousAt_const.mul (hkap.sub (hdv A.den ρ))
  have h8c : ContinuousAt (fun u : Input n => l1 (u.2.2.2.2 - centerR A u) + ρ) v :=
    (l1_cont.continuousAt.comp ((by fun_prop : ContinuousAt (fun u : Input n => u.2.2.2.2) v).sub hc)).add continuousAt_const
  filter_upwards [(valueR_cont (derivY A.P) (w := fun u : Input n => u.2.2.2.2) (by fun_prop)).eventually_ne h₀,
    hs.eventually_ne h₁, hd.eventually_ne h₂, hsl.eventually_lt continuousAt_const h₃,
    h4c.eventually_lt continuousAt_const h₄, h5c.eventually_lt continuousAt_const h₅,
    (hdv A.den ρ).eventually_lt hkap h₆, h7lc.eventually_lt h7rc h₇,
    h8c.eventually_lt continuousAt_const h₈] with u hu₀ hu₁ hu₂ hu₃ hu₄ hu₅ hu₆ hu₇ hu₈
  exact ⟨hu₀, hu₁, hu₂, hu₃, hu₄, hu₅, hu₆, hu₇, hu₈⟩

private def coreVal {n : ℕ} (P : List (Term n)) (x : Fin n → ℝ) (v : ℝ × ℂ × ℝ) := polyVal P x v.1 v.2.1
private def coreDev {n : ℕ} (P : List (Term n)) (x : Fin n → ℝ) (c : ℂ) (r : ℝ) :=
  absVal P (fun j => |x j|) 1 (l1 c + r) - absVal P (fun j => |x j|) 1 (l1 c)
private def CoreTests {n : ℕ} (A : CurveIntegral n) (x : Fin n → ℝ) (Q ε : ℝ) (v : ℝ × ℂ × ℝ) : Prop :=
  coreVal (derivY A.P) x v ≠ 0 ∧ coreVal A.den x v ≠ 0 ∧
  l1 ((coreVal (derivY A.P) x v)⁻¹) < Q ∧
  l1 ((coreVal (derivY A.P) x v)⁻¹) * coreDev (derivY A.P) x v.2.1 (5*v.2.2) < 1/16 ∧
  coreDev A.den x v.2.1 v.2.2 < lm (coreVal A.den x v) ∧
  coreDev A.num x v.2.1 v.2.2 + l1 (coreVal A.num x v / coreVal A.den x v) * coreDev A.den x v.2.1 v.2.2 <
    ε * (lm (coreVal A.den x v) - coreDev A.den x v.2.1 v.2.2)

private theorem coreVal_cont {n : ℕ} (P : List (Term n)) (x : Fin n → ℝ) (v : ℝ × ℂ × ℝ) :
    ContinuousAt (coreVal P x) v := by unfold coreVal; fun_prop
private theorem coreDev_cont {n : ℕ} (P : List (Term n)) (x : Fin n → ℝ) (d : ℝ)
    (v : ℝ × ℂ × ℝ) : ContinuousAt (fun u : ℝ × ℂ × ℝ => coreDev P x u.2.1 (d*u.2.2)) v := by
  unfold coreDev
  fun_prop

private theorem coreTests_eventually {n : ℕ} {A : CurveIntegral n} {x : Fin n → ℝ} {Q ε : ℝ}
    {v : ℝ × ℂ × ℝ} (h : CoreTests A x Q ε v) : ∀ᶠ u in 𝓝 v, CoreTests A x Q ε u := by
  rcases h with ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
  have hS := coreVal_cont (derivY A.P) x v
  have hD := coreVal_cont A.den x v
  have hq := l1_cont.continuousAt.comp (hS.inv₀ h₀)
  have hg := l1_cont.continuousAt.comp ((coreVal_cont A.num x v).div hD h₁)
  have hY := coreDev_cont (derivY A.P) x 5 v
  have hN : ContinuousAt (fun u : ℝ × ℂ × ℝ => coreDev A.num x u.2.1 u.2.2) v := by
    simpa only [one_mul] using coreDev_cont A.num x 1 v
  have hDen : ContinuousAt (fun u : ℝ × ℂ × ℝ => coreDev A.den x u.2.1 u.2.2) v := by
    simpa only [one_mul] using coreDev_cont A.den x 1 v
  have hLm := lm_cont.continuousAt.comp hD
  filter_upwards [hS.eventually_ne h₀, hD.eventually_ne h₁,
    hq.eventually_lt continuousAt_const h₂, (hq.mul hY).eventually_lt continuousAt_const h₃,
    hDen.eventually_lt hLm h₄,
    (hN.add (hg.mul hDen)).eventually_lt (continuousAt_const.mul (hLm.sub hDen)) h₅]
    with u hu₀ hu₁ hu₂ hu₃ hu₄ hu₅
  exact ⟨hu₀,hu₁,hu₂,hu₃,hu₄,hu₅⟩

private theorem core_uniform {n : ℕ} {A : CurveIntegral n} {x : Fin n → ℝ} {y : ℝ → ℂ}
    (hy : A.IsBranch x y) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ Q > (0 : ℝ), ∃ d > (0 : ℝ), ∀ t ∈ Icc η (1-η), ∀ c : ℂ, ∀ r : ℝ,
      ‖c-y t‖ ≤ d → |r| ≤ d → CoreTests A x Q ε (t,c,r) := by
  let K := Icc η (1-η)
  have hsub : K ⊆ Ioo (0 : ℝ) 1 := by intro t ht; constructor <;> linarith [ht.1,ht.2]
  have hyc := hy.1.mono hsub
  have hin : ContinuousOn (fun t : ℝ => (x,t,y t)) K :=
    continuousOn_const.prodMk (continuousOn_id.prodMk hyc)
  have hscont : ContinuousOn (fun t => polyVal (derivY A.P) x t (y t)) K :=
    (continuous_poly_value (derivY A.P)).comp_continuousOn (f := fun t => (x,t,y t)) hin
  have hsne : ∀ t ∈ K, polyVal (derivY A.P) x t (y t) ≠ 0 := by
    intro t ht hn
    exact (hy.2.1 t (hsub ht)).2.1 ((hasDerivAt_polyVal A.P x t (y t)).deriv.trans hn)
  have hqcont : ContinuousOn (fun t => l1 ((polyVal (derivY A.P) x t (y t))⁻¹)) K :=
    l1_cont.comp_continuousOn (f := fun t => (polyVal (derivY A.P) x t (y t))⁻¹) (hscont.inv₀ hsne)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hqcont
  let Q := max B 0 + 1
  have hQ : 0 < Q := by dsimp [Q]; linarith [le_max_right B 0]
  have hmap : ContinuousOn (fun t : ℝ => (t,y t,(0 : ℝ))) K :=
    continuousOn_id.prodMk (hyc.prodMk continuousOn_const)
  have hK : IsCompact ((fun t : ℝ => (t,y t,(0 : ℝ))) '' K) :=
    isCompact_Icc.image_of_continuousOn hmap
  obtain ⟨d,hd,hgood⟩ := compact_tests hK (P := CoreTests A x Q ε) (by
    rintro v ⟨t,ht,rfl⟩
    apply coreTests_eventually
    have hD := (hy.2.1 t (hsub ht)).2.2
    have hpos := lm_pos hD
    have hbound : l1 ((polyVal (derivY A.P) x t (y t))⁻¹) < Q := by
      have hb := hB t ht
      have hh := le_abs_self (l1 ((polyVal (derivY A.P) x t (y t))⁻¹))
      rw [Real.norm_eq_abs] at hb
      dsimp [Q]
      linarith [le_max_left B 0]
    simpa only [CoreTests, coreVal, coreDev, mul_zero, add_zero, sub_self, zero_add, sub_zero] using
      (show polyVal (derivY A.P) x t (y t) ≠ 0 ∧ polyVal A.den x t (y t) ≠ 0 ∧
        l1 ((polyVal (derivY A.P) x t (y t))⁻¹) < Q ∧ (0 : ℝ) < 1/16 ∧
        (0 : ℝ) < lm (polyVal A.den x t (y t)) ∧ 0 < ε * lm (polyVal A.den x t (y t)) from
        ⟨hsne t ht,hD,hbound,by norm_num,hpos,mul_pos hε hpos⟩))
  refine ⟨Q,hQ,d,hd,?_⟩
  intro t ht c r hc hr
  apply hgood (t,y t,0) (mem_image_of_mem _ ht) (t,c,r)
  rw [Prod.dist_eq, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
  exact max_le hd.le (max_le (by simpa only [dist_eq_norm] using hc) hr)

private def ideal {n : ℕ} (x : Fin n → ℝ) (t : ℝ) (w : ℂ) : Input n := (x,x,t,t,w)
@[simp] private theorem midR_ideal {n : ℕ} (x : Fin n → ℝ) (t : ℝ) (w : ℂ) : midR (ideal x t w) = x := by
  funext j
  simp [midR,ideal]
@[simp] private theorem widthR_ideal {n : ℕ} (x : Fin n → ℝ) (t : ℝ) (w : ℂ) : widthR (ideal x t w) = 0 := by
  funext j
  simp [widthR,ideal]
@[simp] private theorem valueR_ideal {n : ℕ} (P : List (Term n)) (x : Fin n → ℝ) (t : ℝ) (w z : ℂ) :
    valueR P (ideal x t w) z = polyVal P x t z := by
  change polyVal P (midR (ideal x t w)) t z = _
  rw [midR_ideal]
@[simp] private theorem devR_ideal {n : ℕ} (P : List (Term n)) (x : Fin n → ℝ) (t : ℝ) (w : ℂ) (T dT W dW : ℝ) :
    devR P (ideal x t w) T dT W dW =
      absVal P (fun j => |x j|) (T+dT) (W+dW) - absVal P (fun j => |x j|) T W := by
  simp [devR]

private theorem l1_nonneg (z : ℂ) : 0 ≤ l1 z := add_nonneg (abs_nonneg _) (abs_nonneg _)

private theorem strict_ideal {n : ℕ} {A : CurveIntegral n} {x : Fin n → ℝ} {t ρ ε Q : ℝ} {w c : ℂ}
    (hc : centerR A (ideal x t w) = c) (hw : polyVal (derivY A.P) x t w ≠ 0)
    (hcore : CoreTests A x Q ε (t,c,ρ))
    (hr : 8/7 * l1 ((polyVal (derivY A.P) x t c)⁻¹) * l1 (polyVal A.P x t c) < ρ)
    (hl : l1 (w-c) + ρ < 5*ρ) : StrictTests A ρ ε (ideal x t w) := by
  rcases hcore with ⟨hS,hD,_,hY,hκ,hε⟩
  change polyVal (derivY A.P) x t c ≠ 0 at hS
  change polyVal A.den x t c ≠ 0 at hD
  have hs : slopeR A (ideal x t w) = polyVal (derivY A.P) x t c := by
    unfold slopeR
    rw [hc,valueR_ideal]
  have hd : denomR A (ideal x t w) = polyVal A.den x t c := by
    unfold denomR
    rw [hc,valueR_ideal]
  have hq : qR A (ideal x t w) = (polyVal (derivY A.P) x t c)⁻¹ := by rw [qR,hs]
  have hg : gR A (ideal x t w) = polyVal A.num x t c / polyVal A.den x t c := by
    rw [gR,hc,valueR_ideal,hd]
  have hzero (P : List (Term n)) (T W : ℝ) : devR P (ideal x t w) T 0 W 0 = 0 := by simp
  have hdev (P : List (Term n)) (r : ℝ) : devR P (ideal x t w) 1 0 (l1 c) r = coreDev P x c r := by simp [coreDev]
  have hres : resR A (ideal x t w) = l1 (polyVal A.P x t c) := by
    change l1 (valueR A.P (ideal x t w) (centerR A (ideal x t w))) +
      devR A.P (ideal x t w) t |t-t| (l1 (centerR A (ideal x t w))) 0 = _
    rw [hc,valueR_ideal,sub_self,abs_zero,hzero,add_zero]
  have herr : errR A (ideal x t w) = 0 := by
    change l1 (valueR A.num (ideal x t w) (centerR A (ideal x t w)) - gR A (ideal x t w) * denomR A (ideal x t w)) +
      devR A.num (ideal x t w) t |t-t| (l1 (centerR A (ideal x t w))) 0 +
      l1 (gR A (ideal x t w)) * devR A.den (ideal x t w) t |t-t| (l1 (centerR A (ideal x t w))) 0 = 0
    rw [hc,valueR_ideal,hg,hd,div_mul_cancel₀ _ hD,sub_self,sub_self,abs_zero,hzero,hzero]
    simp [l1]
  have hkap : kapR A (ideal x t w) = lm (polyVal A.den x t c) := by
    change lm (denomR A (ideal x t w)) - devR A.den (ideal x t w) t |t-t| (l1 (centerR A (ideal x t w))) 0 = _
    rw [hd,hc,sub_self,abs_zero,hzero,sub_zero]
  have hsl : slR A (ideal x t w) = 0 := by
    change l1 (1-qR A (ideal x t w)*slopeR A (ideal x t w)) +
      l1 (qR A (ideal x t w)) * devR (derivY A.P) (ideal x t w) t |t-t| (l1 (centerR A (ideal x t w))) 0 = 0
    rw [hq,hs,hc,inv_mul_cancel₀ hS,sub_self,sub_self,abs_zero,hzero]
    simp [l1]
  refine ⟨by rw [valueR_ideal]; exact hw, by rwa [hs], by rwa [hd], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsl]; norm_num
  · rw [hq,hc,hdev]
    exact hY
  · rw [hq,hres,hc,hzero,add_zero]
    exact hr
  · rw [hc,hdev,hkap]
    exact hκ
  · rw [herr,hc,hdev,hdev,hg,hkap,zero_add]
    exact hε
  · change l1 (w-centerR A (ideal x t w)) + ρ < 5*ρ
    rwa [hc]

private theorem uniform_derivative_bound {n : ℕ} {A : CurveIntegral n} {x : Fin n → ℝ}
    {y : ℝ → ℂ} (hy : A.IsBranch x y) {η : ℝ} (hη : 0 < η) :
    ∃ M > (0 : ℝ), ∀ t ∈ Icc η (1-η), ∀ z : ℂ, ‖z-y t‖ ≤ 1 →
      ‖polyVal (derivY A.P) x t z‖ ≤ M := by
  have hsub : Icc η (1-η) ⊆ Ioo (0 : ℝ) 1 := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (hy.1.mono hsub)
  let B := absVal (derivY A.P) (fun j => |x j|) 1 (max R 0 + 1)
  refine ⟨|B|+1,by positivity,?_⟩
  intro t ht z hz
  have hnorm : ‖z‖ ≤ max R 0 + 1 := by
    have hh := norm_le_norm_sub_add z (y t)
    linarith [hR t ht,le_max_left R 0]
  have htime : |t| ≤ (1 : ℝ) := by
    rw [abs_of_pos (hsub ht).1]
    exact (hsub ht).2.le
  exact (norm_polyVal_le (derivY A.P) (fun _ => le_rfl) htime hnorm).trans
    ((le_abs_self B).trans (by linarith))

private theorem residual_bound {n : ℕ} {P : List (Term n)} {x : Fin n → ℝ} {t M : ℝ} {z c : ℂ}
    (hz : polyVal P x t z = 0) (hc : ‖c-z‖ ≤ 1)
    (hM : ∀ u : ℂ, ‖u-z‖ ≤ 1 → ‖polyVal (derivY P) x t u‖ ≤ M) :
    ‖polyVal P x t c‖ ≤ M * ‖c-z‖ := by
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hasDerivAt_polyVal P x t u).hasDerivWithinAt)
    (fun u hu => hM u (by simpa only [mem_closedBall,dist_eq_norm] using hu))
    (convex_closedBall z 1)
    (show z ∈ closedBall z 1 by simp)
    (show c ∈ closedBall z 1 by simpa only [mem_closedBall,dist_eq_norm] using hc)
  simpa only [hz,sub_zero] using he

private theorem ideal_uniform {n : ℕ} {A : CurveIntegral n} {x : Fin n → ℝ} {y : ℝ → ℂ}
    (hy : A.IsBranch x y) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ ρ₀ > (0 : ℝ), ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∀ t ∈ Icc η (1-η),
      ∀ w : ℂ, ‖w-y t‖ ≤ ρ → StrictTests A ρ ε (ideal x t w) := by
  obtain ⟨Q,hQ,d,hd,hcore⟩ := core_uniform hy hη hε
  obtain ⟨M,hM,hderiv⟩ := uniform_derivative_bound hy hη
  let k := min (1/4 : ℝ) (1/(100*Q*M))
  have hk : 0 < k := lt_min (by norm_num) (by positivity)
  have hkq : k ≤ 1/4 := min_le_left _ _
  have hkm : k * (100*Q*M) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 100*Q*M)).mp (min_le_right _ _)
  have hk1 : k ≤ 1 := by linarith
  obtain ⟨r,hr,hnewton⟩ := uniform_newton hy hη hk
  refine ⟨min r (min d 1),lt_min hr (lt_min hd zero_lt_one),?_⟩
  intro ρ hρ hρ₀ t ht w hw
  have hρr := hρ₀.trans (min_le_left r (min d 1))
  have hρd := hρ₀.trans ((min_le_right r (min d 1)).trans (min_le_left d 1))
  have hρ1 := hρ₀.trans ((min_le_right r (min d 1)).trans (min_le_right d 1))
  obtain ⟨hwne,hcn⟩ := hnewton t ht ρ hρ.le hρr w hw
  let c := w - polyVal A.P x t w / polyVal (derivY A.P) x t w
  have hc : centerR A (ideal x t w) = c := by
    change w - valueR A.P (ideal x t w) w / valueR (derivY A.P) (ideal x t w) w = c
    rw [valueR_ideal,valueR_ideal]
  change ‖c-y t‖ ≤ k*ρ at hcn
  have hcρ : ‖c-y t‖ ≤ ρ := hcn.trans (by nlinarith)
  have hct := hcore t ht c ρ (hcρ.trans hρd) (by simpa [abs_of_pos hρ] using hρd)
  have hq : l1 ((polyVal (derivY A.P) x t c)⁻¹) ≤ Q := hct.2.2.1.le
  have ht' : t ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]
  have hres := residual_bound (hy.2.1 t ht').1 (hcρ.trans hρ1) (hderiv t ht)
  have hres' : l1 (polyVal A.P x t c) ≤ 2*M*k*ρ := by
    have hmul := mul_le_mul_of_nonneg_left hcn hM.le
    have hl := l1_le (polyVal A.P x t c)
    nlinarith
  have hcoeff : (8/7 : ℝ)*Q*2*M*k < 1 := by nlinarith
  have hresTest : 8/7 * l1 ((polyVal (derivY A.P) x t c)⁻¹) * l1 (polyVal A.P x t c) < ρ := by
    calc
      _ ≤ 8/7 * Q * (2*M*k*ρ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num)) hres'
          (l1_nonneg _) (by positivity)
      _ < ρ := by nlinarith [mul_lt_mul_of_pos_right hcoeff hρ]
  have hlink : l1 (w-c) + ρ < 5*ρ := by
    have htri := norm_sub_le_norm_sub_add_norm_sub w (y t) c
    rw [norm_sub_rev (y t) c] at htri
    have hl := l1_le (w-c)
    nlinarith
  exact strict_ideal hc hwne hct hresTest hlink

private theorem real_uniform {n : ℕ} {A : CurveIntegral n} {x : Fin n → ℝ} {y : ℝ → ℂ}
    (hy : A.IsBranch x y) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ ρ₀ > (0 : ℝ), ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∃ h > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ lo hi : Fin n → ℝ, (∀ j, lo j ≤ x j ∧ x j ≤ hi j ∧ hi j - lo j < δ) →
        ∀ a b : ℝ, ∀ w : ℂ, a ∈ Icc η (1-η) → b ∈ Icc η (1-η) → |b-a| ≤ h → ‖w-y a‖ ≤ ρ →
          StrictTests A ρ ε (lo,hi,a,b,w) := by
  obtain ⟨ρ₀,hρ₀,hideal⟩ := ideal_uniform hy hη hε
  refine ⟨ρ₀,hρ₀,?_⟩
  intro ρ hρ hρle
  let K := Icc η (1-η)
  have hsub : K ⊆ Ioo (0 : ℝ) 1 := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  have hyc := hy.1.mono hsub
  let S := K ×ˢ closedBall (0 : ℂ) ρ
  have hyt : ContinuousOn (fun p : ℝ × ℂ => y p.1) S :=
    hyc.comp continuous_fst.continuousOn (fun p hp => hp.1)
  have hmap : ContinuousOn (fun p : ℝ × ℂ => ideal x p.1 (y p.1+p.2)) S := by
    unfold ideal
    exact continuousOn_const.prodMk (continuousOn_const.prodMk
      (continuous_fst.continuousOn.prodMk (continuous_fst.continuousOn.prodMk
        (hyt.add continuous_snd.continuousOn))))
  have hS : IsCompact ((fun p : ℝ × ℂ => ideal x p.1 (y p.1+p.2)) '' S) :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) ρ)).image_of_continuousOn hmap
  obtain ⟨r,hr,hgood⟩ := compact_tests hS (P := StrictTests A ρ ε) (by
    rintro v ⟨⟨t,u⟩,⟨ht,hu⟩,rfl⟩
    apply strictTests_eventually
    apply hideal ρ hρ hρle t ht
    simpa only [add_sub_cancel_left, mem_closedBall, dist_zero_right] using hu)
  refine ⟨r,hr,r,hr,?_⟩
  intro lo hi hbox a b w ha hb hstep hw
  have himage : ideal x a w ∈ (fun p : ℝ × ℂ => ideal x p.1 (y p.1+p.2)) '' S := by
    refine ⟨(a,w-y a),⟨ha,?_⟩,?_⟩
    · simpa only [mem_closedBall,dist_zero_right] using hw
    · change ideal x a (y a + (w-y a)) = ideal x a w
      rw [show y a + (w-y a) = w by abel]
  have hlo : dist lo x ≤ r := (dist_pi_le_iff hr.le).2 (fun j => by
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (hbox j).1)]
    linarith [(hbox j).2.1,(hbox j).2.2])
  have hhi : dist hi x ≤ r := (dist_pi_le_iff hr.le).2 (fun j => by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hbox j).2.1)]
    linarith [(hbox j).1,(hbox j).2.2])
  apply hgood (ideal x a w) himage (lo,hi,a,b,w)
  change max (dist lo x) (max (dist hi x) (max (dist a a) (max (dist b a) (dist w w)))) ≤ r
  simp only [dist_self,Real.dist_eq]
  exact max_le hlo (max_le hhi (max_le hr.le (max_le hstep hr.le)))

private def inputQ {n : ℕ} (lo hi : Fin n → ℚ) (a b : ℚ) (w : Gaussian) : Input n :=
  (fun j => (lo j : ℝ), fun j => (hi j : ℝ), (a : ℝ), (b : ℝ), toC w)
private theorem cast_abs1 (w : Gaussian) : (abs1 w : ℝ) = l1 (toC w) := by simp [abs1,l1,toC]
private theorem cast_absM (w : Gaussian) : (absM w : ℝ) = lm (toC w) := by simp [absM,lm,toC]
private theorem cast_devR {n : ℕ} (P : List (Term n)) (lo hi : Fin n → ℚ) (a b : ℚ) (w : Gaussian)
    (T dT W dW : ℚ) : (dev P lo hi T dT W dW : ℝ) = devR P (inputQ lo hi a b w) T dT W dW := by
  simp only [dev, Rat.cast_sub, majorant_cast, devR, midR, widthR, inputQ,
    StartAux.midpoint, halfwidth, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, Rat.cast_abs]

private theorem sq_ne {z : Gaussian} (hz : toC z ≠ 0) : StartAux.sq z ≠ 0 := by
  intro h
  have hn := sq_toC z
  rw [h,Rat.cast_zero] at hn
  have hh : ‖toC z‖ = 0 := by nlinarith [norm_nonneg (toC z)]
  exact hz (norm_eq_zero.mp hh)

set_option maxHeartbeats 800000 in
private theorem rational_success {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ} {p : Params}
    {a b : ℚ} {w : Gaussian} (hbox : ∀ j, lo j ≤ hi j) (hρ : 0 < p.ρ)
    (hv : StrictTests A p.ρ p.ε (inputQ lo hi a b w)) : (StepAux.run A lo hi p a b w).isSome := by
  let v := inputQ lo hi a b w
  let xd := StartAux.midpoint lo hi
  let dw := eval (derivY A.P) xd a w
  let c := sub w (mul (eval A.P xd a w) (inv dw))
  let S := eval (derivY A.P) xd a c
  let N := eval A.num xd a c
  let D := eval A.den xd a c
  let q := inv S
  let g := mul N (inv D)
  let d := StepAux.candidate A lo hi a b c q g
  have hmid : (fun j => (xd j : ℝ)) = midR v := by
    funext j
    simp [xd,StartAux.midpoint,midR,v,inputQ]
  have heval (P : List (Term n)) (z : Gaussian) : toC (eval P xd a z) = valueR P v (toC z) := by
    rw [eval_toC,hmid]
    rfl
  have hdw : toC dw = valueR (derivY A.P) v v.2.2.2.2 := heval (derivY A.P) w
  have hc : toC c = centerR A v := by
    simp only [c,toC_sub,toC_mul,toC_inv,heval,hdw,centerR,div_eq_mul_inv]
    rfl
  have hS : toC S = slopeR A v := by rw [heval,hc]; rfl
  have hD : toC D = denomR A v := by rw [heval,hc]; rfl
  have hq : toC q = qR A v := by rw [toC_inv,hS]; rfl
  have hg : toC g = gR A v := by rw [toC_mul,toC_inv,heval,hc,hD]; rfl
  have heval' (P : List (Term n)) (z : Gaussian) :
      toC (eval P (StartAux.midpoint lo hi) a z) = valueR P v (toC z) := heval P z
  have hdev (P : List (Term n)) (T dT W dW : ℚ) :
      (dev P lo hi T dT W dW : ℝ) = devR P v T dT W dW := cast_devR P lo hi a b w T dT W dW
  change StrictTests A (p.ρ : ℝ) (p.ε : ℝ) v at hv
  rcases hv with ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
  have hdwsq : StartAux.sq dw ≠ 0 := sq_ne (by rwa [hdw])
  have hSsq : StartAux.sq S ≠ 0 := sq_ne (by rwa [hS])
  have hDsq : StartAux.sq D ≠ 0 := sq_ne (by rwa [hD])
  have hdata : StepAux.data A lo hi a b w = some d := by
    change (if StartAux.sq dw = 0 then none else
      if StartAux.sq S = 0 ∨ StartAux.sq D = 0 then none else some d) = some d
    rw [if_neg hdwsq,if_neg (not_or_intro hSsq hDsq)]
  have hone : toC (1,0) = 1 := by apply Complex.ext <;> simp [toC]
  have hwdata : (d.W : ℝ) = l1 (centerR A v) := by
    change (abs1 c : ℝ) = _
    rw [cast_abs1,hc]
  have hwgdata : (d.WG : ℝ) = l1 (gR A v) := by
    change (abs1 g : ℝ) = _
    rw [cast_abs1,hg]
  have hqdata : (abs1 d.q : ℝ) = l1 (qR A v) := by
    change (abs1 q : ℝ) = _
    rw [cast_abs1,hq]
  have hrdata : (d.εR : ℝ) = resR A v := by
    simp only [d,StepAux.candidate,Rat.cast_add,cast_abs1,heval',hc,hdev,Rat.cast_abs,Rat.cast_sub,Rat.cast_zero]
    rfl
  have hedata : (d.εE : ℝ) = errR A v := by
    simp only [d,StepAux.candidate,Rat.cast_add,Rat.cast_mul,cast_abs1,toC_sub,toC_mul,
      heval',hc,hg,hD,hdev,Rat.cast_abs,Rat.cast_sub,Rat.cast_zero]
    rfl
  have hkdata : (d.κ : ℝ) = kapR A v := by
    simp only [d,StepAux.candidate,Rat.cast_sub,cast_absM,heval',hc,hD,hdev,cast_abs1,Rat.cast_abs,Rat.cast_zero]
    rfl
  have hsdata : (d.slope : ℝ) = slR A v := by
    simp only [d,StepAux.candidate,Rat.cast_add,Rat.cast_mul,cast_abs1,toC_sub,toC_mul,hone,
      heval',hc,hq,hS,hdev,Rat.cast_abs,Rat.cast_sub,Rat.cast_zero]
    rfl
  have hlbody : (abs1 (sub w d.c) : ℝ) = l1 (v.2.2.2.2-centerR A v) := by
    change (abs1 (sub w c) : ℝ) = _
    rw [cast_abs1,toC_sub,hc]
    rfl
  have hcastDev (P : List (Term n)) (r : ℚ) :
      (dev P lo hi 1 0 d.W r : ℝ) = devR P v 1 0 (l1 (centerR A v)) r := by
    rw [hdev,hwdata,Rat.cast_one,Rat.cast_zero]
  apply StepAux.run_isSome_of_data hdata
  refine ⟨hbox,hρ.le,by linarith,?_,?_,?_,?_,?_,?_⟩
  · apply (Rat.cast_le (K := ℝ)).mp
    simpa only [hsdata,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h₃.le
  · apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_div,Rat.cast_one,hqdata,hcastDev] using h₄.le
  · apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_add,hqdata,hrdata,hcastDev,Rat.cast_zero] using h₅.le
  · apply (Rat.cast_lt (K := ℝ)).mp
    simpa only [hcastDev,hkdata] using h₆
  · apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_sub,hedata,hcastDev,hwgdata,hkdata] using h₇.le
  · apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,hlbody] using h₈.le

/-- Accuracy of the exact constant fallback program, with the fixed shared hypotheses. -/
theorem step_accurate_aux {n : ℕ} {A : CurveIntegral n} {x : Fin n → ℝ} {y : ℝ → ℂ}
    (hy : A.IsBranch x y) {η : ℝ} (hη : 0 < η) {ε : ℚ} (hε : 0 < ε) :
    ∃ ρ₀ > (0 : ℝ), ∀ ρ : ℚ, 0 < ρ → (ρ : ℝ) ≤ ρ₀ → ∃ h > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ p : Params, p.ρ = ρ → p.ε = ε → ∀ lo hi : Fin n → ℚ,
        (∀ j, (lo j : ℝ) ≤ x j ∧ x j ≤ hi j ∧ (hi j : ℝ)-lo j < δ) →
          ∀ (a b : ℚ) (w : Gaussian), η ≤ a → (a : ℝ) ≤ 1-η → η ≤ b → (b : ℝ) ≤ 1-η →
            |(b : ℝ)-a| ≤ h → ‖toC w-y a‖ ≤ ρ → (StepAux.run A lo hi p a b w).isSome := by
  obtain ⟨ρ₀,hρ₀,hreal⟩ := real_uniform hy hη (Rat.cast_pos.mpr hε)
  refine ⟨ρ₀,hρ₀,?_⟩
  intro ρ hρ hρle
  obtain ⟨h,hh,δ,hδ,hgood⟩ := hreal (ρ : ℝ) (Rat.cast_pos.mpr hρ) hρle
  refine ⟨h,hh,δ,hδ,?_⟩
  intro p hpρ hpε lo hi hbox a b w ha ha' hb hb' hab hw
  apply rational_success (fun j => Rat.cast_le.mp ((hbox j).1.trans (hbox j).2.1)) (by rwa [hpρ])
  have ht := hgood (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ)) hbox a b (toC w)
    ⟨ha,ha'⟩ ⟨hb,hb'⟩ hab hw
  simpa only [hpρ,hpε,inputQ] using ht

/-! The public theorem `Search.step_accurate_aux` has exactly `Search.step_accurate`'s
hypotheses and quantifiers, with `StepAux.run` in place of its shared wrapper `step`.
The consumer rewrites `Search.step` to `StepAux.run` and applies this theorem.
No shared Step file was edited by this session.

For any branch, positive eta, and positive rational epsilon, choose a positive rho0.
For every positive rational rho at most rho0, choose positive h and delta. These work
for every Params with its rho and epsilon fixed, every parameter box containing x
with coordinate widths below delta, every pair of endpoints in [eta,1-eta] separated
by at most h, and every incoming Gaussian rational within rho of y(a). The actual
executable fallback then returns some Step. There are no additional assumptions.

Proof: a compact graph neighborhood makes one Newton correction contract by any
chosen positive factor k. Continuous strict core tests give a uniform inverse bound
Q and all denominator/integrand margins near the graph. A polynomial derivative
bound M gives a residual bound at the corrected point. Choose
k = min (1/4) (1/(100 Q M)); the residual and incoming-link tests then hold strictly.
For each fixed positive rho, the incoming points form the continuous image of
[eta,1-eta] times a closed disk. Compactness and openness of all strict tests give
one neighborhood radius, used for h and delta. Exact Gaussian-rational cast lemmas
transfer those inequalities to the computed candidate and `Accept`.
`StepAux.run_isSome_of_data` concludes success of the real program.

Sources read: Mathlib Topology/MetricSpace/Thickening.lean,
`IsCompact.exists_cthickening_subset_open`; Topology/Order/Compact.lean and
Analysis/Normed/Group/Bounded.lean for compact continuous bounds;
Analysis/Calculus/MeanValue.lean for the derivative norm estimate.
Program interface: Step/Compute.lean and Step/Success.lean.
Arithmetic bridge: Start/Arithmetic.lean and Start/Analytic.lean (`toC_inv`).
No Tau Ceti module was imported or compiled. -/

#print axioms step_accurate_aux

end CatalanCore.Uniform.Decay.Machine.Search













