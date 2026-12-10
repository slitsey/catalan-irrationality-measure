module
public import CatalanCore.Uniform.Root.G239.Curve.RealRootRank
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RealRootRankCore
open Filter Topology Polynomial CatalanMeasure.Parametric
noncomputable def realRootCount {P : Parameters} (d : AlgebraicData P) (x : ℝ) : ℕ :=
  Set.ncard {r : ℝ | d.G r x = 0}

theorem realRootCount_eq_index_count {P : Parameters} (d : AlgebraicData P) (x : ℝ)
    (r : Fin 4 → ℂ) (hi : Function.Injective r)
    (hr : ∀ w : ℂ, d.G w x = 0 ↔ ∃ i, r i = w) :
    realRootCount d x = Set.ncard {i : Fin 4 | (r i).im = 0} := by
  let A : Set (Fin 4) := {i | (r i).im = 0}
  have he : {w : ℝ | d.G w x = 0} = (fun i => (r i).re) '' A := by
    ext w
    constructor
    · intro hw
      obtain ⟨i,he⟩ := (hr w).mp hw
      exact ⟨i,by simp [A,he],by simp [he]⟩
    · rintro ⟨i,hi,rfl⟩
      have hri : r i = ((r i).re : ℂ) := by apply Complex.ext <;> simp [show (r i).im = 0 from hi]
      exact (hr _).mpr ⟨i,hri⟩
  have hinj : Set.InjOn (fun i => (r i).re) A := by
    intro i hiA j hjA he
    apply hi
    apply Complex.ext he
    exact hiA.trans hjA.symm
  simpa only [realRootCount,he,A] using hinj.ncard_image

theorem real_root_count_eventually {P : Parameters} (d : AlgebraicData P) {x : ℝ}
    (hd : (d.GPolynomial x).natDegree = 4) (hsep : (d.GPolynomial x).Separable) :
    ∀ᶠ t : ℝ in 𝓝 x, realRootCount d t = realRootCount d x := by
  classical
  obtain ⟨f,hfc,henum⟩ := local_enumeration d hd hsep
  have hf0 := henum.self_of_nhds
  have hfr (i : Fin 4) : ∀ᶠ z in 𝓝 (x : ℂ), d.G (f i z) z = 0 := by
    filter_upwards [henum] with z hz
    exact (hz.2 _).mpr ⟨i,rfl⟩
  have hfs (i : Fin 4) : d.Gy (f i x) x ≠ 0 := by
    have hh := hsep.eval₂_derivative_ne_zero (RingHom.id ℂ)
      (by simpa only [AlgebraicData.G,Set.mem_setOf_eq,Polynomial.eval₂_id] using mem_of_mem_nhds (hfr i))
    simpa only [AlgebraicData.Gy,Polynomial.eval₂_id] using hh
  have hre (i : Fin 4) : ∀ᶠ t : ℝ in 𝓝 x, (f i t).im = 0 ↔ (f i x).im = 0 :=
    real_root_germ_reality_stable d (hfc i) (hfr i) (hfs i)
  have hb := Complex.continuous_ofReal.tendsto x
  filter_upwards [eventually_all.mpr hre,hb.eventually henum] with t ht htEnum
  rw [realRootCount_eq_index_count d t (fun i => f i t) htEnum.1 htEnum.2,
    realRootCount_eq_index_count d x (fun i => f i x) hf0.1 hf0.2]
  congr 1
  ext i
  exact ht i

theorem real_root_count_constant {P : Parameters} (d : AlgebraicData P) {J : Set ℝ}
    (hJ : Convex ℝ J) (hdegree : ∀ x ∈ J, (d.GPolynomial x).natDegree = 4)
    (hseparable : ∀ x ∈ J, (d.GPolynomial x).Separable)
    {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    realRootCount d x = realRootCount d y := by
  letI : PreconnectedSpace J := Subtype.preconnectedSpace hJ.isPreconnected
  have hl : IsLocallyConstant (fun q : J => realRootCount d q) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro q
    have he : ∀ᶠ t in 𝓝[J] (q : ℝ), realRootCount d t = realRootCount d q :=
      (real_root_count_eventually d (hdegree q q.property)
        (hseparable q q.property)).filter_mono nhdsWithin_le_nhds
    rw [nhdsWithin_eq_map_subtypeVal q.property] at he
    simpa only [Filter.eventually_map] using he
  exact hl.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩
#print axioms real_root_count_constant
end CatalanCore.Uniform.Root.G239.Curve.RealRootRankCore
