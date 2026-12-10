module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames

@[expose] public section

set_option autoImplicit false

open Filter Topology Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves

/-- The physical local row conditions restrict to a smaller set. -/
theorem RowOn.restrict {U V : Set ℂ} {p : Beta.Tuple} {t k : ℂ} {v : ℂ → Fin 4 → ℂ}
    (h : RowOn U p t k v) (hVU : V ⊆ U) : RowOn V p t k v where
  holo := h.holo.mono (fun z hz => ⟨hVU hz.1, hz.2⟩)
  jump x hx := h.jump x (hVU hx)
  zero hv := h.zero (hVU hv)
  one hv := h.one (hVU hv)
  neg_one hv := h.neg_one (hVU hv)

/-- The limiting local row conditions restrict to a smaller set. -/
theorem ModelRowOn.mono {e : Ends} {v : ℤ} {U V : Set ℂ}
    {w : Fin 9 → Fin 4 → ℂ → ℂ} {f : Fin 4 → ℂ → ℂ}
    (h : ModelRowOn e v U w f) (hVU : V ⊆ U) : ModelRowOn e v V w f where
  holo a := (h.holo a).mono (fun z hz => ⟨hVU hz.1, hz.2⟩)
  jump I x hx hxV := h.jump I x hx (hVU hxV)
  ends p hp hpV := h.ends p hp (hVU hpV)
  zero hv := h.zero (hVU hv)
  infty hv := h.infty (Filter.mem_of_superset hv hVU)

/-- An exact local frame restricts to any smaller open set, retaining its start and matrices. -/
def Local.restrict {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses} {U V : Set ℂ}
    (L : Local P C δ D U) (hVo : IsOpen V) (hVU : V ⊆ U) : Local P C δ D V where
  open_set := hVo
  F := L.F
  M := L.M
  start := L.start
  unit j hj t ht k hk o z hz := L.unit j hj t ht k hk o z (hVU hz)
  holomorphic j hj t ht k hk o :=
    (L.holomorphic j hj t ht k hk o).mono (fun z hz => ⟨hVU hz.1, hz.2⟩)
  exact j hj t ht k hk W hWo hWV o v hv :=
    L.exact j hj t ht k hk W hWo (hWV.trans hVU) o v hv
  converse j hj t ht k hk W hWo hWV o h hh :=
    L.converse j hj t ht k hk W hWo (hWV.trans hVU) o h hh
  marked_bound := by
    constructor
    · intro p hp
      obtain ⟨r, hr, hrU, A, hA, hj⟩ := L.marked_bound.1 p (hVU hp)
      obtain ⟨s, hs, hsV⟩ := Metric.isOpen_iff.mp hVo (p.val : ℂ) hp
      refine ⟨min r s, lt_min hr hs, (Metric.ball_subset_ball (min_le_right _ _)).trans hsV,
        A, hA, ?_⟩
      filter_upwards [hj] with j hj
      intro t ht k hk o z hz0 hzr hzim
      exact hj t ht k hk o z hz0 (hzr.trans_le (min_le_left _ _)) hzim
    · intro hv
      obtain ⟨r, hr, hrU, A, hA, hj⟩ := L.marked_bound.2 (Filter.mem_of_superset hv hVU)
      obtain ⟨R, _, hR⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hv
      let M : ℝ := max 1 (max R r⁻¹)
      have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hRM : R ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      have hrM : r⁻¹ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      refine ⟨M⁻¹, inv_pos.mpr hM, ?_, A, hA, ?_⟩
      · intro z hz
        simp only [inv_inv] at hz
        exact hR (hRM.trans hz.le)
      · filter_upwards [hj] with j hj
        intro t ht k hk o z hz hzim
        simp only [inv_inv] at hz
        exact hj t ht k hk o z (lt_of_le_of_lt hrM hz) hzim
  model_unit κ t hκ ht o parity z hz := L.model_unit κ t hκ ht o parity z (hVU hz)
  model_holo κ t hκ ht o parity :=
    (L.model_holo κ t hκ ht o parity).mono (fun z hz => ⟨hVU hz.1, hz.2⟩)
  model_type κ t hκ ht o parity r := (L.model_type κ t hκ ht o parity r).mono hVU
  model_bounded K hK hKV := L.model_bounded K hK (fun z hz => ⟨hVU (hKV hz).1, (hKV hz).2⟩)
  model_continuous K hK hKV :=
    L.model_continuous K hK (fun z hz => ⟨hVU (hKV hz).1, (hKV hz).2⟩)
  normalization hv := L.normalization (Filter.mem_of_superset hv hVU)
  model_normalization hv := L.model_normalization (Filter.mem_of_superset hv hVU)
  limit K hK hKV := L.limit K hK (fun z hz => ⟨hVU (hKV hz).1, (hKV hz).2⟩)
  inverse_limit K hK hKV := L.inverse_limit K hK (fun z hz => ⟨hVU (hKV hz).1, (hKV hz).2⟩)

#print axioms Local.restrict

end CatalanCore.Uniform.Decay.Machine.RH.Solves




