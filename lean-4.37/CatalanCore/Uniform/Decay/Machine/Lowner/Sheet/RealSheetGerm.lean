module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RawBranches
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Continuity

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

theorem eventually_eq_of_two_limits {ι : Type*} {l : Filter ι} {f g h : ι → ℂ} {a b : ℂ}
    (hf : Tendsto f l (𝓝 a)) (hh : Tendsto h l (𝓝 b)) (hab : a ≠ b)
    (hc : ∀ᶠ i in l, f i = g i ∨ f i = h i) : ∀ᶠ i in l, f i = g i := by
  have hn : ∀ᶠ i in l, f i-h i ≠ 0 := (hf.sub hh).eventually (isOpen_ne.mem_nhds (sub_ne_zero.mpr hab))
  filter_upwards [hn,hc] with i hi hc
  exact hc.resolve_right (fun he => hi (sub_eq_zero.mpr he))

theorem rawRealSheet_ne_deck {ξ η : ℝ} (hη : 0 < η) (x : ℝ) :
    rawRealSheet ξ η x ≠ deck (rawRealSheet ξ η x) := by
  have hp := (rawRealSheet_positive (ξ := ξ) hη x).1
  have hn : rawRealSheet ξ η x ≠ 0 := by intro he; simpa [he] using hp
  have hsq := Complex.normSq_pos.mpr hn
  intro he
  have hh := congrArg Complex.re he
  simp only [deck,neg_re,inv_re] at hh
  have hd := div_pos hp hsq
  linarith

theorem deck_rawBranch_tendsto_real {ξ η : ℝ} (hη : 0 < η) (x : ℝ) :
    Tendsto (fun z => deck (rawBranch ξ η z)) (𝓝[upper] (x : ℂ))
      (𝓝[upper] (deck (rawRealSheet ξ η x))) := by
  have hp := rawRealSheet_positive (ξ := ξ) hη x
  have he : (((rawRealSheet ξ η x).re : ℝ) : ℂ) = rawRealSheet ξ η x := by apply Complex.ext <;> simp [hp.2]
  have hd := deck_tendsto_real hp.1.ne'
  rw [he] at hd
  exact hd.comp (rawBranch_tendsto_real (ξ := ξ) hη x)

theorem sheet_real_germ (L : AnalyticLeg) {ξ η J x : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ)+(η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im) (hx : x ≠ J) :
    sheet L ξ η J =ᶠ[𝓝[upper] (x : ℂ)]
      (if J < x then rawBranch ξ η else fun z => deck (rawBranch ξ η z)) := by
  have hf := (sheet_tendsto_real L hη ha hJ hup hx).mono_right nhdsWithin_le_nhds
  have hr := (rawBranch_tendsto_real (ξ := ξ) hη x).mono_right nhdsWithin_le_nhds
  have hd := (deck_rawBranch_tendsto_real (ξ := ξ) hη x).mono_right nhdsWithin_le_nhds
  have hc : ∀ᶠ z in 𝓝[upper] (x : ℂ), sheet L ξ η J z = rawBranch ξ η z ∨ sheet L ξ η J z = deck (rawBranch ξ η z) := by
    have hoff := real_not_mem_arc L hJ hup hx
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (L.isCompact_range.isClosed.isOpen_compl.mem_nhds hoff)] with z hz ho
    exact sheet_eq_raw_or_deck L hη ha hJ ho hz
  by_cases hright : J < x
  · rw [if_pos hright]
    rw [sheet_real_right L hη ha hJ hup hright] at hf
    exact eventually_eq_of_two_limits hf hd (rawRealSheet_ne_deck hη x) hc
  · rw [if_neg hright]
    have hl : x < J := lt_of_le_of_ne (le_of_not_gt hright) hx
    rw [sheet_real_left L hη ha hJ hup hl] at hf
    exact eventually_eq_of_two_limits hf hr (rawRealSheet_ne_deck hη x).symm (hc.mono (fun z hz => hz.symm))

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.sheet_real_germ
