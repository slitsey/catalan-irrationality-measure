module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Scaling
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Block

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Bornology Set Matrix
open scoped Matrix.Norms.Operator

def sectorAiry : Fin 4 → ℂ → Mat2 :=
  ![AiryProof.upper, AiryProof.lower,
    fun z => AiryProof.upper z * !![1, 0; -1, 1],
    fun z => AiryProof.lower z * !![1, 0; 1, 1]]

def airySector (θ : ℝ) : Fin 4 → Set ℂ :=
  ![{z | 0 ≤ z.arg ∧ z.arg ≤ Real.pi - θ},
    {z | -Real.pi + θ ≤ z.arg ∧ z.arg ≤ 0},
    {z | Real.pi / 3 + θ ≤ z.arg ∧ z.arg ≤ Real.pi},
    {z | -Real.pi < z.arg ∧ z.arg ≤ -(Real.pi / 3 + θ)}]

theorem sector_limit (k : Fin 4) {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    Tendsto (AiryProof.normalize (sectorAiry k))
      (cobounded ℂ ⊓ 𝓟 (airySector θ k)) (𝓝 AiryProof.normalization) := by
  have ha : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 (airySector θ k), z ∈ airySector θ k := by
    apply Filter.Eventually.filter_mono inf_le_right
    exact Filter.eventually_principal.mpr (fun _ hz => hz)
  fin_cases k
  · exact AiryProof.upper_limit inf_le_left hθ ha
  · exact AiryProof.lower_limit inf_le_left hθ ha
  · exact AiryProof.upper_lens_limit inf_le_left hθ ha
  · exact AiryProof.lower_lens_limit inf_le_left hθ ha

theorem airySector_scale (k : Fin 4) {θ a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∈ airySector θ k) : (a : ℂ) * z ∈ airySector θ k := by
  have he : ((a : ℂ) * z).arg = z.arg := Complex.arg_ofReal_mul ha z
  fin_cases k <;> dsimp [airySector] at hz ⊢ <;> simpa only [he] using hz

theorem scaled_sector_limit {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) {f : α → ℂ} (hf : ContinuousOn f K) (hf0 : ∀ z ∈ K, f z ≠ 0)
    (k : Fin 4) {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2))
    (harg : ∀ z ∈ K, f z ∈ airySector θ k) :
    TendstoUniformlyOn
      (fun j z => AiryProof.normalize (sectorAiry k) ((airyScale j : ℂ) * f z))
      (fun _ => AiryProof.normalization) atTop K := by
  exact uniform_scaled_limit (sector_limit k hθ) hK hf hf0 airyScale_tendsto
    (fun z hz _ ha => airySector_scale k ha (harg z hz))

theorem scaled_sector_limit_subset {α : Type*} [TopologicalSpace α] {K L : Set α}
    (hL : IsCompact L) (hKL : K ⊆ L) {f : α → ℂ}
    (hf : ContinuousOn f L) (hf0 : ∀ z ∈ L, f z ≠ 0)
    (k : Fin 4) {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2))
    (harg : ∀ z ∈ K, f z ∈ airySector θ k) :
    TendstoUniformlyOn
      (fun j z => AiryProof.normalize (sectorAiry k) ((airyScale j : ℂ) * f z))
      (fun _ => AiryProof.normalization) atTop K := by
  exact uniform_scaled_limit_subset (sector_limit k hθ) hL hKL hf hf0 airyScale_tendsto
    (fun z hz _ ha => airySector_scale k ha (harg z hz))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
