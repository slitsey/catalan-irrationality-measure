module

public import CatalanCore.Uniform.Content.Generic.UR.DensityClosure
public import CatalanCore.Uniform.Content.Generic.UR.DensityCons

@[expose] public section

/-!
# Density, the per-prime error (UR step 9: `|c_p - n Φ(p/n)| ≤ B n/p`)

`ladder_close`: a discrete pooled ladder `S_d(c-1) + (h - N_d(c-1)) c` whose counts are within `ε` of `n` times the
cell counts `N(v; x)` on `[vlo, vhi)` differs from `n Φ(x)` by at most `ε (vhi - vlo)`.  The only inputs are the
counts: the discrete sums are the sums of the discrete counts (`hSd`, true for `rsum`/`rcnt` of lists with rungs
`≥ vlo`, `DensityCons`), the cell model is rung-consistent (`Cons`).  (`UR/DensityReadoff` specialises to
`Readoff.readN`/`readS`/`readLadder`.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Finset

namespace CatalanCore.Uniform.Content.Generic.UR

namespace CellModel

variable {ι : Type} [Fintype ι] (M : CellModel ι)

lemma Lsum_smul (N : ℤ → ℝ) (a : ℝ) (vlo c : ℤ) :
    Lsum (fun w => a * N w) vlo c = a * Lsum N vlo c := by
  unfold Lsum; rw [Finset.mul_sum]

/-- **The discrete ladder is close to `n` times the cell ladder.** -/
theorem ladder_close (hc : M.Cons) {x n ε : ℝ} (hn : 0 < n) (hε : 0 ≤ ε)
    (hW : ∀ i, 0 ≤ (M.wa i : ℝ) + M.wb i * x) (hhi : (M.H : ℝ) ≤ M.N M.vhi x)
    (Nd : ℤ → ℕ) (Sd : ℤ → ℤ) (hNd : Monotone Nd) (hlow : ∀ v, v < M.vlo → Nd v = 0)
    (hSd : ∀ v, (Sd v : ℝ) = v * (Nd v : ℝ) - ∑ w ∈ Ico M.vlo v, (Nd w : ℝ))
    (h : ℕ) (hh : (h : ℝ) = n * M.H) {c : ℤ} (hc1 : Nd (c - 1) < h) (hc2 : h ≤ Nd c)
    (hcap : h ≤ Nd M.vhi)
    (hd : ∀ w, M.vlo ≤ w → w < M.vhi → |(Nd w : ℝ) - n * M.N w x| ≤ ε)
    {c' : ℤ} (hcut : IsCutF (fun v => M.N v x) (M.H : ℝ) c') :
    |((Sd (c - 1) + ((h : ℤ) - (Nd (c - 1) : ℤ)) * c : ℤ) : ℝ) -
        n * ladF (fun v => M.N v x) (fun v => M.S v x) (M.H : ℝ) c'| ≤ ε * ((M.vhi - M.vlo : ℤ) : ℝ) := by
  have hHpos : (0 : ℝ) < M.H := by exact_mod_cast M.H_pos
  have hhpos : (0 : ℝ) < h := by rw [hh]; positivity
  have hh0 : 0 < h := by exact_mod_cast hhpos
  -- the discrete cut is in `[vlo, vhi]`
  have hcl : M.vlo ≤ c := by
    by_contra hlt
    push Not at hlt
    have := hlow c hlt
    omega
  have hch : c ≤ M.vhi := by
    by_contra hlt
    push Not at hlt
    have h1 : Nd M.vhi ≤ Nd (c - 1) := hNd (by omega)
    omega
  obtain ⟨c'', hc''lo, hc''hi, hc''cut⟩ := M.cut_exists_at hW hhi
  have hc'eq : c' = c'' := cutF_unique hcut hc''cut
  subst hc'eq
  -- scaled cell counts
  set N' : ℤ → ℝ := fun v => n * M.N v x with hN'
  set S' : ℤ → ℝ := fun v => n * M.S v x with hS'
  have hN'mono : Monotone N' := fun a b hab => mul_le_mul_of_nonneg_left (M.N_mono_at hW hab) hn.le
  have hN'low : ∀ v, v < M.vlo → N' v = 0 := fun v hv => by simp only [hN']; rw [M.N_low hv]; ring
  have hS'cons : ∀ v, S' v = v * N' v - Lsum N' M.vlo v := fun v => by
    simp only [hS', hN']
    rw [M.S_eq_cons hc x v, Lsum_smul (fun w => M.N w x) n]; ring
  have hcutN' : IsCutF N' (h : ℝ) c' := by
    refine ⟨?_, fun v hv => ?_⟩
    · simp only [hN']; rw [hh]; exact mul_le_mul_of_nonneg_left hcut.1 hn.le
    · simp only [hN']; rw [hh]; exact mul_lt_mul_of_pos_left (hcut.2 v hv) hn
  have hcutD : IsCutF (fun v => (Nd v : ℝ)) (h : ℝ) c :=
    ⟨by show (h : ℝ) ≤ (Nd c : ℝ); exact_mod_cast hc2, fun v hv => by
      show (Nd v : ℝ) < (h : ℝ)
      have : Nd v ≤ Nd (c - 1) := hNd (by omega)
      exact_mod_cast lt_of_le_of_lt this hc1⟩
  have hlip := ladF_lip (N := fun v => (Nd v : ℝ)) (N' := N') (S := fun v => (Sd v : ℝ)) (S' := S')
    (T := (h : ℝ)) (vlo := M.vlo) (vhi := M.vhi) (c := c) (c' := c') (ε := ε) hε
    (fun a b hab => by show (Nd a : ℝ) ≤ (Nd b : ℝ); exact_mod_cast hNd hab) hN'mono (fun v hv => by exact_mod_cast hlow v hv)
    hN'low hSd hS'cons hcutD hcutN' hcl hch hc''lo hc''hi hd
  have e1 : ladF (fun v => (Nd v : ℝ)) (fun v => (Sd v : ℝ)) (h : ℝ) c =
      ((Sd (c - 1) + ((h : ℤ) - (Nd (c - 1) : ℤ)) * c : ℤ) : ℝ) := by
    unfold ladF; push_cast; ring
  have e2 : ladF N' S' (h : ℝ) c' = n * ladF (fun v => M.N v x) (fun v => M.S v x) (M.H : ℝ) c' := by
    unfold ladF; simp only [hN', hS']; rw [hh]; ring
  rw [e1, e2] at hlip
  exact hlip

end CellModel

end CatalanCore.Uniform.Content.Generic.UR
