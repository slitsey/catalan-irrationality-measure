module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaFirstArgument

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

/-- The actual argument of one positive-period pole, computed from the
rational phase including its fixed translate. -/
def lownerLambdaPolePlace (s : ℚ) (p u j : ℕ) : ℕ :=
  ⌊(p : ℚ) * (lownerLambdaPhase s u + j) - s⌋₊

theorem lownerLambdaPolePlace_spec (s : ℚ) {p u : ℕ} (j : ℕ)
    (hp : |s.num| < (p : ℤ)) (hu : u.Coprime s.den) (hpu : p ≡ u [MOD s.den]) :
    lownerPoleAt p (lownerLambdaPolePlace s p u j) s ∧
      (lownerLambdaPolePlace s p u j : ℚ) + s = (p : ℚ) * (lownerLambdaPhase s u + j) := by
  obtain ⟨i, hpole, hi⟩ := lownerLambda_has_lattice_pole s j hp hu hpu
  have h : (p : ℚ) * (lownerLambdaPhase s u + j) - s = (i : ℚ) := by linarith
  simpa [lownerLambdaPolePlace, h] using (show lownerPoleAt p i s ∧
    (i : ℚ) + s = (p : ℚ) * (lownerLambdaPhase s u + j) from ⟨hpole, hi⟩)

theorem lownerLambdaPolePlace_injective (s : ℚ) {p u : ℕ}
    (hp : |s.num| < (p : ℤ)) (hu : u.Coprime s.den) (hpu : p ≡ u [MOD s.den]) :
    Function.Injective (lownerLambdaPolePlace s p u) := by
  intro j k h
  have hj := (lownerLambdaPolePlace_spec s j hp hu hpu).2
  have hk := (lownerLambdaPolePlace_spec s k hp hu hpu).2
  rw [h, hk] at hj
  have hpos : (0 : ℚ) < p := by exact_mod_cast ((abs_nonneg s.num).trans_lt hp)
  have he : lownerLambdaPhase s u + (k : ℚ) = lownerLambdaPhase s u + j :=
    mul_left_cancel₀ hpos.ne' hj
  have h' : (j : ℚ) = k := (add_left_cancel he).symm
  exact_mod_cast h'

/-- Away from endpoints every actual crossed pole is encoded by exactly
one period of the compact rational pattern. -/
theorem lownerLambda_phase_pole_sum {α : Type*} [AddCommMonoid α]
    (s : ℚ) {p u i j : ℕ} {w : ℝ}
    (hp : |s.num| < (p : ℤ)) (hu : u.Coprime s.den) (hpu : p ≡ u [MOD s.den])
    (hw : w < 1) (hnz : ∀ k < i, (s.den : ℤ) * k + s.num ≠ 0)
    (hcompare : ∀ k : ℕ, (p : ℚ) * (lownerLambdaPhase s u + k) - s < i ↔
      (lownerLambdaPhase s u : ℝ) + k < w + j)
    (F : ℕ → α) :
    (∑ k ∈ (Finset.range i).filter (fun k => lownerPoleAt p k s), F k) =
      ∑ k ∈ (Finset.range (j + 1)).filter (fun k : ℕ => (lownerLambdaPhase s u : ℝ) + k < w + j),
        F (lownerLambdaPolePlace s p u k) := by
  classical
  symm
  refine Finset.sum_bij (fun k _ => lownerLambdaPolePlace s p u k) ?_ ?_ ?_ ?_
  · intro k hk
    have hgeom := (Finset.mem_filter.mp hk).2
    obtain ⟨hpole, hloc⟩ := lownerLambdaPolePlace_spec s k hp hu hpu
    have hval := (hcompare k).mpr hgeom
    have hlt : (lownerLambdaPolePlace s p u k : ℚ) < i := by linarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by exact_mod_cast hlt), hpole⟩
  · intro a _ b _ he
    exact lownerLambdaPolePlace_injective s hp hu hpu he
  · intro t ht
    obtain ⟨ht, ht'⟩ := Finset.mem_filter.mp ht
    have hti := Finset.mem_range.mp ht
    obtain ⟨k, hk⟩ := (lownerLambda_pole_iff_nat_lattice s hp hu hpu (hnz t hti)).mp ht'
    have hphase := lownerLambda_pole_position s hk
    have hloc := (lownerLambdaPolePlace_spec s k hp hu hpu).2
    have htR : (t : ℚ) < i := by exact_mod_cast hti
    have hcomp : (lownerLambdaPhase s u : ℝ) + k < w + j := (hcompare k).mp (by
      change (p : ℚ) * (lownerLambdaPoleIndex s u / (s.den : ℚ) + k) - s < i
      linarith)
    have hpos : (0 : ℝ) < lownerLambdaPhase s u := by
      exact_mod_cast (lownerLambdaPhase_bounds s u).1
    have hk' : k < j + 1 := by
      by_contra! h
      have h' : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
      linarith
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk', hcomp⟩, ?_⟩
    have h : (lownerLambdaPolePlace s p u k : ℚ) = t := by
      unfold lownerLambdaPhase at hloc
      linarith
    exact_mod_cast h
  · intro k _
    rfl

end CatalanCore.Uniform.Content.Generic.UR
