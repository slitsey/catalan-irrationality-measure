module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start.Arithmetic

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Search.StartAux

/-- Grid nodes include both ends. Every point of the square is within `4R/M` of a node. -/
def node (y₀ : Gaussian) (M : ℕ) (R : ℚ) (i j : ℕ) : Gaussian :=
  add y₀ (-R + 2 * R * i / M, -R + 2 * R * j / M)

def cellTest {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (M : ℕ)
    (ρ R : ℚ) (c : Gaussian) (i j : ℕ) : Bool :=
  let κ := node A.y₀ M R i j
  let σ := 4 * R / M
  decide (sq (sub κ A.y₀) > (R + σ) ^ 2) ||
    decide (σ ≤ 5 * ρ ∧ sq (sub κ c) ≤ (5 * ρ - σ) ^ 2) ||
    decide (absM (eval A.P (midpoint lo hi) (1 / 2) κ) >
      dev A.P lo hi (1 / 2) 0 (abs1 κ) σ)

def check {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (M : ℕ)
    (ρ R : ℚ) (c : Gaussian) : Bool :=
  let xd := midpoint lo hi
  let S := eval (derivY A.P) xd (1 / 2) c
  let q := inv S
  decide (0 < M ∧ 0 < ρ ∧ 0 < R ∧ (∀ k, lo k ≤ hi k) ∧
    abs1 (sub (1, 0) (mul q S)) ≤ 1 / 16 ∧
    abs1 q * dev (derivY A.P) lo hi 1 0 (abs1 c) (5 * ρ) ≤ 1 / 16 ∧
    8 / 7 * abs1 q * (abs1 (eval A.P xd (1 / 2) c) + dev A.P lo hi 1 0 (abs1 c) 0) ≤ ρ ∧
    ρ ≤ R ∧ sq (sub c A.y₀) ≤ (R - ρ) ^ 2) &&
    (List.range (M + 1)).all (fun i => (List.range (M + 1)).all (fun j => cellTest A lo hi M ρ R c i j))

def candidates (y₀ : Gaussian) (M : ℕ) : List Gaussian :=
  (List.range (2 * M ^ 2 + 1)).flatMap fun i : ℕ =>
    (List.range (2 * M ^ 2 + 1)).map fun j : ℕ =>
      add y₀ (((i : ℚ) - M ^ 2) / M, ((j : ℚ) - M ^ 2) / M)

def accepts {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (M : ℕ)
    (ρ : ℚ) (c : Gaussian) : Bool :=
  (List.range (3 * M ^ 2 + 1)).any fun k : ℕ => check A lo hi M ρ ((k : ℚ) / M) c

/-- The fallback search uses only rational arithmetic and bounded finite lists. -/
def run {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (p : Params) : Option Gaussian :=
  (candidates A.y₀ p.M).find? (accepts A lo hi p.M p.ρ)

 theorem run_certificate {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ}
    {p : Params} {c : Gaussian} (h : run A lo hi p = some c) :
    ∃ k ∈ List.range (3 * p.M ^ 2 + 1), check A lo hi p.M p.ρ ((k : ℚ) / p.M) c = true := by
  have hc : accepts A lo hi p.M p.ρ c = true := List.find?_some h
  exact List.any_eq_true.mp hc

 theorem run_of_certificate {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ}
    {p : Params} {c : Gaussian} (hc : c ∈ candidates A.y₀ p.M) {k : ℕ}
    (hk : k ∈ List.range (3 * p.M ^ 2 + 1))
    (h : check A lo hi p.M p.ρ ((k : ℚ) / p.M) c = true) : (run A lo hi p).isSome := by
  apply List.find?_isSome.mpr
  refine ⟨c, hc, ?_⟩
  exact List.any_eq_true.mpr ⟨k, hk, h⟩

end CatalanCore.Uniform.Decay.Machine.Search.StartAux
