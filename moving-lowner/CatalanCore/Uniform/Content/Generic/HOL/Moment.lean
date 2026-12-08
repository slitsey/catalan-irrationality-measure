module

public import CatalanCore.Uniform.Content.Generic.UR.PointForm

@[expose] public section

/-!
# The C9 moment design, typed (`hol_points._c9_moment`; ledger C07)

HOL's C9 route reads the design `(e₀, e₁, t₀, z)`, the moment functional
`c_k = ∫_{e₀}^{e₁} x^{t₀} z(x)^k dx` with `t₀ : ℤ` and a Laurent polynomial `z` (`UR.MomentData`).

* `MomentData.zcoef`: HOL's reading of `z` (`row_moment.points`). Zero coefficients are dropped and,
  at a repeated exponent, the last nonzero entry counts.
* `MomentData.Converges`: every `c_k` converges. With integer `t₀` and Laurent `z` this holds iff `0`
  is outside the closed segment between `e₀` and `e₁`, or `t₀ ≥ 0` and `z` has no negative exponent.
* `MomentData.Covers`: `e₀ ≠ e₁` and `Converges`, the set of data on which the design defines a
  functional. Both orientations are designs: reversing the path negates every `c_k`. This supersedes
  `HOL.MomentScheme.Covers` (`HOL/Dict2`, `e₀ < e₁`), which excluded the reversed orientation.
  `HolDescription.moment`'s guard switches to it at the next rebuild of `Covers`.
* `MomentData.compile`: exactly HOL's point form: pairing `moment`, scale `m`, `H = 1`, the one moment
  endpoint, and HOL's provenance `dict(d, pairing='hankel', functional='moment')`.

HOL's C9 route flags data outside `Covers` as not a design (`hol.py`, the C9 branch).
-/

namespace CatalanCore.Uniform.Content.Generic.UR

/-- HOL's coefficient of `x^e` in `z`: the last nonzero entry at exponent `e`, or `0`. -/
def MomentData.zcoef (d : MomentData) (e : ℤ) : ℚ :=
  ((d.laurent.filter (fun ec => (ec.1 == e) && (ec.2 != 0))).getLast?.map Prod.snd).getD 0

/-- Every moment `∫_{e₀}^{e₁} x^{t₀} z(x)^k dx` converges: `0` is off the closed segment, or the
integrand is a polynomial (`t₀ ≥ 0` and no negative exponent of `z`). -/
def MomentData.Converges (d : MomentData) : Prop :=
  (0 < min d.e0 d.e1 ∨ max d.e0 d.e1 < 0) ∨
    (0 ≤ d.t0 ∧ ∀ ec ∈ d.laurent, d.zcoef ec.1 ≠ 0 → 0 ≤ ec.1)

/-- The C9 design guard: a nondegenerate path on which every moment converges. -/
def MomentData.Covers (d : MomentData) : Prop := d.e0 ≠ d.e1 ∧ d.Converges

instance (d : MomentData) : Decidable d.Converges := by
  unfold MomentData.Converges; infer_instance

instance (d : MomentData) : Decidable d.Covers := by
  unfold MomentData.Covers; infer_instance

/-- HOL's C9 point form (`hol_points._c9_moment`). -/
def MomentData.compile (d : MomentData) : PointForm :=
  { pairing := .moment, scale := "m", H := 1, endpoints := [.moment d],
    provenance := [("z", .list (d.laurent.map fun ec => .list [.int ec.1, .rat ec.2])),
      ("e0", .rat d.e0), ("e1", .rat d.e1), ("t0", .int d.t0),
      ("pairing", .str "hankel"), ("functional", .str "moment")] }

theorem MomentData.compile_endpoints (d : MomentData) :
    d.compile.endpoints = [.moment d] ∧ d.compile.pairing = .moment ∧ d.compile.scale = "m" ∧
      d.compile.H = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The reversed path is a design whenever the path is: `Covers` is symmetric in `e₀, e₁`. -/
theorem MomentData.covers_swap (d : MomentData) :
    ({ d with e0 := d.e1, e1 := d.e0 } : MomentData).Covers ↔ d.Covers := by
  unfold MomentData.Covers MomentData.Converges MomentData.zcoef
  simp only [min_comm, max_comm, ne_comm]

end CatalanCore.Uniform.Content.Generic.UR
