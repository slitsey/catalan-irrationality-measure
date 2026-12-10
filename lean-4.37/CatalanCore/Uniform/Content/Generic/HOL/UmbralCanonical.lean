module

public import CatalanCore.Uniform.Content.Generic.HOL.Dict2

@[expose] public section

/-! # The C2 umbral design as HOL compiles it (`hol_points._c2_umbral`; ledger C07)

HOL's C2 parameters are `(r, kN, kK, J)`. The size and the normaliser are not parameters: HOL derives
`H = kK − kN` and the points `(K!)^{2h}`, `(N!)^{−2rh}`, `∏ ((2i)!)^{−2}`, i.e. `fact(kK, 2H)`,
`fact(kN, −2rH)`, `basis(2, −2)`, from the geometry. `UmbralScheme` (`HOL/Dict2`) also stores `H` and
`norm` as fields, so a record whose fields differ from the derived ones is not a HOL design at all. -/

namespace CatalanCore.Uniform.Content.Generic.UR

deriving instance DecidableEq for NormKind
deriving instance DecidableEq for NormPoint

end CatalanCore.Uniform.Content.Generic.UR

namespace CatalanCore.Uniform.Content.Generic.HOL

open CatalanCore.Uniform.Content.Generic.UR

/-- HOL's C2 size `H = kK − kN`. -/
def UmbralScheme.canonicalH (S : UmbralScheme) : ℚ := S.kK - S.kN

/-- HOL's C2 normaliser `fact(kK, 2H)`, `fact(kN, −2rH)`, `basis(2, −2)` (`hol_points._c2_umbral`). -/
def UmbralScheme.canonicalNorm (S : UmbralScheme) : List NormPoint :=
  [⟨.fact, S.kK, 2 * S.canonicalH⟩, ⟨.fact, S.kN, -2 * (S.r : ℚ) * S.canonicalH⟩, ⟨.basis, 2, -2⟩]

/-- The record is the HOL design of its geometry: its size and normaliser are the derived ones. -/
def UmbralScheme.Canonical (S : UmbralScheme) : Prop :=
  S.H = S.canonicalH ∧ S.norm = S.canonicalNorm

instance (S : UmbralScheme) : Decidable S.Canonical := by
  unfold UmbralScheme.Canonical; infer_instance

/-- HOL's design of the geometry `(r, kN, kK, J)`. -/
def UmbralScheme.ofGeometry (r : ℕ) (kN kK : ℚ) (J : ℕ) : UmbralScheme :=
  { r := r, kN := kN, kK := kK, J := J, H := kK - kN,
    norm := [⟨.fact, kK, 2 * (kK - kN)⟩, ⟨.fact, kN, -2 * (r : ℚ) * (kK - kN)⟩, ⟨.basis, 2, -2⟩] }

theorem UmbralScheme.ofGeometry_canonical (r : ℕ) (kN kK : ℚ) (J : ℕ) :
    (UmbralScheme.ofGeometry r kN kK J).Canonical :=
  ⟨rfl, rfl⟩

end CatalanCore.Uniform.Content.Generic.HOL
