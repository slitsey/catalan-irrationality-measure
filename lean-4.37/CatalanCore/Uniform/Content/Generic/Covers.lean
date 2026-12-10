module

public import CatalanCore.Uniform.Content.Generic.HOL.Dict2
public import CatalanCore.Uniform.Content.Generic.HOL.CauchyDomain
public import CatalanCore.Uniform.Content.Generic.HOL.SchemeCovers
public import CatalanCore.Uniform.Content.Generic.HOL.SchemeCert
public import CatalanCore.Uniform.Content.Generic.HOL.BetaScheme
public import CatalanCore.Uniform.Content.Generic.HOL.CharTail
public import CatalanCore.Uniform.Content.Generic.HOL.C1Design
public import CatalanCore.Uniform.Content.Generic.HOL.Moment
public import CatalanCore.Uniform.Content.Generic.HOL.UmbralCanonical
public import CatalanCore.Uniform.Content.Generic.HOL.WeightedDesign
public import CatalanCore.Uniform.Content.Generic.HOL.GammaDesign
public import CatalanCore.Uniform.Content.Generic.HOL.HGDesign
public import CatalanCore.Uniform.Content.Generic.HOL.JetDesign
public import CatalanCore.Uniform.Content.Generic.HOL.MovingArmDesign

@[expose] public section

/-! # `Covers`: the guard of Lemma HOL(a), per kind (ledger entry C07)

A holonomic description is one of the dictionary kinds D(2)-D(10), D(12), the matched Beta–Cauchy design C6′
(`HolDescription`), or a general P-recursive weight (`pRec`).  `Covers` is the conjunction of

* the **dictionary guard** (`dictGuard`): the decidable data guards of `HOL/Dict`, `HOL/Dict2`;
* the **scheme guard** (`schemeGuard`): `Recurrence.SchemeCovers` (Fuchsian with rational exponents,
  Lemma S2) of the recurrence of the weight.  For the run-built kinds it is *proved* from the dictionary
  guard (`split_schemeGuard`: every Gamma run is a balanced order-1 term, `HGData.schemeCovers`); for a
  general P-recursive weight it is the hypothesis `SchemeCovers R` (discharged by `SchemeCert.covers`);
  the finite-sum kinds (Cauchy, tail, moment) and the Beta–Cauchy design carry no recurrence, their scheme
  guard is `True`. -/

namespace CatalanCore.Uniform.Content.Generic.HOL

open CatalanCore.Uniform.Content.Generic.UR

noncomputable section

/-- The holonomic descriptions covered. -/
inductive HolDescription
  | split (S : C1Design)
  | coset (S : CosetScheme)
  | umbral (S : UmbralScheme)
  | cauchy (S : CauchyScheme)
  | tail (S : KroneckerTail)
  | moment (d : MomentData)
  | beta (S : BetaScheme)
  | pRec (R : Recurrence ℚ)
  | weighted (D : WeightedDesign)
  | gamma (D : GammaDesign)
  | hg (D : HGDesign)
  | jet (D : JetDesign)
  | movingArm (D : MovingArmDesign)

/-- The run `Γ(k + b + L)/Γ(k + b)` of a factor at scale `n` as order-1 hypergeometric data. -/
def GammaFactor.runAt (f : GammaFactor) (n : ℕ) : HGData ℚ :=
  runData ((⌊(n : ℚ) * (min f.a0 f.b0)⌋ : ℤ) + 1 : ℚ) (⌊(n : ℚ) * (max f.a0 f.b0)⌋ - ⌊(n : ℚ) * (min f.a0 f.b0)⌋).toNat

/-- The decidable dictionary guard. -/
def HolDescription.dictGuard : HolDescription → Prop
  | .split S => S.toSplitScheme.Covers
  | .coset S => S.Covers
  | .umbral S => S.Covers ∧ S.Canonical
  | .cauchy S => S.Covers ∧ S.Defined
  | .tail S => S.Covers
  | .moment d => d.Covers
  | .beta S => S.Covers
  | .pRec _ => True
  | .weighted D => D.Covers
  | .gamma D => D.Covers
  | .hg D => D.Covers
  | .jet D => D.Covers
  | .movingArm D => D.Covers

/-- The scheme guard (Lemma S2): the recurrence of every run/weight is Fuchsian with rational exponents. -/
def HolDescription.schemeGuard : HolDescription → Prop
  | .split S => ∀ f ∈ S.toSplitScheme.factors, ∀ n : ℕ, (f.runAt n).recur.SchemeCovers
  | .pRec R => R.SchemeCovers
  | .jet _ => True
  | _ => True

/-- **`Covers`**: the dictionary guard together with the scheme guard. -/
def HolDescription.Covers (D : HolDescription) : Prop := D.dictGuard ∧ D.schemeGuard

/-- Every Gamma run is a balanced order-1 term with `Z = 1`: its scheme guard holds unconditionally. -/
theorem GammaFactor.runAt_schemeCovers (f : GammaFactor) (n : ℕ) : (f.runAt n).recur.SchemeCovers := by
  apply HGData.schemeCovers
  · simp [GammaFactor.runAt, runData]
  · simp [GammaFactor.runAt, runData]
  · simp [GammaFactor.runAt, runData]

/-- **The scheme guard of a split description is implied by the dictionary guard (indeed holds
always).** -/
theorem split_schemeGuard (S : C1Design) : (HolDescription.split S).schemeGuard :=
  fun f _ n => f.runAt_schemeCovers n

/-- For a split description `Covers` is exactly the (decidable) dictionary guard. -/
theorem split_covers_iff (S : C1Design) : (HolDescription.split S).Covers ↔ S.toSplitScheme.Covers :=
  ⟨fun h => h.1, fun h => ⟨h, split_schemeGuard S⟩⟩

/-- The finite-sum and coset kinds: `Covers` is the dictionary guard. -/
theorem covers_iff_dict_of_trivial (D : HolDescription)
    (h : D.schemeGuard) : D.Covers ↔ D.dictGuard := ⟨fun h => h.1, fun hd => ⟨hd, h⟩⟩

/-- A P-recursive weight is covered iff its recurrence satisfies the scheme guard; the guard is
discharged by a `SchemeCert` (rational and number-field singular points). -/
theorem pRec_covers_of_cert (R : Recurrence ℚ) (cert : SchemeCert R) : (HolDescription.pRec R).Covers :=
  ⟨trivial, cert.covers⟩

/-- The changed guards, as stated. -/
theorem umbral_covers_iff (S : UmbralScheme) :
    (HolDescription.umbral S).Covers ↔ S.Covers ∧ S.Canonical :=
  covers_iff_dict_of_trivial _ trivial

theorem moment_covers_iff (d : MomentData) : (HolDescription.moment d).Covers ↔ d.Covers :=
  covers_iff_dict_of_trivial _ trivial

theorem beta_covers_iff (S : BetaScheme) :
    (HolDescription.beta S).Covers ↔ S.Covers :=
  covers_iff_dict_of_trivial _ trivial

theorem weighted_covers_iff (D : WeightedDesign) : (HolDescription.weighted D).Covers ↔ D.Covers :=
  covers_iff_dict_of_trivial _ trivial

theorem gamma_covers_iff (D : GammaDesign) : (HolDescription.gamma D).Covers ↔ D.Covers :=
  covers_iff_dict_of_trivial _ trivial

theorem hg_covers_iff (D : HGDesign) : (HolDescription.hg D).Covers ↔ D.Covers :=
  covers_iff_dict_of_trivial _ trivial

theorem jet_covers_iff (D : JetDesign) : (HolDescription.jet D).Covers ↔ D.Covers :=
  covers_iff_dict_of_trivial _ trivial

theorem movingArm_covers_iff (D : MovingArmDesign) : (HolDescription.movingArm D).Covers ↔ D.Covers :=
  covers_iff_dict_of_trivial _ trivial

/-- The umbral kernel `D_N^r / D_K` as a split description (zero run `(0, kN]` of multiplicity `r − 1`,
pole run `(kN, kK]`): the umbral dictionary guard gives the split guard. -/
def UmbralScheme.toSplit (S : UmbralScheme) : SplitScheme where
  factors := (if 2 ≤ S.r then [⟨S.kN, 0, S.r - 1⟩] else []) ++ [⟨S.kN, S.kK, 1⟩]
  reflection := true
  J := S.J
  H := S.H
  norm := S.norm

theorem UmbralScheme.toSplit_covers (S : UmbralScheme) (h : S.Covers) : S.toSplit.Covers := by
  obtain ⟨_, h2, h3⟩ := h
  intro f hf
  simp only [UmbralScheme.toSplit, List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hf
  rcases hf with ⟨_, rfl⟩ | rfl
  · refine ⟨by simp; omega, ?_⟩
    simp only
    exact ne_of_gt h2
  · exact ⟨by simp, ne_of_lt h3⟩

end

end CatalanCore.Uniform.Content.Generic.HOL
