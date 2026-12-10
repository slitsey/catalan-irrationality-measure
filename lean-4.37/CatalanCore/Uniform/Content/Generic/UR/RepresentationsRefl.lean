module

public import CatalanCore.Uniform.Content.Generic.UR.Representations

@[expose] public section

/-!
# The representation maximum for any test basis (reflected families: `(X²)^i`)

`det_val_ge_sup` of `UR/Representations` is stated for the Hankel basis `X^i`.  The Gram matrix of a form
on any pair of test families `u, w` (`gram`) scales by `r` when the form does, so the same maximum holds for
the reflected families, whose class matrices and full matrix are read on the basis `(X²)^i`
(`secGram`, `qFam (X²)`).
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

noncomputable section

variable {K : Type*} [Field K]

lemma gram_smul (r : K) (L : PolyForm K) {h : ℕ} (u w : Fin h → Polynomial K) :
    gram (r • L) u w = r • gram L u w := by
  ext a b
  simp [gram]

theorem gram_det_smul (r : K) (L : PolyForm K) {h : ℕ} (u w : Fin h → Polynomial K) :
    (gram (r • L) u w).det = r ^ h * (gram L u w).det := by
  rw [gram_smul, Matrix.det_smul, Fintype.card_fin]

/-- **The representation maximum for an arbitrary Gram pairing**: if `ℒ = r_g • ℒ_g` for every member of a
finite family and `v det gram(ℒ_g) ≥ c_g`, then `v det gram(ℒ) ≥ max_g (h · v r_g + c_g)`. -/
theorem det_val_ge_sup_gram (v : AddValuation K (WithTop ℤ)) {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (L : PolyForm K) (r : ι → K) (Lg : ι → PolyForm K) {h : ℕ} (u w : Fin h → Polynomial K) (c : ι → ℤ)
    (hrep : ∀ g ∈ s, L = r g • Lg g)
    (hc : ∀ g ∈ s, ((c g : ℤ) : WithTop ℤ) ≤ v (gram (Lg g) u w).det) :
    s.sup' hs (fun g => h • v (r g) + ((c g : ℤ) : WithTop ℤ)) ≤ v (gram L u w).det :=
  val_ge_sup v s hs (r := r) (e := fun _ => h) (y := fun g => (gram (Lg g) u w).det) c
    (fun g hg => by rw [hrep g hg, gram_det_smul]) hc

/-- The Gram matrix of a form on the reflected basis `(X²)^i`. -/
def hankelSq (L : PolyForm K) (h : ℕ) : Matrix (Fin h) (Fin h) K :=
  gram L (fun r : Fin h => ((Polynomial.X : Polynomial K) ^ 2) ^ (r : ℕ))
    (fun s : Fin h => ((Polynomial.X : Polynomial K) ^ 2) ^ (s : ℕ))

lemma hankelSq_apply (L : PolyForm K) (h : ℕ) (r s : Fin h) :
    hankelSq L h r s = L ((Polynomial.X : Polynomial K) ^ (2 * ((r : ℕ) + (s : ℕ)))) := by
  simp only [hankelSq, gram, Matrix.of_apply]
  rw [← pow_mul, ← pow_mul, ← pow_add, mul_add]

/-- **The reflected representation maximum**: the Hankel-in-`X²` version of `det_val_ge_sup`. -/
theorem det_val_ge_sup_sq (v : AddValuation K (WithTop ℤ)) {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (L : PolyForm K) (r : ι → K) (Lg : ι → PolyForm K) (h : ℕ) (c : ι → ℤ)
    (hrep : ∀ g ∈ s, L = r g • Lg g)
    (hc : ∀ g ∈ s, ((c g : ℤ) : WithTop ℤ) ≤ v (hankelSq (Lg g) h).det) :
    s.sup' hs (fun g => h • v (r g) + ((c g : ℤ) : WithTop ℤ)) ≤ v (hankelSq L h).det :=
  det_val_ge_sup_gram v s hs L r Lg _ _ c hrep hc

end

end CatalanCore.Uniform.Content.Generic.UR
