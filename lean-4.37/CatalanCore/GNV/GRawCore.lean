module

public import CatalanCore.GNV.GCentral
public import OAI.NumberTheory.Catalan.Arithmetic.OddPrimeGeneralExtraction

@[expose] public section

namespace CatalanCore.GNV

open OAI.InternalCatalan Polynomial Finset

/-- `ε = (-1)^((p-1)/2)`. -/
def eps (p : ℕ) : ZMod p := (-1) ^ ((p - 1) / 2)

/-- The central-coefficient pairing `∑_b c(j+2b) c̄_b` of a coefficient list. -/
noncomputable def gam (p : ℕ) [Fact p.Prime] (c : ℕ → ZMod p) (j B : ℕ) : ZMod p :=
  ∑ b ∈ range B, c (j + 2 * b) * cbar p b

theorem sum_range_mul_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) (p B : ℕ) :
    ∑ l ∈ range (B * p), f l = ∑ b ∈ range B, ∑ a ∈ range p, f (a + p * b) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    exact Finset.sum_congr rfl (fun a _ => congrArg f (by ring))

theorem sum_range_even_odd {M : Type*} [AddCommMonoid M] (h : ℕ → M) (m : ℕ)
    (hodd : ∀ a, h (2 * a + 1) = 0) :
    ∑ d ∈ range (2 * m + 1), h d = ∑ a ∈ range (m + 1), h (2 * a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ _ (m + 1),
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring, hodd m, add_zero]

theorem two_m_add_one {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) : 2 * ((p - 1) / 2) + 1 = p := by
  have := hp.out.eq_two_or_odd
  omega

/-- The coefficient of `X * c * E` as a convolution of length `p`. -/
theorem coeff_X_mul_weight {p : ℕ} [hp : Fact p.Prime] (c : (ZMod p)[X]) (H s : ℕ)
    (hc : ∀ t, H ≤ t → c.coeff t = 0) (hs : p ≤ s) :
    (X * c * oddPrimeWeight p).coeff s =
      ∑ d ∈ range p, (oddPrimeWeight p).coeff d * c.coeff (s - 1 - d) := by
  rw [oddPrimeExtraction_coeff hp.out.pos c hc s, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  have hd' : d < p := Finset.mem_range.mp hd
  rw [Finset.sum_eq_single (s - 1 - d)]
  · have : s = s - 1 - d + 1 + d := by omega
    rw [ite_eq_left this]
    ring
  · intro i _ hi
    have : ¬ s = i + 1 + d := by omega
    rw [ite_eq_right this]
  · intro hn
    have hge : H ≤ s - 1 - d := by
      by_contra h
      exact hn (Finset.mem_range.mpr (by omega))
    rw [hc _ hge]
    simp

theorem inner_reflect {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (c : (ZMod p)[X]) (H j : ℕ)
    (hc : ∀ t, H ≤ t → c.coeff t = 0) :
    ∑ a ∈ range p, (if 2 * a < p then (oddPrimeWeight p).coeff (2 * a) * c.coeff (j + 2 * a) else 0)
      = eps p * (X * c * oddPrimeWeight p).coeff (j + p) := by
  set m := (p - 1) / 2 with hm
  have hp1 : 2 * m + 1 = p := two_m_add_one hp2
  rw [coeff_X_mul_weight c H (j + p) hc (by omega)]
  have hodd : ∀ a, (oddPrimeWeight p).coeff (2 * a + 1) * c.coeff (j + p - 1 - (2 * a + 1)) = 0 := by
    intro a
    rw [oddPrimeWeight_coeff_odd p (2 * a + 1) (by omega), zero_mul]
  have hs := sum_range_even_odd (fun d => (oddPrimeWeight p).coeff d * c.coeff (j + p - 1 - d)) m hodd
  rw [hp1] at hs
  rw [hs]
  have hl : ∑ a ∈ range p, (if 2 * a < p then (oddPrimeWeight p).coeff (2 * a) * c.coeff (j + 2 * a) else 0)
      = ∑ a ∈ range (m + 1), (oddPrimeWeight p).coeff (2 * a) * c.coeff (j + 2 * a) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
    · intros; rfl
  rw [hl, ← Finset.sum_range_reflect (fun a => (oddPrimeWeight p).coeff (2 * a) * c.coeff (j + 2 * a)) (m + 1)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a < m + 1 := Finset.mem_range.mp ha
  have hr : m + 1 - 1 - a = m - a := by omega
  simp only [hr]
  have h := oddPrimeWeight_coeff_reverse hp.out hp2 (d := 2 * a) (by omega)
  have h2 : p - 1 - 2 * a = 2 * (m - a) := by omega
  rw [h2] at h
  have h3 : j + 2 * (m - a) = j + p - 1 - 2 * a := by omega
  rw [h3, h]
  unfold eps
  ring

/-- The main digit step: pairing a coefficient list with the central coefficients
equals `ε` times the same pairing of `X * c * E` along the `p`-progression. -/
theorem gam_reflect {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (c : (ZMod p)[X])
    (H1 J ℓ : ℕ) (hc : ∀ t, H1 * p ≤ t → c.coeff t = 0) :
    gam p c.coeff (p * J + ℓ) (H1 * p) =
      eps p * ∑ b ∈ range H1, cbar p b *
        (X * c * oddPrimeWeight p).coeff (p * (J + 2 * b + 1) + ℓ) := by
  unfold gam
  rw [sum_range_mul_split (fun l => c.coeff (p * J + ℓ + 2 * l) * cbar p l) p H1, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have hpos := hp.out.pos
  have step : ∀ a ∈ range p, c.coeff (p * J + ℓ + 2 * (a + p * b)) * cbar p (a + p * b) =
      cbar p b * (if 2 * a < p then (oddPrimeWeight p).coeff (2 * a) *
        c.coeff (p * J + ℓ + 2 * p * b + 2 * a) else 0) := by
    intro a ha
    have ha' : a < p := Finset.mem_range.mp ha
    have hmod : (a + p * b) % p = a := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha']
    have hdiv : (a + p * b) / p = b := by
      rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ha', zero_add]
    rw [cbar_digit hp2 (a + p * b), hmod, hdiv]
    have e : p * J + ℓ + 2 * (a + p * b) = p * J + ℓ + 2 * p * b + 2 * a := by ring
    rw [e]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl step, ← Finset.mul_sum,
    inner_reflect hp2 c (H1 * p) (p * J + ℓ + 2 * p * b) hc]
  have e2 : p * (J + 2 * b + 1) + ℓ = p * J + ℓ + 2 * p * b + p := by ring
  rw [e2]
  ring

/-- Extraction: if the progression coefficients of `X * c * E` are a linear
combination of two coefficient lists, so is the pairing. -/
theorem gam_extract {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (c R0 R1 : (ZMod p)[X])
    (a b : ZMod p) (H1 J ℓ : ℕ) (hc : ∀ t, H1 * p ≤ t → c.coeff t = 0)
    (hQ : ∀ u, (X * c * oddPrimeWeight p).coeff (p * (u + 1) + ℓ) =
      a * R0.coeff u + b * R1.coeff u) :
    gam p c.coeff (p * J + ℓ) (H1 * p) =
      eps p * (a * gam p R0.coeff J H1 + b * gam p R1.coeff J H1) := by
  rw [gam_reflect hp2 c H1 J ℓ hc]
  congr 1
  unfold gam
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have := hQ (J + 2 * x)
  rw [show J + 2 * x + 1 = J + 2 * x + 1 from rfl] at this
  rw [this]
  ring

end CatalanCore.GNV
