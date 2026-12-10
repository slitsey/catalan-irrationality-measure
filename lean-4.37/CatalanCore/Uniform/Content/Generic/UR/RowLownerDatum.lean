module

public import CatalanCore.Uniform.Content.Generic.Covers
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLoss
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerCorank
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanCore.Uniform.Content.Generic.HOL

/-- The role of a node in the alternating frame. -/
inductive LownerNodeKind
  | double
  | row
  | column
  deriving DecidableEq

def lownerNodeKind {K : Type*} [Field K] (F : CauchyFrame K) (t : ℤ) : LownerNodeKind :=
  if t ∈ F.R ∩ F.C then .double else if t ∈ F.R then .row else .column

/-- Ordered nodes in the residue class σ, together with their period indices. -/
def lownerClassNodes {K : Type*} [Field K] (F : CauchyFrame K) (p : ℕ) (σ : ℤ) :
    List (ℤ × LownerNodeKind × ℤ) :=
  ((F.nodes.filter fun t => t % (p : ℤ) = σ % (p : ℤ)).sort (· ≤ ·)).map
    (fun t => (t, lownerNodeKind F t, t / (p : ℤ)))

/-- Active shift and order pairs. Equal rational arms are grouped before
the ordinary-prime or first-pole test. -/
def lownerActiveTerms (S : CauchyScheme) : Finset (ℚ × ℕ) :=
  ((S.terms.map fun t => (t.1, t.2.1)).toFinset).filter
    (fun t => S.netCoeff t.1 t.2 ≠ 0)

/-- The active pole arguments below t, identified by integer index, shift and order. -/
def lownerPolesBelow (S : CauchyScheme) (p : ℕ) (t : ℤ) : Finset (ℕ × ℚ × ℕ) :=
  ((Finset.range t.toNat) ×ˢ lownerActiveTerms S).filter fun (k, s, _) =>
    (p : ℤ) ∣ (s.den : ℤ) * (k : ℤ) + s.num

/-- Reduction of a rational whose denominator is a unit. -/
def lownerQDigit (k : Type*) [Field k] (q : ℚ) : k := (q.num : k) / (q.den : k)

/-- The representative of the shift residue in 1, …, p. -/
def lownerShiftRep (p : ℕ) [Fact p.Prime] (s : ℚ) : ℕ :=
  let a := (lownerQDigit (ZMod p) s).val
  if a = 0 then p else a

theorem lownerShiftRep_pos (p : ℕ) [hp : Fact p.Prime] (s : ℚ) :
    0 < lownerShiftRep p s := by
  unfold lownerShiftRep
  dsimp only
  split_ifs with h
  · exact hp.out.pos
  · exact Nat.pos_of_ne_zero h

theorem lownerShiftRep_le (p : ℕ) [Fact p.Prime] (s : ℚ) : lownerShiftRep p s ≤ p := by
  unfold lownerShiftRep
  dsimp only
  split_ifs
  · exact le_rfl
  · exact (ZMod.val_lt _).le

theorem lownerShiftRep_cast (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] (s : ℚ) :
    (lownerShiftRep p s : k) = lownerQDigit k s := by
  have h : (lownerShiftRep p s : ZMod p) = lownerQDigit (ZMod p) s := by
    unfold lownerShiftRep
    dsimp only
    split_ifs with h
    · have h0 := (ZMod.val_eq_zero _).1 h
      rw [h0, ZMod.natCast_self]
    · exact ZMod.natCast_zmod_val _
  have hz := congrArg (ZMod.castHom (dvd_refl p) k) h
  simpa [lownerQDigit] using hz

/-- The simple-pole residue function R(σ) used in the L2 pictures. It is
read in the range where the shift and coefficient denominators are p-units. -/
def lownerR (S : CauchyScheme) (p : ℕ) [Fact p.Prime] (σ : ℤ) : ZMod p :=
  let i := ((-σ) % (p : ℤ)).toNat
  ∑ t ∈ lownerActiveTerms S,
    if t.2 = 1 ∧ 1 ≤ i ∧ i < lownerShiftRep p t.1 then
      lownerQDigit (ZMod p) (S.netCoeff t.1 t.2) else 0

section Depth

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))

/-- The least polar depth from the finite node and diagonal prefixes. -/
def lownerPolarDepth (F : CauchyFrame K) : ℕ :=
  max (F.nodes.sup fun t => lownerDenLoss v (F.f t))
    ((F.R ∩ F.C).sup (fun t => lownerDenLoss v (F.d t)) - 1)

theorem lownerPolarDepth_spec {P : K} (hP : v P = 1) (F : CauchyFrame K) :
    F.PolarDepth v P (lownerPolarDepth v F) := by
  have hle (k : ℕ) (y : K) (hy : lownerDenLoss v y ≤ k) : 0 ≤ v (P ^ k * y) := by
    rw [AddValuation.map_mul, AddValuation.map_pow, hP]
    have hk : k • (1 : WithTop ℤ) = ((k : ℕ) : WithTop ℤ) := by simp
    rw [hk]
    let loss : ℤ := -(lownerDenLoss v y : ℤ)
    have h0' : (0 : ℤ) ≤ (k : ℤ) + loss := sub_nonneg.mpr (by exact_mod_cast hy)
    have h0 : 0 ≤ (((k : ℤ) + loss : ℤ) : WithTop ℤ) := WithTop.coe_le_coe.mpr h0'
    rw [WithTop.coe_add] at h0
    exact h0.trans (add_le_add (le_refl _) (lownerDenLoss_bound v y))
  constructor
  · intro t ht
    exact hle _ _ ((Finset.le_sup (f := fun t => lownerDenLoss v (F.f t)) ht).trans (le_max_left _ _))
  · intro t ht
    have hD : lownerDenLoss v (F.d t) ≤ (F.R ∩ F.C).sup fun t => lownerDenLoss v (F.d t) :=
      Finset.le_sup (f := fun t => lownerDenLoss v (F.d t)) ht
    have hk := le_max_right (F.nodes.sup fun t => lownerDenLoss v (F.f t))
      ((F.R ∩ F.C).sup (fun t => lownerDenLoss v (F.d t)) - 1)
    exact hle _ _ (by unfold lownerPolarDepth; omega)

/-- The finite entrywise certificate is available on every compiled Cauchy
frame, including primes assigned to C04 and C48. -/
theorem lownerCompiledEntryLoss {p : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (S : CauchyScheme) (hS : (HolDescription.cauchy S).Covers) (x : K) (n : ℕ) :
    ∃ F : CauchyFrame K, S.compile.cauchyFrameAt K x n = some F ∧
      ∀ {h : ℕ} (i j : Fin h → Fin F.n),
        ((-((h * lownerEntryLoss v F : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
          v (F.lowner.submatrix i j).det := by
  have hd : S.Defined := hS.1.2
  obtain ⟨g, hg⟩ := hd.geometry
  exact ⟨_, S.frameAt_of_decode hg x n, fun i j => lownerEntryLoss_minor v hp hpv _ i j⟩

end Depth
end CatalanCore.Uniform.Content.Generic.UR
