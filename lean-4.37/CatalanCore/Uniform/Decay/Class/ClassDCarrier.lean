module

public import CatalanCore.Uniform.Decay.Class.ClassDDisplacement
public import CatalanCore.Uniform.Decay.Class.ClassDProbeProducts
public import CatalanCore.Uniform.Decay.Class.CurveSignContourB1
public import CatalanCore.Uniform.Decay.Jet.PoleAtoms
public import CatalanCore.Uniform.Decay.Jet.PoleHead
public import CatalanCore.Uniform.Decay.Jet.PoleRay
public import CatalanCore.Uniform.Decay.Machine.Lowner.AndreiefNorm
public import CatalanCore.Uniform.Decay.Jet.Field
public import CatalanCore.Uniform.Decay.Nodes.EnumGeom
public import CatalanCore.Uniform.Decay.Nodes.ErrGeom
public import CatalanCore.Uniform.Decay.Polygon.Space
public import CatalanCore.Decay.TheoremA
public import CatalanLambda.Decay.AndreiefGeneric

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class

open Filter Finset MeasureTheory
open CatalanCore.Decay.ComplexEnergy CatalanCore.Decay.SignedEnergy
open CatalanCore.Decay.TheoremA CatalanCore.Decay.WeakGas
open CatalanCore.Uniform.Decay.Jet CatalanCore.Uniform.Support CatalanCore.Rect
open CatalanCore.Uniform.Decay.Nodes
open CatalanLambda.Decay (elog elog_self)
open scoped BigOperators ENNReal

/-- A translated component of the ordinary physical carrier. The pole order
is the order of the corresponding rational increment. -/
structure ClassDPole where
  offset : ℚ
  offset_pos : 0 < offset
  offset_le : offset ≤ 1
  order : ℕ
  order_pos : 0 < order
  weight : ℚ
  head : ℕ → ℕ
  headRate : ℚ
  headError : ℝ

namespace ClassDPole

def increment (p : ClassDPole) (r k : ℕ) : ℚ :=
  p.weight / (((k + p.head r : ℕ) : ℚ) + p.offset) ^ p.order

def diagonalTerm (p : ClassDPole) (k : ℕ) : ℚ :=
  (p.order : ℚ) * p.weight / ((k : ℚ) + p.offset) ^ (p.order + 1)

end ClassDPole

/-- A rational design specifies the periodic node grids and the translated
pole increments that generate the entries. The common scale uses the design's
integer ray, including bounded variations in the translated heads. -/
structure ClassDRationalDesign extends ClassDDesign where
  poleCount : ℕ
  pole : Fin poleCount → ClassDPole
  blocks : BlockGeom
  geometry_eq : ∀ r, geometry r = blocks.geometry (stride * r)
  pole_balance : (∑ j, (if (pole j).order = 1 then (pole j).weight else 0)) = 0
  head_close : ∀ r j, |((pole j).head r : ℝ) -
    ((pole j).headRate : ℝ) * ((stride * r : ℕ) : ℝ)| ≤ (pole j).headError
  value_eq : ∀ r i, value r i =
    ∑ j, ∑ k ∈ Finset.range i, (pole j).increment r k
  diagonal_eq : ∀ r i, diagonal r i =
    ∑ j, ∑ k ∈ Finset.range (i + (pole j).head r), (pole j).diagonalTerm k
  centre_eq : centre =
    ∑ j, ∑' k : ℕ, ((pole j).diagonalTerm k : ℝ)

namespace ClassDPole

/-- The atom uses the same translated index in both arguments. -/
noncomputable def atom (p : ClassDPole) (a b k : ℕ) : ℝ :=
  (p.weight : ℝ) * poleAtom p.order (p.offset : ℝ) a b k

theorem summable_atom (p : ClassDPole) (a b : ℕ) : Summable (p.atom a b) :=
  (summable_poleAtom p.order p.order_pos (by exact_mod_cast p.offset_pos) a b).mul_left _

theorem atom_comm (p : ClassDPole) (a b k : ℕ) : p.atom a b k = p.atom b a k := by
  unfold atom
  rw [poleAtom_comm]

/-- Change the real crossing by a finite signed correction. The two sums
are over opposite half-open intervals, so at most one is nonempty. -/
theorem atom_change_cut (p : ClassDPole) (a b head cut : ℕ) :
    (∑' k : ℕ, p.atom a b (k + head)) =
      (∑' k : ℕ, p.atom a b (k + cut)) +
        (∑ k ∈ Finset.Ico head cut, p.atom a b k) -
        ∑ k ∈ Finset.Ico cut head, p.atom a b k := by
  have hh := (p.summable_atom a b).sum_add_tsum_nat_add head
  have hc := (p.summable_atom a b).sum_add_tsum_nat_add cut
  have hz (m n : ℕ) (hnm : n ≤ m) :
      (∑ k ∈ Finset.Ico m n, p.atom a b k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
    omega
  rcases le_total head cut with h | h
  · rw [hz cut head h, sub_zero, Finset.sum_Ico_eq_sub _ h]
    linarith
  · rw [hz head cut h, add_zero, Finset.sum_Ico_eq_sub _ h]
    linarith

theorem atom_diag (p : ClassDPole) (a k : ℕ) :
    p.atom a a k = (p.diagonalTerm (k + a) : ℝ) := by
  simp only [atom, poleAtom, eq_self, if_true, polePower, diagonalTerm,
    Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_pow]
  ring

theorem tsum_atom_diag (p : ClassDPole) (r a : ℕ) :
    (∑' k : ℕ, p.atom a a (k + p.head r)) =
      (∑' k : ℕ, (p.diagonalTerm k : ℝ)) -
        ∑ k ∈ Finset.range (a + p.head r), (p.diagonalTerm k : ℝ) := by
  have hs : Summable (fun k : ℕ => (p.diagonalTerm k : ℝ)) :=
    (p.summable_atom 0 0).congr fun k => by simp [atom_diag]
  have ht := hs.sum_add_tsum_nat_add (a + p.head r)
  rw [← ht, add_sub_cancel_left]
  apply tsum_congr
  intro k
  rw [atom_diag, Nat.add_right_comm, Nat.add_assoc]

theorem tsum_atom_lt (p : ClassDPole) (r : ℕ) {a b : ℕ} (hab : a < b) :
    (∑' k : ℕ, p.atom a b (k + p.head r)) =
      (∑ k ∈ Finset.Ico a b, (p.increment r k : ℝ)) / ((b : ℝ) - a) := by
  let s : ℝ := (p.head r : ℝ) + p.offset
  have hpos : 0 < (p.offset : ℝ) := by exact_mod_cast p.offset_pos
  have hs : 0 < s := by dsimp [s]; positivity
  have ht := ((hasSum_poleAtom_lt p.order p.order_pos hs a b hab).mul_left
    (p.weight : ℝ)).tsum_eq
  calc
    _ = ∑' k : ℕ, (p.weight : ℝ) * poleAtom p.order s a b k := by
      apply tsum_congr
      intro k
      simp only [atom, poleAtom, if_neg hab.ne, polePower, Nat.cast_add]
      simp only [s]
      ring_nf
    _ = _ := by
      rw [ht, ← mul_div_assoc, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      simp only [polePower, increment, Rat.cast_div, Rat.cast_pow, Rat.cast_add,
        Rat.cast_natCast, Nat.cast_add, s]
      ring

/-- The two opposite indices of a confluent pole use the sum and difference
of their jet coordinates. The middle index, when present, uses the coordinate
itself. This gives exactly one site per unit of the order. -/
noncomputable def symmetricJetRow {d : ℕ} (u : Fin d → ℂ) (k : Fin d) : ℂ :=
  if k < k.rev then u k + u k.rev
  else if k.rev < k then u k - u k.rev
  else u k

noncomputable def symmetricJetWeight {d : ℕ} (k : Fin d) : ℂ :=
  if k < k.rev then 1 / 2 else if k.rev < k then -(1 / 2) else 1

private theorem sum_symmetricJet {d : ℕ} (u v : Fin d → ℂ) :
    (∑ k, symmetricJetWeight k * symmetricJetRow u k * symmetricJetRow v k) =
      ∑ k : Fin d, u k * v k.rev := by
  let F (k : Fin d) := symmetricJetWeight k * symmetricJetRow u k * symmetricJetRow v k
  let G (k : Fin d) := u k * v k.rev
  have hp (k : Fin d) : F k + F k.rev = G k + G k.rev := by
    rcases lt_trichotomy k k.rev with h | h | h
    · simp [F, G, symmetricJetWeight, symmetricJetRow, h, not_lt_of_gt h]
      ring
    · simp [F, G, symmetricJetWeight, symmetricJetRow, ← h]
    · simp [F, G, symmetricJetWeight, symmetricJetRow, h, not_lt_of_gt h]
      ring
  have hF : (∑ k : Fin d, F k.rev) = ∑ k, F k := Equiv.sum_comp Fin.revPerm F
  have hG : (∑ k : Fin d, G k.rev) = ∑ k, G k := Equiv.sum_comp Fin.revPerm G
  have hs : (∑ k : Fin d, (F k + F k.rev)) = ∑ k : Fin d, (G k + G k.rev) :=
    Finset.sum_congr rfl fun k _ => hp k
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hF, hG] at hs
  change ∑ k, F k = ∑ k, G k
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
  simpa only [two_mul] using hs

noncomputable def normalizedJet (p : ClassDPole) (a m : ℕ) (k : Fin p.order) : ℂ :=
  (((m : ℂ) + (p.offset : ℂ) + (a : ℂ))⁻¹) ^ (k.val + 1)

/-- The normalized atom splits into a number of signed rank-one labels
equal to the pole order at the same physical point. -/
theorem atom_eq_rankOne (p : ClassDPole) (a b m : ℕ) :
    (p.atom a b m : ℂ) = ∑ k : Fin p.order, (p.weight : ℂ) *
      symmetricJetWeight k * symmetricJetRow (p.normalizedJet a m) k *
        symmetricJetRow (p.normalizedJet b m) k := by
  have hpos : 0 < (p.offset : ℝ) := by exact_mod_cast p.offset_pos
  have hsum : (∑ k : Fin p.order, (p.weight : ℂ) * symmetricJetWeight k *
      symmetricJetRow (p.normalizedJet a m) k * symmetricJetRow (p.normalizedJet b m) k) =
      (p.weight : ℂ) * ∑ k : Fin p.order, symmetricJetWeight k *
        symmetricJetRow (p.normalizedJet a m) k * symmetricJetRow (p.normalizedJet b m) k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum, sum_symmetricJet]
  simp only [atom, Complex.ofReal_mul, Complex.ofReal_ratCast]
  rw [poleAtom_eq_geom p.order hpos, poleGeom, Complex.ofReal_sum]
  congr 1
  let f (k : ℕ) := (((m : ℂ) + (p.offset : ℂ) + (a : ℂ))⁻¹) ^ (k + 1) *
    (((m : ℂ) + (p.offset : ℂ) + (b : ℂ))⁻¹) ^ (p.order - k)
  have he : (∑ k : Fin p.order, p.normalizedJet a m k * p.normalizedJet b m k.rev) =
      ∑ k ∈ Finset.range p.order, f k := by
    rw [← Fin.sum_univ_eq_sum_range f p.order]
    apply Finset.sum_congr rfl
    intro k _
    have hk : k.rev.val + 1 = p.order - k.val := by
      have hb := k.isLt
      change p.order - (k.val + 1) + 1 = _
      omega
    simp only [f, normalizedJet, hk]
  rw [he]
  apply Finset.sum_congr rfl
  intro k _
  simp [f]

/-- Each normalized coordinate is the ordinary kernel derivative at the
physical pole, divided by its factorial. -/
theorem normalizedJet_eq_derivative (p : ClassDPole) (a m : ℕ) (k : Fin p.order) :
    p.normalizedJet a m k = -((k.val.factorial : ℂ)⁻¹) *
      iteratedDeriv k.val (fun z : ℂ => (z - (a : ℂ))⁻¹)
        (-(m : ℂ) - (p.offset : ℂ)) := by
  have hpos : 0 < (p.offset : ℝ) := by exact_mod_cast p.offset_pos
  rw [← Complex.ofReal_ratCast, iteratedDeriv_inv_negative k.val hpos a m]
  have hk : (k.val.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k.val
  unfold normalizedJet
  rw [Complex.ofReal_ratCast]
  field_simp
  <;> ring

end ClassDPole

namespace ClassDRationalDesign

/-- The ordinary real matrix entry before varying the displacement. -/
noncomputable def entry (D : ClassDRationalDesign) (r a b : ℕ) : ℝ :=
  (lw (D.value r) (D.diagonal r) a b : ℝ) + if a = b then D.centre else 0

private theorem value_sub (D : ClassDRationalDesign) (r : ℕ) {a b : ℕ}
    (hab : a ≤ b) :
    ((D.value r b - D.value r a : ℚ) : ℝ) =
      ∑ j, ∑ k ∈ Finset.Ico a b, ((D.pole j).increment r k : ℝ) := by
  simp only [D.value_eq, ← Finset.sum_sub_distrib, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_Ico_eq_sub _ hab, Rat.cast_sum]

/-- Every entry is the absolutely convergent sum of the moving pole tails.
This also includes the recentered diagonal with the complete translated head
removed from the unshifted target. -/
theorem entry_eq_atom_tails (D : ClassDRationalDesign) (r a b : ℕ) :
    D.entry r a b =
      ∑ j, ∑' k : ℕ, (D.pole j).atom a b (k + (D.pole j).head r) := by
  have hlt (x y : ℕ) (hxy : x < y) :
      D.entry r x y = ∑ j, ∑' k : ℕ, (D.pole j).atom x y (k + (D.pole j).head r) := by
    simp only [entry, lw, if_neg hxy.ne, add_zero]
    rw [Rat.cast_div, D.value_sub r hxy.le, Rat.cast_sub, Finset.sum_div]
    simp only [Rat.cast_natCast]
    apply Finset.sum_congr rfl
    intro j _
    exact ((D.pole j).tsum_atom_lt r hxy).symm
  rcases lt_trichotomy a b with hab | hab | hab
  · exact hlt a b hab
  · subst b
    simp only [entry, lw, eq_self, if_true, Rat.cast_neg, D.centre_eq, D.diagonal_eq, Rat.cast_sum,
      ClassDPole.tsum_atom_diag]
    rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
  · have hentry : D.entry r a b = D.entry r b a := by
      simp only [entry, lw, if_neg hab.ne, if_neg hab.ne.symm, add_zero]
      congr 1
      rw [show D.value r b - D.value r a = -(D.value r a - D.value r b) by ring,
        show ((b : ℚ) - a) = -((a : ℚ) - b) by ring, neg_div_neg_eq]
    rw [hentry, hlt b a hab]
    apply Finset.sum_congr rfl
    intro j _
    exact tsum_congr fun k => (D.pole j).atom_comm b a _

/-- The translated carrier and reference carrier differ by exactly the poles
between the moving start and the selected crossing in each coset. -/
theorem entry_eq_cut_tails (D : ClassDRationalDesign) (r a b : ℕ)
    (cut : Fin D.poleCount → ℕ) :
    D.entry r a b =
      ∑ j, (∑' k : ℕ, (D.pole j).atom a b (k + cut j)) +
        ∑ j, ((∑ k ∈ Finset.Ico ((D.pole j).head r) (cut j), (D.pole j).atom a b k) -
          ∑ k ∈ Finset.Ico (cut j) ((D.pole j).head r), (D.pole j).atom a b k) := by
  rw [entry_eq_atom_tails, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [(D.pole j).atom_change_cut a b ((D.pole j).head r) (cut j)]
  ring

private theorem seqFullN_eq_entry (D : ClassDRationalDesign) (r : ℕ)
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (c : ι → ℕ) (xs ys : κ → ℕ) (hc : Function.Injective c)
    (hcy : ∀ i j, c i ≠ ys j) (hxc : ∀ i j, xs i ≠ c j)
    (hxy : ∀ i j, xs i ≠ ys j) :
    seqFullN (D.value r) (D.diagonal r) c xs ys (D.centre : ℂ) =
      Matrix.of (fun i j => ((D.entry r (Sum.elim c xs i) (Sum.elim c ys j) : ℝ) : ℂ)) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · by_cases hij : i = j
    · subst j
      simp [seqFullN, Blk, Matrix.fromBlocks, Matrix.one_apply, entry]
    · have h' : c i ≠ c j := fun e => hij (hc e)
      simp [seqFullN, Blk, Matrix.fromBlocks, Matrix.one_apply, entry, hij, h']
  · simp [seqFullN, Blk, Matrix.fromBlocks, entry, hcy]
  · simp [seqFullN, Blk, Matrix.fromBlocks, entry, hxc]
  · simp [seqFullN, Blk, Matrix.fromBlocks, entry, hxy]

/-- Exact ordinary matrix behind a displacement coefficient. The labels
on the two sides agree only at a retained common node. -/
theorem centralMinor_eq_entry_det (D : ClassDRationalDesign)
    (i : D.geometry.Index) (T : Finset i.2) :
    let G := D.geometry i.1
    let c : T → ℕ := fun a => (((a.1 : i.2).1 : G.C) : ℕ)
    D.toClassDDesign.centralMinor i T =
      (Matrix.of (fun a b =>
        ((D.entry i.1 (Sum.elim c G.xs a) (Sum.elim c G.ys b) : ℝ) : ℂ))).det := by
  dsimp [ClassDDesign.centralMinor]
  congr 1
  apply D.seqFullN_eq_entry
  · intro a b hab
    exact Subtype.ext (Subtype.ext (Subtype.ext hab))
  · intro a b h
    apply (Finset.disjoint_left.mp (D.geometry i.1).disjCY) a.1.1.2
    rw [h]
    exact (D.geometry i.1).Y'.orderEmbOfFin_mem (D.geometry i.1).card_eq.symm b
  · intro a b h
    apply (Finset.disjoint_left.mp (D.geometry i.1).disjCX) b.1.1.2
    rw [← h]
    exact (D.geometry i.1).X'.orderEmbOfFin_mem rfl a
  · intro a b h
    have ha : (D.geometry i.1).xs a ∈ (D.geometry i.1).X' :=
      (D.geometry i.1).X'.orderEmbOfFin_mem rfl a
    apply (Finset.disjoint_left.mp (D.geometry i.1).disjXY) ha
    rw [h]
    exact (D.geometry i.1).Y'.orderEmbOfFin_mem (D.geometry i.1).card_eq.symm b

/-- Enumerate the actual reduced row and column sets in the same order as
the ordinary central moment. -/
theorem exists_centralMinor_nodes (D : ClassDRationalDesign) (i : D.familyOf.ι) (T : Finset i.2) :
    let k := T.card + (D.geometry i.1).k
    ∃ s t : Fin k → ℕ, Function.Injective s ∧ Function.Injective t ∧
      Finset.univ.image s = D.toClassDDesign.rows i \ D.toClassDDesign.probeNodes i T ∧
      Finset.univ.image t = D.toClassDDesign.cols i \ D.toClassDDesign.probeNodes i T ∧
      D.toClassDDesign.centralMinor i T =
        (Matrix.of fun a b => (D.entry i.1 (s a) (t b) : ℂ)).det := by
  dsimp only
  let G := D.geometry i.1
  let c : T → ℕ := fun a => (((a.1 : i.2).1 : G.C) : ℕ)
  let k := T.card + G.k
  let e : Fin k ≃ T ⊕ Fin G.k :=
    (Fintype.equivFinOfCardEq (by simp [k] : Fintype.card (T ⊕ Fin G.k) = k)).symm
  let s := Sum.elim c G.xs ∘ e
  let t := Sum.elim c G.ys ∘ e
  have hlabel (b : Fin G.k → ℕ) (hb : Function.Injective b) (H : Finset ℕ)
      (hH : Disjoint G.C H) (hm : ∀ j, b j ∈ H) :
      Function.Injective (Sum.elim c b) := by
    intro a j h
    rcases a with a | a <;> rcases j with j | j
    · exact congrArg Sum.inl (Subtype.ext (Subtype.ext (Subtype.ext h)))
    · have hc : c a ∈ G.C := a.1.1.2
      have hj : b j ∈ H := hm j
      change c a = b j at h
      exact False.elim ((Finset.disjoint_left.mp hH) (h ▸ hc) hj)
    · have hc : c j ∈ G.C := j.1.1.2
      have ha : b a ∈ H := hm a
      change b a = c j at h
      exact False.elim ((Finset.disjoint_left.mp hH) (h.symm ▸ hc) ha)
    · exact congrArg Sum.inr (hb h)
  have hiX : Function.Injective G.xs := (G.X'.orderEmbOfFin rfl).injective
  have hiY : Function.Injective G.ys := (G.Y'.orderEmbOfFin G.card_eq.symm).injective
  have hmX (j : Fin G.k) : G.xs j ∈ G.X' := G.X'.orderEmbOfFin_mem rfl j
  have hmY (j : Fin G.k) : G.ys j ∈ G.Y' := G.Y'.orderEmbOfFin_mem G.card_eq.symm j
  have himg (H : Finset ℕ) (hcard : H.card = G.k) (b : Fin G.k → ℕ)
      (hb : b = H.orderEmbOfFin hcard) :
      Finset.univ.image (Sum.elim c b ∘ e) = D.toClassDDesign.retainedNodes i T ∪ H := by
    rw [← Finset.image_image, Finset.image_univ_equiv]
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, ClassDDesign.retainedNodes]
    constructor
    · rintro ⟨j, rfl⟩
      rcases j with j | j
      · exact Or.inl ⟨j.1, j.2, rfl⟩
      · exact Or.inr (hb.symm ▸ H.orderEmbOfFin_mem hcard j)
    · rintro (⟨j, hj, rfl⟩ | ha)
      · exact ⟨Sum.inl ⟨j, hj⟩, rfl⟩
      · have he : a ∈ Set.range (H.orderEmbOfFin hcard) := by
          rw [Finset.range_orderEmbOfFin]
          exact ha
        obtain ⟨j, hj⟩ := he
        exact ⟨Sum.inr j, by simpa [hb] using hj⟩
  refine ⟨s, t, (hlabel _ hiX _ G.disjCX hmX).comp e.injective,
    (hlabel _ hiY _ G.disjCY hmY).comp e.injective, ?_, ?_, ?_⟩
  · rw [D.toClassDDesign.rows_sdiff_probeNodes]
    exact himg G.X' rfl G.xs rfl
  · rw [D.toClassDDesign.cols_sdiff_probeNodes]
    exact himg G.Y' G.card_eq.symm G.ys rfl
  · have he := D.centralMinor_eq_entry_det i T
    let A := Matrix.of fun a b : T ⊕ Fin G.k =>
      (D.entry i.1 (Sum.elim c G.xs a) (Sum.elim c G.ys b) : ℂ)
    change D.toClassDDesign.centralMinor i T = A.det at he
    change D.toClassDDesign.centralMinor i T = (A.submatrix e e).det
    exact he.trans (Matrix.det_submatrix_equiv_self e A).symm

end ClassDRationalDesign

noncomputable def intervalPieceMeasure (p : Piece) : Measure ℂ :=
  ENNReal.ofReal p.w • (volume.restrict (Set.Ioc p.lo p.hi)).map Complex.ofReal

noncomputable def pieceMeasure : List Piece → Measure ℂ
  | [] => 0
  | p :: ps => intervalPieceMeasure p + pieceMeasure ps

private theorem measurable_elog_right (z : ℂ) : Measurable (elog z) := by
  unfold elog
  fun_prop

private theorem integrable_elog_piece (p : Piece) (z : ℂ) (hp : p.lo ≤ p.hi) :
    Integrable (elog z) (intervalPieceMeasure p) := by
  unfold intervalPieceMeasure
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  rw [integrable_map_measure (measurable_elog_right z).aestronglyMeasurable
    Complex.continuous_ofReal.measurable.aemeasurable]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hp).mp
    (intervalIntegrable_elog z p.lo p.hi)

private theorem integrable_elog_pieces (ps : List Piece) (z : ℂ)
    (hp : ∀ p ∈ ps, p.lo ≤ p.hi) : Integrable (elog z) (pieceMeasure ps) := by
  induction ps with
  | nil => simp [pieceMeasure]
  | cons p ps ih =>
    exact (integrable_elog_piece p z (hp p (by simp))).add_measure
      (ih fun q hq => hp q (List.mem_cons_of_mem _ hq))

private theorem integral_elog_pieces (ps : List Piece) (z : ℂ)
    (hp : ∀ p ∈ ps, 0 ≤ p.w ∧ p.lo ≤ p.hi) :
    (∫ t, elog z t ∂pieceMeasure ps) = ppotC ps z := by
  induction ps with
  | nil => simp [pieceMeasure, ppotC]
  | cons p ps ih =>
    have h := hp p (by simp)
    have ht : ∀ q ∈ ps, 0 ≤ q.w ∧ q.lo ≤ q.hi := fun q hq =>
      hp q (List.mem_cons_of_mem _ hq)
    rw [pieceMeasure, integral_add_measure (integrable_elog_piece p z h.2)
      (integrable_elog_pieces ps z fun q hq => (ht q hq).2), ih ht]
    simp only [ppotC, List.map_cons, List.sum_cons, intervalPieceMeasure,
      integral_smul_measure, ENNReal.toReal_ofReal h.1, smul_eq_mul]
    rw [integral_map Complex.continuous_ofReal.measurable.aemeasurable
      (measurable_elog_right z).aestronglyMeasurable, intervalIntegral.integral_of_le h.2]

private theorem ppotC_ofReal (ps : List Piece) (x : ℝ) :
    ppotC ps (x : ℂ) = ppot ps x := by
  unfold ppotC ppot
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [p.pot_eq_integral, ← intervalIntegral.integral_const_mul]
  apply congrArg (fun f : ℝ → ℝ => ∫ t in p.lo..p.hi, f t)
  funext t
  simp only [elog, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  ring

private theorem continuous_piecePot (p : Piece) : Continuous p.pot := by
  unfold Piece.pot
  exact continuous_const.mul ((continuous_Lam.comp (continuous_id.sub continuous_const)).sub
    (continuous_Lam.comp (continuous_id.sub continuous_const)))

private theorem continuous_ppot (ps : List Piece) : Continuous (ppot ps) := by
  induction ps with
  | nil =>
    change Continuous (fun _ : ℝ => (0 : ℝ))
    exact continuous_const
  | cons p ps ih =>
    change Continuous (fun x => p.pot x + ppot ps x)
    exact (continuous_piecePot p).add ih

private theorem integral_ppot_interval (p : Piece) (ps : List Piece) :
    (∫ x in p.lo..p.hi, ppot ps x) =
      (ps.map fun q => q.w * pairEnergy p.lo p.hi q.lo q.hi).sum := by
  induction ps with
  | nil => simp [ppot]
  | cons q qs ih =>
    have hq := continuous_piecePot q
    have he : (∫ x in p.lo..p.hi, q.pot x) = q.w * pairEnergy p.lo p.hi q.lo q.hi := by
      have hw (x t : ℝ) : -q.w * Real.log |x - t| = q.w * (-Real.log |x - t|) := by ring
      simp_rw [q.pot_eq_integral, hw,
        intervalIntegral.integral_const_mul, pairEnergy_eq_integral]
    change (∫ x in p.lo..p.hi, q.pot x + ppot qs x) = _
    rw [intervalIntegral.integral_add (hq.intervalIntegrable _ _)
      ((continuous_ppot qs).intervalIntegrable _ _), he, ih]
    rfl

private theorem integrable_ppotC_piece (p : Piece) (ps : List Piece) (hp : p.lo ≤ p.hi) :
    Integrable (ppotC ps) (intervalPieceMeasure p) := by
  unfold intervalPieceMeasure
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  apply Complex.isometry_ofReal.isClosedEmbedding.measurableEmbedding.integrable_map_iff.2
  change Integrable (fun x : ℝ => ppotC ps (x : ℂ)) _
  simp_rw [ppotC_ofReal]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hp).mp
    ((continuous_ppot ps).intervalIntegrable _ _)

private theorem integrable_ppotC_pieces (A B : List Piece)
    (ha : ∀ p ∈ A, p.lo ≤ p.hi) : Integrable (ppotC B) (pieceMeasure A) := by
  induction A with
  | nil => simp [pieceMeasure]
  | cons p ps ih =>
    exact (integrable_ppotC_piece p B (ha p (by simp))).add_measure
      (ih fun q hq => ha q (List.mem_cons_of_mem _ hq))

private theorem integral_ppotC_pieces (A B : List Piece)
    (ha : ∀ p ∈ A, 0 ≤ p.w ∧ p.lo ≤ p.hi) :
    (∫ z, ppotC B z ∂pieceMeasure A) = mutE A B := by
  induction A with
  | nil => simp [pieceMeasure, mutE]
  | cons p ps ih =>
    have hp := ha p (by simp)
    have hps (q : Piece) (hq : q ∈ ps) : 0 ≤ q.w ∧ q.lo ≤ q.hi :=
      ha q (List.mem_cons_of_mem _ hq)
    rw [pieceMeasure, integral_add_measure (integrable_ppotC_piece p B hp.2)
      (integrable_ppotC_pieces ps B fun q hq => (hps q hq).2), ih hps,
      mutE_cons_left]
    congr 1
    rw [intervalPieceMeasure, integral_smul_measure, ENNReal.toReal_ofReal hp.1, smul_eq_mul,
      Complex.isometry_ofReal.isClosedEmbedding.measurableEmbedding.integral_map,
      ← intervalIntegral.integral_of_le hp.2]
    simp_rw [ppotC_ofReal]
    rw [integral_ppot_interval, ← List.sum_map_mul_left]
    apply congrArg List.sum
    exact List.map_congr_left fun q _ => by simp [pairInteraction, mul_assoc]

private theorem energyC_pieceMeasure (ps : List Piece)
    (hp : ∀ p ∈ ps, 0 ≤ p.w ∧ p.lo ≤ p.hi) :
    energyC (pieceMeasure ps) = -selfEnergy ps := by
  have he (z : ℂ) : potC (pieceMeasure ps) z = -ppotC ps z := by
    have hm := integral_elog_pieces ps z hp
    unfold elog at hm
    rw [integral_neg] at hm
    simpa [potC] using congrArg Neg.neg hm
  unfold energyC selfEnergy
  simp_rw [he]
  rw [integral_neg, integral_ppotC_pieces ps ps hp]

private theorem piece_valid_in_collection (B : BlockCollection) (p : Piece) (hp : p ∈ B.pieces) :
    0 ≤ p.w ∧ p.lo ≤ p.hi := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
  exact ⟨by unfold PeriodicBlock.piece; positivity,
    by change ((B.block j).u : ℝ) ≤ ((B.block j).v : ℝ)
       exact_mod_cast (B.block j).huv.le⟩

/-- The node charge is the average of the two actual periodic-grid limits. -/
noncomputable def ClassDRationalDesign.nodeMeasure (D : ClassDRationalDesign) : Measure ℂ :=
  ENNReal.ofReal (1 / 2) •
    (pieceMeasure D.blocks.rowPieces + pieceMeasure D.blocks.colPieces)

theorem ClassDRationalDesign.potC_nodeMeasure (D : ClassDRationalDesign) (z : ℂ) :
    potC D.nodeMeasure z = -D.blocks.nodePot z := by
  have hr (p : Piece) (hp : p ∈ D.blocks.rowPieces) : 0 ≤ p.w ∧ p.lo ≤ p.hi := by
    rcases List.mem_append.mp hp with hp | hp
    · exact piece_valid_in_collection _ p hp
    · exact piece_valid_in_collection _ p hp
  have hc (p : Piece) (hp : p ∈ D.blocks.colPieces) : 0 ≤ p.w ∧ p.lo ≤ p.hi := by
    rcases List.mem_append.mp hp with hp | hp
    · exact piece_valid_in_collection _ p hp
    · exact piece_valid_in_collection _ p hp
  have he : (∫ t, elog z t ∂D.nodeMeasure) = -potC D.nodeMeasure z := by
    unfold elog potC
    rw [integral_neg]
  rw [ClassDRationalDesign.nodeMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul,
    integral_add_measure (integrable_elog_pieces _ z fun p hp => (hr p hp).2)
      (integrable_elog_pieces _ z fun p hp => (hc p hp).2),
    integral_elog_pieces _ z hr, integral_elog_pieces _ z hc] at he
  unfold BlockGeom.nodePot ClassDRationalDesign.nodeMeasure
  linarith

/-- For the equal-density row and column grids used by the physical trial,
the average of their separate node energies is the energy of that node measure. -/
theorem ClassDRationalDesign.nodeEnergy_eq (D : ClassDRationalDesign)
    (h : pieceMeasure D.blocks.rowPieces = pieceMeasure D.blocks.colPieces) :
    D.blocks.nodeEnergy = -energyC D.nodeMeasure := by
  have hr (p : Piece) (hp : p ∈ D.blocks.rowPieces) : 0 ≤ p.w ∧ p.lo ≤ p.hi := by
    rcases List.mem_append.mp hp with hp | hp
    · exact piece_valid_in_collection _ p hp
    · exact piece_valid_in_collection _ p hp
  have hc (p : Piece) (hp : p ∈ D.blocks.colPieces) : 0 ≤ p.w ∧ p.lo ≤ p.hi := by
    rcases List.mem_append.mp hp with hp | hp
    · exact piece_valid_in_collection _ p hp
    · exact piece_valid_in_collection _ p hp
  have heR := energyC_pieceMeasure D.blocks.rowPieces hr
  have heC := energyC_pieceMeasure D.blocks.colPieces hc
  rw [← h] at heC
  have hnode : D.nodeMeasure = pieceMeasure D.blocks.rowPieces := by
    unfold nodeMeasure
    rw [← h, smul_add, ← add_smul]
    rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  rw [hnode]
  change (selfEnergy D.blocks.rowPieces + selfEnergy D.blocks.colPieces) / 2 = _
  linarith

namespace ClassDRationalDesign

theorem exists_nodeBound (D : ClassDRationalDesign) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ j, ((D.blocks.common.block j).v : ℝ) ≤ B) ∧
      (∀ j, ((D.blocks.row.block j).v : ℝ) ≤ B) ∧
      (∀ j, ((D.blocks.column.block j).v : ℝ) ≤ B) := by
  let b (K : BlockCollection) : ℝ := ∑ j, ((K.block j).v : ℝ)
  have h0 (K : BlockCollection) (j : Fin K.n) : (0 : ℝ) ≤ (K.block j).v :=
    by exact_mod_cast (K.block j).hu.trans (K.block j).huv.le
  have hs (K : BlockCollection) : 0 ≤ b K := Finset.sum_nonneg fun j _ => h0 K j
  have hb (K : BlockCollection) (j : Fin K.n) : ((K.block j).v : ℝ) ≤ b K :=
    Finset.single_le_sum (fun k _ => h0 K k) (Finset.mem_univ j)
  refine ⟨b D.blocks.common + b D.blocks.row + b D.blocks.column,
    add_nonneg (add_nonneg (hs _) (hs _)) (hs _), ?_, ?_, ?_⟩
  · intro j
    linarith [hb D.blocks.common j, hs D.blocks.row, hs D.blocks.column]
  · intro j
    linarith [hb D.blocks.row j, hs D.blocks.common, hs D.blocks.column]
  · intro j
    linarith [hb D.blocks.column j, hs D.blocks.common, hs D.blocks.row]

private theorem normalizedNode_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (fun a : ℕ => (a : ℂ) / (n : ℂ)) := by
  have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  intro a b hab
  exact_mod_cast (div_left_inj' h0).mp hab

/-- The fixed-node Vandermonde factor has the two separate grid energies. -/
theorem full_vand_log_bound (D : ClassDRationalDesign) {n : ℕ} (hn : 0 < n)
    {B : ℝ} (hB : 0 ≤ B)
    (hBc : ∀ j, ((D.blocks.common.block j).v : ℝ) ≤ B)
    (hBr : ∀ j, ((D.blocks.row.block j).v : ℝ) ≤ B)
    (hBq : ∀ j, ((D.blocks.column.block j).v : ℝ) ≤ B) :
    let x : ℕ → ℂ := fun a => (a : ℂ) / (n : ℂ)
    Real.log (absVand x (D.blocks.geometry n).rows * absVand x (D.blocks.geometry n).cols) ≤
      -(n : ℝ) ^ 2 * D.blocks.nodeEnergy + D.blocks.E4 n B / 2 := by
  dsimp only
  let x : ℕ → ℂ := fun a => (a : ℂ) / (n : ℂ)
  have hx : Function.Injective x := normalizedNode_injective hn
  rw [Real.log_mul (absVand_pos hx _).ne' (absVand_pos hx _).ne']
  have hh := D.blocks.as_hyp hn hB hBc hBr hBq
  simp only [elog, Finset.sum_neg_distrib] at hh
  rw [← two_log_absVand hx (D.blocks.geometry n).rows,
    ← two_log_absVand hx (D.blocks.geometry n).cols] at hh
  linarith

/-- The full-grid derivative uses the punctured potential at the probe itself. -/
theorem full_probe_log_bound (D : ClassDRationalDesign) {n : ℕ} (hn : 0 < n)
    {B : ℝ} (hB : 0 ≤ B)
    (hBc : ∀ j, ((D.blocks.common.block j).v : ℝ) ≤ B)
    (hBr : ∀ j, ((D.blocks.row.block j).v : ℝ) ≤ B)
    (hBq : ∀ j, ((D.blocks.column.block j).v : ℝ) ≤ B)
    {a : ℕ} (ha : a ∈ (D.blocks.geometry n).C) :
    let x : ℕ → ℂ := fun j => (j : ℂ) / (n : ℂ);
    -Real.log (nodeDerivAbs x (D.blocks.geometry n).rows a *
       nodeDerivAbs x (D.blocks.geometry n).cols a) ≤
      -(2 * n : ℝ) * potC D.nodeMeasure (x a) + D.blocks.E3 n B := by
  dsimp only
  let x : ℕ → ℂ := fun a => (a : ℂ) / (n : ℂ)
  have hx : Function.Injective x := normalizedNode_injective hn
  rw [Real.log_mul (nodeDerivAbs_pos hx _ _).ne' (nodeDerivAbs_pos hx _ _).ne',
    log_nodeDerivAbs hx, log_nodeDerivAbs hx, D.potC_nodeMeasure]
  have hh := D.blocks.rs_hyp hn hB hBc hBr hBq
    (Finset.mem_union_left _ ha) (Finset.mem_union_left _ ha)
  simp only [elog, Finset.sum_neg_distrib] at hh
  linarith

/-- The full-grid free-point envelope keeps the source tail term linear in
the physical imaginary part. -/
theorem full_free_log_bound (D : ClassDRationalDesign) {n : ℕ} (hn : 0 < n)
    {B : ℝ} (hB : 0 ≤ B)
    (hBc : ∀ j, ((D.blocks.common.block j).v : ℝ) ≤ B)
    (hBr : ∀ j, ((D.blocks.row.block j).v : ℝ) ≤ B)
    (hBq : ∀ j, ((D.blocks.column.block j).v : ℝ) ≤ B)
    {a₀ m₀ : ℝ} (ha₀ : 1 ≤ a₀) (hm₀ : 0 < m₀) (z : ℂ)
    (hz : m₀ ≤ -z.re) (ht : ‖z‖ ≤ a₀ * n + 2 * |z.im|) :
    (∑ j ∈ (D.blocks.geometry n).rows, elog (z / (n : ℂ)) ((j : ℂ) / (n : ℂ))) +
      (∑ j ∈ (D.blocks.geometry n).cols, elog (z / (n : ℂ)) ((j : ℂ) / (n : ℂ))) ≤
        -(2 * n : ℝ) * potC D.nodeMeasure (z / (n : ℂ)) +
          D.blocks.E1 n B a₀ m₀ + D.blocks.E2 * |z.im| / n := by
  rw [D.potC_nodeMeasure]
  convert D.blocks.ps_hyp hn hB hBc hBr hBq hm₀ ha₀ z hz ht using 1 <;> ring

private theorem normalizedNode_log_abs_le {n a b : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 ≤ B)
    (ha : (a : ℝ) ≤ B * n) (hb : (b : ℝ) ≤ B * n) :
    |Real.log ‖(a : ℂ) / (n : ℂ) - (b : ℂ) / (n : ℂ)‖| ≤
      Real.log (n : ℝ) + Real.log (1 + B) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn₁
  have hlogB : 0 ≤ Real.log (1 + B) := Real.log_nonneg (by linarith)
  by_cases h : a = b
  · subst b
    simpa using add_nonneg hlogn hlogB
  have hd : ‖(a : ℂ) / (n : ℂ) - (b : ℂ) / (n : ℂ)‖ = |(a : ℝ) - b| / n := by
    rw [← sub_div, norm_div, show (a : ℂ) - (b : ℂ) = ((↑((a : ℝ) - (b : ℝ))) : ℂ) by simp,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  have hmin : (1 : ℝ) ≤ |(a : ℝ) - b| := by
    rcases lt_or_gt_of_ne h with hab | hba
    · have h' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h' : (b : ℝ) + 1 ≤ a := by exact_mod_cast hba
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hmax : |(a : ℝ) - b| ≤ B * n := by
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) a],
      by linarith [Nat.cast_nonneg (α := ℝ) b]⟩
  have hl := Real.log_le_log (by positivity : 0 < 1 / (n : ℝ))
    (div_le_div_of_nonneg_right hmin hn'.le)
  have hu := Real.log_le_log (by positivity : 0 < |(a : ℝ) - b| / n)
    (show |(a : ℝ) - b| / n ≤ 1 + B from (div_le_iff₀ hn').2 (by nlinarith))
  rw [Real.log_div one_ne_zero hn'.ne', Real.log_one, zero_sub] at hl
  rw [hd, abs_le]
  constructor <;> linarith

private theorem normalizedFree_log_abs_le {n j : ℕ} (hn : 0 < n) {B a₀ m₀ : ℝ}
    (hB : 0 ≤ B) (ha₀ : 1 ≤ a₀) (hm₀ : 0 < m₀) (hj : (j : ℝ) ≤ B * n)
    (z : ℂ) (hz : m₀ ≤ -z.re) (ht : ‖z‖ ≤ a₀ * n + 2 * |z.im|) :
    |Real.log ‖z / (n : ℂ) - (j : ℂ) / (n : ℂ)‖| ≤
      Real.log (n : ℝ) + |Real.log m₀| + Real.log (1 + a₀ + B) + |z.im| / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn₁
  have hlogB : 0 ≤ Real.log (1 + a₀ + B) := Real.log_nonneg (by linarith)
  have hdim : 0 ≤ |z.im| / n := div_nonneg (abs_nonneg _) hn'.le
  have hd : ‖z / (n : ℂ) - (j : ℂ) / (n : ℂ)‖ = ‖z - (j : ℂ)‖ / n := by
    rw [← sub_div, norm_div, Complex.norm_natCast]
  have hneg : (z - (j : ℂ)).re ≤ -m₀ := by
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hlo : m₀ ≤ ‖z - (j : ℂ)‖ := by
    apply le_trans _ (Complex.abs_re_le_norm _)
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hhi : ‖z - (j : ℂ)‖ ≤ (a₀ + B) * n + 2 * |z.im| := by
    have hnorm := norm_sub_le z (j : ℂ)
    rw [Complex.norm_natCast] at hnorm
    linarith
  have h₁ := Real.log_le_log (div_pos hm₀ hn')
    (div_le_div_of_nonneg_right hlo hn'.le)
  rw [Real.log_div hm₀.ne' hn'.ne'] at h₁
  have h₂a : ‖z - (j : ℂ)‖ / n ≤ (1 + a₀ + B) + (1 + a₀ + B) * (|z.im| / n) := by
    apply (div_le_iff₀ hn').2
    have hmul := mul_le_mul_of_nonneg_right (show 2 ≤ 1 + a₀ + B by linarith)
      (abs_nonneg z.im)
    calc
      _ ≤ (a₀ + B) * n + 2 * |z.im| := hhi
      _ ≤ (1 + a₀ + B) * n + (1 + a₀ + B) * |z.im| := by nlinarith
      _ = _ := by field_simp <;> ring
  have h₂ := Real.log_le_log (div_pos (hm₀.trans_le hlo) hn') h₂a
  have he : (1 + a₀ + B) + (1 + a₀ + B) * (|z.im| / n) =
      (1 + a₀ + B) * (1 + |z.im| / n) := by ring
  rw [he, Real.log_mul (by linarith) (by linarith)] at h₂
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + |z.im| / n by linarith)
  rw [hd, abs_le]
  constructor <;> linarith [abs_nonneg (Real.log m₀), neg_abs_le (Real.log m₀)]

/-- Normalizing the actual full or initially deleted member changes the
fixed-node energy factor only by the bounded-deletion log error. -/
theorem member_vand_log_bound (D : ClassDRationalDesign) (i : D.familyOf.ι)
    {n : ℕ} (hs : D.toClassDDesign.nativeScale i = n) (hn : 0 < n)
    {B : ℝ} (hB : 0 ≤ B)
    (hBc : ∀ j, ((D.blocks.common.block j).v : ℝ) ≤ B)
    (hBr : ∀ j, ((D.blocks.row.block j).v : ℝ) ≤ B)
    (hBq : ∀ j, ((D.blocks.column.block j).v : ℝ) ≤ B) :
    let x : ℕ → ℂ := fun j => (j : ℂ) / (n : ℂ)
    let E := Real.log (n : ℝ) + Real.log (1 + B)
    Real.log (absVand x (D.toClassDDesign.rows i) * absVand x (D.toClassDDesign.cols i)) ≤
      -(n : ℝ) ^ 2 * D.blocks.nodeEnergy + D.blocks.C4 B * n * (1 + Real.log (1 + n)) / 2 +
        ((D.blocks.geometry n).rows.card + (D.blocks.geometry n).cols.card : ℝ) *
          (D.toClassDDesign.deleted i).card * E := by
  dsimp only
  let x : ℕ → ℂ := fun j => (j : ℂ) / (n : ℂ)
  let S := D.toClassDDesign.deleted i
  let R := (D.blocks.geometry n).rows
  let C := (D.blocks.geometry n).cols
  let E := Real.log (n : ℝ) + Real.log (1 + B)
  have hg : D.geometry i.1 = D.blocks.geometry n :=
    (D.geometry_eq _).trans (congrArg D.blocks.geometry hs)
  have hR : D.toClassDDesign.rows i = R \ S := by
    rw [D.toClassDDesign.rows_eq_sdiff, hg]
  have hC : D.toClassDDesign.cols i = C \ S := by
    rw [D.toClassDDesign.cols_eq_sdiff, hg]
  have hS : S ⊆ (D.blocks.geometry n).C := by
    change (D.geometry i.1).C \ D.toClassDDesign.common i ⊆ _
    rw [hg]
    exact Finset.sdiff_subset
  have hSR : S ⊆ R := fun j hj => Finset.mem_union_left _ (hS hj)
  have hSC : S ⊆ C := fun j hj => Finset.mem_union_left _ (hS hj)
  have hRbd : ∀ j ∈ R, (j : ℝ) ≤ B * n := by
    intro j hj
    rcases D.blocks.mem_rows_cases n j hj with hj | hj
    · exact BlockGeom.node_lt_bound D.blocks.common n j hBc hj
    · exact BlockGeom.node_lt_bound D.blocks.row n j hBr hj
  have hCbd : ∀ j ∈ C, (j : ℝ) ≤ B * n := by
    intro j hj
    rcases D.blocks.mem_cols_cases n j hj with hj | hj
    · exact BlockGeom.node_lt_bound D.blocks.common n j hBc hj
    · exact BlockGeom.node_lt_bound D.blocks.column n j hBq hj
  have hE : 0 ≤ E :=
    add_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Real.log_nonneg (by linarith))
  have hx : Function.Injective x := normalizedNode_injective hn
  have hr := abs_double_sum_sdiff_sub_sum R S hSR (fun a b => Real.log ‖x a - x b‖) E hE
    (fun a ha b hb => normalizedNode_log_abs_le hn hB (hRbd a ha) (hRbd b hb))
  have hc := abs_double_sum_sdiff_sub_sum C S hSC (fun a b => Real.log ‖x a - x b‖) E hE
    (fun a ha b hb => normalizedNode_log_abs_le hn hB (hCbd a ha) (hCbd b hb))
  rw [← two_log_absVand hx, ← two_log_absVand hx] at hr hc
  have hfull := D.full_vand_log_bound hn hB hBc hBr hBq
  change Real.log (absVand x R * absVand x C) ≤
    -(n : ℝ) ^ 2 * D.blocks.nodeEnergy + D.blocks.E4 n B / 2 at hfull
  have hE4 := D.blocks.E4_le hn (D.blocks.nodeEnum n) hB
  change Real.log (absVand x (D.toClassDDesign.rows i) * absVand x (D.toClassDDesign.cols i)) ≤
    -(n : ℝ) ^ 2 * D.blocks.nodeEnergy + D.blocks.C4 B * n * (1 + Real.log (1 + n)) / 2 +
      ((R.card : ℝ) + C.card) * S.card * E
  rw [hR, hC, Real.log_mul (absVand_pos hx _).ne' (absVand_pos hx _).ne']
  rw [Real.log_mul (absVand_pos hx _).ne' (absVand_pos hx _).ne'] at hfull
  linarith [(abs_le.mp hr).2, (abs_le.mp hc).2]

/-- The free-particle bound through the actual bounded initial deletion.
The additional tail coefficient is exactly two times the deletion depth. -/
theorem member_free_log_bound (D : ClassDRationalDesign) (i : D.familyOf.ι)
    {n : ℕ} (hs : D.toClassDDesign.nativeScale i = n) (hn : 0 < n)
    {B : ℝ} (hB : 0 ≤ B)
    (hBc : ∀ j, ((D.blocks.common.block j).v : ℝ) ≤ B)
    (hBr : ∀ j, ((D.blocks.row.block j).v : ℝ) ≤ B)
    (hBq : ∀ j, ((D.blocks.column.block j).v : ℝ) ≤ B)
    {a₀ m₀ : ℝ} (ha₀ : 1 ≤ a₀) (hm₀ : 0 < m₀) (z : ℂ)
    (hz : m₀ ≤ -z.re) (ht : ‖z‖ ≤ a₀ * n + 2 * |z.im|)
    (hdepth : (D.toClassDDesign.deleted i).card ≤ D.depthBound) :
    let u : ℂ := z / (n : ℂ)
    let x : ℕ → ℂ := fun j => (j : ℂ) / (n : ℂ)
    (∑ j ∈ D.toClassDDesign.rows i, elog u (x j)) +
      (∑ j ∈ D.toClassDDesign.cols i, elog u (x j)) ≤
    -(2 * n : ℝ) * potC D.nodeMeasure u + D.blocks.E1 n B a₀ m₀ +
      2 * D.depthBound * (Real.log (n : ℝ) + |Real.log m₀| + Real.log (1 + a₀ + B)) +
      (D.blocks.E2 + 2 * D.depthBound) * |z.im| / n := by
  dsimp only
  let S := D.toClassDDesign.deleted i
  let R := (D.blocks.geometry n).rows
  let C := (D.blocks.geometry n).cols
  let E := Real.log (n : ℝ) + |Real.log m₀| + Real.log (1 + a₀ + B)
  let g (j : ℕ) := elog (z / (n : ℂ)) ((j : ℂ) / (n : ℂ))
  have hg : D.geometry i.1 = D.blocks.geometry n :=
    (D.geometry_eq _).trans (congrArg D.blocks.geometry hs)
  have hR : D.toClassDDesign.rows i = R \ S := by
    rw [D.toClassDDesign.rows_eq_sdiff, hg]
  have hC : D.toClassDDesign.cols i = C \ S := by
    rw [D.toClassDDesign.cols_eq_sdiff, hg]
  have hS : S ⊆ (D.blocks.geometry n).C := by
    change (D.geometry i.1).C \ D.toClassDDesign.common i ⊆ _
    rw [hg]
    exact Finset.sdiff_subset
  have hSR : S ⊆ R := fun j hj => Finset.mem_union_left _ (hS hj)
  have hSC : S ⊆ C := fun j hj => Finset.mem_union_left _ (hS hj)
  have hm (j : ℕ) (hj : j ∈ S) : (j : ℝ) ≤ B * n :=
    BlockGeom.node_lt_bound D.blocks.common n j hBc (hS hj)
  have hlog (j : ℕ) (hj : j ∈ S) : |g j| ≤ E + |z.im| / n := by
    simpa only [g, E, elog, abs_neg] using normalizedFree_log_abs_le hn hB ha₀ hm₀ (hm j hj) z hz ht
  have h₁ := (abs_le.mp (abs_sum_sdiff_sub_sum R S hSR g _ hlog)).2
  have h₂ := (abs_le.mp (abs_sum_sdiff_sub_sum C S hSC g _ hlog)).2
  have hb := D.full_free_log_bound hn hB hBc hBr hBq ha₀ hm₀ z hz ht
  have hE : 0 ≤ E + |z.im| / n := by
    have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hlB : 0 ≤ Real.log (1 + a₀ + B) := Real.log_nonneg (by linarith)
    have hd := div_nonneg (abs_nonneg z.im) (Nat.cast_nonneg (α := ℝ) n)
    dsimp [E]
    linarith [abs_nonneg (Real.log m₀)]
  have hupper := mul_le_mul_of_nonneg_right (show (S.card : ℝ) ≤ D.depthBound by exact_mod_cast hdepth) hE
  rw [hR, hC]
  change (∑ j ∈ R \ S, g j) + (∑ j ∈ C \ S, g j) ≤ _
  change (∑ j ∈ R, g j) + (∑ j ∈ C, g j) ≤ _ at hb
  change _ ≤ -(2 * n : ℝ) * potC D.nodeMeasure (z / (n : ℂ)) + D.blocks.E1 n B a₀ m₀ +
    2 * D.depthBound * E + (D.blocks.E2 + 2 * D.depthBound) * |z.im| / n
  calc
    _ ≤ -(2 * n : ℝ) * potC D.nodeMeasure (z / (n : ℂ)) + D.blocks.E1 n B a₀ m₀ +
      D.blocks.E2 * |z.im| / n + 2 * (D.depthBound : ℝ) * (E + |z.im| / n) := by linarith
    _ = _ := by ring

theorem member_probe_log_bound (D : ClassDRationalDesign) (i : D.familyOf.ι)
    {n : ℕ} (hs : D.toClassDDesign.nativeScale i = n) (hn : 0 < n)
    {B : ℝ} (hB : 0 ≤ B)
    (hBc : ∀ j, ((D.blocks.common.block j).v : ℝ) ≤ B)
    (hBr : ∀ j, ((D.blocks.row.block j).v : ℝ) ≤ B)
    (hBq : ∀ j, ((D.blocks.column.block j).v : ℝ) ≤ B)
    (hdepth : (D.toClassDDesign.deleted i).card ≤ D.depthBound)
    {a : ℕ} (ha : a ∈ D.toClassDDesign.common i) :
    let x : ℕ → ℂ := fun j => (j : ℂ) / (n : ℂ);
    -Real.log (nodeDerivAbs x (D.toClassDDesign.rows i) a) -
      Real.log (nodeDerivAbs x (D.toClassDDesign.cols i) a) ≤
      -(2 * n : ℝ) * potC D.nodeMeasure (x a) + D.blocks.E3 n B +
        2 * D.depthBound * (Real.log (n : ℝ) + Real.log (1 + B)) := by
  dsimp only
  let x : ℕ → ℂ := fun j => (j : ℂ) / (n : ℂ)
  let S := D.toClassDDesign.deleted i
  let R := (D.blocks.geometry n).rows
  let C := (D.blocks.geometry n).cols
  let E := Real.log (n : ℝ) + Real.log (1 + B)
  let g (j : ℕ) := Real.log ‖x a - x j‖
  have hg : D.geometry i.1 = D.blocks.geometry n :=
    (D.geometry_eq _).trans (congrArg D.blocks.geometry hs)
  have hR : D.toClassDDesign.rows i = R \ S := by
    rw [D.toClassDDesign.rows_eq_sdiff, hg]
  have hC : D.toClassDDesign.cols i = C \ S := by
    rw [D.toClassDDesign.cols_eq_sdiff, hg]
  have hS : S ⊆ (D.blocks.geometry n).C := by
    change (D.geometry i.1).C \ D.toClassDDesign.common i ⊆ _
    rw [hg]
    exact Finset.sdiff_subset
  have hSR : S ⊆ R := fun j hj => Finset.mem_union_left _ (hS hj)
  have hSC : S ⊆ C := fun j hj => Finset.mem_union_left _ (hS hj)
  have ha' : a ∈ (D.blocks.geometry n).C := hg ▸ D.toClassDDesign.common_subset i ha
  have hm (j : ℕ) (hj : j ∈ (D.blocks.geometry n).C) : (j : ℝ) ≤ B * n :=
    BlockGeom.node_lt_bound D.blocks.common n j hBc hj
  have hlog (j : ℕ) (hj : j ∈ S) : |g j| ≤ E :=
    normalizedNode_log_abs_le hn hB (hm a ha') (hm j (hS hj))
  have h₁ := (abs_le.mp (abs_sum_sdiff_sub_sum R S hSR g E hlog)).1
  have h₂ := (abs_le.mp (abs_sum_sdiff_sub_sum C S hSC g E hlog)).1
  have hE : 0 ≤ E :=
    add_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Real.log_nonneg (by linarith))
  have hupper := mul_le_mul_of_nonneg_right (show (S.card : ℝ) ≤ D.depthBound by exact_mod_cast hdepth) hE
  have hx : Function.Injective x := normalizedNode_injective hn
  have hb := D.full_probe_log_bound hn hB hBc hBr hBq ha'
  dsimp only at hb
  rw [Real.log_mul (nodeDerivAbs_pos hx _ _).ne' (nodeDerivAbs_pos hx _ _).ne',
    log_nodeDerivAbs hx, log_nodeDerivAbs hx] at hb
  rw [hR, hC, log_nodeDerivAbs hx, log_nodeDerivAbs hx]
  change -(∑ j ∈ R \ S, g j) - (∑ j ∈ C \ S, g j) ≤ _
  change -((∑ j ∈ R, g j) + ∑ j ∈ C, g j) ≤ _ at hb
  change _ ≤ -(2 * n : ℝ) * potC D.nodeMeasure (x a) + D.blocks.E3 n B + 2 * D.depthBound * E
  linarith

end ClassDRationalDesign

namespace ClassDRationalDesign

noncomputable def simpleWeight (D : ClassDRationalDesign) (j : Fin D.poleCount) : ℂ :=
  if (D.pole j).order = 1 then (D.pole j).weight else 0

theorem simpleWeight_sum (D : ClassDRationalDesign) : ∑ j, D.simpleWeight j = 0 := by
  have h := congrArg (fun q : ℚ => (q : ℂ)) D.pole_balance
  simpa only [Rat.cast_sum, Rat.cast_zero, apply_ite, simpleWeight] using h

def higherOrders (D : ClassDRationalDesign) : Finset (Fin D.poleCount) :=
  Finset.univ.filter fun j => 2 ≤ (D.pole j).order

noncomputable def periodicTerm (D : ClassDRationalDesign) (z : ℂ) (m : ℤ) : ℂ :=
  balancedPoleTerm D.simpleWeight (fun j => ((D.pole j).offset : ℝ)) z m -
    ∑ j ∈ D.higherOrders, ((D.pole j).weight : ℂ) *
      (1 / ((z + ((D.pole j).offset : ℝ)) + (m : ℂ)) ^ (D.pole j).order)

/-- The same periodic rational increments in bilateral cotangent form. -/
noncomputable def periodicSource (D : ClassDRationalDesign) (z : ℂ) : ℂ :=
  balancedPoleClosed D.simpleWeight (fun j => ((D.pole j).offset : ℝ)) z -
    ∑ j ∈ D.higherOrders, ((D.pole j).weight : ℂ) *
      higherPoleClosed ((D.pole j).order - 2) (z + ((D.pole j).offset : ℝ))

private theorem order_of_mem_higherOrders (D : ClassDRationalDesign) {j : Fin D.poleCount}
    (hj : j ∈ D.higherOrders) : 2 ≤ (D.pole j).order := (Finset.mem_filter.mp hj).2

theorem periodicTerm_eq (D : ClassDRationalDesign) (z : ℂ) (m : ℤ) :
    D.periodicTerm z m =
      -∑ j, ((D.pole j).weight : ℂ) /
        (z + (m : ℂ) + ((D.pole j).offset : ℝ)) ^ (D.pole j).order := by
  unfold periodicTerm balancedPoleTerm higherOrders
  rw [Finset.sum_filter, sub_eq_add_neg, ← neg_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hj := (D.pole j).order_pos
  by_cases h : (D.pole j).order = 1
  · simp [simpleWeight, h]
  · have h' : 2 ≤ (D.pole j).order := by omega
    simp [simpleWeight, h, h', mul_one_div]
    congr 2 <;> ring

private theorem summable_higher_terms (D : ClassDRationalDesign) (z : ℂ)
    (j : Fin D.poleCount) (hj : j ∈ D.higherOrders) :
    Summable (fun m : ℤ => ((D.pole j).weight : ℂ) *
      (1 / ((z + ((D.pole j).offset : ℝ)) + (m : ℂ)) ^ (D.pole j).order)) :=
  (summable_higherPoleSeries _ (D.order_of_mem_higherOrders hj) _).mul_left _

theorem summable_periodicTerm (D : ClassDRationalDesign) (z : ℂ) :
    Summable (D.periodicTerm z) :=
  (summable_balancedPoleTerm D.simpleWeight _ D.simpleWeight_sum z).sub
    (summable_sum fun j hj => D.summable_higher_terms z j hj)

theorem tsum_periodicTerm_eq_source (D : ClassDRationalDesign) {z : ℂ} (hz : z.im ≠ 0) :
    (∑' m : ℤ, D.periodicTerm z m) = D.periodicSource z := by
  have hfree (j : Fin D.poleCount) :
      z + (((D.pole j).offset : ℝ) : ℂ) ∈ Complex.integerComplement := by
    intro hmem
    obtain ⟨m, hm⟩ := (by simpa [Complex.integerComplement] using hmem :
      ∃ m : ℤ, (m : ℂ) = z + (((D.pole j).offset : ℝ) : ℂ))
    apply hz
    have he := congrArg Complex.im hm
    simpa using he.symm
  simp only [periodicTerm, periodicSource]
  rw [(summable_balancedPoleTerm D.simpleWeight _ D.simpleWeight_sum z).tsum_sub
    (summable_sum fun j hj => D.summable_higher_terms z j hj),
    balancedPoleSeries_eq_cot _ _ D.simpleWeight_sum hfree,
    Summable.tsum_finsetSum (fun j hj => D.summable_higher_terms z j hj)]
  change balancedPoleClosed _ _ _ - _ = _
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have he : (D.pole j).order - 2 + 2 = (D.pole j).order :=
    Nat.sub_add_cancel (D.order_of_mem_higherOrders hj)
  rw [tsum_mul_left, ← higherPoleSeries_eq_closed ((D.pole j).order - 2) (by simpa using hz), he]
  rfl

noncomputable def sourceBound (D : ClassDRationalDesign) (κ : ℝ) : ℝ :=
  Real.pi * (∑ j, ‖D.simpleWeight j‖) / κ +
    ∑ j ∈ D.higherOrders, ‖((D.pole j).weight : ℂ)‖ * higherPoleK ((D.pole j).order - 2) κ

theorem norm_periodicSource_le (D : ClassDRationalDesign) {κ : ℝ} (hκ : 0 < κ) {z : ℂ}
    (hsin : ∀ j, κ * Real.exp (Real.pi * |z.im|) ≤
      ‖Complex.sin ((Real.pi : ℂ) * (z + ((D.pole j).offset : ℝ)))‖) :
    ‖D.periodicSource z‖ ≤ D.sourceBound κ * Real.exp (-(2 * Real.pi * |z.im|)) := by
  unfold periodicSource sourceBound
  rw [add_mul, Finset.sum_mul]
  refine (norm_sub_le _ _).trans (add_le_add
    (norm_balancedPoleClosed_le _ _ D.simpleWeight_sum hκ hsin) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hh := norm_higherPoleClosed_le ((D.pole j).order - 2) hκ
    (z := z + (((D.pole j).offset : ℝ) : ℂ)) (by simpa using hsin j)
  simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using hh

open CatalanLambda.Decay (contL rayI) in
private theorem contL_periodicTerm (D : ClassDRationalDesign) {x φ : ℝ}
    (hx : x < 0) (hφ₁ : Real.pi / 2 < φ) (hφ₂ : φ < Real.pi) (a b : ℕ)
    (m : ℤ) (hclear : ∀ j, -(m : ℝ) - ((D.pole j).offset : ℝ) ≠ x) :
    contL x φ (fun z => D.periodicTerm z m * ((z - (a : ℂ))⁻¹ * (z - (b : ℂ))⁻¹)) =
      ∑ j, -((D.pole j).weight : ℂ) *
        contL x φ (gPole ((D.pole j).order - 1)
          (-(m : ℝ) - ((D.pole j).offset : ℝ)) a b) := by
  have ha : x < (a : ℝ) := hx.trans_le (Nat.cast_nonneg a)
  have hb : x < (b : ℝ) := hx.trans_le (Nat.cast_nonneg b)
  have h₀ : 0 < φ := by linarith [Real.pi_pos]
  rw [← contL_sum_gPole Finset.univ _ _ _ (fun j _ => hclear j) ha.ne.symm
    hb.ne.symm (Real.sin_pos_of_pos_of_lt_pi h₀ hφ₂).ne']
  congr 1
  funext z
  rw [D.periodicTerm_eq, ← Finset.sum_neg_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  have horder := Nat.sub_add_cancel (D.pole j).order_pos
  have hden :
      z - (((-(m : ℝ) - ((D.pole j).offset : ℝ)) : ℝ) : ℂ) =
        z + (m : ℂ) + (((D.pole j).offset : ℝ) : ℂ) := by
    push_cast
    ring
  simp only [gPole, horder, hden, neg_div, div_eq_mul_inv, inv_pow, mul_assoc]
  push_cast
  ring

/-- At each nonnegative lattice index the left-closing contour picks exactly
the cosets left of the crossing. The integrand sign cancels the contour's
residue sign. -/
theorem contL_periodicTerm_nat (D : ClassDRationalDesign) {x φ : ℝ}
    (hx : x < 0) (hφ₁ : Real.pi / 2 < φ) (hφ₂ : φ < Real.pi) (a b m : ℕ)
    (hclear : ∀ j, -(m : ℝ) - ((D.pole j).offset : ℝ) ≠ x) :
    CatalanLambda.Decay.contL x φ (fun z =>
      D.periodicTerm z (m : ℤ) * ((z - (a : ℂ))⁻¹ * (z - (b : ℂ))⁻¹)) =
      (2 * Real.pi * Complex.I) * ∑ j, if -(m : ℝ) - ((D.pole j).offset : ℝ) < x
        then ((D.pole j).atom a b m : ℂ) else 0 := by
  have ha : x < (a : ℝ) := hx.trans_le (Nat.cast_nonneg a)
  have hb : x < (b : ℝ) := hx.trans_le (Nat.cast_nonneg b)
  rw [D.contL_periodicTerm hx hφ₁ hφ₂ a b (m : ℤ) (by simpa using hclear), Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  let p := D.pole j
  let t : ℝ := -(m : ℝ) - (p.offset : ℝ)
  have hp : 0 < (p.offset : ℝ) := by exact_mod_cast p.offset_pos
  have ht : t < 0 := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hta : t ≠ (a : ℝ) := (ht.trans_le (Nat.cast_nonneg a)).ne
  have htb : t ≠ (b : ℝ) := (ht.trans_le (Nat.cast_nonneg b)).ne
  have htc : t ≠ x := hclear j
  change -(p.weight : ℂ) *
      CatalanLambda.Decay.contL x φ (gPole (p.order - 1) t a b) =
      (2 * Real.pi * Complex.I) * (if t < x then (p.atom a b m : ℂ) else 0)
  rw [contL_gPole (p.order - 1) t a b x φ hφ₁ hφ₂ htc ha hb]
  by_cases h : t < x
  · simp only [if_pos h]
    have hnorm := normalized_kernel_atom (p.order - 1) hp a b m
    rw [Nat.sub_add_cancel p.order_pos] at hnorm
    have hderiv := poleKernel_iteratedDeriv (p.order - 1) (a : ℝ) (b : ℝ) hta htb
    simp only [t, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_natCast] at hderiv
    rw [hderiv]
    unfold ClassDPole.atom
    rw [Complex.ofReal_mul]
    push_cast at *
    rw [← hnorm]
    ring
  · simp only [if_neg h, mul_zero]

theorem contL_periodicTerm_neg (D : ClassDRationalDesign) {x φ : ℝ}
    (hx : x < 0) (hφ₁ : Real.pi / 2 < φ) (hφ₂ : φ < Real.pi) (a b : ℕ)
    (m : ℤ) (hm : m < 0) :
    CatalanLambda.Decay.contL x φ (fun z =>
      D.periodicTerm z m * ((z - (a : ℂ))⁻¹ * (z - (b : ℂ))⁻¹)) = 0 := by
  have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
  have hright (j : Fin D.poleCount) : x < -(m : ℝ) - ((D.pole j).offset : ℝ) := by
    have hh : ((D.pole j).offset : ℝ) ≤ 1 := by exact_mod_cast (D.pole j).offset_le
    linarith
  rw [D.contL_periodicTerm hx hφ₁ hφ₂ a b m (fun j => (hright j).ne')]
  apply Finset.sum_eq_zero
  intro j _
  rw [contL_gPole _ _ _ _ _ _ hφ₁ hφ₂ (hright j).ne'
    (hx.trans_le (Nat.cast_nonneg _)) (hx.trans_le (Nat.cast_nonneg _)),
    if_neg (not_lt_of_gt (hright j)), mul_zero]

open CatalanLambda.Decay (rayPt kap2 kap2_pos norm_inv_rayPt_le) in
private theorem periodicTerm_ray_majorant (D : ClassDRationalDesign) {x θ d : ℝ}
    (hθ : Real.sin θ ≠ 0)
    (hclear : ∀ (m : ℤ) j, -(m : ℝ) - ((D.pole j).offset : ℝ) ≠ x)
    (hd : ∀ m : ℤ, -(m : ℝ) - d ≠ x) :
    ∃ B : ℤ → ℝ, Summable B ∧
      ∀ (m : ℤ) (t : ℝ), 0 ≤ t → ‖D.periodicTerm (rayPt x θ t) m‖ ≤ B m := by
  let K := Real.sqrt (kap2 θ)
  have hK : 0 < K := Real.sqrt_pos.mpr (kap2_pos hθ)
  let low (j : Fin D.poleCount) (m : ℤ) : ℝ :=
    ‖D.simpleWeight j‖ * (‖((x : ℂ) + (m : ℂ) + (((D.pole j).offset : ℝ) : ℂ))⁻¹ -
      ((x : ℂ) + (m : ℂ) + (d : ℂ))⁻¹‖ / K ^ 2)
  let high (j : Fin D.poleCount) (m : ℤ) : ℝ :=
    ‖((D.pole j).weight : ℂ)‖ *
      (‖1 / (((x : ℂ) + (((D.pole j).offset : ℝ) : ℂ)) + (m : ℂ)) ^ (D.pole j).order‖ /
        K ^ (D.pole j).order)
  refine ⟨fun m => (∑ j, low j m) + ∑ j ∈ D.higherOrders, high j m, ?_, ?_⟩
  · apply Summable.add (summable_sum fun j _ => ?_) (summable_sum fun j hj => ?_)
    · have hh := (CatalanCore.Decay.summable_pair_int (x : ℂ)
        ((D.pole j).offset : ℝ) d).norm
      simpa only [low, one_div] using (hh.div_const (K ^ 2)).mul_left ‖D.simpleWeight j‖
    · have hh := (summable_higherPoleSeries _ (D.order_of_mem_higherOrders hj)
        ((x : ℂ) + (((D.pole j).offset : ℝ) : ℂ))).norm
      exact (hh.div_const _).mul_left _
  · intro m t ht
    set z := rayPt x θ t
    have shift (s : ℝ) (u : ℂ) :
        u - (((-(m : ℝ) - s) : ℝ) : ℂ) = u + (m : ℂ) + (s : ℂ) := by
      push_cast
      ring
    unfold periodicTerm
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [balancedPoleTerm_pair _ _ D.simpleWeight_sum z (d : ℂ) m, norm_neg]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hh := CatalanCore.Frame.norm_D_ray_le (-(m : ℝ) - ((D.pole j).offset : ℝ))
        (-(m : ℝ) - d) (hclear m j) (hd m) hθ ht
      rw [shift, shift, shift, shift] at hh
      simpa only [low, one_div, z] using hh
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      let s : ℝ := (D.pole j).offset
      let p : ℝ := -(m : ℝ) - s
      let k := (D.pole j).order
      have hp : p ≠ x := hclear m j
      have hxp : 0 < |x - p| := abs_pos.mpr (sub_ne_zero.mpr hp.symm)
      have hl := (norm_inv_rayPt_le p hp hθ ht).trans
        (one_div_le_one_div_of_le (show 0 < K * |x - p| by positivity)
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht) hK.le))
      have hh := pow_le_pow_left₀ (norm_nonneg _) hl k
      rw [← norm_pow, inv_pow, div_pow, one_pow, mul_pow] at hh
      have hnorm : ‖(x : ℂ) - (p : ℂ)‖ = |x - p| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [← hnorm, ← norm_pow] at hh
      simp only [p, shift] at hh
      simpa only [high, s, k, z, add_right_comm, one_div, norm_inv,
        div_eq_mul_inv, mul_inv_rev, mul_comm, one_mul, mul_one] using hh

open CatalanLambda.Decay (rayI rayPt kap2 kap2_pos norm_inv_rayPt_le integrableOn_invsq) in
private theorem rayI_periodicTerm_hasSum (D : ClassDRationalDesign) {x θ d : ℝ} (hx : x < 0)
    (hθ : Real.sin θ ≠ 0) (a b : ℕ)
    (hclear : ∀ (m : ℤ) j, -(m : ℝ) - ((D.pole j).offset : ℝ) ≠ x)
    (hd : ∀ m : ℤ, -(m : ℝ) - d ≠ x) :
    HasSum (fun m : ℤ => rayI x θ (fun z =>
      D.periodicTerm z m * ((z - (a : ℂ))⁻¹ * (z - (b : ℂ))⁻¹)))
      (rayI x θ (fun z => D.periodicSource z * ((z - (a : ℂ))⁻¹ * (z - (b : ℂ))⁻¹))) := by
  obtain ⟨B, hB, hpoint⟩ := D.periodicTerm_ray_majorant hθ hclear hd
  have hB0 (m : ℤ) : 0 ≤ B m := (norm_nonneg _).trans (hpoint m 0 le_rfl)
  let K := Real.sqrt (kap2 θ)
  have hK : 0 < K := Real.sqrt_pos.mpr (kap2_pos hθ)
  have hv (c : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      ‖(rayPt x θ t - (c : ℂ))⁻¹‖ ≤ 1 / (K * (-x + t)) := by
    have hc := hx.trans_le (Nat.cast_nonneg c)
    have hk := norm_inv_rayPt_le (c : ℝ) hc.ne' hθ ht
    rw [Complex.ofReal_natCast, abs_of_neg (sub_neg.mpr hc)] at hk
    apply hk.trans
    exact one_div_le_one_div_of_le (mul_pos hK (add_pos_of_pos_of_nonneg (neg_pos.mpr hx) ht))
      (mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) c]) hK.le)
  let f : ℝ → ℝ := fun t => (1 / K ^ 2) * (1 / (-x + t) ^ 2)
  unfold rayI
  apply hasSum_integral_of_dominated_convergence (fun m t => B m * f t)
  · intro m
    apply Measurable.aestronglyMeasurable
    simp only [periodicTerm_eq, rayPt]
    fun_prop
  · intro m
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    have ht' : 0 ≤ t := le_of_lt ht
    have hpos : 0 < 1 / (K * (-x + t)) :=
      one_div_pos.mpr (mul_pos hK (add_pos_of_pos_of_nonneg (neg_pos.mpr hx) ht'))
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    calc
      _ ≤ B m * ((1 / (K * (-x + t))) * (1 / (K * (-x + t)))) :=
        mul_le_mul (hpoint m t ht') (mul_le_mul (hv a t ht') (hv b t ht')
          (norm_nonneg _) hpos.le) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hB0 m)
      _ = _ := by dsimp [f]; field_simp
  · exact Filter.Eventually.of_forall fun t => hB.mul_right (f t)
  · simp_rw [tsum_mul_right]
    exact ((integrableOn_invsq (-x) (neg_pos.mpr hx)).const_mul (1 / K ^ 2)).const_mul _
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    have hi : (rayPt x θ t).im ≠ 0 := by
      simp only [rayPt, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.exp_ofReal_mul_I_im, zero_mul, add_zero, zero_add]
      exact mul_ne_zero ht.ne' hθ
    have hs := (D.summable_periodicTerm (rayPt x θ t)).hasSum
    rw [D.tsum_periodicTerm_eq_source hi] at hs
    exact (hs.mul_right _).mul_right _

/-- The first natural lattice index strictly to the left of a cleared crossing. -/
noncomputable def crossingCut (D : ClassDRationalDesign) (x : ℝ) (j : Fin D.poleCount) : ℕ :=
  ⌈-x - ((D.pole j).offset : ℝ)⌉₊

theorem crossingCut_le_iff (D : ClassDRationalDesign) (x : ℝ) (j : Fin D.poleCount) (m : ℕ)
    (hclear : -(m : ℝ) - ((D.pole j).offset : ℝ) ≠ x) :
    D.crossingCut x j ≤ m ↔ -(m : ℝ) - ((D.pole j).offset : ℝ) < x := by
  rw [crossingCut, Nat.ceil_le]
  constructor
  · intro h
    exact (show -(m : ℝ) - ((D.pole j).offset : ℝ) ≤ x by linarith).lt_of_ne hclear
  · intro h
    linarith

open CatalanLambda.Decay (contL rayI) in
theorem hasSum_crossing_residues (D : ClassDRationalDesign) {x φ : ℝ}
    (hx : x < 0) (hφ₁ : Real.pi / 2 < φ) (hφ₂ : φ < Real.pi) (a b : ℕ)
    (hclear : ∀ (m : ℤ) j, -(m : ℝ) - ((D.pole j).offset : ℝ) ≠ x) :
    HasSum (fun m : ℕ => ∑ j, if D.crossingCut x j ≤ m then ((D.pole j).atom a b m : ℂ) else 0)
      ((2 * Real.pi * Complex.I)⁻¹ * contL x φ (fun z =>
        D.periodicSource z * ((z - (a : ℂ))⁻¹ * (z - (b : ℂ))⁻¹))) := by
  have hφ₀ : 0 < φ := by linarith [Real.pi_pos]
  have hs := (Real.sin_pos_of_pos_of_lt_pi hφ₀ hφ₂).ne'
  have hs' : Real.sin (-φ) ≠ 0 := by
    rw [Real.sin_neg]
    exact neg_ne_zero.mpr hs
  have hhalf (m : ℤ) : -(m : ℝ) - (1 / 2 - x) ≠ x := by
    intro h
    have he : (((2 * m : ℤ) : ℝ)) = -1 := by push_cast; linarith
    have he' : 2 * m = (-1 : ℤ) := by exact_mod_cast he
    omega
  let f (m : ℤ) (z : ℂ) := D.periodicTerm z m * ((z - (a : ℂ))⁻¹ * (z - (b : ℂ))⁻¹)
  have hh := ((D.rayI_periodicTerm_hasSum hx hs' a b hclear hhalf).sub
    (D.rayI_periodicTerm_hasSum hx hs a b hclear hhalf)).mul_left
      ((2 * Real.pi * Complex.I : ℂ)⁻¹)
  have he (m : ℤ) (hm : m ∉ Set.range (Nat.cast : ℕ → ℤ)) :
      (2 * Real.pi * Complex.I)⁻¹ * (rayI x (-φ) (f m) - rayI x φ (f m)) = 0 := by
    have hm' : m < 0 := by
      by_contra h
      exact hm ⟨m.toNat, Int.toNat_of_nonneg (not_lt.mp h)⟩
    rw [← contL, D.contL_periodicTerm_neg hx hφ₁ hφ₂ a b m hm', mul_zero]
  have hnat := (Nat.cast_injective.hasSum_iff he).mpr hh
  apply hnat.congr_fun
  intro m
  have hm (j : Fin D.poleCount) : -(m : ℝ) - ((D.pole j).offset : ℝ) ≠ x := by
    simpa using hclear (m : ℤ) j
  have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h :
      (2 * Real.pi * Complex.I)⁻¹ * (rayI x (-φ) (f m) - rayI x φ (f m)) =
        ∑ j, if D.crossingCut x j ≤ m then ((D.pole j).atom a b m : ℂ) else 0 := by
    rw [← contL, D.contL_periodicTerm_nat hx hφ₁ hφ₂ a b m hm,
      ← mul_assoc, inv_mul_cancel₀ hπ, one_mul]
    simp only [D.crossingCut_le_iff x _ m (hm _)]
  first
  | exact h
  | exact h.symm

open CatalanLambda.Decay (contL) in
/-- Exact translated pairing in the physical source before deforming the
reference rays. The remaining finite terms retain their signed corrections. -/
theorem entry_eq_reference_contour (D : ClassDRationalDesign) (r a b : ℕ) {x φ : ℝ}
    (hx : x < 0) (hφ₁ : Real.pi / 2 < φ) (hφ₂ : φ < Real.pi)
    (hclear : ∀ (m : ℤ) j, -(m : ℝ) - ((D.pole j).offset : ℝ) ≠ x) :
    (D.entry r a b : ℂ) =
      (2 * Real.pi * Complex.I)⁻¹ * contL x φ (fun z =>
        D.periodicSource z * ((z - (a : ℂ))⁻¹ * (z - (b : ℂ))⁻¹)) +
      ∑ j, (((∑ k ∈ Finset.Ico ((D.pole j).head r) (D.crossingCut x j), (D.pole j).atom a b k) -
        ∑ k ∈ Finset.Ico (D.crossingCut x j) ((D.pole j).head r), (D.pole j).atom a b k : ℝ) : ℂ) := by
  have ht (j : Fin D.poleCount) :
      HasSum (fun m => if D.crossingCut x j ≤ m then ((D.pole j).atom a b m : ℂ) else 0)
        ((∑' k : ℕ, (D.pole j).atom a b (k + D.crossingCut x j) : ℝ) : ℂ) := by
    let c := D.crossingCut x j
    let f : ℕ → ℂ := fun m => if c ≤ m then ((D.pole j).atom a b m : ℂ) else 0
    have he (k : ℕ) : f (k + c) = ((D.pole j).atom a b (k + c) : ℂ) := by
      simp [f]
    have hf : Summable f := (summable_nat_add_iff c).mp
      (Summable.congr (Complex.summable_ofReal.mpr
        ((summable_nat_add_iff c).mpr ((D.pole j).summable_atom a b))) (fun k => (he k).symm))
    have hz : ∑ k ∈ Finset.range c, f k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp only [f, if_neg (not_le_of_gt (Finset.mem_range.mp hk))]
    have hs := hf.sum_add_tsum_nat_add c
    rw [hz, zero_add] at hs
    change HasSum f ((∑' k : ℕ, (D.pole j).atom a b (k + c) : ℝ) : ℂ)
    rw [Complex.ofReal_tsum, ← tsum_congr he, hs]
    exact hf.hasSum
  have hs := D.hasSum_crossing_residues hx hφ₁ hφ₂ a b hclear
  have he : ((2 * Real.pi * Complex.I)⁻¹ * contL x φ (fun z =>
        D.periodicSource z * ((z - (a : ℂ))⁻¹ * (z - (b : ℂ))⁻¹))) =
      ∑ j, ((∑' k : ℕ, (D.pole j).atom a b (k + D.crossingCut x j) : ℝ) : ℂ) := by
    rw [← hs.tsum_eq, Summable.tsum_finsetSum (fun j _ => (ht j).summable)]
    apply Finset.sum_congr rfl
    intro j _
    exact (ht j).tsum_eq
  rw [D.entry_eq_cut_tails r a b (D.crossingCut x), he, Complex.ofReal_add]
  simp only [Complex.ofReal_sum]

noncomputable def periodicMoment (D : ClassDRationalDesign) (a b : ℕ) (z : ℂ) : ℂ :=
  D.periodicSource z * ((z - (a : ℂ))⁻¹ * (z - (b : ℂ))⁻¹)

theorem periodicMoment_differentiableAt (D : ClassDRationalDesign) (a b : ℕ)
    {z : ℂ} (hz : ∀ j, Complex.sin ((Real.pi : ℂ) * (z + ((D.pole j).offset : ℝ))) ≠ 0)
    (ha : z ≠ (a : ℂ)) (hb : z ≠ (b : ℂ)) : DifferentiableAt ℂ (D.periodicMoment a b) z := by
  have hd : DifferentiableAt ℂ D.periodicSource z := by
    unfold periodicSource balancedPoleClosed
    apply DifferentiableAt.sub
    · apply DifferentiableAt.neg
      apply DifferentiableAt.fun_sum
      intro j _
      apply DifferentiableAt.const_mul
      apply DifferentiableAt.const_mul
      simp only [Complex.cot_eq_cos_div_sin]
      exact DifferentiableAt.div (by fun_prop) (by fun_prop) (hz j)
    · apply DifferentiableAt.fun_sum
      intro j _
      exact ((hasDerivAt_higherPoleClosed ((D.pole j).order - 2) (hz j)).comp z
        ((hasDerivAt_id z).add_const (((D.pole j).offset : ℝ) : ℂ))).differentiableAt.const_mul _
  have ha' := (((hasDerivAt_id z).sub_const (a : ℂ)).inv (sub_ne_zero.mpr ha)).differentiableAt
  have hb' := (((hasDerivAt_id z).sub_const (b : ℂ)).inv (sub_ne_zero.mpr hb)).differentiableAt
  exact hd.mul (ha'.mul hb')

theorem periodic_sin_ne_of_im (D : ClassDRationalDesign) {z : ℂ} (hz : z.im ≠ 0)
    (j : Fin D.poleCount) :
    Complex.sin ((Real.pi : ℂ) * (z + ((D.pole j).offset : ℝ))) ≠ 0 := by
  intro hs
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hs
  have him := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re,
    Complex.intCast_im, mul_zero, zero_mul, add_zero] at him
  exact mul_ne_zero Real.pi_ne_zero hz (by simpa [mul_comm] using him)

theorem periodic_sin_ne_at_crossing (D : ClassDRationalDesign) {x : ℝ}
    (hclear : ∀ (m : ℤ) j, -(m : ℝ) - ((D.pole j).offset : ℝ) ≠ x)
    (j : Fin D.poleCount) :
    Complex.sin ((Real.pi : ℂ) * ((x : ℂ) + ((D.pole j).offset : ℝ))) ≠ 0 := by
  intro hs
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hs
  have hr := congrArg Complex.re hk
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_im, Complex.ofReal_re,
    Complex.intCast_re, Complex.intCast_im, zero_mul, mul_zero, sub_zero] at hr
  have hh : Real.pi * (x + ((D.pole j).offset : ℝ)) = Real.pi * (k : ℝ) := by
    simpa only [mul_comm Real.pi (k : ℝ)] using hr
  have he := mul_left_cancel₀ Real.pi_ne_zero hh
  apply hclear (-k) j
  push_cast
  linarith

theorem sourceBound_nonneg (D : ClassDRationalDesign) {κ : ℝ} (hκ : 0 < κ) :
    0 ≤ D.sourceBound κ := by
  unfold sourceBound
  exact add_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
    mul_nonneg (norm_nonneg _) (higherPoleK_nonneg _ hκ))

theorem norm_periodicSource_high (D : ClassDRationalDesign) {z : ℂ} (hz : 1 / 8 ≤ |z.im|) :
    ‖D.periodicSource z‖ ≤ D.sourceBound (1 / 4) * Real.exp (-(2 * Real.pi * |z.im|)) := by
  apply D.norm_periodicSource_le (by norm_num)
  intro j
  let w := (Real.pi : ℂ) * (z + (((D.pole j).offset : ℝ) : ℂ))
  have hw : |w.im| = Real.pi * |z.im| := by simp [w, Complex.mul_im, abs_mul, Real.pi_pos.le]
  have hge : 3 / 8 ≤ |w.im| := by rw [hw]; nlinarith [Real.pi_gt_three]
  have h := CatalanCore.Decay.norm_sin_ge w hge
  rw [hw] at h
  simpa [w, div_eq_mul_inv, mul_comm] using h

theorem norm_periodicMoment_high (D : ClassDRationalDesign) (a b : ℕ) {σ : ℝ}
    (hσ : |σ| = 1) (z : ℂ) (hz : 1 ≤ σ * z.im) :
    ‖D.periodicMoment a b z‖ ≤ D.sourceBound (1 / 4) / (σ * z.im) ^ 2 := by
  have hi : σ * z.im = |z.im| := by
    rw [← abs_of_nonneg (show 0 ≤ σ * z.im by linarith), abs_mul, hσ, one_mul]
  have him : 0 < |z.im| := by linarith
  have hk (c : ℕ) : ‖(z - (c : ℂ))⁻¹‖ ≤ 1 / (σ * z.im) := by
    rw [norm_inv, ← one_div, hi]
    exact one_div_le_one_div_of_le him (by simpa using Complex.abs_im_le_norm (z - (c : ℂ)))
  have hex : Real.exp (-(2 * Real.pi * |z.im|)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [Real.pi_pos, abs_nonneg z.im]
  have hK := D.sourceBound_nonneg (by norm_num : (0 : ℝ) < 1 / 4)
  have hE := (D.norm_periodicSource_high (z := z) (by linarith)).trans
    (mul_le_of_le_one_right hK hex)
  have hp : 0 ≤ 1 / (σ * z.im) := one_div_nonneg.mpr (by linarith)
  unfold periodicMoment
  rw [norm_mul, norm_mul]
  calc
    _ ≤ D.sourceBound (1 / 4) * ((1 / (σ * z.im)) * (1 / (σ * z.im))) :=
      mul_le_mul hE (mul_le_mul (hk a) (hk b) (norm_nonneg _) hp)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hK
    _ = _ := by field_simp

open CatalanCore.Uniform.Decay.Polygon CatalanLambda.Decay in
private theorem periodicMoment_path (D : ClassDRationalDesign) (a b : ℕ) {x σ θ : ℝ}
    (hx : x < 0) (hσ : |σ| = 1) (hθ : 0 < σ * Real.sin θ)
    (hclear : ∀ (m : ℤ) j, -(m : ℝ) - ((D.pole j).offset : ℝ) ≠ x)
    (pts : List ℂ) (hpts : ∀ z ∈ pts, 0 < σ * z.im) {d : ℂ} (hd : 0 < σ * d.im) :
    IntegrableOn (fun t => D.periodicMoment a b (pathPt d (x : ℂ) pts t) *
      pathDer d (x : ℂ) pts t) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), D.periodicMoment a b (pathPt d (x : ℂ) pts t) *
      pathDer d (x : ℂ) pts t) = rayI x θ (D.periodicMoment a b) := by
  have hhalf : DifferentiableOn ℂ (D.periodicMoment a b) (halfP σ) := by
    intro z hz
    have him : z.im ≠ 0 := by
      intro he
      change 0 < σ * z.im at hz
      rw [he, mul_zero] at hz
      exact lt_irrefl _ hz
    have hnat (k : ℕ) : z ≠ (k : ℂ) := by
      intro h
      exact him (by simpa using congrArg Complex.im h)
    exact (D.periodicMoment_differentiableAt a b (D.periodic_sin_ne_of_im him)
      (hnat a) (hnat b)).differentiableWithinAt
  have hsinNear (j : Fin D.poleCount) : ∀ᶠ z : ℂ in nhds (x : ℂ),
        Complex.sin ((Real.pi : ℂ) * (z + ((D.pole j).offset : ℝ))) ≠ 0 :=
    (show ContinuousAt (fun z : ℂ =>
      Complex.sin ((Real.pi : ℂ) * (z + ((D.pole j).offset : ℝ)))) (x : ℂ)
      from by fun_prop).eventually_ne (D.periodic_sin_ne_at_crossing hclear j)
  have hnode (k : ℕ) : (x : ℂ) ≠ (k : ℂ) := by
    intro h
    have hr : x = (k : ℝ) := by simpa using congrArg Complex.re h
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hnear : ∀ᶠ z : ℂ in nhds (x : ℂ),
      (∀ j, Complex.sin ((Real.pi : ℂ) * (z + ((D.pole j).offset : ℝ))) ≠ 0) ∧
        z ≠ (a : ℂ) ∧ z ≠ (b : ℂ) := by
    filter_upwards [Filter.eventually_all.2 hsinNear,
      continuous_id.continuousAt.eventually_ne (hnode a),
      continuous_id.continuousAt.eventually_ne (hnode b)] with z hz ha hb
    exact ⟨hz, ha, hb⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hdiff : DifferentiableOn ℂ (D.periodicMoment a b) (Metric.ball (x : ℂ) δ) := by
    intro z hz
    obtain ⟨hs, ha, hb⟩ := hball hz
    exact (D.periodicMoment_differentiableAt a b hs ha hb).differentiableWithinAt
  have hdec := D.norm_periodicMoment_high a b hσ
  have hK := D.sourceBound_nonneg (by norm_num : (0 : ℝ) < 1 / 4)
  have hv : (x : ℂ).im = 0 := Complex.ofReal_im _
  obtain ⟨hi, he⟩ := pathInt_of_deform (σ := σ) hv hδ hhalf hdiff pts hpts hd hK hdec
  refine ⟨hi, he.trans ?_⟩
  rw [rayI_eq_rayInt]
  exact deform (σ := σ) hv hδ hhalf hdiff pts hpts hd
    (by simpa only [Complex.exp_ofReal_mul_I_im] using hθ) hK hdec

open CatalanCore.Uniform.Decay.Polygon CatalanLambda.Decay in
/-- Transport the exact entry at the cleared crossing to the selected
upper and lower polygonal paths, with their limiting rays. -/
theorem entry_eq_physical_paths (D : ClassDRationalDesign) (r a b : ℕ) {x : ℝ}
    (hx : x < 0)
    (hclear : ∀ (m : ℤ) j, -(m : ℝ) - ((D.pole j).offset : ℝ) ≠ x)
    (upper lower : List ℂ) {du dl : ℂ}
    (hu : ∀ z ∈ upper, 0 < z.im) (hl : ∀ z ∈ lower, z.im < 0)
    (hdu : 0 < du.im) (hdl : dl.im < 0) :
    (D.entry r a b : ℂ) =
      (2 * Real.pi * Complex.I)⁻¹ *
        ((∫ t in Set.Ioi (0 : ℝ), D.periodicMoment a b (pathPt dl (x : ℂ) lower t) *
            pathDer dl (x : ℂ) lower t) -
          ∫ t in Set.Ioi (0 : ℝ), D.periodicMoment a b (pathPt du (x : ℂ) upper t) *
            pathDer du (x : ℂ) upper t) +
      ∑ j, (((∑ k ∈ Finset.Ico ((D.pole j).head r) (D.crossingCut x j), (D.pole j).atom a b k) -
        ∑ k ∈ Finset.Ico (D.crossingCut x j) ((D.pole j).head r), (D.pole j).atom a b k : ℝ) : ℂ) := by
  let φ := 3 * Real.pi / 4
  have hφ₁ : Real.pi / 2 < φ := by dsimp [φ]; linarith [Real.pi_pos]
  have hφ₂ : φ < Real.pi := by dsimp [φ]; linarith [Real.pi_pos]
  have hsin : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hφ₂
  have hsu : 0 < 1 * Real.sin φ := by simpa using hsin
  have hsl : 0 < (-1) * Real.sin (-φ) := by simpa [Real.sin_neg] using hsin
  have hup := (D.periodicMoment_path a b hx (σ := 1) (by norm_num)
    hsu hclear upper (by simpa using hu) (by simpa using hdu)).2
  have hlo := (D.periodicMoment_path a b hx (σ := -1) (by norm_num)
    hsl hclear lower (by simpa using hl) (by simpa using hdl)).2
  rw [hup, hlo]
  exact D.entry_eq_reference_contour r a b hx hφ₁ hφ₂ hclear

/-- Residue labels retain the coset, natural index and jet coordinate.
The jet coordinates are distinct even when the original pole is confluent. -/
abbrev ResidueLabel (D : ClassDRationalDesign) : Type :=
  Σ j : Fin D.poleCount, ℕ × Fin (D.pole j).order

noncomputable def residueLabels (D : ClassDRationalDesign) (r : ℕ) (x : ℝ) :
    Finset D.ResidueLabel :=
  Finset.univ.sigma fun j =>
    (Finset.Ico ((D.pole j).head r) (D.crossingCut x j) ∪
      Finset.Ico (D.crossingCut x j) ((D.pole j).head r)).product Finset.univ

noncomputable def residueCenter (D : ClassDRationalDesign) (q : D.ResidueLabel) : ℂ :=
  -(q.2.1 : ℂ) - ((D.pole q.1).offset : ℂ)

noncomputable def residueRow (D : ClassDRationalDesign) (a : ℕ) (q : D.ResidueLabel) : ℂ :=
  ClassDPole.symmetricJetRow ((D.pole q.1).normalizedJet a q.2.1) q.2.2

noncomputable def residueWeight (D : ClassDRationalDesign) (r : ℕ) (q : D.ResidueLabel) : ℂ :=
  (if (D.pole q.1).head r ≤ q.2.1 then 1 else -1) *
    ((D.pole q.1).weight : ℂ) * ClassDPole.symmetricJetWeight q.2.2

theorem residue_sum_eq_correction (D : ClassDRationalDesign) (r a b : ℕ) (x : ℝ) :
    (∑ q ∈ D.residueLabels r x, D.residueWeight r q * D.residueRow a q * D.residueRow b q) =
      ∑ j, (((∑ k ∈ Finset.Ico ((D.pole j).head r) (D.crossingCut x j), (D.pole j).atom a b k) -
        ∑ k ∈ Finset.Ico (D.crossingCut x j) ((D.pole j).head r), (D.pole j).atom a b k : ℝ) : ℂ) := by
  classical
  rw [residueLabels, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  let P := Finset.Ico ((D.pole j).head r) (D.crossingCut x j)
  let N := Finset.Ico (D.crossingCut x j) ((D.pole j).head r)
  have hd : Disjoint P N := by
    refine Finset.disjoint_left.mpr fun k hk ht => ?_
    have h₁ := (Finset.mem_Ico.mp hk).1
    have h₂ := (Finset.mem_Ico.mp ht).2
    omega
  let f (q : ℕ × Fin (D.pole j).order) :=
    D.residueWeight r ⟨j, q⟩ * D.residueRow a ⟨j, q⟩ * D.residueRow b ⟨j, q⟩
  have hp : (∑ q ∈ (P ∪ N).product (Finset.univ : Finset (Fin (D.pole j).order)), f q) =
      ∑ m ∈ P ∪ N, ∑ k : Fin (D.pole j).order, f (m, k) :=
    Finset.sum_product (P ∪ N) Finset.univ f
  change (∑ q ∈ (P ∪ N).product Finset.univ, f q) =
    ((↑((∑ k ∈ P, (D.pole j).atom a b k) - ∑ k ∈ N, (D.pole j).atom a b k)) : ℂ)
  rw [hp, Finset.sum_union hd, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_sum]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have h := (Finset.mem_Ico.mp hk).1
    simp only [f, residueWeight, if_pos h, one_mul, residueRow]
    exact ((D.pole j).atom_eq_rankOne a b k).symm
  · apply Finset.sum_congr rfl
    intro k hk
    have h := not_le_of_gt (Finset.mem_Ico.mp hk).2
    simp only [f, residueWeight, if_neg h, neg_mul, one_mul, residueRow, Finset.sum_neg_distrib]
    rw [(D.pole j).atom_eq_rankOne a b k]

theorem norm_residueWeight_le (D : ClassDRationalDesign) (r : ℕ) (q : D.ResidueLabel) :
    ‖D.residueWeight r q‖ ≤ ∑ j, ‖((D.pole j).weight : ℂ)‖ := by
  have hsgn : ‖(if (D.pole q.1).head r ≤ q.2.1 then (1 : ℂ) else -1)‖ = 1 := by
    split <;> simp
  have hjet : ‖ClassDPole.symmetricJetWeight q.2.2‖ ≤ 1 := by
    unfold ClassDPole.symmetricJetWeight
    split_ifs <;> norm_num [norm_div]
  unfold residueWeight
  rw [norm_mul, norm_mul, hsgn, one_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) hjet).trans ?_
  exact Finset.single_le_sum (f := fun j => ‖((D.pole j).weight : ℂ)‖)
    (fun j _ => norm_nonneg _) (Finset.mem_univ q.1)

def jetOrder (D : ClassDRationalDesign) : ℕ := ∑ j, (D.pole j).order

def jetIndex (D : ClassDRationalDesign) (j : Fin D.poleCount) (k : Fin (D.pole j).order) :
    Fin (D.jetOrder + 1) :=
  ⟨k.val, k.isLt.trans_le (Nat.le_succ_of_le
    (Finset.single_le_sum (fun i _ => Nat.zero_le (D.pole i).order) (Finset.mem_univ j)))⟩

noncomputable def jetCoordinate {J : ℕ} (j k : Fin (J + 1)) : ℂ :=
  if j = k then -((k.val.factorial : ℂ)⁻¹) else 0

noncomputable def residueCoeff (D : ClassDRationalDesign) (q : D.ResidueLabel) :
    Fin (D.jetOrder + 1) → ℂ :=
  let k := q.2.2
  let j := D.jetIndex q.1 k
  let j' := D.jetIndex q.1 k.rev
  if k < k.rev then fun l => jetCoordinate l j + jetCoordinate l j'
  else if k.rev < k then fun l => jetCoordinate l j - jetCoordinate l j'
  else fun l => jetCoordinate l j

theorem residueRow_eq_jet (D : ClassDRationalDesign) (a : ℕ) (q : D.ResidueLabel) :
    D.residueRow a q = ∑ k : Fin (D.jetOrder + 1), D.residueCoeff q k *
      iteratedDeriv k.val (fun z : ℂ => (z - (a : ℂ))⁻¹) (D.residueCenter q) := by
  let p := D.pole q.1
  let F (l : Fin (D.jetOrder + 1)) :=
    iteratedDeriv l.val (fun z : ℂ => (z - (a : ℂ))⁻¹) (D.residueCenter q)
  have hcoord (i : Fin p.order) :
      (∑ l : Fin (D.jetOrder + 1), jetCoordinate l (D.jetIndex q.1 i) * F l) =
        p.normalizedJet a q.2.1 i := by
    rw [p.normalizedJet_eq_derivative]
    rw [Finset.sum_eq_single (D.jetIndex q.1 i)]
    · simp [jetCoordinate, jetIndex, F, residueCenter, p]
    · intro l _ hl
      simp [jetCoordinate, hl]
    · simp
  change ClassDPole.symmetricJetRow (p.normalizedJet a q.2.1) q.2.2 =
    ∑ l : Fin (D.jetOrder + 1), D.residueCoeff q l * F l
  by_cases h : q.2.2 < q.2.2.rev
  · simp only [ClassDPole.symmetricJetRow, residueCoeff, if_pos h, add_mul,
      Finset.sum_add_distrib, hcoord]
  · by_cases h' : q.2.2.rev < q.2.2
    · simp only [ClassDPole.symmetricJetRow, residueCoeff, if_neg h, if_pos h',
        sub_mul, Finset.sum_sub_distrib, hcoord]
    · simp only [ClassDPole.symmetricJetRow, residueCoeff, if_neg h, if_neg h', hcoord]

theorem exists_residueCoeff_norm_bound (D : ClassDRationalDesign) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ q k, ‖D.residueCoeff q k‖ ≤ H := by
  let V (j : Fin D.poleCount) :=
    ∑ i : Fin (D.pole j).order, ∑ l : Fin (D.jetOrder + 1), ‖D.residueCoeff ⟨j, 0, i⟩ l‖
  refine ⟨∑ j, V j, Finset.sum_nonneg fun j _ => ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => norm_nonneg _
  · intro q k
    have he : D.residueCoeff q k = D.residueCoeff ⟨q.1, 0, q.2.2⟩ k := rfl
    rw [he]
    have h₁ : ‖D.residueCoeff ⟨q.1, 0, q.2.2⟩ k‖ ≤
        ∑ l : Fin (D.jetOrder + 1), ‖D.residueCoeff ⟨q.1, 0, q.2.2⟩ l‖ :=
      Finset.single_le_sum (fun l _ => norm_nonneg _) (Finset.mem_univ k)
    have h₂ : (∑ l : Fin (D.jetOrder + 1), ‖D.residueCoeff ⟨q.1, 0, q.2.2⟩ l‖) ≤ V q.1 :=
      Finset.single_le_sum (f := fun i : Fin (D.pole q.1).order =>
        ∑ l : Fin (D.jetOrder + 1), ‖D.residueCoeff ⟨q.1, 0, i⟩ l‖)
        (fun i _ => Finset.sum_nonneg fun l _ => norm_nonneg _)
        (Finset.mem_univ q.2.2)
    have h₃ : V q.1 ≤ ∑ j, V j :=
      Finset.single_le_sum (f := V) (fun j _ => Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun l _ => norm_nonneg _) (Finset.mem_univ q.1)
    exact h₁.trans (h₂.trans h₃)

end ClassDRationalDesign

open CatalanCore.Uniform.Decay.Polygon

/-- The rounded physical crossing and the two oriented paths to infinity. -/
structure ClassDPhysicalPaths (D : ClassDRationalDesign) where
  crossing : ℝ
  crossing_neg : crossing < 0
  crossing_clear : ∀ (m : ℤ) j, -(m : ℝ) - ((D.pole j).offset : ℝ) ≠ crossing
  upper : List ℂ
  lower : List ℂ
  upper_dir : ℂ
  lower_dir : ℂ
  upper_pos : ∀ z ∈ upper, 0 < z.im
  lower_neg : ∀ z ∈ lower, z.im < 0
  upper_dir_pos : 0 < upper_dir.im
  lower_dir_neg : lower_dir.im < 0

namespace ClassDPhysicalPaths

variable {D : ClassDRationalDesign}

abbrev Label (D : ClassDRationalDesign) := (ℝ ⊕ ℝ) ⊕ D.ResidueLabel

instance residueMeasurableSpace (D : ClassDRationalDesign) : MeasurableSpace D.ResidueLabel := ⊤
instance residueMeasurableSingleton (D : ClassDRationalDesign) : MeasurableSingletonClass D.ResidueLabel :=
  ⟨fun _ => by trivial⟩

theorem upper_embedding :
    MeasurableEmbedding (fun t : ℝ => (Sum.inl (Sum.inl t) : Label D)) := by
  refine ⟨Sum.inl_injective.comp Sum.inl_injective, measurable_inl.comp measurable_inl, ?_⟩
  intro s hs
  rw [show (fun t : ℝ => (Sum.inl (Sum.inl t) : Label D)) = Sum.inl ∘ Sum.inl from rfl,
    Set.image_comp]
  exact hs.inl_image.inl_image

theorem lower_embedding :
    MeasurableEmbedding (fun t : ℝ => (Sum.inl (Sum.inr t) : Label D)) := by
  refine ⟨Sum.inl_injective.comp Sum.inr_injective, measurable_inl.comp measurable_inr, ?_⟩
  intro s hs
  rw [show (fun t : ℝ => (Sum.inl (Sum.inr t) : Label D)) = Sum.inl ∘ Sum.inr from rfl,
    Set.image_comp]
  exact hs.inr_image.inl_image

instance labelMeasurableSingleton (D : ClassDRationalDesign) : MeasurableSingletonClass (Label D) where
  measurableSet_singleton q := by
    rcases q with (q | q) | q
    · simpa only [Set.image_singleton] using
        (upper_embedding (D := D)).measurableSet_image' (measurableSet_singleton q)
    · simpa only [Set.image_singleton] using
        (lower_embedding (D := D)).measurableSet_image' (measurableSet_singleton q)
    · simpa only [Set.image_singleton] using (measurableSet_singleton q).inr_image

noncomputable def upperPoint (P : ClassDPhysicalPaths D) (t : ℝ) : ℂ :=
  pathPt P.upper_dir (P.crossing : ℂ) P.upper t

noncomputable def lowerPoint (P : ClassDPhysicalPaths D) (t : ℝ) : ℂ :=
  pathPt P.lower_dir (P.crossing : ℂ) P.lower t

noncomputable def rows (P : ClassDPhysicalPaths D) (a : ℕ) : Label D → ℂ :=
  Sum.elim (Sum.elim (fun t => (P.upperPoint t - (a : ℂ))⁻¹)
    (fun t => (P.lowerPoint t - (a : ℂ))⁻¹)) (D.residueRow a)

noncomputable def weight (P : ClassDPhysicalPaths D) (r : ℕ) : Label D → ℂ :=
  Sum.elim (Sum.elim
    (fun t => -(2 * Real.pi * Complex.I)⁻¹ * D.periodicSource (P.upperPoint t) *
      pathDer P.upper_dir (P.crossing : ℂ) P.upper t)
    (fun t => (2 * Real.pi * Complex.I)⁻¹ * D.periodicSource (P.lowerPoint t) *
      pathDer P.lower_dir (P.crossing : ℂ) P.lower t))
    (D.residueWeight r)

noncomputable def sourceMeasure (P : ClassDPhysicalPaths D) (r : ℕ) : Measure (Label D) :=
  (volume.restrict (Set.Ioi (0 : ℝ))).map (fun t => Sum.inl (Sum.inl t)) +
  (volume.restrict (Set.Ioi (0 : ℝ))).map (fun t => Sum.inl (Sum.inr t)) +
  ∑ q ∈ D.residueLabels r P.crossing, Measure.dirac (Sum.inr q)

instance sourceMeasure_sigmaFinite (P : ClassDPhysicalPaths D) (r : ℕ) :
    SigmaFinite (P.sourceMeasure r) := by
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  haveI : SigmaFinite (μ.map (fun t : ℝ => (Sum.inl (Sum.inl t) : Label D))) :=
    (upper_embedding (D := D)).sigmaFinite_map
  haveI : SigmaFinite (μ.map (fun t : ℝ => (Sum.inl (Sum.inr t) : Label D))) :=
    (lower_embedding (D := D)).sigmaFinite_map
  have hfinite (A : Finset D.ResidueLabel) :
      IsFiniteMeasure (∑ q ∈ A, Measure.dirac (Sum.inr q) : Measure (Label D)) := by
    classical
    induction A using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; infer_instance
    | @insert q A hq ih =>
        rw [Finset.sum_insert hq]
        letI := ih
        infer_instance
  letI := hfinite (D.residueLabels r P.crossing)
  change SigmaFinite (μ.map _ + μ.map _ + _)
  infer_instance

theorem integrable_moment_pair (P : ClassDPhysicalPaths D) (r a b : ℕ) :
    Integrable (fun q => P.weight r q * P.rows a q * P.rows b q) (P.sourceMeasure r) := by
  let f := fun q => P.weight r q * P.rows a q * P.rows b q
  have hup := (D.periodicMoment_path a b P.crossing_neg (σ := 1) (θ := Real.pi / 2) (by norm_num)
    (by simp) P.crossing_clear P.upper (by simpa using P.upper_pos)
    (by simpa using P.upper_dir_pos)).1
  have hlo := (D.periodicMoment_path a b P.crossing_neg (σ := -1) (θ := -(Real.pi / 2)) (by norm_num)
    (by simp [Real.sin_neg]) P.crossing_clear P.lower (by simpa using P.lower_neg)
    (by simpa using P.lower_dir_neg)).1
  have hu : Integrable (fun t => f (Sum.inl (Sum.inl t))) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine (hup.const_mul (-(2 * Real.pi * Complex.I)⁻¹)).congr (ae_of_all _ fun t => ?_)
    simp only [f, weight, rows, Sum.elim_inl, upperPoint, ClassDRationalDesign.periodicMoment]
    ring
  have hl : Integrable (fun t => f (Sum.inl (Sum.inr t))) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine (hlo.const_mul ((2 * Real.pi * Complex.I)⁻¹)).congr (ae_of_all _ fun t => ?_)
    simp only [f, weight, rows, Sum.elim_inl, Sum.elim_inr, lowerPoint, ClassDRationalDesign.periodicMoment]
    ring
  unfold sourceMeasure
  exact ((((upper_embedding (D := D)).integrable_map_iff (g := f)).2 hu).add_measure
    (((lower_embedding (D := D)).integrable_map_iff (g := f)).2 hl)).add_measure
    (integrable_finsetSum_measure.2 fun q _ => integrable_dirac (by simp))

/-- The signed source measure represents the recentered entry exactly. -/
theorem entry_eq_moment_integral (P : ClassDPhysicalPaths D) (r a b : ℕ) :
    (D.entry r a b : ℂ) =
      ∫ q, P.weight r q * P.rows a q * P.rows b q ∂(P.sourceMeasure r) := by
  let f := fun q => P.weight r q * P.rows a q * P.rows b q
  have hf : Integrable f (P.sourceMeasure r) := P.integrable_moment_pair r a b
  unfold sourceMeasure at hf ⊢
  change _ = ∫ q, f q ∂_
  rw [integral_add_measure hf.left_of_add_measure hf.right_of_add_measure,
    integral_add_measure hf.left_of_add_measure.left_of_add_measure
      hf.left_of_add_measure.right_of_add_measure,
    (upper_embedding (D := D)).integral_map f, (lower_embedding (D := D)).integral_map f,
    integral_finsetSum_measure (integrable_finsetSum_measure.1 hf.right_of_add_measure)]
  simp_rw [integral_dirac]
  have hu : (fun t : ℝ => f (Sum.inl (Sum.inl t))) = fun t =>
      -(2 * Real.pi * Complex.I)⁻¹ * (D.periodicMoment a b (P.upperPoint t) *
        pathDer P.upper_dir (P.crossing : ℂ) P.upper t) := by
    funext t
    simp only [f, weight, rows, Sum.elim_inl, ClassDRationalDesign.periodicMoment]
    ring
  have hl : (fun t : ℝ => f (Sum.inl (Sum.inr t))) = fun t =>
      (2 * Real.pi * Complex.I)⁻¹ * (D.periodicMoment a b (P.lowerPoint t) *
        pathDer P.lower_dir (P.crossing : ℂ) P.lower t) := by
    funext t
    simp only [f, weight, rows, Sum.elim_inl, Sum.elim_inr, ClassDRationalDesign.periodicMoment]
    ring
  rw [hu, hl, integral_const_mul, integral_const_mul]
  have hsum : (∑ q ∈ D.residueLabels r P.crossing, f (Sum.inr q)) =
      ∑ q ∈ D.residueLabels r P.crossing, D.residueWeight r q * D.residueRow a q * D.residueRow b q := rfl
  rw [hsum, D.residue_sum_eq_correction]
  rw [D.entry_eq_physical_paths r a b P.crossing_neg P.crossing_clear P.upper P.lower
    P.upper_pos P.lower_neg P.upper_dir_pos P.lower_dir_neg]
  unfold upperPoint lowerPoint
  ring

/-- Andréief on the exact signed source, prior to comparison with a real
helper grid or the shifted probe atoms. -/
theorem norm_entry_det_le_andreief (P : ClassDPhysicalPaths D) (r : ℕ)
    {k : ℕ} (s t : Fin k → ℕ) :
    ‖(Matrix.of (fun i j => (D.entry r (s i) (t j) : ℂ))).det‖ ≤
      (1 / (k.factorial : ℝ)) *
        ∫ q : Fin k → Label D, (∏ ℓ, ‖P.weight r (q ℓ)‖) *
          ‖(Matrix.of (fun i ℓ => P.rows (s i) (q ℓ))).det‖ *
          ‖(Matrix.of (fun j ℓ => P.rows (t j) (q ℓ))).det‖ ∂(Measure.pi fun _ => P.sourceMeasure r) := by
  simpa only [P.entry_eq_moment_integral, Function.comp_apply] using
    CatalanLambda.Decay.norm_det_le_andreief (P.sourceMeasure r) (P.weight r)
      (P.rows ∘ s) (P.rows ∘ t) (fun i j => P.integrable_moment_pair r (s i) (t j))

theorem integrable_andreief_norm (P : ClassDPhysicalPaths D) (r : ℕ)
    {k : ℕ} (s t : Fin k → ℕ) :
    Integrable (fun q : Fin k → Label D => (∏ ℓ, ‖P.weight r (q ℓ)‖) *
      ‖(Matrix.of (fun i ℓ => P.rows (s i) (q ℓ))).det‖ *
      ‖(Matrix.of (fun j ℓ => P.rows (t j) (q ℓ))).det‖) (Measure.pi fun _ => P.sourceMeasure r) := by
  simpa only [Function.comp_apply] using
    CatalanCore.Uniform.Decay.Machine.Lowner.integrable_andreief_term (P.sourceMeasure r) (P.weight r)
      (P.rows ∘ s) (P.rows ∘ t) (fun i j => P.integrable_moment_pair r (s i) (t j))

def active (P : ClassDPhysicalPaths D) (r : ℕ) : Label D → Prop :=
  Sum.elim (Sum.elim (fun t => 0 < t) (fun t => 0 < t))
    (fun q => q ∈ D.residueLabels r P.crossing)

theorem measurableSet_active (P : ClassDPhysicalPaths D) (r : ℕ) :
    MeasurableSet {q | P.active r q} := by
  rw [measurableSet_sum_iff]
  constructor
  · exact measurableSet_sum_iff.2 ⟨measurableSet_Ioi, measurableSet_Ioi⟩
  · trivial

theorem ae_active (P : ClassDPhysicalPaths D) (r : ℕ) :
    ∀ᵐ q ∂P.sourceMeasure r, P.active r q := by
  unfold sourceMeasure
  rw [ae_add_measure_iff, ae_add_measure_iff, ae_finsetSum_measure_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [ae_map_iff (upper_embedding (D := D)).measurable.aemeasurable (P.measurableSet_active r)]
    exact ae_restrict_mem measurableSet_Ioi
  · rw [ae_map_iff (lower_embedding (D := D)).measurable.aemeasurable (P.measurableSet_active r)]
    exact ae_restrict_mem measurableSet_Ioi
  · intro q hq
    rw [ae_dirac_iff (P.measurableSet_active r)]
    exact hq

theorem ae_active_pi (P : ClassDPhysicalPaths D) (r k : ℕ) :
    ∀ᵐ q : Fin k → Label D ∂(Measure.pi fun _ => P.sourceMeasure r), ∀ i, P.active r (q i) :=
  Filter.eventually_all.2 fun i =>
    (Measure.tendsto_eval_ae_ae (i := i)).eventually (P.ae_active r)

def isResidue : Label D → Bool := Sum.elim (fun _ => false) (fun _ => true)

noncomputable def center (P : ClassDPhysicalPaths D) : Label D → ℂ :=
  Sum.elim (Sum.elim P.upperPoint P.lowerPoint) D.residueCenter

noncomputable def helperPoint (P : ClassDPhysicalPaths D) (helper : D.ResidueLabel → ℂ) :
    Label D → ℂ := Sum.elim (Sum.elim P.upperPoint P.lowerPoint) helper

/-- Spatial conditions on the physical helpers, before any determinant or
energy bound. The constants are in the unscaled physical coordinates. -/
structure HelperGeometry (P : ClassDPhysicalPaths D) (r : ℕ) (C g d a : ℝ)
    (helper : D.ResidueLabel → ℂ) : Prop where
  real : ∀ q ∈ D.residueLabels r P.crossing, (helper q).im = 0
  center_left : ∀ q ∈ D.residueLabels r P.crossing, (D.residueCenter q).re ≤ -a
  displacement : ∀ q ∈ D.residueLabels r P.crossing, ‖D.residueCenter q - helper q‖ ≤ C
  radius_gap : ∀ q ∈ D.residueLabels r P.crossing, ∀ w ∈ D.residueLabels r P.crossing,
    q ≠ w → g ≤ ‖helper q - helper w‖
  contour_gap : ∀ q ∈ D.residueLabels r P.crossing, ∀ l : ℝ ⊕ ℝ,
    P.active r (Sum.inl l) → d ≤ ‖helper q - P.center (Sum.inl l)‖
  no_node : ∀ q, P.active r q → ∀ t : ℕ, P.helperPoint helper q ≠ (t : ℂ)

private theorem rows_as_finite_jet (P : ClassDPhysicalPaths D) (helper : D.ResidueLabel → ℂ)
    (a : ℕ) (q : Label D) :
    P.rows a q = jetRowFinite (fun l : Label D => isResidue l = true) D.jetOrder
      P.center (P.helperPoint helper) (Sum.elim (fun _ _ => 0) D.residueCoeff) a q := by
  rcases q with (t | t) | q
  · rfl
  · rfl
  · simpa [rows, jetRowFinite, isResidue, center] using D.residueRow_eq_jet a q

open CatalanLambda.Decay (cexpr) in
/-- The same finite comparison applies to every reduced ordinary minor.
The bounds on the coefficients depend on the fixed rational design. -/
theorem exists_helper_det_bound (D : ClassDRationalDesign) {C g d a : ℝ}
    (hC : 0 ≤ C) (hg : 0 < g) (hd : 0 < d) (ha : 0 < a) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
      ∀ (P : ClassDPhysicalPaths D) (r : ℕ) (helper : D.ResidueLabel → ℂ),
        P.HelperGeometry r C g d a helper →
      ∀ {k : ℕ} (s : Fin k → ℕ), Function.Injective s →
      ∀ q : Fin k → Label D, (∀ l, P.active r (q l)) →
        ‖(Matrix.of fun i l : Fin k => P.rows (s i) (q l)).det‖ ≤
          Real.exp ((k : ℝ) * (c₁ + c₂ * Real.log ((k : ℝ) + 1))) *
            ‖cexpr (fun l => P.helperPoint helper (q l)) (fun i => (s i : ℂ))‖ := by
  obtain ⟨H, hH, hcoef⟩ := D.exists_residueCoeff_norm_bound
  obtain ⟨c₁, c₂, hc₁, hc₂, hj⟩ := finite_jet_cauchy_bound D.jetOrder H C g d a hH hC hg hd ha
  refine ⟨c₁, c₂, hc₁, hc₂, ?_⟩
  intro P r helper hG k s hs q hq
  classical
  let L := {l : Label D // P.active r l}
  let head : L → Prop := fun l => isResidue l.1 = true
  let x : L → ℂ := fun l => P.center l.1
  let y : L → ℂ := fun l => P.helperPoint helper l.1
  let A : L → Fin (D.jetOrder + 1) → ℂ := fun l =>
    Sum.elim (fun _ _ => 0) D.residueCoeff l.1
  have hx (l : L) (hl : head l) : (x l).im = 0 ∧ (x l).re ≤ -a := by
    rcases l with ⟨l | v, hv⟩
    · simp [head, isResidue] at hl
    · refine ⟨?_, hG.center_left v hv⟩
      simp [x, center, ClassDRationalDesign.residueCenter]
  have hy (l : L) (hl : head l) : (y l).im = 0 := by
    rcases l with ⟨l | v, hv⟩
    · simp [head, isResidue] at hl
    · exact hG.real v hv
  have hm (l : L) (hl : head l) : ‖x l - y l‖ ≤ C := by
    rcases l with ⟨l | v, hv⟩
    · simp [head, isResidue] at hl
    · exact hG.displacement v hv
  have hA (l : L) (hl : head l) (j : Fin (D.jetOrder + 1)) : ‖A l j‖ ≤ H := by
    rcases l with ⟨l | v, hv⟩
    · simp [head, isResidue] at hl
    · exact hcoef v j
  have hc (l : L) (hl : ¬head l) : x l = y l := by
    rcases l with ⟨l | v, hv⟩
    · rfl
    · simp [head, isResidue] at hl
  have hnear (l w : L) (hl : head l) (hw : head w) (h : y l ≠ y w) :
      g ≤ ‖y l - y w‖ := by
    rcases l with ⟨l | v, hv⟩
    · simp [head, isResidue] at hl
    rcases w with ⟨w | v', hv'⟩
    · simp [head, isResidue] at hw
    exact hG.radius_gap v hv v' hv' (fun h' => h (congrArg helper h'))
  have hfar (l w : L) (hl : head l) (hw : ¬head w) : d ≤ ‖y l - y w‖ := by
    rcases l with ⟨l | v, hv⟩
    · simp [head, isResidue] at hl
    rcases w with ⟨w | v', hv'⟩
    · exact hG.contour_gap v hv w hv'
    · simp [head, isResidue] at hw
  have heq (b : ℕ) (l : L) :
      jetRowFinite head D.jetOrder x y A b l = P.rows b l.1 :=
    (P.rows_as_finite_jet helper b l.1).symm
  have hcoll (l w : L) (hy' : y l = y w) (b : ℕ) :
      jetRowFinite head D.jetOrder x y A b l = jetRowFinite head D.jetOrder x y A b w := by
    by_cases hl : head l <;> by_cases hw : head w
    · rcases l with ⟨l | v, hv⟩
      · simp [head, isResidue] at hl
      rcases w with ⟨w | v', hv'⟩
      · simp [head, isResidue] at hw
      have hh : v = v' := by
        by_contra h
        have hh := hG.radius_gap v hv v' hv' h
        change helper v = helper v' at hy'
        rw [hy', sub_self, norm_zero] at hh
        exact (not_le_of_gt hg) hh
      simp [heq, hh]
    · have hh := hfar l w hl hw
      rw [hy', sub_self, norm_zero] at hh
      exact False.elim ((not_le_of_gt hd) hh)
    · have hh := hfar w l hw hl
      rw [← hy', sub_self, norm_zero] at hh
      exact False.elim ((not_le_of_gt hd) hh)
    · simp only [jetRowFinite, if_neg hl, if_neg hw, hy']
  let q' : Fin k → L := fun l => ⟨q l, hq l⟩
  have h := hj head x y A hx hy hm hA hc hnear hfar
    (fun l => hG.no_node l.1 l.2) hcoll k s hs q'
  simpa only [heq, q', y] using h

end ClassDPhysicalPaths

/-- The positive mobile trial, fixed signed node background, and actual
carrier charts of the solved physical comparison. The two node grids have
the same limiting node measure. -/
structure ClassDTrial (D : ClassDDesign) (ρ : ℝ) (contactLoss : ℝ := 0) where
  Mode : Type
  [modeFinite : Fintype Mode]
  X : Type
  [space : MeasurableSpace X]
  measure : Mode → Measure X
  [measureSigmaFinite : ∀ mode, SigmaFinite (measure mode)]
  point : X → ℂ
  probeSet : Set X
  old : Measure ℂ
  [oldFinite : IsFiniteMeasure old]
  probe : Measure ℂ
  [probeFinite : IsFiniteMeasure probe]
  nodes : Measure ℂ
  [nodesFinite : IsFiniteMeasure nodes]
  modeOf : D.familyOf.ι → Mode
  count : Mode → ℕ → ℕ
  sites : Mode → ℕ → Finset X
  count_eq : ∀ i, D.familyOf.Adm i →
    count (modeOf i) (D.nativeScale i) = i.2.card + (D.geometry i.1).k
  mass : ℝ
  level : ℝ
  deficit : ℝ
  b : ℝ
  A : ℝ
  α : ℝ
  countError : ℝ
  siteCount : ℝ
  siteRadius : ℝ
  clearance : ℝ
  nodeBall : BallMajA nodes b A α
  weakHyp : ∀ mode, WeakHyp
    (κ := Unit) (P := Unit) (J := Unit) (X := fun _ => X)
    (fun _ => measure mode) (fun _ _ => point) (fun _ _ => 1)
    (fun _ x => 2 * Real.pi * |(point x).im| + 2 * potC nodes (point x))
    (CurveSign.shiftProbeField (fun _ => probeSet) ρ
      (fun _ x => 2 * Real.pi * |(point x).im| + 2 * potC nodes (point x)))
    (fun _ _ => old + probe) (fun _ _ => 1) b A α
    (fun _ => mass) (fun _ => level) (fun _ => deficit)
    (fun n _ => count mode n) countError (fun n _ => sites mode n)
    siteCount siteRadius clearance
  contact : mass * level - deficit =
    (∫ z, 2 * Real.pi * |z.im| + 2 * potC nodes z - 2 * potC (old + probe) z
      ∂(old + probe)) + ρ * probe.real Set.univ - contactLoss

namespace ClassDTrial

variable {D : ClassDDesign} {ρ contactLoss : ℝ}

noncomputable def mobile (W : ClassDTrial D ρ contactLoss) : Measure ℂ := W.old + W.probe

noncomputable def cost (W : ClassDTrial D ρ contactLoss) (x : W.X) : ℝ :=
  2 * Real.pi * |(W.point x).im| + 2 * potC W.nodes (W.point x)

noncomputable def atomCost (W : ClassDTrial D ρ contactLoss) (x : W.X) : ℝ :=
  letI := W.space
  CurveSign.shiftProbeField (κ := Unit) (fun _ => W.probeSet) ρ
    (fun _ => W.cost) () x

noncomputable def partition (W : ClassDTrial D ρ contactLoss) (n : ℕ) (i : D.familyOf.ι) : ℝ :=
  letI := W.space
  partitionZ (κ := Unit) (P := Unit) (X := fun _ => W.X)
    (fun _ => W.measure (W.modeOf i)) (fun _ _ => W.point) (fun _ _ => 1)
    (fun _ x => Real.exp (-(n : ℝ) * W.cost x))
    (fun _ x => Real.exp (-(n : ℝ) * W.atomCost x))
    (fun _ => W.count (W.modeOf i) n) (fun _ => W.sites (W.modeOf i) n)

noncomputable def nodeExponent (W : ClassDTrial D ρ contactLoss) : ℝ :=
  energyC W.nodes

noncomputable def dual (W : ClassDTrial D ρ contactLoss) : ℝ :=
  dualValue (κ := Unit) (fun _ => W.mass) (fun _ => W.level) (fun _ => W.deficit)
    (Qval (P := Unit) (J := Unit) (fun _ _ => 1) (fun _ _ => W.mobile))

noncomputable def openedEnergy (W : ClassDTrial D ρ contactLoss) : ℝ :=
  -trialEnergy (fun j : Bool => if j then (-1 : ℝ) else 1)
    (fun j => if j then W.nodes else W.mobile) +
    (∫ z, 2 * Real.pi * |z.im| ∂W.mobile) + ρ * W.probe.real Set.univ

end ClassDTrial

namespace ClassDTrial

/-- The geometric identification of the rounded physical source with the
solved contour. The chart measures carry the tail reserve and the labels
identify the actual discrete capacities. -/
structure MarkedFor (D : ClassDRationalDesign) {ρ contactLoss : ℝ}
    (W : ClassDTrial D.toClassDDesign ρ contactLoss) where
  start : ℕ
  start_pos : 0 < start
  paths : ℕ → W.Mode → ClassDPhysicalPaths D
  helper : ℕ → W.Mode → D.ResidueLabel → ℂ
  helperDisplacement : ℝ
  helperSeparation : ℝ
  contourSeparation : ℝ
  poleClearance : ℝ
  helperDisplacement_nonneg : 0 ≤ helperDisplacement
  helperSeparation_pos : 0 < helperSeparation
  contourSeparation_pos : 0 < contourSeparation
  poleClearance_pos : 0 < poleClearance
  helperGeometry : ∀ r, start ≤ r → ∀ mode, (paths r mode).HelperGeometry r helperDisplacement
    helperSeparation contourSeparation poleClearance (helper r mode)
  nodeMeasure_eq : W.nodes = D.nodeMeasure
  row_col_measure_eq : pieceMeasure D.blocks.rowPieces = pieceMeasure D.blocks.colPieces
  pathLabel : ℕ → W.Mode → (ℝ ⊕ ℝ) → W.X
  residueLabel : ℕ → W.Mode → D.ResidueLabel → W.X
  probeLabel : ℕ → W.Mode → ℕ → W.X
  measurable_pathLabel : ∀ r mode, letI := W.space; Measurable (pathLabel r mode)
  path_point : ∀ r, start ≤ r → ∀ mode l, (paths r mode).active r (Sum.inl l) →
    W.point (pathLabel r mode l) = (paths r mode).center (Sum.inl l) / ↑(D.stride * r)
  residue_point : ∀ r, start ≤ r → ∀ mode q, q ∈ D.residueLabels r (paths r mode).crossing →
    W.point (residueLabel r mode q) = helper r mode q / ↑(D.stride * r)
  probe_point : ∀ r, start ≤ r → ∀ mode j, j ∈ (D.geometry r).C →
    W.point (probeLabel r mode j) = (j : ℂ) / ↑(D.stride * r)
  residue_site : ∀ r, start ≤ r → ∀ mode q, q ∈ D.residueLabels r (paths r mode).crossing →
    residueLabel r mode q ∈ W.sites mode (D.stride * r) ∧
      residueLabel r mode q ∉ W.probeSet
  probe_site : ∀ r, start ≤ r → ∀ mode j, j ∈ (D.geometry r).C →
    probeLabel r mode j ∈ W.sites mode (D.stride * r) ∧ probeLabel r mode j ∈ W.probeSet
  sinClearance : ℝ
  sinClearance_pos : 0 < sinClearance
  sine_guard : ∀ r, start ≤ r → ∀ mode l, (paths r mode).active r (Sum.inl l) → ∀ j,
    let z := (paths r mode).center (Sum.inl l)
    sinClearance * Real.exp (Real.pi * |z.im|) ≤
      ‖Complex.sin ((Real.pi : ℂ) * (z + ((D.pole j).offset : ℝ)))‖
  leftClearance : ℝ
  leftClearance_pos : 0 < leftClearance
  pathWidth : ℝ
  pathWidth_le : 1 ≤ pathWidth
  physical_envelope : ∀ r, start ≤ r → ∀ mode q, (paths r mode).active r q →
    let z := (paths r mode).helperPoint (helper r mode) q
    leftClearance ≤ -z.re ∧ ‖z‖ ≤ pathWidth * ((D.stride * r : ℕ) : ℝ) + 2 * |z.im|
  chartFactor : ℝ
  chartFactor_nonneg : 0 ≤ chartFactor
  chartPower : ℕ
  upper_chart : ∀ r, start ≤ r → ∀ mode, letI := W.space
    let P := paths r mode
    let n := D.stride * r
    Measure.map (fun t => pathLabel r mode (Sum.inl t))
      ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun t =>
      ENNReal.ofReal (‖pathDer P.upper_dir (P.crossing : ℂ) P.upper t‖ *
        Real.exp ((D.blocks.E2 + 2 * D.depthBound) * |(P.upperPoint t).im| / n)))) ≤
        ENNReal.ofReal (chartFactor * ((n : ℝ) + 1) ^ chartPower) • W.measure mode
  lower_chart : ∀ r, start ≤ r → ∀ mode, letI := W.space
    let P := paths r mode
    let n := D.stride * r
    Measure.map (fun t => pathLabel r mode (Sum.inr t))
      ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun t =>
      ENNReal.ofReal (‖pathDer P.lower_dir (P.crossing : ℂ) P.lower t‖ *
        Real.exp ((D.blocks.E2 + 2 * D.depthBound) * |(P.lowerPoint t).im| / n)))) ≤
        ENNReal.ofReal (chartFactor * ((n : ℝ) + 1) ^ chartPower) • W.measure mode

namespace MarkedFor

variable {D : ClassDRationalDesign} {ρ contactLoss : ℝ} {W : ClassDTrial D.toClassDDesign ρ contactLoss}

def sourceLabel (M : MarkedFor D W) (r : ℕ) (mode : W.Mode) :
    ClassDPhysicalPaths.Label D → W.X :=
  Sum.elim (M.pathLabel r mode) (M.residueLabel r mode)

theorem measurable_sourceLabel (M : MarkedFor D W) (r : ℕ) (mode : W.Mode) :
    letI := W.space
    Measurable (M.sourceLabel r mode) := by
  letI := W.space
  exact (M.measurable_pathLabel r mode).sumElim Measurable.of_discrete

theorem sourceLabel_point (M : MarkedFor D W) (r : ℕ) (hr : M.start ≤ r) (mode : W.Mode)
    (q : ClassDPhysicalPaths.Label D) (hq : (M.paths r mode).active r q) :
    W.point (M.sourceLabel r mode q) =
      (M.paths r mode).helperPoint (M.helper r mode) q / ↑(D.stride * r) := by
  rcases q with l | p
  · exact M.path_point r hr mode l hq
  · exact M.residue_point r hr mode p hq

noncomputable def sourceDensity (M : MarkedFor D W) (r : ℕ) (mode : W.Mode) :
    ClassDPhysicalPaths.Label D → ℝ :=
  let P := M.paths r mode
  let n := D.stride * r
  Sum.elim (Sum.elim
    (fun t => ‖pathDer P.upper_dir (P.crossing : ℂ) P.upper t‖ *
      Real.exp ((D.blocks.E2 + 2 * D.depthBound) * |(P.upperPoint t).im| / n))
    (fun t => ‖pathDer P.lower_dir (P.crossing : ℂ) P.lower t‖ *
      Real.exp ((D.blocks.E2 + 2 * D.depthBound) * |(P.lowerPoint t).im| / n)))
    (fun _ => 1)

theorem sourceDensity_nonneg (M : MarkedFor D W) (r : ℕ) (mode : W.Mode)
    (q : ClassDPhysicalPaths.Label D) : 0 ≤ M.sourceDensity r mode q := by
  rcases q with (t | t) | p <;> simp [sourceDensity]
  <;> positivity

theorem measurable_sourceDensity (M : MarkedFor D W) (r : ℕ) (mode : W.Mode) :
    Measurable (M.sourceDensity r mode) := by
  unfold sourceDensity
  apply Measurable.sumElim _ measurable_const
  apply Measurable.sumElim
  · apply Measurable.mul (measurable_pathDer _ _ _).norm
    apply Real.measurable_exp.comp
    exact (measurable_const.mul (continuous_abs.measurable.comp
      (Complex.continuous_im.measurable.comp (measurable_pathPt _ _ _)))).div_const _
  · apply Measurable.mul (measurable_pathDer _ _ _).norm
    apply Real.measurable_exp.comp
    exact (measurable_const.mul (continuous_abs.measurable.comp
      (Complex.continuous_im.measurable.comp (measurable_pathPt _ _ _)))).div_const _

noncomputable def amplitude (M : MarkedFor D W) : ℝ :=
  1 + ‖((2 * Real.pi * Complex.I : ℂ)⁻¹)‖ * D.sourceBound M.sinClearance +
    ∑ j, ‖((D.pole j).weight : ℂ)‖

theorem amplitude_ge_one (M : MarkedFor D W) : 1 ≤ M.amplitude := by
  have hc := D.sourceBound_nonneg M.sinClearance_pos
  have hs : 0 ≤ ∑ j, ‖((D.pole j).weight : ℂ)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  unfold amplitude
  linarith [mul_nonneg (norm_nonneg ((2 * Real.pi * Complex.I : ℂ)⁻¹)) hc]

theorem weight_with_tail_le (M : MarkedFor D W) (r : ℕ) (hr : M.start ≤ r) (mode : W.Mode)
    (q : ClassDPhysicalPaths.Label D) (hq : (M.paths r mode).active r q) :
    let P := M.paths r mode
    let z := P.helperPoint (M.helper r mode) q
    ‖P.weight r q‖ *
        Real.exp ((D.blocks.E2 + 2 * D.depthBound) * |z.im| / (D.stride * r : ℕ)) ≤
      M.amplitude * M.sourceDensity r mode q * Real.exp (-(2 * Real.pi * |z.im|)) := by
  let P := M.paths r mode
  have hc := D.sourceBound_nonneg M.sinClearance_pos
  have hsum : 0 ≤ ∑ j, ‖((D.pole j).weight : ℂ)‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hamp : ‖((2 * Real.pi * Complex.I : ℂ)⁻¹)‖ * D.sourceBound M.sinClearance ≤ M.amplitude := by
    unfold amplitude
    linarith
  have hb (z : ℂ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
      (hh : ‖D.periodicSource z‖ ≤ D.sourceBound M.sinClearance *
        Real.exp (-(2 * Real.pi * |z.im|))) :
      ‖((2 * Real.pi * Complex.I : ℂ)⁻¹)‖ * ‖D.periodicSource z‖ * s * t ≤
        M.amplitude * (s * t) * Real.exp (-(2 * Real.pi * |z.im|)) := by
    calc
      _ ≤ (‖((2 * Real.pi * Complex.I : ℂ)⁻¹)‖ * (D.sourceBound M.sinClearance *
          Real.exp (-(2 * Real.pi * |z.im|)))) * s * t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hh (norm_nonneg _)) hs) ht
      _ = (‖((2 * Real.pi * Complex.I : ℂ)⁻¹)‖ * D.sourceBound M.sinClearance) *
          (s * t) * Real.exp (-(2 * Real.pi * |z.im|)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hamp (mul_nonneg hs ht)) (Real.exp_pos _).le
  rcases q with (t | t) | p
  · have hh := D.norm_periodicSource_le M.sinClearance_pos (M.sine_guard r hr mode (Sum.inl t) hq)
    dsimp [ClassDPhysicalPaths.helperPoint, ClassDPhysicalPaths.center, ClassDPhysicalPaths.weight,
      sourceDensity, P] at hh ⊢
    rw [norm_mul, norm_mul, norm_neg]
    exact hb _ _ _ (norm_nonneg _) (Real.exp_pos _).le hh
  · have hh := D.norm_periodicSource_le M.sinClearance_pos (M.sine_guard r hr mode (Sum.inr t) hq)
    dsimp [ClassDPhysicalPaths.helperPoint, ClassDPhysicalPaths.center, ClassDPhysicalPaths.weight,
      sourceDensity, P] at hh ⊢
    rw [norm_mul, norm_mul]
    exact hb _ _ _ (norm_nonneg _) (Real.exp_pos _).le hh
  · have hreal := (M.helperGeometry r hr mode).real p hq
    dsimp [ClassDPhysicalPaths.helperPoint, ClassDPhysicalPaths.weight, sourceDensity, P]
    simp only [hreal, abs_zero, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
    have hd := D.norm_residueWeight_le r p
    unfold amplitude
    linarith [mul_nonneg (norm_nonneg ((2 * Real.pi * Complex.I : ℂ)⁻¹)) hc]

private theorem withDensity_map_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) (μ : Measure X) {g : Y → ℝ≥0∞} (hg : Measurable g) :
    (μ.map f).withDensity g = (μ.withDensity (g ∘ f)).map f := by
  ext A hA
  rw [withDensity_apply _ hA, Measure.map_apply hf hA, withDensity_apply _ (hf hA),
    ← lintegral_indicator hA, lintegral_map (hg.indicator hA) hf, ← lintegral_indicator (hf hA)]
  congr 1

noncomputable def oldSites (M : MarkedFor D W) (r : ℕ) (mode : W.Mode) : Finset W.X := by
  classical
  exact (D.residueLabels r (M.paths r mode).crossing).image (M.residueLabel r mode)

theorem oldSites_valid (M : MarkedFor D W) (r : ℕ) (hr : M.start ≤ r) (mode : W.Mode)
    {q : W.X} (hq : q ∈ M.oldSites r mode) :
    q ∈ W.sites mode (D.stride * r) ∧ q ∉ W.probeSet := by
  classical
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  exact M.residue_site r hr mode p hp

theorem residueLabel_injOn (M : MarkedFor D W) (r : ℕ) (hr : M.start ≤ r) (mode : W.Mode) :
    Set.InjOn (M.residueLabel r mode) (D.residueLabels r (M.paths r mode).crossing : Set D.ResidueLabel) := by
  intro q hq p hp he
  by_contra h
  have hsep := (M.helperGeometry r hr mode).radius_gap q hq p hp h
  have hs : (D.stride * r : ℕ) ≠ 0 :=
    Nat.ne_of_gt (Nat.mul_pos D.stride_pos (M.start_pos.trans_le hr))
  have hs' : ((D.stride * r : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hs
  have hp' := congrArg W.point he
  rw [M.residue_point r hr mode q hq, M.residue_point r hr mode p hp] at hp'
  rw [(div_left_inj' hs').mp hp', sub_self, norm_zero] at hsep
  exact (not_le_of_gt M.helperSeparation_pos) hsep

/-- The physical derivative and its tail reserve push forward to the same
continuum measure as WeakHyp, with exactly one Dirac mass per old helper. -/
theorem weighted_source_le (M : MarkedFor D W) (r : ℕ) (hr : M.start ≤ r) (mode : W.Mode) :
    letI := W.space
    let n := D.stride * r
    (((M.paths r mode).sourceMeasure r).withDensity (fun q =>
      ENNReal.ofReal (M.sourceDensity r mode q))).map (M.sourceLabel r mode) ≤
      (2 * ENNReal.ofReal (M.chartFactor * ((n : ℝ) + 1) ^ M.chartPower)) • W.measure mode +
        ∑ q ∈ M.oldSites r mode, Measure.dirac q := by
  classical
  letI := W.space
  let P := M.paths r mode
  let f := M.sourceLabel r mode
  let g := ENNReal.ofReal ∘ M.sourceDensity r mode
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  let u : ℝ → ClassDPhysicalPaths.Label D := fun t => Sum.inl (Sum.inl t)
  let l : ℝ → ClassDPhysicalPaths.Label D := fun t => Sum.inl (Sum.inr t)
  have hf : Measurable f := M.measurable_sourceLabel r mode
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (M.measurable_sourceDensity r mode)
  have hu : Measurable u := measurable_inl.comp measurable_inl
  have hl : Measurable l := measurable_inl.comp measurable_inr
  let K := ENNReal.ofReal (M.chartFactor * (((D.stride * r : ℕ) : ℝ) + 1) ^ M.chartPower)
  have H₁ : ((μ.map u).withDensity g).map f ≤ K • W.measure mode := by
    rw [withDensity_map_eq hu μ hg, Measure.map_map hf hu]
    exact M.upper_chart r hr mode
  have H₂ : ((μ.map l).withDensity g).map f ≤ K • W.measure mode := by
    rw [withDensity_map_eq hl μ hg, Measure.map_map hf hl]
    exact M.lower_chart r hr mode
  have hAtomic (A : Finset D.ResidueLabel) :
      (((∑ q ∈ A, Measure.dirac (Sum.inr q) : Measure (ClassDPhysicalPaths.Label D)).withDensity g).map f) =
        ∑ q ∈ A, Measure.dirac (M.residueLabel r mode q) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert q A hq ih =>
      rw [Finset.sum_insert hq, Finset.sum_insert hq, withDensity_add_measure,
        Measure.map_add _ _ hf, ih, dirac_withDensity' hg]
      have h1 : g (Sum.inr q) = 1 := ENNReal.ofReal_one
      rw [h1, one_smul, Measure.map_dirac' hf]
      rfl
  change ((P.sourceMeasure r).withDensity g).map f ≤ (2 * K) • W.measure mode +
    ∑ q ∈ M.oldSites r mode, Measure.dirac q
  rw [ClassDPhysicalPaths.sourceMeasure, withDensity_add_measure, withDensity_add_measure,
    Measure.map_add _ _ hf, Measure.map_add _ _ hf, hAtomic]
  rw [oldSites, Finset.sum_image (fun q hq p hp => M.residueLabel_injOn r hr mode hq hp)]
  refine add_le_add_left (add_le_add H₁ H₂ |>.trans_eq ?_) _
  rw [← add_smul, two_mul]

end MarkedFor

open CatalanLambda.Decay (cexpr) in
def MarkedFor.helperDetBound {D : ClassDRationalDesign} {ρ contactLoss : ℝ}
    {W : ClassDTrial D.toClassDDesign ρ contactLoss} (M : MarkedFor D W) (c₁ c₂ : ℝ) : Prop :=
  ∀ (r : ℕ), M.start ≤ r → ∀ (mode : W.Mode) {k : ℕ} (s : Fin k → ℕ), Function.Injective s →
    ∀ q : Fin k → ClassDPhysicalPaths.Label D, (∀ l, (M.paths r mode).active r (q l)) →
      ‖(Matrix.of fun i j : Fin k => (M.paths r mode).rows (s i) (q j)).det‖ ≤
        Real.exp ((k : ℝ) * (c₁ + c₂ * Real.log ((k : ℝ) + 1))) *
          ‖cexpr (fun l => (M.paths r mode).helperPoint (M.helper r mode) (q l))
            (fun i => (s i : ℂ))‖

end ClassDTrial

/-- The physical signed source equipped with its uniform ordinary-minor
helper comparison. All moments come from the rational design. -/
inductive ClassDCarrier : (D : ClassDDesign) → {ρ contactLoss : ℝ} → ClassDTrial D ρ contactLoss → Type 1
  | ofPhysical (D : ClassDRationalDesign) {ρ contactLoss : ℝ}
      (W : ClassDTrial D.toClassDDesign ρ contactLoss) (M : ClassDTrial.MarkedFor D W)
      (c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
      (hcompare : M.helperDetBound c₁ c₂) : ClassDCarrier D.toClassDDesign W

/-- A rational periodic design and its marked solved curve determine the
source and its helper comparison uniformly in the native scale. -/
theorem classDCarrier_of_design (D : ClassDRationalDesign) (ρ : ℝ) {contactLoss : ℝ}
    (W : ClassDTrial D.toClassDDesign ρ contactLoss) (hmark : ClassDTrial.MarkedFor D W) :
    Nonempty (ClassDCarrier D.toClassDDesign W) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hcomp⟩ := ClassDPhysicalPaths.exists_helper_det_bound D
    hmark.helperDisplacement_nonneg hmark.helperSeparation_pos hmark.contourSeparation_pos
    hmark.poleClearance_pos
  refine ⟨.ofPhysical D W hmark c₁ c₂ hc₁ hc₂ ?_⟩
  intro r hr mode k s hs q hq
  exact hcomp (hmark.paths r mode) r (hmark.helper r mode) (hmark.helperGeometry r hr mode)
    s hs q hq

end CatalanCore.Uniform.Decay.Class



