module

public import CatalanCore.Uniform.Content.Machine.HeadSize

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.UR
open GuardedDensity

namespace GExpr.HeadCompile.PrimitiveCuts
open MeasureTheory Set Filter

/-- Primitive cut lists are proof witnesses; the public compiler never calls them. -/
def floorCuts (env : List ℤ) (X U : ℚ) (a : Affine) : List ℚ :=
  ((floorRuns env (1/U) X a).drop 1).map (fun r => r.lower)

def atomCuts (X U : ℚ) (g : RootAtom) : List ℚ :=
  ((atomRuns (1/U) X g).drop 1).map (fun r => r.lower)

def integerCuts (env : List ℤ) (X U : ℚ) : IExpr → List ℚ
  | .coefficient _ => []
  | .floor a => floorCuts env X U a
  | .add a b => integerCuts env X U a ++ integerCuts env X U b
  | .neg a => integerCuts env X U a
  | .mul a b => integerCuts env X U a ++ integerCuts env X U b
  | .mod a _ => integerCuts env X U a

def guardCuts (env : List ℤ) (X U : ℚ) : Guard → List ℚ
  | .affine a strict => atomCuts X U (a.threshold env 0 strict)
  | .integer a b _ => integerCuts env X U a ++ integerCuts env X U b
  | .and a b => guardCuts env X U a ++ guardCuts env X U b
  | .or a b => guardCuts env X U a ++ guardCuts env X U b
  | .not a => guardCuts env X U a

theorem floorCuts_length (env : List ℤ) (B : ℕ) (X U : ℚ) (a : Affine)
    (hU : 0 < U) (hw : 1/U < X) (he : ∀ z ∈ env, |(z : ℝ)| ≤ (B : ℝ)) :
    (floorCuts env X U a).length ≤ a.jumps B X U := by
  have h := floorRuns_length_le_jumps a B env X U (1/U) X hU
    (le_refl _) hw.le (le_refl _) he
  simp only [floorCuts,List.length_map,List.length_drop]
  omega

theorem atomCuts_length (X U : ℚ) (g : RootAtom) : (atomCuts X U g).length ≤ 1 := by
  have h := atomRuns_length (1/U) X g
  simp only [atomCuts,List.length_map,List.length_drop]
  omega

theorem integerCuts_length (env : List ℤ) (B : ℕ) (X U : ℚ) (a : IExpr)
    (hU : 0 < U) (hw : 1/U < X) (he : ∀ z ∈ env, |(z : ℝ)| ≤ (B : ℝ)) :
    (integerCuts env X U a).length ≤ a.jumps B X U := by
  induction a with
  | coefficient c => simp [integerCuts,IExpr.jumps]
  | floor a => exact floorCuts_length env B X U a hU hw he
  | add a b ha hb => simpa only [integerCuts,IExpr.jumps,List.length_append] using Nat.add_le_add ha hb
  | neg a ha => exact ha
  | mul a b ha hb => simpa only [integerCuts,IExpr.jumps,List.length_append] using Nat.add_le_add ha hb
  | mod a m ha => exact ha

theorem guardCuts_length (env : List ℤ) (B : ℕ) (X U : ℚ) (g : Guard)
    (hU : 0 < U) (hw : 1/U < X) (he : ∀ z ∈ env, |(z : ℝ)| ≤ (B : ℝ)) :
    (guardCuts env X U g).length ≤ g.jumps B X U := by
  induction g with
  | affine a strict => exact atomCuts_length X U _
  | integer a b strict =>
    have ha := integerCuts_length env B X U a hU hw he
    have hb := integerCuts_length env B X U b hU hw he
    simp only [guardCuts,Guard.jumps,List.length_append]
    omega
  | and a b ha hb => simpa only [guardCuts,Guard.jumps,List.length_append] using Nat.add_le_add ha hb
  | or a b ha hb => simpa only [guardCuts,Guard.jumps,List.length_append] using Nat.add_le_add ha hb
  | not a ha => exact ha

theorem floor_constant (env : List ℤ) (X U : ℚ) (a : Affine) (lo hi : ℚ)
    (hU : 0 < U) (hlo : 1/U ≤ lo) (hwin : lo < hi) (hhi : hi ≤ X)
    (hc : ∀ c ∈ floorCuts env X U a, ¬(lo < c ∧ c < hi)) :
    ∃ k : ℤ, ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), ⌊a.cont env x⌋ = k := by
  have hp := floorRuns_partition env (1/U) X a (one_div_pos.mpr hU)
  obtain ⟨r,hr,hl,hh⟩ := hp.unbroken hwin hlo hhi hc
  refine ⟨r.value,?_⟩
  intro x hx
  have hx' : r.Active x := ⟨(Rat.cast_le.mpr hl).trans_lt hx.1,hx.2.trans_le (Rat.cast_le.mpr hh)⟩
  have hx0 : 0 < x := (Rat.cast_pos.mpr (one_div_pos.mpr hU)).trans_le
    ((Rat.cast_le.mpr hlo).trans hx.1.le)
  exact (floorRuns_sound env (1/U) X a r hr x hx' hx0).symm

theorem atom_constant (X U : ℚ) (g : RootAtom) (lo hi : ℚ)
    (hlo : 1/U ≤ lo) (hwin : lo < hi) (hhi : hi ≤ X)
    (hc : ∀ c ∈ atomCuts X U g, ¬(lo < c ∧ c < hi)) :
    ∃ v : Bool, ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), g.holds x ↔ v = true := by
  have hp := atomRuns_partition (1/U) X g
  obtain ⟨r,hr,hl,hh⟩ := hp.unbroken hwin hlo hhi hc
  refine ⟨r.value,?_⟩
  intro x hx
  have hx' : r.Active x := ⟨(Rat.cast_le.mpr hl).trans_lt hx.1,hx.2.trans_le (Rat.cast_le.mpr hh)⟩
  exact (atomRuns_sound (1/U) X g r hr x hx').symm

theorem integer_constant (env : List ℤ) (X U : ℚ) (a : IExpr) (lo hi : ℚ)
    (hU : 0 < U) (hlo : 1/U ≤ lo) (hwin : lo < hi) (hhi : hi ≤ X)
    (hc : ∀ c ∈ integerCuts env X U a, ¬(lo < c ∧ c < hi)) :
    ∃ k : ℤ, ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), a.cont env x = k := by
  induction a with
  | coefficient c => exact ⟨c.eval env,fun _ _ => rfl⟩
  | floor a => exact floor_constant env X U a lo hi hU hlo hwin hhi hc
  | add a b ha hb =>
    obtain ⟨k,hk⟩ := ha (fun c hm => hc c (List.mem_append_left _ hm))
    obtain ⟨j,hj⟩ := hb (fun c hm => hc c (List.mem_append_right _ hm))
    exact ⟨k+j,fun x hx => by simp only [IExpr.cont,hk x hx,hj x hx]⟩
  | neg a ha =>
    obtain ⟨k,hk⟩ := ha hc
    exact ⟨-k,fun x hx => by simp only [IExpr.cont,hk x hx]⟩
  | mul a b ha hb =>
    obtain ⟨k,hk⟩ := ha (fun c hm => hc c (List.mem_append_left _ hm))
    obtain ⟨j,hj⟩ := hb (fun c hm => hc c (List.mem_append_right _ hm))
    exact ⟨k*j,fun x hx => by simp only [IExpr.cont,hk x hx,hj x hx]⟩
  | mod a m ha =>
    obtain ⟨k,hk⟩ := ha hc
    exact ⟨k % (m : ℤ),fun x hx => by simp only [IExpr.cont,hk x hx]⟩

theorem guard_constant (env : List ℤ) (X U : ℚ) (g : Guard) (lo hi : ℚ)
    (hU : 0 < U) (hlo : 1/U ≤ lo) (hwin : lo < hi) (hhi : hi ≤ X)
    (hc : ∀ c ∈ guardCuts env X U g, ¬(lo < c ∧ c < hi)) :
    ∃ v : Bool, ∀ x ∈ Ioo (lo : ℝ) (hi : ℝ), g.cont env x ↔ v = true := by
  induction g with
  | affine a strict =>
    obtain ⟨v,hv⟩ := atom_constant X U (a.threshold env 0 strict) lo hi hlo hwin hhi hc
    refine ⟨v,?_⟩
    intro x hx
    have hx0 : 0 < x := (Rat.cast_pos.mpr (one_div_pos.mpr hU)).trans_le
      ((Rat.cast_le.mpr hlo).trans hx.1.le)
    have ht : (a.threshold env 0 strict).holds x ↔ (Guard.affine a strict).cont env x := by
      simpa only [Guard.cont,Int.cast_zero] using a.threshold_holds env 0 strict x hx0
    exact ht.symm.trans (hv x hx)
  | integer a b strict =>
    obtain ⟨k,hk⟩ := integer_constant env X U a lo hi hU hlo hwin hhi
      (fun c hm => hc c (List.mem_append_left _ hm))
    obtain ⟨j,hj⟩ := integer_constant env X U b lo hi hU hlo hwin hhi
      (fun c hm => hc c (List.mem_append_right _ hm))
    refine ⟨if strict then decide (k<j) else decide (k≤j),?_⟩
    intro x hx
    cases strict <;> simp [Guard.cont,hk x hx,hj x hx]
  | and a b ha hb =>
    obtain ⟨va,hva⟩ := ha (fun c hm => hc c (List.mem_append_left _ hm))
    obtain ⟨vb,hvb⟩ := hb (fun c hm => hc c (List.mem_append_right _ hm))
    exact ⟨va && vb,fun x hx => by simp [Guard.cont,hva x hx,hvb x hx]⟩
  | or a b ha hb =>
    obtain ⟨va,hva⟩ := ha (fun c hm => hc c (List.mem_append_left _ hm))
    obtain ⟨vb,hvb⟩ := hb (fun c hm => hc c (List.mem_append_right _ hm))
    exact ⟨va || vb,fun x hx => by simp [Guard.cont,hva x hx,hvb x hx]⟩
  | not a ha =>
    obtain ⟨v,hv⟩ := ha hc
    exact ⟨!v,fun x hx => by simp [Guard.cont,hv x hx]⟩

/-- All primitive cuts of the syntactically bounded index environments.
This is used only in the global cardinality proof, not in the live compiler. -/
def exprCuts (B : ℕ) (X U : ℚ) (env : List ℤ) : GExpr → List ℚ
  | .affine _ _ _ => []
  | .integer a => integerCuts env X U a
  | .add a b => exprCuts B X U env a ++ exprCuts B X U env b
  | .scale _ a => exprCuts B X U env a
  | .indexScale _ a => exprCuts B X U env a
  | .choose g a b => guardCuts env X U g ++ exprCuts B X U env a ++ exprCuts B X U env b
  | .min a b => exprCuts B X U env a ++ exprCuts B X U env b
  | .max a b => exprCuts B X U env a ++ exprCuts B X U env b
  | .sum l h body =>
      let N := l.bound B X U+h.bound B X U
      integerCuts env X U l ++ integerCuts env X U h ++
        (GExpr.indices (-(N : ℤ)) N).flatMap (fun i => exprCuts (Nat.max B N) X U (i::env) body)
  | .labels order body =>
      order.flatMap fun i => exprCuts (Nat.max B ((order.map Int.natAbs).foldr Nat.max 0)) X U (i::env) body
  | .residue a => floorCuts env X U a.toAffine

theorem exprCuts_length (B : ℕ) (X U : ℚ) (env : List ℤ) (E : GExpr)
    (hU : 0 < U) (hw : 1/U < X) (he : ∀ z ∈ env, |(z : ℝ)| ≤ (B : ℝ)) :
    (exprCuts B X U env E).length ≤ E.jumps B X U := by
  induction E generalizing B env with
  | affine a b offset => simp [exprCuts,GExpr.jumps]
  | integer a => exact integerCuts_length env B X U a hU hw he
  | add a b ha hb =>
    simpa only [exprCuts,GExpr.jumps,List.length_append] using Nat.add_le_add (ha B env he) (hb B env he)
  | scale c a ha => exact ha B env he
  | indexScale c a ha => exact ha B env he
  | choose g a b ha hb =>
    simpa only [exprCuts,GExpr.jumps,List.length_append,Nat.add_assoc] using
      Nat.add_le_add (guardCuts_length env B X U g hU hw he) (Nat.add_le_add (ha B env he) (hb B env he))
  | min a b ha hb =>
    simpa only [exprCuts,GExpr.jumps,List.length_append] using Nat.add_le_add (ha B env he) (hb B env he)
  | max a b ha hb =>
    simpa only [exprCuts,GExpr.jumps,List.length_append] using Nat.add_le_add (ha B env he) (hb B env he)
  | sum l h body ih =>
    let N := l.bound B X U+h.bound B X U
    have hparts : ∀ i ∈ GExpr.indices (-(N : ℤ)) N,
        (exprCuts (Nat.max B N) X U (i::env) body).length ≤ body.jumps (Nat.max B N) X U := by
      intro i hi
      have hb := (mem_indices_iff _ _ _).mp hi
      have hiR : |(i : ℝ)| ≤ (N : ℝ) := by
        exact_mod_cast (abs_le.mpr hb : |i| ≤ (N : ℤ))
      exact ih _ (i::env) (GExpr.HeadBound.env_cons_abs_le B N env i he hiR)
    have hlen : (GExpr.indices (-(N : ℤ)) N).length = 2*N+1 := by
      simp only [GExpr.indices,List.length_map,List.length_range]
      omega
    have hbody := PieceBound.flatMap_length_le (GExpr.indices (-(N : ℤ)) N)
      (fun i => exprCuts (Nat.max B N) X U (i::env) body) (body.jumps (Nat.max B N) X U) hparts
    rw [hlen,mul_comm] at hbody
    simpa only [exprCuts,GExpr.jumps,List.length_append,Nat.add_assoc] using
      Nat.add_le_add (integerCuts_length env B X U l hU hw he)
        (Nat.add_le_add (integerCuts_length env B X U h hU hw he) hbody)
  | labels order body ih =>
    simp only [exprCuts,GExpr.jumps]
    rw [Nat.mul_comm]
    apply PieceBound.flatMap_length_le
    intro i hi
    exact ih _ (i::env) (GExpr.HeadBound.env_cons_abs_le B _ env i he (GExpr.HeadBound.label_abs_le order i hi))
  | residue a => exact floorCuts_length env B X U a.toAffine hU hw he

open PieceBound

/-- The semantic formula at one primitive component. It is a proof witness only. -/
noncomputable def frozen (env : List ℤ) (lo hi : ℚ) : GExpr → Formula
  | .affine a b _ => .affine ⟨a.eval env,b.eval env⟩
  | .integer a => .affine ⟨(a.cont env (((lo+hi)/2 : ℚ) : ℝ) : ℚ),0⟩
  | .add a b => .binary .add (frozen env lo hi a) (frozen env lo hi b)
  | .scale c a => .scale c (frozen env lo hi a)
  | .indexScale c a => .scale (c.eval env) (frozen env lo hi a)
  | .choose g a b => by
      classical
      exact if g.cont env (((lo+hi)/2 : ℚ) : ℝ) then frozen env lo hi a else frozen env lo hi b
  | .min a b => .binary .min (frozen env lo hi a) (frozen env lo hi b)
  | .max a b => .binary .max (frozen env lo hi a) (frozen env lo hi b)
  | .sum l h body =>
      (GExpr.indices (l.cont env (((lo+hi)/2 : ℚ) : ℝ)) (h.cont env (((lo+hi)/2 : ℚ) : ℝ))).foldl
        (fun acc i => .binary .add acc (frozen (i::env) lo hi body)) (.affine ⟨0,0⟩)
  | .labels order body => order.foldl
      (fun acc i => .binary .add acc (frozen (i::env) lo hi body)) (.affine ⟨0,0⟩)
  | .residue a => .affine ⟨a.slope.eval env,
      a.intercept.eval env-(⌊a.toAffine.cont env (((lo+hi)/2 : ℚ) : ℝ)⌋ : ℚ)⟩

theorem formula_fold_leaves_le {ι : Type} (order : List ι) (f : ι → Formula) (M : ℕ)
    (hf : ∀ i ∈ order, (f i).leaves ≤ M) (acc : Formula) :
    (order.foldl (fun out i => Formula.binary .add out (f i)) acc).leaves ≤ acc.leaves+order.length*M := by
  induction order generalizing acc with
  | nil => simp
  | cons i is ih =>
    have hi := hf i List.mem_cons_self
    have ht := ih (fun j hj => hf j (List.mem_cons_of_mem _ hj)) (.binary .add acc (f i))
    simp only [List.foldl_cons,List.length_cons,Formula.leaves] at *
    rw [Nat.add_mul,Nat.one_mul]
    omega

theorem midpoint_mem (lo hi : ℚ) (h : lo < hi) :
    (((lo+hi)/2 : ℚ) : ℝ) ∈ Ioo (lo : ℝ) (hi : ℝ) := by
  constructor
  · exact_mod_cast (show lo < (lo+hi)/2 by linarith)
  · exact_mod_cast (show (lo+hi)/2 < hi by linarith)

theorem bound_values (B : ℕ) (env : List ℤ) (X U lo hi : ℚ) (l h : IExpr)
    (hU : 0 < U) (hlo : 1/U ≤ lo) (hwin : lo < hi) (hhi : hi ≤ X)
    (he : ∀ z ∈ env, |(z : ℝ)| ≤ (B : ℝ)) :
    |l.cont env (((lo+hi)/2 : ℚ) : ℝ)| ≤ (l.bound B X U : ℤ) ∧
      |h.cont env (((lo+hi)/2 : ℚ) : ℝ)| ≤ (h.bound B X U : ℤ) := by
  have hm := midpoint_mem lo hi hwin
  have hc := GExpr.HeadBound.head_coordinates X U hU (((lo+hi)/2 : ℚ) : ℝ)
    ((Rat.cast_le.mpr hlo).trans hm.1.le) (hm.2.le.trans (Rat.cast_le.mpr hhi))
  have hR : 0 ≤ Max.max X U := hU.le.trans (le_max_right _ _)
  exact ⟨by exact_mod_cast GExpr.HeadBound.integer_abs_le l B X U env _ he hR hc,
    by exact_mod_cast GExpr.HeadBound.integer_abs_le h B X U env _ he hR hc⟩

theorem bounded_index (B : ℕ) (env : List ℤ) (X U lo hi : ℚ) (l h : IExpr)
    (hU : 0 < U) (hlo : 1/U ≤ lo) (hwin : lo < hi) (hhi : hi ≤ X)
    (he : ∀ z ∈ env, |(z : ℝ)| ≤ (B : ℝ)) (i : ℤ)
    (hi' : i ∈ GExpr.indices (l.cont env (((lo+hi)/2 : ℚ) : ℝ)) (h.cont env (((lo+hi)/2 : ℚ) : ℝ))) :
    i ∈ GExpr.indices (-((l.bound B X U+h.bound B X U : ℕ) : ℤ)) (l.bound B X U+h.bound B X U) := by
  have hb := bound_values B env X U lo hi l h hU hlo hwin hhi he
  have hm := (mem_indices_iff _ _ _).mp hi'
  apply (mem_indices_iff _ _ _).mpr
  have hl := abs_le.mp hb.1
  have hh := abs_le.mp hb.2
  constructor <;> omega

theorem indices_length_bounded (B : ℕ) (env : List ℤ) (X U lo hi : ℚ) (l h : IExpr)
    (hU : 0 < U) (hlo : 1/U ≤ lo) (hwin : lo < hi) (hhi : hi ≤ X)
    (he : ∀ z ∈ env, |(z : ℝ)| ≤ (B : ℝ)) :
    (GExpr.indices (l.cont env (((lo+hi)/2 : ℚ) : ℝ)) (h.cont env (((lo+hi)/2 : ℚ) : ℝ))).length ≤
      2*(l.bound B X U+h.bound B X U)+1 := by
  have hb := bound_values B env X U lo hi l h hU hlo hwin hhi he
  have hl := abs_le.mp hb.1
  have hh := abs_le.mp hb.2
  simp only [GExpr.indices,List.length_map,List.length_range]
  omega

theorem frozen_leaves (E : GExpr) (B : ℕ) (env : List ℤ) (X U lo hi : ℚ)
    (hU : 0 < U) (hlo : 1/U ≤ lo) (hwin : lo < hi) (hhi : hi ≤ X)
    (he : ∀ z ∈ env, |(z : ℝ)| ≤ (B : ℝ)) :
    (frozen env lo hi E).leaves ≤ E.size B X U := by
  classical
  induction E generalizing B env with
  | affine a b offset => exact le_refl _
  | integer a => simp only [frozen,Formula.leaves,GExpr.size]; omega
  | add a b ha hb =>
    have ha := ha B env he
    have hb := hb B env he
    simp only [frozen,Formula.leaves,GExpr.size]
    omega
  | scale c a ha =>
    have ha := ha B env he
    simp only [frozen,Formula.leaves,GExpr.size]
    omega
  | indexScale c a ha =>
    have ha := ha B env he
    simp only [frozen,Formula.leaves,GExpr.size]
    omega
  | choose g a b ha hb =>
    have ha := ha B env he
    have hb := hb B env he
    simp only [frozen,GExpr.size]
    split <;> omega
  | min a b ha hb =>
    have ha := ha B env he
    have hb := hb B env he
    simp only [frozen,Formula.leaves,GExpr.size]
    omega
  | max a b ha hb =>
    have ha := ha B env he
    have hb := hb B env he
    simp only [frozen,Formula.leaves,GExpr.size]
    omega
  | sum l h body ih =>
    let N := l.bound B X U+h.bound B X U
    let is := GExpr.indices (l.cont env (((lo+hi)/2 : ℚ) : ℝ)) (h.cont env (((lo+hi)/2 : ℚ) : ℝ))
    have hm : ∀ i ∈ is, (frozen (i::env) lo hi body).leaves ≤ body.size (Nat.max B N) X U := by
      intro i hi'
      have hp := (mem_indices_iff _ _ _).mp (bounded_index B env X U lo hi l h hU hlo hwin hhi he i hi')
      have hiR : |(i : ℝ)| ≤ (N : ℝ) := by exact_mod_cast (abs_le.mpr hp : |i| ≤ (N : ℤ))
      exact ih _ (i::env) (GExpr.HeadBound.env_cons_abs_le B N env i he hiR)
    have hf := formula_fold_leaves_le is (fun i => frozen (i::env) lo hi body)
      (body.size (Nat.max B N) X U) hm (.affine ⟨0,0⟩)
    have hl := indices_length_bounded B env X U lo hi l h hU hlo hwin hhi he
    have hmul := Nat.mul_le_mul_right (body.size (Nat.max B N) X U) hl
    exact hf.trans (Nat.add_le_add_left hmul 1)
  | labels order body ih =>
    have hm : ∀ i ∈ order, (frozen (i::env) lo hi body).leaves ≤
        body.size (Nat.max B ((order.map Int.natAbs).foldr Nat.max 0)) X U := by
      intro i hi'
      exact ih _ (i::env) (GExpr.HeadBound.env_cons_abs_le B _ env i he (GExpr.HeadBound.label_abs_le order i hi'))
    exact formula_fold_leaves_le order _ _ hm (.affine ⟨0,0⟩)
  | residue a => exact le_refl _

theorem formula_fold_value {ι : Type} (order : List ι) (f : ι → Formula) (acc : Formula) (x : ℝ) :
    (order.foldl (fun out i => Formula.binary .add out (f i)) acc).value x =
      acc.value x+(order.map (fun i => (f i).value x)).sum := by
  induction order generalizing acc with
  | nil => simp
  | cons i is ih =>
    simpa only [List.foldl_cons,Formula.value,BinOp.eval,List.map_cons,List.sum_cons,add_assoc] using
      ih (.binary .add acc (f i))

theorem frozen_value (E : GExpr) (B : ℕ) (env : List ℤ) (X U lo hi : ℚ)
    (hU : 0 < U) (hlo : 1/U ≤ lo) (hwin : lo < hi) (hhi : hi ≤ X)
    (he : ∀ z ∈ env, |(z : ℝ)| ≤ (B : ℝ))
    (hc : ∀ c ∈ exprCuts B X U env E, ¬(lo < c ∧ c < hi))
    (x : ℝ) (hx : x ∈ Ioo (lo : ℝ) (hi : ℝ)) :
    (frozen env lo hi E).value x = E.contAt env x := by
  classical
  have hmid := midpoint_mem lo hi hwin
  induction E generalizing B env with
  | affine a b offset => rfl
  | integer a =>
    obtain ⟨k,hk⟩ := integer_constant env X U a lo hi hU hlo hwin hhi hc
    have hf := (hk _ hmid).trans (hk x hx).symm
    simp only [frozen,Formula.value,formValue,Rat.cast_intCast,Rat.cast_zero,zero_mul,add_zero,GExpr.contAt,hf]
  | add a b ha hb =>
    have ha := ha B env he (fun c hm => hc c (List.mem_append_left _ hm))
    have hb := hb B env he (fun c hm => hc c (List.mem_append_right _ hm))
    simpa only [frozen,Formula.value,BinOp.eval,GExpr.contAt] using congrArg₂ (·+·) ha hb
  | scale c a ha =>
    simpa only [frozen,Formula.value,GExpr.contAt] using congrArg (fun z : ℝ => (c : ℝ)*z) (ha B env he hc)
  | indexScale c a ha =>
    simpa only [frozen,Formula.value,GExpr.contAt,Rat.cast_intCast] using
      congrArg (fun z : ℝ => (c.eval env : ℝ)*z) (ha B env he hc)
  | choose g a b ha hb =>
    obtain ⟨v,hv⟩ := guard_constant env X U g lo hi hU hlo hwin hhi
      (fun c hm => hc c (List.mem_append_left _ (List.mem_append_left _ hm)))
    have hg : g.cont env (((lo+hi)/2 : ℚ) : ℝ) ↔ g.cont env x := (hv _ hmid).trans (hv x hx).symm
    simp only [frozen,GExpr.contAt]
    by_cases hm : g.cont env (((lo+hi)/2 : ℚ) : ℝ)
    · rw [if_pos hm,if_pos (hg.mp hm)]
      exact ha B env he (fun c hc' => hc c (List.mem_append_left _ (List.mem_append_right _ hc')))
    · rw [if_neg hm,if_neg (fun h => hm (hg.mpr h))]
      exact hb B env he (fun c hc' => hc c (List.mem_append_right _ hc'))
  | min a b ha hb =>
    have ha := ha B env he (fun c hm => hc c (List.mem_append_left _ hm))
    have hb := hb B env he (fun c hm => hc c (List.mem_append_right _ hm))
    simpa only [frozen,Formula.value,BinOp.eval,GExpr.contAt] using congrArg₂ Min.min ha hb
  | max a b ha hb =>
    have ha := ha B env he (fun c hm => hc c (List.mem_append_left _ hm))
    have hb := hb B env he (fun c hm => hc c (List.mem_append_right _ hm))
    simpa only [frozen,Formula.value,BinOp.eval,GExpr.contAt] using congrArg₂ Max.max ha hb
  | sum l h body ih =>
    obtain ⟨kl,hkl⟩ := integer_constant env X U l lo hi hU hlo hwin hhi
      (fun c hm => hc c (List.mem_append_left _ (List.mem_append_left _ hm)))
    obtain ⟨kh,hkh⟩ := integer_constant env X U h lo hi hU hlo hwin hhi
      (fun c hm => hc c (List.mem_append_left _ (List.mem_append_right _ hm)))
    have hlx := (hkl x hx).trans (hkl _ hmid).symm
    have hhx := (hkh x hx).trans (hkh _ hmid).symm
    simp only [frozen,formula_fold_value,Formula.value,formValue,Rat.cast_zero,zero_mul,zero_add,GExpr.contAt,hlx,hhx]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi'
    let N := l.bound B X U+h.bound B X U
    have hiN := bounded_index B env X U lo hi l h hU hlo hwin hhi he i hi'
    have hp := (mem_indices_iff _ _ _).mp hiN
    have hiR : |(i : ℝ)| ≤ (N : ℝ) := by exact_mod_cast (abs_le.mpr hp : |i| ≤ (N : ℤ))
    exact ih _ (i::env) (GExpr.HeadBound.env_cons_abs_le B N env i he hiR)
      (fun c hm => hc c (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,hiN,hm⟩)))
  | labels order body ih =>
    simp only [frozen,formula_fold_value,Formula.value,formValue,Rat.cast_zero,zero_mul,zero_add,GExpr.contAt]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi'
    exact ih _ (i::env) (GExpr.HeadBound.env_cons_abs_le B _ env i he (GExpr.HeadBound.label_abs_le order i hi'))
      (fun c hm => hc c (List.mem_flatMap.mpr ⟨i,hi',hm⟩))
  | residue a =>
    obtain ⟨k,hk⟩ := floor_constant env X U a.toAffine lo hi hU hlo hwin hhi hc
    have hf := (hk _ hmid).trans (hk x hx).symm
    have hx0 : 0 < x := (Rat.cast_pos.mpr (one_div_pos.mpr hU)).trans_le
      ((Rat.cast_le.mpr hlo).trans hx.1.le)
    simp only [frozen,Formula.value,hf]
    simpa only [GExpr.contAt,ReciprocalAffine.cont] using
      residue_formValue a env ⌊a.toAffine.cont env x⌋ x hx0

theorem floor_no_endpoint (env : List ℤ) (X U lo hi wlo whi : ℚ) (a : Affine)
    (hU : 0 < U) (hlo : 1/U ≤ lo) (hwin : lo < hi) (hhi : hi ≤ X) (hwlo : 1/U ≤ wlo)
    (hcuts : ∀ c ∈ floorCuts env X U a, ¬(lo < c ∧ c < hi))
    (r : Run ℤ) (hr : r ∈ floorRuns env wlo whi a) (c : ℚ)
    (hcw : wlo < c ∧ c < whi) (hc : lo < c ∧ c < hi) (he : r.Endpoint c) : False := by
  obtain ⟨k,hk⟩ := floor_constant env X U a lo hi hU hlo hwin hhi hcuts
  have hw0 := (one_div_pos.mpr hU).trans_le hwlo
  apply (floorRuns_partition env wlo whi a hw0).no_endpoint_of_constant
    (floorRuns_distinct env wlo whi a) k ?_ c hcw hc r hr he
  intro p hp x hx hpx
  have hx0 : 0 < x := (Rat.cast_pos.mpr (one_div_pos.mpr hU)).trans_le
    ((Rat.cast_le.mpr hlo).trans hx.1.le)
  exact (floorRuns_sound env wlo whi a p hp x hpx hx0).trans (hk x hx)

theorem atom_no_endpoint (X U lo hi wlo whi : ℚ) (g : RootAtom)
    (hlo : 1/U ≤ lo) (hwin : lo < hi) (hhi : hi ≤ X)
    (hcuts : ∀ c ∈ atomCuts X U g, ¬(lo < c ∧ c < hi))
    (r : Run Bool) (hr : r ∈ atomRuns wlo whi g) (c : ℚ)
    (hcw : wlo < c ∧ c < whi) (hc : lo < c ∧ c < hi) (he : r.Endpoint c) : False := by
  obtain ⟨k,hk⟩ := atom_constant X U g lo hi hlo hwin hhi hcuts
  apply (atomRuns_partition wlo whi g).no_endpoint_of_constant
    (atomRuns_distinct wlo whi g) k ?_ c hcw hc r hr he
  intro p hp x hx hpx
  have hv : p.value = true ↔ k = true := (atomRuns_sound wlo whi g p hp x hpx).trans (hk x hx)
  cases hvp : p.value <;> cases hvk : k <;> simp_all

theorem formula_fold_roots {ι : Type} (order : List ι) (f : ι → Formula) (acc : Formula)
    (lo hi : ℚ) (cs : List ℚ)
    (h : (order.foldl (fun out i => Formula.binary .add out (f i)) acc).RootsCovered lo hi cs) :
    acc.RootsCovered lo hi cs ∧ ∀ i ∈ order, (f i).RootsCovered lo hi cs := by
  induction order generalizing acc with
  | nil => exact ⟨h,by simp⟩
  | cons i is ih =>
    have ht := ih (.binary .add acc (f i)) h
    refine ⟨ht.1.1,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ht.1.2.1
    · exact ht.2 j hj

end GExpr.HeadCompile.PrimitiveCuts

#print axioms GExpr.HeadCompile.PrimitiveCuts.floor_no_endpoint
#print axioms GExpr.HeadCompile.PrimitiveCuts.formula_fold_roots
#print axioms GExpr.HeadCompile.PrimitiveCuts.frozen_value
#print axioms GExpr.HeadCompile.PrimitiveCuts.frozen_leaves
#print axioms GExpr.HeadCompile.PrimitiveCuts.exprCuts_length
#print axioms GExpr.HeadCompile.PrimitiveCuts.guard_constant
#print axioms GExpr.HeadCompile.PrimitiveCuts.floor_constant
#print axioms GExpr.HeadCompile.PrimitiveCuts.guardCuts_length
end CatalanCore.Uniform.Content.Generic.UR
