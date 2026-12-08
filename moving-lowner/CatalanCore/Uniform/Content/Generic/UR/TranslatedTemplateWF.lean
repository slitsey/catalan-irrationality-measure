module

public import CatalanCore.Uniform.Content.Generic.UR.GExprCoreCombinators
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityBudget
public import CatalanCore.Uniform.Content.Machine.TailEmit

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open GuardedDensity

/-- Enlarging a floor-enumeration budget preserves every integer floor site. -/
theorem translatedIExpr_floorBound_mono (a : IExpr) {B C : ℕ} (hBC : B ≤ C)
    (env : List ℤ) (x : ℝ) (h : a.FloorBound B env x) : a.FloorBound C env x := by
  induction a with
  | coefficient c => trivial
  | floor a =>
    dsimp only [IExpr.FloorBound] at h ⊢
    constructor <;> omega
  | add a b iha ihb => exact ⟨iha h.1,ihb h.2⟩
  | neg a ih => exact ih h
  | mul a b iha ihb => exact ⟨iha h.1,ihb h.2⟩
  | mod a m ih => exact ih h

theorem translatedGuard_floorBound_mono (g : Guard) {B C : ℕ} (hBC : B ≤ C)
    (env : List ℤ) (x : ℝ) (h : g.FloorBound B env x) : g.FloorBound C env x := by
  induction g with
  | affine a strict => trivial
  | integer a b strict =>
    exact ⟨translatedIExpr_floorBound_mono a hBC env x h.1,
      translatedIExpr_floorBound_mono b hBC env x h.2⟩
  | and a b iha ihb => exact ⟨iha h.1,ihb h.2⟩
  | or a b iha ihb => exact ⟨iha h.1,ihb h.2⟩
  | not a ih => exact ih h

/-- Budget monotonicity for the complete GExpr grammar, including bound indices. -/
theorem translatedGExpr_floorBound_mono (E : GExpr) {B C : ℕ} (hBC : B ≤ C)
    (env : List ℤ) (x : ℝ) (h : E.FloorBound B env x) : E.FloorBound C env x := by
  induction E generalizing env with
  | affine a b offset => trivial
  | integer a => exact translatedIExpr_floorBound_mono a hBC env x h
  | add a b iha ihb => exact ⟨iha env h.1,ihb env h.2⟩
  | scale c a ih => exact ih env h
  | indexScale c a ih => exact ih env h
  | choose g a b iha ihb =>
    dsimp only [GExpr.FloorBound] at h ⊢
    refine ⟨translatedGuard_floorBound_mono g hBC env x h.1,?_⟩
    split_ifs at h ⊢ with hg
    · exact iha env h.2
    · exact ihb env h.2
  | min a b iha ihb => exact ⟨iha env h.1,ihb env h.2⟩
  | max a b iha ihb => exact ⟨iha env h.1,ihb env h.2⟩
  | sum lo hi body ih =>
    exact ⟨translatedIExpr_floorBound_mono lo hBC env x h.1,
      translatedIExpr_floorBound_mono hi hBC env x h.2.1,
      fun i hi => ih (i::env) (h.2.2 i hi)⟩
  | labels order body ih => exact fun i hi => ih (i::env) (h i hi)
  | residue a =>
    dsimp only [GExpr.FloorBound,IExpr.FloorBound] at h ⊢
    constructor <;> omega

/-- Constant affine coefficients may carry the finite discrete endpoint offset. -/
noncomputable def translatedAffine_envelope (a b offset : Coeff) (X : ℚ) (hX : 0 < X) :
    (GExpr.affine a b offset).Envelope X := by
  let A : ℝ := |(a.eval [] : ℝ)| +|(b.eval [] : ℝ)| *(X : ℝ)
  let O : ℝ := |(offset.eval [] : ℝ)|
  have hA : 0 ≤ A := add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (Rat.cast_nonneg.mpr hX.le))
  refine ⟨A+O,A,add_nonneg hA (abs_nonneg _),hA,?_,?_⟩
  · intro x hx hxX
    change |(a.eval [] : ℝ)+(b.eval [] : ℝ)*x| ≤ A
    exact (abs_add_le _ _).trans (by
      rw [abs_mul,abs_of_pos hx]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hxX (abs_nonneg _)))
  · intro n p hn hp hpx
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    change |(a.eval [] : ℝ)*n+(b.eval [] : ℝ)*p+(offset.eval [] : ℝ)| ≤ (A+O)*n
    calc
      _ ≤ |(a.eval [] : ℝ)*n+(b.eval [] : ℝ)*p| +O := abs_add_le _ _
      _ ≤ |(a.eval [] : ℝ)*n| +|(b.eval [] : ℝ)*p| +O := by
        have hh := abs_add_le ((a.eval [] : ℝ)*n) ((b.eval [] : ℝ)*p)
        linarith only [hh]
      _ = |(a.eval [] : ℝ)| *n+|(b.eval [] : ℝ)| *p+O := by
        rw [abs_mul,abs_mul,abs_of_nonneg hn0,abs_of_nonneg hp0]
      _ ≤ |(a.eval [] : ℝ)| *n+|(b.eval [] : ℝ)| *(n*(X : ℝ))+O := by
        have hh := mul_le_mul_of_nonneg_left hpx (abs_nonneg (b.eval [] : ℝ))
        linarith only [hh]
      _ ≤ |(a.eval [] : ℝ)| *n+|(b.eval [] : ℝ)| *(n*(X : ℝ))+O*n := by
        have hh := mul_le_mul_of_nonneg_left hnR (abs_nonneg (offset.eval [] : ℝ))
        dsimp only [O] at hh ⊢
        linarith only [hh]
      _ = (A+O)*n := by dsimp only [A]; ring

/-- Affine syntax has no floor sites and no zero-tie restriction. -/
noncomputable def translatedAffine_wfCore (a b offset : Coeff) (X : ℚ) (hX : 0 < X) :
    (GExpr.affine a b offset).WFCore X :=
  ⟨hX,fun _ _ => ⟨0,fun _ _ _ => trivial⟩,trivial,translatedAffine_envelope a b offset X hX⟩

#print axioms translatedGExpr_floorBound_mono
#print axioms translatedAffine_wfCore

private theorem translatedMin_choice (a b : ℝ) : min a b = a ∨ min a b = b := by
  rcases le_total a b with h | h
  · exact Or.inl (min_eq_left h)
  · exact Or.inr (min_eq_right h)

private theorem translatedMax_choice (a b : ℝ) : max a b = a ∨ max a b = b := by
  rcases le_total a b with h | h
  · exact Or.inr (max_eq_right h)
  · exact Or.inl (max_eq_left h)

private noncomputable def translatedEnvelope_select (E A B : GExpr) (X : ℚ)
    (hA : A.Envelope X) (hB : B.Envelope X)
    (hCont : ∀ x, E.cont x = A.cont x ∨ E.cont x = B.cont x)
    (hDisc : ∀ n p, E.disc n p = A.disc n p ∨ E.disc n p = B.disc n p) :
    E.Envelope X where
  discreteBound := max hA.discreteBound hB.discreteBound
  continuumBound := max hA.continuumBound hB.continuumBound
  discrete_nonneg := hA.discrete_nonneg.trans (le_max_left _ _)
  continuum_nonneg := hA.continuum_nonneg.trans (le_max_left _ _)
  continuum := by
    intro x hx hxX
    rcases hCont x with h | h
    · rw [h]; exact (hA.continuum x hx hxX).trans (le_max_left _ _)
    · rw [h]; exact (hB.continuum x hx hxX).trans (le_max_right _ _)
  discrete := by
    intro n p hn hp hpx
    rcases hDisc n p with h | h
    · rw [h]
      exact (hA.discrete n p hn hp hpx).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n))
    · rw [h]
      exact (hB.discrete n p hn hp hpx).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg n))

noncomputable def translatedEnvelope_add {A B : GExpr} {X : ℚ}
    (hA : A.Envelope X) (hB : B.Envelope X) : (GExpr.add A B).Envelope X where
  discreteBound := hA.discreteBound+hB.discreteBound
  continuumBound := hA.continuumBound+hB.continuumBound
  discrete_nonneg := add_nonneg hA.discrete_nonneg hB.discrete_nonneg
  continuum_nonneg := add_nonneg hA.continuum_nonneg hB.continuum_nonneg
  continuum := by
    intro x hx hxX
    change |A.cont x+B.cont x| ≤ _
    exact (abs_add_le _ _).trans (add_le_add (hA.continuum x hx hxX) (hB.continuum x hx hxX))
  discrete := by
    intro n p hn hp hpx
    change |A.disc n p+B.disc n p| ≤ _
    calc
      _ ≤ |A.disc n p| +|B.disc n p| := abs_add_le _ _
      _ ≤ hA.discreteBound*n+hB.discreteBound*n :=
        add_le_add (hA.discrete n p hn hp hpx) (hB.discrete n p hn hp hpx)
      _ = _ := by ring

noncomputable def translatedEnvelope_scale (c : ℚ) {A : GExpr} {X : ℚ}
    (hA : A.Envelope X) : (GExpr.scale c A).Envelope X where
  discreteBound := |(c : ℝ)| *hA.discreteBound
  continuumBound := |(c : ℝ)| *hA.continuumBound
  discrete_nonneg := mul_nonneg (abs_nonneg _) hA.discrete_nonneg
  continuum_nonneg := mul_nonneg (abs_nonneg _) hA.continuum_nonneg
  continuum := by
    intro x hx hxX
    change |(c : ℝ)*A.cont x| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hA.continuum x hx hxX) (abs_nonneg _)
  discrete := by
    intro n p hn hp hpx
    change |(c : ℝ)*A.disc n p| ≤ _
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA.discrete n p hn hp hpx) (abs_nonneg _)

noncomputable def translatedEnvelope_min {A B : GExpr} {X : ℚ}
    (hA : A.Envelope X) (hB : B.Envelope X) : (GExpr.min A B).Envelope X :=
  translatedEnvelope_select _ A B X hA hB
    (fun x => translatedMin_choice _ _) (fun n p => translatedMin_choice _ _)

noncomputable def translatedEnvelope_max {A B : GExpr} {X : ℚ}
    (hA : A.Envelope X) (hB : B.Envelope X) : (GExpr.max A B).Envelope X :=
  translatedEnvelope_select _ A B X hA hB
    (fun x => translatedMax_choice _ _) (fun n p => translatedMax_choice _ _)

noncomputable def translatedEnvelope_choose (g : Guard) {A B : GExpr} {X : ℚ}
    (hA : A.Envelope X) (hB : B.Envelope X) : (GExpr.choose g A B).Envelope X := by
  classical
  apply translatedEnvelope_select _ A B X hA hB
  · intro x
    dsimp only [GExpr.cont,GExpr.contAt]
    split <;> simp
  · intro n p
    dsimp only [GExpr.disc,GExpr.discAt]
    split <;> simp

private noncomputable def translatedWFCore_pair (E A B : GExpr) {X : ℚ}
    (hA : A.WFCore X) (hB : B.WFCore X)
    (hEnvelope : E.Envelope X) (hTies : E.ZeroTies X [])
    (hFloor : ∀ N x, E.FloorBound N [] x ↔ A.FloorBound N [] x ∧ B.FloorBound N [] x) :
    E.WFCore X := by
  refine ⟨hA.window_pos,?_,hTies,hEnvelope⟩
  intro t ht
  obtain ⟨a,ha⟩ := hA.compact t ht
  obtain ⟨b,hb⟩ := hB.compact t ht
  refine ⟨max a b,fun x htx hxX => (hFloor _ _).mpr ?_⟩
  exact ⟨translatedGExpr_floorBound_mono A (le_max_left _ _) [] x (ha x htx hxX),
    translatedGExpr_floorBound_mono B (le_max_right _ _) [] x (hb x htx hxX)⟩

noncomputable def translatedWFCore_add {A B : GExpr} {X : ℚ}
    (hA : A.WFCore X) (hB : B.WFCore X) : (GExpr.add A B).WFCore X :=
  translatedWFCore_pair _ A B hA hB (translatedEnvelope_add hA.envelope hB.envelope)
    ⟨hA.ties,hB.ties⟩ (fun _ _ => Iff.rfl)

noncomputable def translatedWFCore_min {A B : GExpr} {X : ℚ}
    (hA : A.WFCore X) (hB : B.WFCore X) : (GExpr.min A B).WFCore X :=
  translatedWFCore_pair _ A B hA hB (translatedEnvelope_min hA.envelope hB.envelope)
    ⟨hA.ties,hB.ties⟩ (fun _ _ => Iff.rfl)

noncomputable def translatedWFCore_max {A B : GExpr} {X : ℚ}
    (hA : A.WFCore X) (hB : B.WFCore X) : (GExpr.max A B).WFCore X :=
  translatedWFCore_pair _ A B hA hB (translatedEnvelope_max hA.envelope hB.envelope)
    ⟨hA.ties,hB.ties⟩ (fun _ _ => Iff.rfl)

noncomputable def translatedWFCore_scale (c : ℚ) {A : GExpr} {X : ℚ}
    (hA : A.WFCore X) : (GExpr.scale c A).WFCore X :=
  ⟨hA.window_pos,hA.compact,hA.ties,translatedEnvelope_scale c hA.envelope⟩

noncomputable def translatedWFCore_choose {g : Guard} {A B : GExpr} {X : ℚ}
    (hg : GGuardCore g X) (hA : A.WFCore X) (hB : B.WFCore X) :
    (GExpr.choose g A B).WFCore X := by
  classical
  refine ⟨hA.window_pos,?_,⟨Or.inl hg.ties,hA.ties,hB.ties⟩,
    translatedEnvelope_choose g hA.envelope hB.envelope⟩
  intro t ht
  obtain ⟨a,ha⟩ := hA.compact t ht
  obtain ⟨b,hb⟩ := hB.compact t ht
  obtain ⟨c,hc⟩ := hg.compact t ht
  refine ⟨max c (max a b),fun x htx hxX => ⟨hc _ (le_max_left _ _) x htx hxX,?_⟩⟩
  change (if g.cont [] x then A.FloorBound _ [] x else B.FloorBound _ [] x)
  split
  · exact translatedGExpr_floorBound_mono A
      ((le_max_left a b).trans (le_max_right c _)) [] x (ha x htx hxX)
  · exact translatedGExpr_floorBound_mono B
      ((le_max_right a b).trans (le_max_right c _)) [] x (hb x htx hxX)

/-- A structural certificate for the closed affine/guarded template grammar.
The evaluator's emitted formula is certified by these same constructors. -/
inductive TranslatedTemplateWFGrammar (X : ℚ) : GExpr → Prop where
  | affine (a b offset : Coeff) : TranslatedTemplateWFGrammar X (.affine a b offset)
  | add {a b} : TranslatedTemplateWFGrammar X a → TranslatedTemplateWFGrammar X b →
      TranslatedTemplateWFGrammar X (.add a b)
  | scale (c : ℚ) {a} : TranslatedTemplateWFGrammar X a →
      TranslatedTemplateWFGrammar X (.scale c a)
  | min {a b} : TranslatedTemplateWFGrammar X a → TranslatedTemplateWFGrammar X b →
      TranslatedTemplateWFGrammar X (.min a b)
  | max {a b} : TranslatedTemplateWFGrammar X a → TranslatedTemplateWFGrammar X b →
      TranslatedTemplateWFGrammar X (.max a b)
  | choose {g a b} : GGuardCore g X → TranslatedTemplateWFGrammar X a →
      TranslatedTemplateWFGrammar X b → TranslatedTemplateWFGrammar X (.choose g a b)

theorem TranslatedTemplateWFGrammar.nonempty_wfCore {X : ℚ} {E : GExpr}
    (h : TranslatedTemplateWFGrammar X E) (hX : 0 < X) : Nonempty (E.WFCore X) := by
  induction h with
  | affine a b o => exact ⟨translatedAffine_wfCore a b o X hX⟩
  | add ha hb iha ihb => exact ⟨translatedWFCore_add (Classical.choice iha) (Classical.choice ihb)⟩
  | scale c ha ih => exact ⟨translatedWFCore_scale c (Classical.choice ih)⟩
  | min ha hb iha ihb => exact ⟨translatedWFCore_min (Classical.choice iha) (Classical.choice ihb)⟩
  | max ha hb iha ihb => exact ⟨translatedWFCore_max (Classical.choice iha) (Classical.choice ihb)⟩
  | choose hg ha hb iha ihb =>
    exact ⟨translatedWFCore_choose hg (Classical.choice iha) (Classical.choice ihb)⟩

noncomputable def TranslatedTemplateWFGrammar.wfCore {X : ℚ} {E : GExpr}
    (h : TranslatedTemplateWFGrammar X E) (hX : 0 < X) : E.WFCore X :=
  Classical.choice (h.nonempty_wfCore hX)

#print axioms translatedWFCore_min
#print axioms translatedWFCore_max
#print axioms translatedWFCore_choose
#print axioms TranslatedTemplateWFGrammar.wfCore

namespace TailCompiler

/-- Closed integer coefficient syntax is constant in the period index. -/
theorem translated_indexPoly_nil (c : ICoeff) :
    indexPoly [] c = some (Poly.const ((c.eval [] : ℤ) : ℚ)) := by
  induction c with
  | constant z => rfl
  | index i => simp [indexPoly,ICoeff.eval,Poly.zero,Poly.const]
  | add a b iha ihb =>
    simp [indexPoly,iha,ihb,Poly.add,Poly.const,ICoeff.eval,Int.cast_add]
  | mul a b iha ihb =>
    simp [indexPoly,iha,ihb,Poly.mul,Poly.const,ICoeff.eval,Int.cast_mul]

theorem translated_coeffPoly_nil (c : Coeff) :
    coeffPoly [] c = some (Poly.const (c.eval [])) := by
  simp [coeffPoly,translated_indexPoly_nil,Poly.scale,Poly.const,Coeff.eval]

theorem translated_scoreSeries_affine (P : ℚ) (s : Span) (a b offset : Coeff) :
    scoreSeries P [] s (.affine a b offset) =
      some (onePiece s ⟨Poly.const (a.eval []),Poly.const (b.eval [])⟩) := by
  simp [scoreSeries,translated_coeffPoly_nil]

end TailCompiler

/-- A closed affine leaf always passes the actual shared tail compiler;
the finite discrete offset does not alter its continuum tail. -/
theorem translatedAffine_tail_ok (a b offset : Coeff) (X : ℚ) :
    (GExpr.affine a b offset).tailEmit X ≠ none := by
  simp [GExpr.tailEmit,TailCompiler.scorePeriod,TailCompiler.translated_scoreSeries_affine,
    TailCompiler.onePiece,TailCompiler.checkCover,TailCompiler.traverse,TailCompiler.checkLeaf,
    TailCompiler.Poly.const]

#print axioms translatedAffine_tail_ok

/-- Every integer subexpression has a finite floor-site budget on a compact
positive coordinate interval, including floors hidden in comparisons. -/
theorem translatedIExpr_compact (a : IExpr) (env : List ℤ) (b X : ℝ) (hb : 0 < b) :
    ∃ N : ℕ, ∀ x : ℝ, b ≤ x → x ≤ X → a.FloorBound N env x := by
  induction a with
  | coefficient c => exact ⟨0,fun _ _ _ => trivial⟩
  | floor a =>
    obtain ⟨N,hN⟩ := IExpr.exists_compact_bound (.floor a) env b X hb
    refine ⟨N,fun x hbx hxX => ?_⟩
    have habs := hN x hbx hxX
    change |((⌊a.cont env x⌋ : ℤ) : ℝ)| ≤ N at habs
    have hbounds := abs_le.mp habs
    constructor
    · exact_mod_cast hbounds.1
    · exact_mod_cast hbounds.2
  | add a c iha ihc | mul a c iha ihc =>
    obtain ⟨A,hA⟩ := iha
    obtain ⟨C,hC⟩ := ihc
    exact ⟨max A C,fun x hbx hxX =>
      ⟨translatedIExpr_floorBound_mono a (le_max_left _ _) env x (hA x hbx hxX),
       translatedIExpr_floorBound_mono c (le_max_right _ _) env x (hC x hbx hxX)⟩⟩
  | neg a ih => exact ih
  | mod a m ih => exact ih

theorem translatedGuard_compact (g : Guard) (env : List ℤ) (b X : ℝ) (hb : 0 < b) :
    ∃ N : ℕ, ∀ x : ℝ, b ≤ x → x ≤ X → g.FloorBound N env x := by
  induction g with
  | affine a strict => exact ⟨0,fun _ _ _ => trivial⟩
  | integer a c strict =>
    obtain ⟨A,hA⟩ := translatedIExpr_compact a env b X hb
    obtain ⟨C,hC⟩ := translatedIExpr_compact c env b X hb
    exact ⟨max A C,fun x hbx hxX =>
      ⟨translatedIExpr_floorBound_mono a (le_max_left _ _) env x (hA x hbx hxX),
       translatedIExpr_floorBound_mono c (le_max_right _ _) env x (hC x hbx hxX)⟩⟩
  | and a c iha ihc | or a c iha ihc =>
    obtain ⟨A,hA⟩ := iha
    obtain ⟨C,hC⟩ := ihc
    exact ⟨max A C,fun x hbx hxX =>
      ⟨translatedGuard_floorBound_mono a (le_max_left _ _) env x (hA x hbx hxX),
       translatedGuard_floorBound_mono c (le_max_right _ _) env x (hC x hbx hxX)⟩⟩
  | not a ih => exact ih

/-- A guard's only nonautomatic regularity obligation is its exact zero-site tie rule. -/
theorem translatedGuard_core (g : Guard) (X : ℚ) (hTie : g.ZeroTies []) :
    GGuardCore g X := by
  refine ⟨hTie,?_⟩
  intro b hb
  obtain ⟨N,hN⟩ := translatedGuard_compact g [] b (X : ℝ) hb
  exact ⟨N,fun K hK x hbx hxX =>
    translatedGuard_floorBound_mono g hK [] x (hN x hbx hxX)⟩

theorem TranslatedTemplateWFGrammar.foldl_min {X : ℚ}
    (xs : List GExpr) (a : GExpr) (ha : TranslatedTemplateWFGrammar X a)
    (hxs : ∀ e ∈ xs, TranslatedTemplateWFGrammar X e) :
    TranslatedTemplateWFGrammar X (xs.foldl GExpr.min a) := by
  induction xs generalizing a with
  | nil => exact ha
  | cons e es ih =>
    exact ih (GExpr.min a e) (.min ha (hxs e List.mem_cons_self))
      (fun f hf => hxs f (List.mem_cons_of_mem e hf))

theorem TranslatedTemplateWFGrammar.foldl_max {X : ℚ}
    (xs : List GExpr) (a : GExpr) (ha : TranslatedTemplateWFGrammar X a)
    (hxs : ∀ e ∈ xs, TranslatedTemplateWFGrammar X e) :
    TranslatedTemplateWFGrammar X (xs.foldl GExpr.max a) := by
  induction xs generalizing a with
  | nil => exact ha
  | cons e es ih =>
    exact ih (GExpr.max a e) (.max ha (hxs e List.mem_cons_self))
      (fun f hf => hxs f (List.mem_cons_of_mem e hf))

theorem TranslatedTemplateWFGrammar.foldr_add {X : ℚ}
    (xs : List GExpr) (a : GExpr) (ha : TranslatedTemplateWFGrammar X a)
    (hxs : ∀ e ∈ xs, TranslatedTemplateWFGrammar X e) :
    TranslatedTemplateWFGrammar X (xs.foldr GExpr.add a) := by
  induction xs with
  | nil => exact ha
  | cons e es ih =>
    exact .add (hxs e List.mem_cons_self)
      (ih (fun f hf => hxs f (List.mem_cons_of_mem e hf)))

#print axioms translatedGuard_core
#print axioms TranslatedTemplateWFGrammar.foldl_min
#print axioms TranslatedTemplateWFGrammar.foldl_max

/-- A reciprocal floor multiplied by the physical coordinate stays bounded. -/
theorem translatedReciprocalFloor_cont_bound (a b X x : ℝ)
    (hx : 0 < x) (hxX : x ≤ X) :
    |((⌊a+b/x⌋ : ℤ) : ℝ)| *x ≤ (|a| +1)*X+|b| := by
  have hF := GuardedDensity.abs_floor_le (a+b/x)
  have hA : |a+b/x| ≤ |a| +|b|/x := by
    simpa only [abs_div,abs_of_pos hx] using abs_add_le a (b/x)
  have hB : |((⌊a+b/x⌋ : ℤ) : ℝ)| ≤ |a| +|b|/x+1 := by
    linarith only [hF,hA]
  calc
    _ ≤ (|a| +|b|/x+1)*x := mul_le_mul_of_nonneg_right hB hx.le
    _ = (|a| +1)*x+|b| := by field_simp; ring
    _ ≤ (|a| +1)*X+|b| := by
      have h := mul_le_mul_of_nonneg_left hxX (add_nonneg (abs_nonneg a) zero_le_one)
      linarith only [h]

/-- The native discrete endpoint offset contributes a bounded integer term,
and both the floor and its prime-weighted value are O(n) on the bulk window. -/
theorem translatedReciprocalFloor_disc_bound (a b c X : ℝ)
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p) (hpx : (p : ℝ) ≤ (n : ℝ)*X) :
    let i : ℤ := ⌊a+b*((n : ℝ)/p)+c/p⌋
    let C := (|a| +1)*X+|b| +|c|
    |(i : ℝ)| *(p : ℝ) ≤ C*n ∧ |(i : ℝ)| ≤ C*n := by
  dsimp only
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p from hp)
  have hF := GuardedDensity.abs_floor_le (a+b*((n : ℝ)/p)+c/p)
  have hA : |a+b*((n : ℝ)/p)+c/p| ≤ |a| +|b| *((n : ℝ)/p)+|c|/p := by
    calc
      _ ≤ |a+b*((n : ℝ)/p)| +|c/p| := abs_add_le _ _
      _ ≤ (|a| +|b*((n : ℝ)/p)|)+|c/p| := by
        have h := abs_add_le a (b*((n : ℝ)/p))
        linarith only [h]
      _ = _ := by
        rw [abs_mul,abs_div c (p : ℝ),abs_of_pos hpR,
          abs_of_nonneg (div_nonneg hn0 hpR.le)]
  have hB : |((⌊a+b*((n : ℝ)/p)+c/p⌋ : ℤ) : ℝ)| ≤
      |a| +|b| *((n : ℝ)/p)+|c|/p+1 := by linarith only [hF,hA]
  have hWeighted : |((⌊a+b*((n : ℝ)/p)+c/p⌋ : ℤ) : ℝ)| *p ≤
      ((|a| +1)*X+|b| +|c|)*n := by
    calc
      _ ≤ (|a| +|b| *((n : ℝ)/p)+|c|/p+1)*p :=
        mul_le_mul_of_nonneg_right hB hpR.le
      _ = (|a| +1)*p+|b| *n+|c| := by field_simp; ring
      _ ≤ (|a| +1)*((n : ℝ)*X)+|b| *n+|c| *n := by
        have hW := mul_le_mul_of_nonneg_left hpx (add_nonneg (abs_nonneg a) zero_le_one)
        have hC := mul_le_mul_of_nonneg_left hn1 (abs_nonneg c)
        linarith only [hW,hC]
      _ = _ := by ring
  refine ⟨hWeighted,?_⟩
  have hI := mul_le_mul_of_nonneg_left hp1
    (abs_nonneg (((⌊a+b*((n : ℝ)/p)+c/p⌋ : ℤ) : ℝ)))
  simpa only [mul_one] using hI.trans hWeighted

#print axioms translatedReciprocalFloor_cont_bound
#print axioms translatedReciprocalFloor_disc_bound

/-- Arithmetic size data for a body whose single bound index is a reciprocal
floor. Its growth is measured after multiplication by x or p. -/
structure TranslatedIndexEnvelope (E : GExpr) (X : ℚ) (C : ℝ) where
  continuumBound : ℝ
  discreteBound : ℝ
  continuum_nonneg : 0 ≤ continuumBound
  discrete_nonneg : 0 ≤ discreteBound
  continuum : ∀ (i : ℤ) (x : ℝ), 0 < x → x ≤ (X : ℝ) →
    |(i : ℝ)| *x ≤ C → |E.contAt [i] x| ≤ continuumBound
  discrete : ∀ (i : ℤ) (n p : ℕ), 0 < n → 0 < p →
    (p : ℝ) ≤ (n : ℝ)*(X : ℝ) →
    |(i : ℝ)| *(p : ℝ) ≤ C*n → |(i : ℝ)| ≤ C*n →
    |E.discAt [i] n p| ≤ discreteBound*n

private theorem translatedIndexedAffine_abs (a b c i x : ℝ) :
    |a+(b+c*i)*x| ≤ |a| +|b| *|x| +|c| *(|i| *|x|) := by
  calc
    _ ≤ |a| +|(b+c*i)*x| := abs_add_le _ _
    _ = |a| +|b+c*i| *|x| := by rw [abs_mul]
    _ ≤ |a| +(|b| +|c*i|)*|x| := by
      have hh := mul_le_mul_of_nonneg_right (abs_add_le b (c*i)) (abs_nonneg x)
      linarith only [hh]
    _ = _ := by rw [abs_mul]; ring

/-- An index-independent intercept and a slope/offset affine in the bound index
give an explicit weighted-index envelope. -/
noncomputable def translatedIndexAffine_envelope (a b offset : Coeff)
    (a0 b0 b1 o0 o1 : ℚ)
    (ha : ∀ i : ℤ, a.eval [i] = a0)
    (hb : ∀ i : ℤ, b.eval [i] = b0+b1*(i : ℚ))
    (ho : ∀ i : ℤ, offset.eval [i] = o0+o1*(i : ℚ))
    (X : ℚ) (hX : 0 < X) (C : ℝ) (hC : 0 ≤ C) :
    TranslatedIndexEnvelope (.affine a b offset) X C := by
  let V : ℝ := |(a0 : ℝ)| +|(b0 : ℝ)| *(X : ℝ)+|(b1 : ℝ)| *C
  let D : ℝ := V+|(o0 : ℝ)| +|(o1 : ℝ)| *C
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨V,D,hV,hD,?_,?_⟩
  · intro i x hx hxX hi
    change |(a.eval [i] : ℝ)+(b.eval [i] : ℝ)*x| ≤ V
    rw [ha i,hb i]
    push_cast
    have he := translatedIndexedAffine_abs (a0 : ℝ) b0 b1 (i : ℝ) x
    rw [abs_of_pos hx] at he
    have hB := mul_le_mul_of_nonneg_left hxX (abs_nonneg (b0 : ℝ))
    have hI := mul_le_mul_of_nonneg_left hi (abs_nonneg (b1 : ℝ))
    dsimp only [V]
    linarith only [he,hB,hI]
  · intro i n p hn hp hpx hiP hiN
    change |(a.eval [i] : ℝ)*n+(b.eval [i] : ℝ)*p+(offset.eval [i] : ℝ)| ≤ D*n
    rw [ha i,hb i,ho i]
    push_cast
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have he := translatedIndexedAffine_abs ((a0 : ℝ)*n) b0 b1 (i : ℝ) (p : ℝ)
    rw [abs_mul,abs_of_nonneg hn0,abs_of_nonneg hp0] at he
    have hO : |(o0 : ℝ)+(o1 : ℝ)*i| ≤ |(o0 : ℝ)| +|(o1 : ℝ)| *|(i : ℝ)| := by
      simpa only [abs_mul] using abs_add_le (o0 : ℝ) ((o1 : ℝ)*i)
    have hAll := abs_add_le ((a0 : ℝ)*n+((b0 : ℝ)+(b1 : ℝ)*i)*p)
      ((o0 : ℝ)+(o1 : ℝ)*i)
    have hB := mul_le_mul_of_nonneg_left hpx (abs_nonneg (b0 : ℝ))
    have hI := mul_le_mul_of_nonneg_left hiP (abs_nonneg (b1 : ℝ))
    have hO0 := mul_le_mul_of_nonneg_left hn1 (abs_nonneg (o0 : ℝ))
    have hO1 := mul_le_mul_of_nonneg_left hiN (abs_nonneg (o1 : ℝ))
    dsimp only [D,V]
    nlinarith only [he,hO,hAll,hB,hI,hO0,hO1]

/-- Structural regularity of a floor-free one-index payload, separately from
the reciprocal floor which binds its index. -/
structure TranslatedIndexRegular (E : GExpr) (X : ℚ) (C : ℝ)
    extends TranslatedIndexEnvelope E X C where
  ties : ∀ i : ℤ, E.ZeroTies X [i]
  floors : ∀ (N : ℕ) (i : ℤ) (x : ℝ), E.FloorBound N [i] x

noncomputable def translatedIndexAffine_regular (a b offset : Coeff)
    (a0 b0 b1 o0 o1 : ℚ)
    (ha : ∀ i : ℤ, a.eval [i] = a0)
    (hb : ∀ i : ℤ, b.eval [i] = b0+b1*(i : ℚ))
    (ho : ∀ i : ℤ, offset.eval [i] = o0+o1*(i : ℚ))
    (X : ℚ) (hX : 0 < X) (C : ℝ) (hC : 0 ≤ C) :
    TranslatedIndexRegular (.affine a b offset) X C where
  toTranslatedIndexEnvelope := translatedIndexAffine_envelope a b offset a0 b0 b1 o0 o1 ha hb ho X hX C hC
  ties := fun _ => trivial
  floors := fun _ _ _ => trivial

#print axioms translatedIndexAffine_regular

/-- A constant true guard whose modulus contributes N to the syntax period,
without introducing any floor enumeration or changing either interpretation. -/
def translatedPeriodGuard (N : ℕ) : Guard :=
  .integer (.mod (.coefficient (.constant 0)) N) (.coefficient (.constant 0)) false

def translatedPeriodPad (N : ℕ) (E : GExpr) : GExpr :=
  .choose (translatedPeriodGuard N) E E

theorem translatedPeriodGuard_cont (N : ℕ) (env : List ℤ) (x : ℝ) :
    (translatedPeriodGuard N).cont env x := by
  simp [translatedPeriodGuard,Guard.cont,IExpr.cont,ICoeff.eval]

theorem translatedPeriodGuard_disc (N : ℕ) (env : List ℤ) (n p : ℕ) :
    (translatedPeriodGuard N).disc env n p := by
  simp [translatedPeriodGuard,Guard.disc,IExpr.disc,ICoeff.eval]

theorem translatedPeriodPad_cont (N : ℕ) (E : GExpr) (env : List ℤ) (x : ℝ) :
    (translatedPeriodPad N E).contAt env x = E.contAt env x := by
  classical
  simp [translatedPeriodPad,GExpr.contAt,translatedPeriodGuard_cont]

theorem translatedPeriodPad_disc (N : ℕ) (E : GExpr) (env : List ℤ) (n p : ℕ) :
    (translatedPeriodPad N E).discAt env n p = E.discAt env n p := by
  classical
  simp [translatedPeriodPad,GExpr.discAt,translatedPeriodGuard_disc]

theorem translatedPeriodPad_period (N : ℕ) (E : GExpr) :
    TailCompiler.scorePeriod (translatedPeriodPad N E) =
      (max 1 N).lcm (TailCompiler.scorePeriod E) := by
  simp [translatedPeriodPad,translatedPeriodGuard,TailCompiler.scorePeriod,
    TailCompiler.guardPeriod,TailCompiler.intPeriod]

namespace TailCompiler

theorem translated_intPeriod_pos (a : IExpr) : 0 < intPeriod a := by
  induction a with
  | coefficient c => exact Nat.zero_lt_one
  | floor a =>
    dsimp only [intPeriod]
    split <;> positivity
  | add a b iha ihb | mul a b iha ihb => exact Nat.lcm_pos iha ihb
  | neg a ih => exact ih
  | mod a m ih =>
    exact Nat.mul_pos (Nat.zero_lt_one.trans_le (le_max_left _ _)) ih

theorem translated_guardPeriod_pos (g : Guard) : 0 < guardPeriod g := by
  induction g with
  | affine a strict => exact Nat.zero_lt_one
  | integer a b strict =>
    exact Nat.lcm_pos (translated_intPeriod_pos a) (translated_intPeriod_pos b)
  | and a b iha ihb | or a b iha ihb => exact Nat.lcm_pos iha ihb
  | not a ih => exact ih

theorem translated_scorePeriod_pos (E : GExpr) : 0 < scorePeriod E := by
  induction E with
  | affine a b offset => exact Nat.zero_lt_one
  | integer a => exact translated_intPeriod_pos a
  | add a b iha ihb | min a b iha ihb | max a b iha ihb => exact Nat.lcm_pos iha ihb
  | scale c a ih | indexScale c a ih => exact ih
  | choose g a b iha ihb =>
    exact Nat.lcm_pos (translated_guardPeriod_pos g) (Nat.lcm_pos iha ihb)
  | sum lo hi body ih =>
    exact Nat.lcm_pos (Nat.lcm_pos (translated_intPeriod_pos lo) (translated_intPeriod_pos hi)) ih
  | labels order body ih => exact ih
  | residue a => exact a.slope.factor.den_pos

end TailCompiler

theorem translatedPeriodPad_period_ge (N : ℕ) (E : GExpr) :
    N ≤ TailCompiler.scorePeriod (translatedPeriodPad N E) := by
  rw [translatedPeriodPad_period]
  exact (le_max_right 1 N).trans
    (Nat.le_of_dvd (Nat.lcm_pos (by omega) (TailCompiler.translated_scorePeriod_pos E))
      (Nat.dvd_lcm_left _ _))

theorem translatedPeriodPad_start_ge (N : ℕ) (E : GExpr) (X : ℚ) :
    (N : ℚ) ≤ max ((max 1 (TailCompiler.scorePeriod (translatedPeriodPad N E)) : ℕ) : ℚ) (1/X) := by
  apply le_trans _ (le_max_left _ _)
  exact_mod_cast (translatedPeriodPad_period_ge N E).trans (le_max_right _ _)

noncomputable def translatedPeriodPad_wfCore (N : ℕ) {E : GExpr} {X : ℚ}
    (h : E.WFCore X) : (translatedPeriodPad N E).WFCore X :=
  translatedWFCore_choose
    (translatedGuard_core (translatedPeriodGuard N) X ⟨trivial,trivial⟩) h h

theorem TranslatedTemplateWFGrammar.periodPad (N : ℕ) {E : GExpr} {X : ℚ}
    (h : TranslatedTemplateWFGrammar X E) :
    TranslatedTemplateWFGrammar X (translatedPeriodPad N E) :=
  .choose (translatedGuard_core (translatedPeriodGuard N) X ⟨trivial,trivial⟩) h h

#print axioms translatedPeriodPad_cont
#print axioms translatedPeriodPad_disc
#print axioms translatedPeriodPad_start_ge
#print axioms translatedPeriodPad_wfCore

noncomputable def translatedReciprocalFloorBudget (r : ReciprocalAffine) (X : ℚ) : ℝ :=
  (|(r.intercept.eval [] : ℝ)| +1)*(X : ℝ)+
    |(r.slope.eval [] : ℝ)| +|(r.offset.eval [] : ℝ)|

theorem translatedReciprocalFloorBudget_nonneg (r : ReciprocalAffine) (X : ℚ) (hX : 0 < X) :
    0 ≤ translatedReciprocalFloorBudget r X := by
  unfold translatedReciprocalFloorBudget
  positivity

theorem translatedIndices_self (i : ℤ) : GExpr.indices i i = [i] := by
  simp [GExpr.indices]

/-- The exact singleton reciprocal-floor binder is WF from a structurally
regular weighted-index payload. Its index is allowed to diverge as x tends to zero. -/
noncomputable def translatedSingletonFloor_wfCore (r : ReciprocalAffine)
    (body : GExpr) (X : ℚ) (hX : 0 < X) (hTie : r.toAffine.FloorTie [])
    (hBody : TranslatedIndexRegular body X (translatedReciprocalFloorBudget r X)) :
    (GExpr.sum (.floor r.toAffine) (.floor r.toAffine) body).WFCore X := by
  refine ⟨hX,?_,⟨hTie,hTie,fun i _ => hBody.ties i⟩,
    ⟨hBody.discreteBound,hBody.continuumBound,hBody.discrete_nonneg,
      hBody.continuum_nonneg,?_,?_⟩⟩
  · intro b hb
    obtain ⟨N,hN⟩ := translatedIExpr_compact (.floor r.toAffine) [] b (X : ℝ) hb
    refine ⟨N,fun x hbx hxX => ⟨hN x hbx hxX,hN x hbx hxX,?_⟩⟩
    exact fun i _ => hBody.floors N i x
  · intro x hx hxX
    have hWeight : |((⌊r.toAffine.cont [] x⌋ : ℤ) : ℝ)| *x ≤
        translatedReciprocalFloorBudget r X := by
      have h := translatedReciprocalFloor_cont_bound (r.intercept.eval [] : ℝ)
        (r.slope.eval [] : ℝ) (X : ℝ) x hx hxX
      have h' := h.trans (le_add_of_nonneg_right (abs_nonneg (r.offset.eval [] : ℝ)))
      simpa only [translatedReciprocalFloorBudget,ReciprocalAffine.toAffine,
        Affine.cont,div_eq_mul_inv] using h'
    have h := hBody.continuum (⌊r.toAffine.cont [] x⌋) x hx hxX hWeight
    simpa only [GExpr.cont,GExpr.contAt,IExpr.cont,translatedIndices_self,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using h
  · intro n p hn hp hpx
    have hBounds := translatedReciprocalFloor_disc_bound (r.intercept.eval [] : ℝ)
      (r.slope.eval [] : ℝ) (r.offset.eval [] : ℝ) (X : ℝ) n p hn hp hpx
    have hWeight :
        |((⌊r.toAffine.disc [] n p⌋ : ℤ) : ℝ)| *(p : ℝ) ≤ translatedReciprocalFloorBudget r X*n ∧
        |((⌊r.toAffine.disc [] n p⌋ : ℤ) : ℝ)| ≤ translatedReciprocalFloorBudget r X*n := by
      simpa only [translatedReciprocalFloorBudget,ReciprocalAffine.toAffine,Affine.disc] using hBounds
    have h := hBody.discrete (⌊r.toAffine.disc [] n p⌋) n p hn hp hpx hWeight.1 hWeight.2
    simpa only [GExpr.disc,GExpr.discAt,IExpr.disc,translatedIndices_self,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using h

#print axioms translatedSingletonFloor_wfCore

private noncomputable def translatedIndexEnvelope_select (E A B : GExpr) (X : ℚ) (C : ℝ)
    (hA : TranslatedIndexEnvelope A X C) (hB : TranslatedIndexEnvelope B X C)
    (hCont : ∀ i x, E.contAt [i] x = A.contAt [i] x ∨ E.contAt [i] x = B.contAt [i] x)
    (hDisc : ∀ i n p, E.discAt [i] n p = A.discAt [i] n p ∨ E.discAt [i] n p = B.discAt [i] n p) :
    TranslatedIndexEnvelope E X C where
  continuumBound := max hA.continuumBound hB.continuumBound
  discreteBound := max hA.discreteBound hB.discreteBound
  continuum_nonneg := hA.continuum_nonneg.trans (le_max_left _ _)
  discrete_nonneg := hA.discrete_nonneg.trans (le_max_left _ _)
  continuum := by
    intro i x hx hxX hi
    rcases hCont i x with h | h
    · rw [h]; exact (hA.continuum i x hx hxX hi).trans (le_max_left _ _)
    · rw [h]; exact (hB.continuum i x hx hxX hi).trans (le_max_right _ _)
  discrete := by
    intro i n p hn hp hpx hiP hiN
    rcases hDisc i n p with h | h
    · rw [h]
      exact (hA.discrete i n p hn hp hpx hiP hiN).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n))
    · rw [h]
      exact (hB.discrete i n p hn hp hpx hiP hiN).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg n))

noncomputable def translatedIndexEnvelope_add {A B : GExpr} {X : ℚ} {C : ℝ}
    (hA : TranslatedIndexEnvelope A X C) (hB : TranslatedIndexEnvelope B X C) :
    TranslatedIndexEnvelope (.add A B) X C where
  continuumBound := hA.continuumBound+hB.continuumBound
  discreteBound := hA.discreteBound+hB.discreteBound
  continuum_nonneg := add_nonneg hA.continuum_nonneg hB.continuum_nonneg
  discrete_nonneg := add_nonneg hA.discrete_nonneg hB.discrete_nonneg
  continuum := by
    intro i x hx hxX hi
    exact (abs_add_le _ _).trans
      (add_le_add (hA.continuum i x hx hxX hi) (hB.continuum i x hx hxX hi))
  discrete := by
    intro i n p hn hp hpx hiP hiN
    calc
      _ ≤ |A.discAt [i] n p| +|B.discAt [i] n p| := abs_add_le _ _
      _ ≤ hA.discreteBound*n+hB.discreteBound*n :=
        add_le_add (hA.discrete i n p hn hp hpx hiP hiN) (hB.discrete i n p hn hp hpx hiP hiN)
      _ = _ := by ring

noncomputable def translatedIndexEnvelope_scale (c : ℚ) {A : GExpr} {X : ℚ} {C : ℝ}
    (hA : TranslatedIndexEnvelope A X C) : TranslatedIndexEnvelope (.scale c A) X C where
  continuumBound := |(c : ℝ)| *hA.continuumBound
  discreteBound := |(c : ℝ)| *hA.discreteBound
  continuum_nonneg := mul_nonneg (abs_nonneg _) hA.continuum_nonneg
  discrete_nonneg := mul_nonneg (abs_nonneg _) hA.discrete_nonneg
  continuum := by
    intro i x hx hxX hi
    change |(c : ℝ)*A.contAt [i] x| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hA.continuum i x hx hxX hi) (abs_nonneg _)
  discrete := by
    intro i n p hn hp hpx hiP hiN
    change |(c : ℝ)*A.discAt [i] n p| ≤ _
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA.discrete i n p hn hp hpx hiP hiN) (abs_nonneg _)

noncomputable def translatedIndexRegular_add {A B : GExpr} {X : ℚ} {C : ℝ}
    (hA : TranslatedIndexRegular A X C) (hB : TranslatedIndexRegular B X C) :
    TranslatedIndexRegular (.add A B) X C where
  toTranslatedIndexEnvelope := translatedIndexEnvelope_add hA.toTranslatedIndexEnvelope hB.toTranslatedIndexEnvelope
  ties := fun i => ⟨hA.ties i,hB.ties i⟩
  floors := fun N i x => ⟨hA.floors N i x,hB.floors N i x⟩

noncomputable def translatedIndexRegular_scale (c : ℚ) {A : GExpr} {X : ℚ} {C : ℝ}
    (hA : TranslatedIndexRegular A X C) : TranslatedIndexRegular (.scale c A) X C where
  toTranslatedIndexEnvelope := translatedIndexEnvelope_scale c hA.toTranslatedIndexEnvelope
  ties := hA.ties
  floors := hA.floors

noncomputable def translatedIndexRegular_min {A B : GExpr} {X : ℚ} {C : ℝ}
    (hA : TranslatedIndexRegular A X C) (hB : TranslatedIndexRegular B X C) :
    TranslatedIndexRegular (.min A B) X C where
  toTranslatedIndexEnvelope := translatedIndexEnvelope_select _ A B X C
    hA.toTranslatedIndexEnvelope hB.toTranslatedIndexEnvelope
    (fun i x => translatedMin_choice _ _) (fun i n p => translatedMin_choice _ _)
  ties := fun i => ⟨hA.ties i,hB.ties i⟩
  floors := fun N i x => ⟨hA.floors N i x,hB.floors N i x⟩

noncomputable def translatedIndexRegular_max {A B : GExpr} {X : ℚ} {C : ℝ}
    (hA : TranslatedIndexRegular A X C) (hB : TranslatedIndexRegular B X C) :
    TranslatedIndexRegular (.max A B) X C where
  toTranslatedIndexEnvelope := translatedIndexEnvelope_select _ A B X C
    hA.toTranslatedIndexEnvelope hB.toTranslatedIndexEnvelope
    (fun i x => translatedMax_choice _ _) (fun i n p => translatedMax_choice _ _)
  ties := fun i => ⟨hA.ties i,hB.ties i⟩
  floors := fun N i x => ⟨hA.floors N i x,hB.floors N i x⟩

/-- Floor-free integer syntax includes parity and every finite modulus. -/
inductive TranslatedFloorFreeIExpr : IExpr → Prop where
  | coefficient (c : ICoeff) : TranslatedFloorFreeIExpr (.coefficient c)
  | add {a b} : TranslatedFloorFreeIExpr a → TranslatedFloorFreeIExpr b → TranslatedFloorFreeIExpr (.add a b)
  | neg {a} : TranslatedFloorFreeIExpr a → TranslatedFloorFreeIExpr (.neg a)
  | mul {a b} : TranslatedFloorFreeIExpr a → TranslatedFloorFreeIExpr b → TranslatedFloorFreeIExpr (.mul a b)
  | mod {a} : TranslatedFloorFreeIExpr a → (m : ℕ) → TranslatedFloorFreeIExpr (.mod a m)

theorem TranslatedFloorFreeIExpr.ties {a : IExpr} (h : TranslatedFloorFreeIExpr a)
    (env : List ℤ) : a.ZeroTies env := by
  induction h with
  | coefficient c => trivial
  | add ha hb iha ihb | mul ha hb iha ihb => exact ⟨iha,ihb⟩
  | neg ha ih | mod ha m ih => exact ih

theorem TranslatedFloorFreeIExpr.floors {a : IExpr} (h : TranslatedFloorFreeIExpr a)
    (N : ℕ) (env : List ℤ) (x : ℝ) : a.FloorBound N env x := by
  induction h with
  | coefficient c => trivial
  | add ha hb iha ihb | mul ha hb iha ihb => exact ⟨iha,ihb⟩
  | neg ha ih | mod ha m ih => exact ih

structure TranslatedIndexGuardRegular (g : Guard) : Prop where
  ties : ∀ i : ℤ, g.ZeroTies [i]
  floors : ∀ (N : ℕ) (i : ℤ) (x : ℝ), g.FloorBound N [i] x

theorem translatedIndexGuard_affine (a : Affine) (strict : Bool)
    (hTie : ∀ i : ℤ, a.GuardTie [i] strict) :
    TranslatedIndexGuardRegular (.affine a strict) :=
  ⟨hTie,fun _ _ _ => trivial⟩

theorem translatedIndexGuard_integer (a b : IExpr) (strict : Bool)
    (ha : TranslatedFloorFreeIExpr a) (hb : TranslatedFloorFreeIExpr b) :
    TranslatedIndexGuardRegular (.integer a b strict) :=
  ⟨fun i => ⟨ha.ties [i],hb.ties [i]⟩,
    fun N i x => ⟨ha.floors N [i] x,hb.floors N [i] x⟩⟩

theorem translatedIndexGuard_and {a b : Guard}
    (ha : TranslatedIndexGuardRegular a) (hb : TranslatedIndexGuardRegular b) :
    TranslatedIndexGuardRegular (.and a b) :=
  ⟨fun i => ⟨ha.ties i,hb.ties i⟩,fun N i x => ⟨ha.floors N i x,hb.floors N i x⟩⟩

theorem translatedIndexGuard_or {a b : Guard}
    (ha : TranslatedIndexGuardRegular a) (hb : TranslatedIndexGuardRegular b) :
    TranslatedIndexGuardRegular (.or a b) :=
  ⟨fun i => ⟨ha.ties i,hb.ties i⟩,fun N i x => ⟨ha.floors N i x,hb.floors N i x⟩⟩

theorem translatedIndexGuard_not {a : Guard} (ha : TranslatedIndexGuardRegular a) :
    TranslatedIndexGuardRegular (.not a) := ⟨ha.ties,ha.floors⟩

noncomputable def translatedIndexRegular_choose {g : Guard} {A B : GExpr} {X : ℚ} {C : ℝ}
    (hg : TranslatedIndexGuardRegular g)
    (hA : TranslatedIndexRegular A X C) (hB : TranslatedIndexRegular B X C) :
    TranslatedIndexRegular (.choose g A B) X C := by
  classical
  refine ⟨translatedIndexEnvelope_select _ A B X C
      hA.toTranslatedIndexEnvelope hB.toTranslatedIndexEnvelope ?_ ?_,?_,?_⟩
  · intro i x
    dsimp only [GExpr.contAt]
    split <;> simp
  · intro i n p
    dsimp only [GExpr.discAt]
    split <;> simp
  · intro i
    exact ⟨Or.inl (hg.ties i),hA.ties i,hB.ties i⟩
  · intro N i x
    refine ⟨hg.floors N i x,?_⟩
    split
    · exact hA.floors N i x
    · exact hB.floors N i x

noncomputable def translatedWFCore_foldl_min {X : ℚ} (xs : List GExpr) (a : GExpr)
    (ha : a.WFCore X) (hxs : ∀ e ∈ xs, e.WFCore X) : (xs.foldl GExpr.min a).WFCore X := by
  induction xs generalizing a with
  | nil => exact ha
  | cons e es ih =>
    exact ih (GExpr.min a e) (translatedWFCore_min ha (hxs e List.mem_cons_self))
      (fun f hf => hxs f (List.mem_cons_of_mem e hf))

noncomputable def translatedWFCore_foldl_max {X : ℚ} (xs : List GExpr) (a : GExpr)
    (ha : a.WFCore X) (hxs : ∀ e ∈ xs, e.WFCore X) : (xs.foldl GExpr.max a).WFCore X := by
  induction xs generalizing a with
  | nil => exact ha
  | cons e es ih =>
    exact ih (GExpr.max a e) (translatedWFCore_max ha (hxs e List.mem_cons_self))
      (fun f hf => hxs f (List.mem_cons_of_mem e hf))

#print axioms translatedIndexRegular_choose
#print axioms translatedWFCore_foldl_min

private theorem translatedFiniteNatBound {α : Type*} (xs : List α) (P : α → ℕ → Prop)
    (hMono : ∀ i A B, A ≤ B → P i A → P i B)
    (h : ∀ i ∈ xs, ∃ N, P i N) : ∃ N, ∀ i ∈ xs, P i N := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons i xs ih =>
    obtain ⟨A,hA⟩ := h i List.mem_cons_self
    obtain ⟨B,hB⟩ := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    refine ⟨max A B,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hMono j A _ (le_max_left _ _) hA
    · exact hMono j B _ (le_max_right _ _) (hB j hj)

/-- Every actual floor site in the complete GExpr grammar has a finite compact
budget, including nested bound indices and both sides of all selectors. -/
theorem translatedGExpr_compact (E : GExpr) (env : List ℤ) (b X : ℝ) (hb : 0 < b) :
    ∃ N : ℕ, ∀ x : ℝ, b ≤ x → x ≤ X → E.FloorBound N env x := by
  classical
  induction E generalizing env with
  | affine a c offset => exact ⟨0,fun _ _ _ => trivial⟩
  | integer a => exact translatedIExpr_compact a env b X hb
  | add a c iha ihc | min a c iha ihc | max a c iha ihc =>
    obtain ⟨A,hA⟩ := iha env
    obtain ⟨C,hC⟩ := ihc env
    exact ⟨max A C,fun x hbx hxX =>
      ⟨translatedGExpr_floorBound_mono a (le_max_left _ _) env x (hA x hbx hxX),
       translatedGExpr_floorBound_mono c (le_max_right _ _) env x (hC x hbx hxX)⟩⟩
  | scale c a ih | indexScale c a ih => exact ih env
  | choose g a c iha ihc =>
    obtain ⟨A,hA⟩ := iha env
    obtain ⟨C,hC⟩ := ihc env
    obtain ⟨G,hG⟩ := translatedGuard_compact g env b X hb
    refine ⟨max G (max A C),fun x hbx hxX => ⟨
      translatedGuard_floorBound_mono g (le_max_left _ _) env x (hG x hbx hxX),?_⟩⟩
    split
    · exact translatedGExpr_floorBound_mono a
        ((le_max_left A C).trans (le_max_right G _)) env x (hA x hbx hxX)
    · exact translatedGExpr_floorBound_mono c
        ((le_max_right A C).trans (le_max_right G _)) env x (hC x hbx hxX)
  | sum lo hi body ih =>
    obtain ⟨L,hL⟩ := translatedIExpr_compact lo env b X hb
    obtain ⟨H,hH⟩ := translatedIExpr_compact hi env b X hb
    obtain ⟨K,hK⟩ := IExpr.interval_bound lo hi env b X hb
    let is := GExpr.indices (-(K : ℤ)) K
    obtain ⟨B,hB⟩ := translatedFiniteNatBound is
      (fun i N => ∀ x : ℝ, b ≤ x → x ≤ X → body.FloorBound N (i::env) x)
      (fun i A B hAB hA x hbx hxX =>
        translatedGExpr_floorBound_mono body hAB (i::env) x (hA x hbx hxX))
      (fun i _ => ih (i::env))
    refine ⟨max L (max H B),fun x hbx hxX => ⟨
      translatedIExpr_floorBound_mono lo (le_max_left _ _) env x (hL x hbx hxX),
      translatedIExpr_floorBound_mono hi ((le_max_left H B).trans (le_max_right L _)) env x (hH x hbx hxX),?_⟩⟩
    intro i hi
    have his : i ∈ is := by
      have hh := (mem_indices_iff _ _ _).mp hi
      have hk := hK x hbx hxX
      exact (mem_indices_iff _ _ _).mpr ⟨by omega,by omega⟩
    exact translatedGExpr_floorBound_mono body
      ((le_max_right H B).trans (le_max_right L _)) (i::env) x (hB i his x hbx hxX)
  | labels order body ih =>
    obtain ⟨N,hN⟩ := translatedFiniteNatBound order
      (fun i N => ∀ x : ℝ, b ≤ x → x ≤ X → body.FloorBound N (i::env) x)
      (fun i A B hAB hA x hbx hxX =>
        translatedGExpr_floorBound_mono body hAB (i::env) x (hA x hbx hxX))
      (fun i _ => ih (i::env))
    exact ⟨N,fun x hbx hxX i hi => hN i hi x hbx hxX⟩
  | residue a => exact translatedIExpr_compact (.floor a.toAffine) env b X hb

private theorem translatedAbs_sum_map {α : Type*} (xs : List α) (f : α → ℝ) :
    |(xs.map f).sum| ≤ (xs.map (fun i => |f i|)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

/-- Every expression value is bounded on a positive compact interval.
The finite-index bound is derived from the actual syntax, even under nested sums. -/
theorem translatedGExpr_cont_compact (E : GExpr) (env : List ℤ) (b X : ℝ) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, b ≤ x → x ≤ X → |E.contAt env x| ≤ C := by
  classical
  induction E generalizing env with
  | affine a c offset =>
    refine ⟨|(a.eval env : ℝ)| +|(c.eval env : ℝ)| *|X|,by positivity,?_⟩
    intro x hbx hxX
    have hx : 0 < x := hb.trans_le hbx
    have hxx : |x| ≤ |X| := by rw [abs_of_pos hx]; exact hxX.trans (le_abs_self X)
    exact (abs_add_le _ _).trans (by
      rw [abs_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hxx (abs_nonneg _)))
  | integer a =>
    obtain ⟨N,hN⟩ := a.exists_compact_bound env b X hb
    exact ⟨N,Nat.cast_nonneg N,hN⟩
  | add a c iha ihc =>
    obtain ⟨A,hA,ha⟩ := iha env
    obtain ⟨C,hC,hc⟩ := ihc env
    exact ⟨A+C,add_nonneg hA hC,fun x hbx hxX =>
      (abs_add_le _ _).trans (add_le_add (ha x hbx hxX) (hc x hbx hxX))⟩
  | scale c a ih =>
    obtain ⟨A,hA,ha⟩ := ih env
    refine ⟨|(c : ℝ)| *A,mul_nonneg (abs_nonneg _) hA,?_⟩
    intro x hbx hxX
    change |(c : ℝ)*a.contAt env x| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ha x hbx hxX) (abs_nonneg _)
  | indexScale c a ih =>
    obtain ⟨A,hA,ha⟩ := ih env
    refine ⟨|(c.eval env : ℝ)| *A,mul_nonneg (abs_nonneg _) hA,?_⟩
    intro x hbx hxX
    change |(c.eval env : ℝ)*a.contAt env x| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ha x hbx hxX) (abs_nonneg _)
  | choose g a c iha ihc =>
    obtain ⟨A,hA,ha⟩ := iha env
    obtain ⟨C,hC,hc⟩ := ihc env
    refine ⟨max A C,hA.trans (le_max_left _ _),fun x hbx hxX => ?_⟩
    change |(if g.cont env x then a.contAt env x else c.contAt env x)| ≤ _
    split
    · exact (ha x hbx hxX).trans (le_max_left _ _)
    · exact (hc x hbx hxX).trans (le_max_right _ _)
  | min a c iha ihc =>
    obtain ⟨A,hA,ha⟩ := iha env
    obtain ⟨C,hC,hc⟩ := ihc env
    refine ⟨max A C,hA.trans (le_max_left _ _),fun x hbx hxX => ?_⟩
    rcases translatedMin_choice (a.contAt env x) (c.contAt env x) with h | h
    · change |min _ _| ≤ _; rw [h]; exact (ha x hbx hxX).trans (le_max_left _ _)
    · change |min _ _| ≤ _; rw [h]; exact (hc x hbx hxX).trans (le_max_right _ _)
  | max a c iha ihc =>
    obtain ⟨A,hA,ha⟩ := iha env
    obtain ⟨C,hC,hc⟩ := ihc env
    refine ⟨max A C,hA.trans (le_max_left _ _),fun x hbx hxX => ?_⟩
    rcases translatedMax_choice (a.contAt env x) (c.contAt env x) with h | h
    · change |max _ _| ≤ _; rw [h]; exact (ha x hbx hxX).trans (le_max_left _ _)
    · change |max _ _| ≤ _; rw [h]; exact (hc x hbx hxX).trans (le_max_right _ _)
  | sum lo hi body ih =>
    obtain ⟨K,hK⟩ := IExpr.interval_bound lo hi env b X hb
    let is := GExpr.indices (-(K : ℤ)) K
    obtain ⟨M,hM,hm⟩ := finite_uniform_bound is
      (fun i x => |body.contAt (i::env) x|) b X (fun i _ => ih (i::env))
    refine ⟨(2*(K : ℝ)+1)*M,mul_nonneg (by positivity) hM,?_⟩
    intro x hbx hxX
    obtain ⟨hlo,hhi⟩ := hK x hbx hxX
    have hsub : ∀ i ∈ GExpr.indices (lo.cont env x) (hi.cont env x), i ∈ is := by
      intro i hi'
      have hh := (mem_indices_iff _ _ _).mp hi'
      exact (mem_indices_iff _ _ _).mpr ⟨by omega,by omega⟩
    exact (translatedAbs_sum_map _ _).trans
      ((sum_le_length_mul _ (fun i => |body.contAt (i::env) x|) M
        (fun i hi' => hm i (hsub i hi') x hbx hxX)).trans
          (mul_le_mul_of_nonneg_right (indices_length_bound _ _ K hlo hhi) hM))
  | labels order body ih =>
    obtain ⟨M,hM,hm⟩ := finite_uniform_bound order
      (fun i x => |body.contAt (i::env) x|) b X (fun i _ => ih (i::env))
    exact ⟨(order.length : ℝ)*M,mul_nonneg (Nat.cast_nonneg _) hM,fun x hbx hxX =>
      (translatedAbs_sum_map _ _).trans
        (sum_le_length_mul order _ M (fun i hi => hm i hi x hbx hxX))⟩
  | residue a =>
    refine ⟨|X|,abs_nonneg _,fun x hbx hxX => ?_⟩
    have hx : 0 < x := hb.trans_le hbx
    have hlo := Int.floor_le (a.cont env x)
    have hhi := Int.lt_floor_add_one (a.cont env x)
    have hfrac : 0 ≤ a.cont env x-(⌊a.cont env x⌋ : ℤ) := by linarith only [hlo]
    have hfrac1 : a.cont env x-(⌊a.cont env x⌋ : ℤ) ≤ 1 := by linarith only [hhi]
    change |x*(a.cont env x-(⌊a.cont env x⌋ : ℤ))| ≤ _
    rw [abs_mul,abs_of_pos hx,abs_of_nonneg hfrac]
    exact (mul_le_mul_of_nonneg_left hfrac1 hx.le).trans
      (by simpa only [mul_one] using hxX.trans (le_abs_self X))

/-- An expression which vanishes below a positive cutoff has a full-window
continuum bound from syntax alone. Exact zero-offset scaling supplies the discrete bound. -/
noncomputable def translatedSupported_wfCore (E : GExpr) (b X : ℚ)
    (hb : 0 < b) (hX : 0 < X) (hTie : E.ZeroTies X [])
    (hZero : ∀ x : ℝ, 0 < x → x ≤ (X : ℝ) → x < (b : ℝ) → E.cont x = 0)
    (hScale : ∀ n p : ℕ, 0 < n → 0 < p → E.disc n p = (n : ℝ)*E.cont ((p : ℝ)/n)) :
    E.WFCore X := by
  have hCore : GExprCore E X := by
    refine ⟨hTie,?_,?_⟩
    · intro t ht
      obtain ⟨N,hN⟩ := translatedGExpr_compact E [] t (X : ℝ) ht
      exact ⟨N,fun K hK x htx hxX =>
        translatedGExpr_floorBound_mono E hK [] x (hN x htx hxX)⟩
    · obtain ⟨C,hC,hBound⟩ := translatedGExpr_cont_compact E [] (b : ℝ) (X : ℝ) (Rat.cast_pos.mpr hb)
      refine ⟨C,hC,fun x hx hxX => ?_⟩
      by_cases hbx : (b : ℝ) ≤ x
      · exact hBound x hbx hxX
      · rw [hZero x hx hxX (lt_of_not_ge hbx),abs_zero]
        exact hC
  exact hCore.toWFCore hX hScale

#print axioms translatedGExpr_compact
#print axioms translatedGExpr_cont_compact
#print axioms translatedSupported_wfCore

/-- Only offsets at integer floors need this exact-scaling certificate.
Ordinary affine prices may still have their finite discrete debit. -/
def TranslatedIExprExactSites : IExpr → Prop
  | .coefficient _ => True
  | .floor a => ∀ env : List ℤ, a.offset.eval env = 0
  | .add a b | .mul a b => TranslatedIExprExactSites a ∧ TranslatedIExprExactSites b
  | .neg a | .mod a _ => TranslatedIExprExactSites a

def TranslatedGuardExactSites : Guard → Prop
  | .affine a _ => ∀ env : List ℤ, a.offset.eval env = 0
  | .integer a b _ => TranslatedIExprExactSites a ∧ TranslatedIExprExactSites b
  | .and a b | .or a b => TranslatedGuardExactSites a ∧ TranslatedGuardExactSites b
  | .not a => TranslatedGuardExactSites a

def TranslatedGExprExactSites : GExpr → Prop
  | .affine _ _ _ => True
  | .integer a => TranslatedIExprExactSites a
  | .add a b | .min a b | .max a b => TranslatedGExprExactSites a ∧ TranslatedGExprExactSites b
  | .scale _ a | .indexScale _ a | .labels _ a => TranslatedGExprExactSites a
  | .choose g a b => TranslatedGuardExactSites g ∧ TranslatedGExprExactSites a ∧ TranslatedGExprExactSites b
  | .sum lo hi body => TranslatedIExprExactSites lo ∧ TranslatedIExprExactSites hi ∧ TranslatedGExprExactSites body
  | .residue a => ∀ env : List ℤ, a.offset.eval env = 0

theorem translatedIExpr_ties_of_exactSites (a : IExpr) (h : TranslatedIExprExactSites a)
    (env : List ℤ) : a.ZeroTies env := by
  induction a with
  | coefficient c => trivial
  | floor a =>
    intro _ _
    rw [h env]
  | add a b iha ihb | mul a b iha ihb => exact ⟨iha h.1,ihb h.2⟩
  | neg a ih | mod a m ih => exact ih h

theorem translatedGuard_ties_of_exactSites (g : Guard) (h : TranslatedGuardExactSites g)
    (env : List ℤ) : g.ZeroTies env := by
  induction g with
  | affine a strict =>
    intro _ _
    rw [h env]
    cases strict <;> exact le_rfl
  | integer a b strict =>
    exact ⟨translatedIExpr_ties_of_exactSites a h.1 env,
      translatedIExpr_ties_of_exactSites b h.2 env⟩
  | and a b iha ihb | or a b iha ihb => exact ⟨iha h.1,ihb h.2⟩
  | not a ih => exact ih h

/-- Exact zero offsets at floors/comparisons imply all stable-zero-site
conditions by syntax, including both alternatives and every bound environment. -/
theorem translatedGExpr_ties_of_exactSites (E : GExpr) (h : TranslatedGExprExactSites E)
    (X : ℚ) (env : List ℤ) : E.ZeroTies X env := by
  induction E generalizing env with
  | affine a b offset => trivial
  | integer a => exact translatedIExpr_ties_of_exactSites a h env
  | add a b iha ihb | min a b iha ihb | max a b iha ihb => exact ⟨iha h.1 env,ihb h.2 env⟩
  | scale c a ih | indexScale c a ih => exact ih h env
  | choose g a b iha ihb =>
    exact ⟨Or.inl (translatedGuard_ties_of_exactSites g h.1 env),iha h.2.1 env,ihb h.2.2 env⟩
  | sum lo hi body ih =>
    exact ⟨translatedIExpr_ties_of_exactSites lo h.1 env,
      translatedIExpr_ties_of_exactSites hi h.2.1 env,fun i _ => ih h.2.2 (i::env)⟩
  | labels order body ih => exact fun i _ => ih h (i::env)
  | residue a =>
    intro _ _
    change 0 ≤ a.offset.eval env
    rw [h env]

/-- Generic positive-cutoff choice for nested reciprocal-floor formulas.
Its payload can use the entire GExpr grammar. -/
noncomputable def translatedGuardedSupported_wfCore (g : Guard) (A : GExpr)
    (b X : ℚ) (hb : 0 < b) (hX : 0 < X)
    (hSites : TranslatedGExprExactSites
      (.choose g A (.affine ⟨0,.constant 1⟩ ⟨0,.constant 1⟩)))
    (hSupport : ∀ x : ℝ, 0 < x → x ≤ (X : ℝ) → g.cont [] x → (b : ℝ) ≤ x)
    (hScale : ∀ n p : ℕ, 0 < n → 0 < p →
      (GExpr.choose g A (.affine ⟨0,.constant 1⟩ ⟨0,.constant 1⟩)).disc n p =
        (n : ℝ)*(GExpr.choose g A (.affine ⟨0,.constant 1⟩ ⟨0,.constant 1⟩)).cont ((p : ℝ)/n)) :
    (GExpr.choose g A (.affine ⟨0,.constant 1⟩ ⟨0,.constant 1⟩)).WFCore X := by
  classical
  apply translatedSupported_wfCore _ b X hb hX
    (translatedGExpr_ties_of_exactSites _ hSites X []) _ hScale
  intro x hx hxX hxb
  have hg : ¬g.cont [] x := fun h => (not_le_of_gt hxb) (hSupport x hx hxX h)
  simp [GExpr.cont,GExpr.contAt,hg,Coeff.eval,ICoeff.eval]

#print axioms translatedGExpr_ties_of_exactSites
#print axioms translatedGuardedSupported_wfCore

def translatedTailPeriod (E : GExpr) : ℚ := (max 1 (TailCompiler.scorePeriod E) : ℕ)

def translatedTailSpan (E : GExpr) (X : ℚ) : TailCompiler.Span :=
  let P := translatedTailPeriod E
  let U := max P (1/X)
  ⟨U,U+P⟩

/-- A raw one-period compiler certificate, before the final emitter. The
cancellation field is exactly the finite polynomial integrability check. -/
structure TranslatedTailSeriesCertificate (E : GExpr) (P : ℚ) (s : TailCompiler.Span) where
  series : TailCompiler.Series TailCompiler.Score
  compiled : TailCompiler.scoreSeries P [] s E = some series
  cover : TailCompiler.checkCover s.upper s.lower series = true
  cancel : ∀ a ∈ series, a.value.a.q = 0 ∧
    a.value.a.l/P+a.value.b.q/(P*P) = 0

private theorem translatedTraverse_exists {α β : Type} (xs : List α) (f : α → Option β)
    (h : ∀ a ∈ xs, ∃ b, f a = some b) :
    ∃ ys, TailCompiler.traverse f xs = some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons a xs ih =>
    obtain ⟨b,hb⟩ := h a List.mem_cons_self
    obtain ⟨ys,hys⟩ := ih (fun c hc => h c (List.mem_cons_of_mem a hc))
    exact ⟨b::ys,by simp [TailCompiler.traverse,hb,hys]⟩

/-- Raw phase coverage and coefficient cancellation discharge the actual
shared emitter; no tail-success conclusion is an input. -/
theorem TranslatedTailSeriesCertificate.tail_ok (E : GExpr) (X : ℚ)
    (h : TranslatedTailSeriesCertificate E (translatedTailPeriod E) (translatedTailSpan E X)) :
    E.tailEmit X ≠ none := by
  obtain ⟨terms,hTerms⟩ := translatedTraverse_exists h.series
    (TailCompiler.checkLeaf (translatedTailPeriod E)) (by
      intro a ha
      have hc := h.cancel a ha
      dsimp only [TailCompiler.checkLeaf]
      rw [if_pos hc]
      exact ⟨_,rfl⟩)
  have hOut : E.tailEmit X =
      some ((translatedTailSpan E X).lower,translatedTailPeriod E,terms) := by
    change (do
      let xs ← TailCompiler.scoreSeries (translatedTailPeriod E) [] (translatedTailSpan E X) E
      if TailCompiler.checkCover (translatedTailSpan E X).upper (translatedTailSpan E X).lower xs then
        let ts ← TailCompiler.traverse (TailCompiler.checkLeaf (translatedTailPeriod E)) xs
        pure ((translatedTailSpan E X).lower,translatedTailPeriod E,ts)
      else none) = _
    simp only [h.compiled,Option.bind_eq_bind,Option.bind_some,h.cover,Bool.true_eq,if_true,hTerms]
    rfl
  rw [hOut]
  exact Option.some_ne_none _

def translatedTailSeries_affine (a b offset : Coeff) (P : ℚ)
    (s : TailCompiler.Span) (hs : s.lower < s.upper) :
    TranslatedTailSeriesCertificate (.affine a b offset) P s where
  series := TailCompiler.onePiece s
    ⟨TailCompiler.Poly.const (a.eval []),TailCompiler.Poly.const (b.eval [])⟩
  compiled := TailCompiler.translated_scoreSeries_affine P s a b offset
  cover := by simp [TailCompiler.onePiece,TailCompiler.checkCover,hs]
  cancel := by
    intro z hz
    simp only [TailCompiler.onePiece,List.mem_singleton] at hz
    subst z
    simp [TailCompiler.Poly.const]

theorem translated_checkCover_mapPieces {α β : Type} (f : α → β)
    (xs : TailCompiler.Series α) (L R : ℚ) :
    TailCompiler.checkCover R L (TailCompiler.mapPieces f xs) =
      TailCompiler.checkCover R L xs := by
  induction xs generalizing L with
  | nil => rfl
  | cons a xs ih =>
    simp only [TailCompiler.mapPieces] at ih
    simp only [TailCompiler.mapPieces,List.map_cons,TailCompiler.checkCover]
    rw [ih]

def translatedTailSeries_scale (c : ℚ) {E : GExpr} {P : ℚ} {s : TailCompiler.Span}
    (h : TranslatedTailSeriesCertificate E P s) :
    TranslatedTailSeriesCertificate (.scale c E) P s where
  series := TailCompiler.mapPieces (TailCompiler.Score.scale c) h.series
  compiled := by simp only [TailCompiler.scoreSeries,h.compiled,Option.map_some]
  cover := by rw [translated_checkCover_mapPieces]; exact h.cover
  cancel := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    have hc := h.cancel a ha
    dsimp only [TailCompiler.Score.scale,TailCompiler.Poly.scale]
    refine ⟨by rw [hc.1,mul_zero],?_⟩
    calc
      _ = c*(a.value.a.l/P+a.value.b.q/(P*P)) := by ring
      _ = 0 := by rw [hc.2,mul_zero]

theorem translated_checkCover_bounds {α : Type} (xs : TailCompiler.Series α) (L R : ℚ)
    (h : TailCompiler.checkCover R L xs = true) :
    L ≤ R ∧ ∀ a ∈ xs, L ≤ a.span.lower ∧ a.span.upper ≤ R ∧ a.span.lower < a.span.upper := by
  induction xs generalizing L with
  | nil =>
    simp only [TailCompiler.checkCover,decide_eq_true_eq] at h
    exact ⟨le_of_eq h,by simp⟩
  | cons a xs ih =>
    simp only [TailCompiler.checkCover,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hLower,hWidth⟩,hTail⟩ := h
    have ht := ih a.span.upper hTail
    refine ⟨hWidth.le.trans ht.1,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨le_of_eq hLower,ht.1,by simpa only [←hLower] using hWidth⟩
    · have hh := ht.2 z hz
      exact ⟨hWidth.le.trans hh.1,hh.2.1,hh.2.2⟩

theorem translated_checkCover_contained {α : Type} (xs : TailCompiler.Series α)
    (s : TailCompiler.Span) (h : TailCompiler.checkCover s.upper s.lower xs = true) :
    xs.all (fun a => s.contains a.span) = true := by
  apply List.all_eq_true.mpr
  intro a ha
  simp only [TailCompiler.Span.contains,decide_eq_true_eq]
  have hh := (translated_checkCover_bounds xs s.lower s.upper h).2 a ha
  exact ⟨hh.1,hh.2.1⟩

#print axioms TranslatedTailSeriesCertificate.tail_ok
#print axioms translatedTailSeries_affine
#print axioms translatedTailSeries_scale

namespace TailCompiler

theorem translated_refine_onePiece {α β : Type} (s : Span) (a : α) (b : β)
    (f : Span → α → Option (Series β))
    (hf : f s a = some (onePiece s b)) :
    refinePieces f (onePiece s a) = some (onePiece s b) := by
  simp [refinePieces,onePiece,traverse,hf,Span.contains]

theorem translated_overlay_onePiece {α β : Type} (s : Span) (hs : s.lower < s.upper)
    (a : α) (b : β) :
    overlay (onePiece s a) (onePiece s b) = onePiece s (a,b) := by
  cases s with
  | mk l r =>
    simp [onePiece,overlay,overlayRow,not_le_of_gt hs]

theorem translated_modPoly_zero (N : ℕ) :
    modPoly N (Poly.const 0) = some (Poly.const 0) := by
  by_cases hN : N = 0
  · simp [modPoly,hN]
  · simp [modPoly,hN,Poly.readShift,readInt,Poly.const]

theorem translated_integerSeries_mod_zero (P : ℚ) (s : Span) (N : ℕ) :
    integerSeries P [] s (.mod (.coefficient (.constant 0)) N) =
      some (onePiece s (Poly.const 0)) := by
  simp only [integerSeries,indexPoly,Option.map_some,Option.bind_eq_bind,Option.bind_some]
  apply translated_refine_onePiece
  exact congrArg (fun z => z.map (onePiece s)) (translated_modPoly_zero N)

theorem translated_zero_decisions (s : Span) :
    (polySigns (Poly.const 0)).decisions s false = some (onePiece s true) := by
  cases s with
  | mk l r =>
    simp [polySigns,Poly.const,PhaseSigns.decisions,PhaseSigns.rows,PhaseAffine.seam,
      PhaseSigns.decision,PhaseAffine.nonnegOver,PhaseAffine.nonposOver,
      PhaseAffine.posInside,PhaseAffine.negInside,PhaseAffine.atQ,
      betweenSeams,traverse,onePiece]

theorem translated_guardSeries_periodGuard (P : ℚ) (s : Span) (N : ℕ)
    (hs : s.lower < s.upper) :
    guardSeries P [] s (translatedPeriodGuard N) = some (onePiece s true) := by
  unfold translatedPeriodGuard
  rw [guardSeries,translated_integerSeries_mod_zero]
  simp only [integerSeries,indexPoly,Option.map_some,Option.bind_eq_bind,Option.bind_some]
  rw [translated_overlay_onePiece s hs]
  apply translated_refine_onePiece
  simpa [Poly.sub,Poly.add,Poly.scale,Poly.const] using translated_zero_decisions s

end TailCompiler

/-- Padding preserves the raw phase certificate at the newly chosen common
period/start. The certificate is for E at that period, rather than E's old start. -/
def TranslatedTailSeriesCertificate.periodPad (N : ℕ)
    {E : GExpr} {P : ℚ} {s : TailCompiler.Span}
    (h : TranslatedTailSeriesCertificate E P s) (hs : s.lower < s.upper) :
    TranslatedTailSeriesCertificate (translatedPeriodPad N E) P s where
  series := h.series
  compiled := by
    have hAll := translated_checkCover_contained h.series s h.cover
    have hAll' := List.all_eq_true.mp hAll
    simp [translatedPeriodPad,TailCompiler.scoreSeries,
      TailCompiler.translated_guardSeries_periodGuard P s N hs,
      TailCompiler.refinePieces,TailCompiler.onePiece,TailCompiler.traverse,
      h.compiled,hAll,hAll']
    exact hAll'
  cover := h.cover
  cancel := h.cancel

theorem translatedPadded_tail_ok (N : ℕ) (E : GExpr) (X : ℚ)
    (h : TranslatedTailSeriesCertificate E (translatedTailPeriod (translatedPeriodPad N E))
      (translatedTailSpan (translatedPeriodPad N E) X)) :
    (translatedPeriodPad N E).tailEmit X ≠ none := by
  have hp : (0 : ℚ) < translatedTailPeriod (translatedPeriodPad N E) := by
    unfold translatedTailPeriod
    exact_mod_cast (Nat.zero_lt_one.trans_le (le_max_left 1
      (TailCompiler.scorePeriod (translatedPeriodPad N E))))
  have hs : (translatedTailSpan (translatedPeriodPad N E) X).lower <
      (translatedTailSpan (translatedPeriodPad N E) X).upper := by
    dsimp only [translatedTailSpan]
    linarith only [hp]
  exact TranslatedTailSeriesCertificate.tail_ok (translatedPeriodPad N E) X
    (TranslatedTailSeriesCertificate.periodPad N h hs)

#print axioms TailCompiler.translated_guardSeries_periodGuard
#print axioms TranslatedTailSeriesCertificate.periodPad
#print axioms translatedPadded_tail_ok

namespace TailCompiler

/-- A linear phase row nonpositive at both ends has no interior zero seam. -/
theorem translated_noSeam_of_nonpos (a : PhaseAffine) (s : Span)
    (h : a.nonposOver s = true) : a.seam s = none := by
  have he : a.atQ s.lower ≤ 0 ∧ a.atQ s.upper ≤ 0 := by
    simpa only [PhaseAffine.nonposOver,decide_eq_true_eq] using h
  by_cases hslope : a.slope = 0
  · simp [PhaseAffine.seam,hslope]
  · simp only [PhaseAffine.seam,hslope,ite_false]
    change (if s.lower < -a.intercept/a.slope ∧ -a.intercept/a.slope < s.upper
        then some (-a.intercept/a.slope) else none) = none
    by_cases hroot : s.lower < -a.intercept/a.slope ∧ -a.intercept/a.slope < s.upper
    · exfalso
      have hz : a.intercept+a.slope*(-a.intercept/a.slope) = 0 := by
        field_simp [hslope]
        ring
      rcases lt_or_gt_of_ne hslope with hneg | hpos
      · have hm := mul_lt_mul_of_neg_left hroot.1 hneg
        dsimp only [PhaseAffine.atQ] at he
        nlinarith only [hm,hz,he.1]
      · have hm := mul_lt_mul_of_pos_left hroot.2 hpos
        dsimp only [PhaseAffine.atQ] at he
        nlinarith only [hm,hz,he.2]
    · simp [hroot]

theorem translated_nonneg_false_of_negInside (a : PhaseAffine) (s : Span)
    (h : a.negInside s = true) : a.nonnegOver s = false := by
  have hn : a.atQ s.lower < 0 ∨ a.atQ s.upper < 0 := by
    have hh : (a.nonposOver s = true) ∧ (a.atQ s.lower < 0 ∨ a.atQ s.upper < 0) := by
      simpa only [PhaseAffine.negInside,Bool.and_eq_true,decide_eq_true_eq] using h
    exact hh.2
  unfold PhaseAffine.nonnegOver
  rw [decide_eq_false_iff_not]
  intro hp
  rcases hn with hn | hn
  · exact (not_le_of_gt hn) hp.1
  · exact (not_le_of_gt hn) hp.2

theorem translated_decisions_single (a : PhaseSigns) (s : Span) (strict b : Bool)
    (hSeam : ∀ row ∈ a.rows, row.seam s = none)
    (hDecision : a.decision s strict = some b) :
    a.decisions s strict = some (onePiece s b) := by
  have h0 := hSeam a.constant (by simp [PhaseSigns.rows])
  have h1 := hSeam a.linear (by simp [PhaseSigns.rows])
  have h2 := hSeam a.quadratic (by simp [PhaseSigns.rows])
  have h3 := hSeam a.cubic (by simp [PhaseSigns.rows])
  cases s with
  | mk l r =>
    simpa [PhaseSigns.decisions,PhaseSigns.rows,h0,h1,h2,h3,
      betweenSeams,traverse,onePiece,hDecision]

/-- A finite common-sign certificate makes a guard uniformly false over
every period, with no branch search and no emitter-success premise. -/
theorem translated_decisions_false (a : PhaseSigns) (s : Span) (strict : Bool)
    (hRows : a.rows.all (fun row => row.nonposOver s) = true)
    (hNegative : a.constant.negInside s = true) :
    a.decisions s strict = some (onePiece s false) := by
  apply translated_decisions_single
  · intro row hrow
    exact translated_noSeam_of_nonpos row s (List.all_eq_true.mp hRows row hrow)
  · have hConst := translated_nonneg_false_of_negInside a.constant s hNegative
    have hAll : a.rows.all (fun row => row.nonnegOver s) = false := by
      simp [PhaseSigns.rows,hConst]
    simp [PhaseSigns.decision,hAll,hRows,hNegative]

/-- Physical lower-cutoff guards are false after their exact reciprocal cut. -/
theorem translated_guardSeries_lower_false (P b : ℚ) (s : Span) (strict : Bool)
    (hP : 0 < P) (hb : 0 < b) (hs : s.lower < s.upper) (hStart : 1/b ≤ s.lower) :
    guardSeries P [] s
      (.affine ⟨.physical,⟨-b,.constant 1⟩,⟨1,.constant 1⟩,⟨0,.constant 1⟩⟩ strict) =
      some (onePiece s false) := by
  have hL : 1 ≤ b*s.lower := by
    have hh := (div_le_iff₀ hb).mp hStart
    nlinarith only [hh]
  have hU : 1 < b*s.upper := by
    have hh := mul_lt_mul_of_pos_left hs hb
    linarith only [hL,hh]
  have hPb : 0 < P*b := mul_pos hP hb
  simp only [guardSeries,guardScore,translated_coeffPoly_nil]
  simp only [Coeff.eval,ICoeff.eval,Int.cast_one,mul_one,Option.bind_eq_bind,Option.bind_some]
  apply translated_decisions_false
  · simp [Score.signs,Poly.const,PhaseSigns.rows,PhaseAffine.nonposOver,PhaseAffine.atQ]
    exact ⟨⟨hL,hU.le⟩,hPb.le⟩
  · simp [Score.signs,Poly.const,PhaseAffine.negInside,PhaseAffine.nonposOver,PhaseAffine.atQ]
    constructor
    · constructor <;> nlinarith only [hL,hU]
    · right
      nlinarith only [hU]

end TailCompiler

def translatedTailSeries_lowerGuardZero (P b : ℚ) (s : TailCompiler.Span)
    (A : GExpr) (strict : Bool) (hP : 0 < P) (hb : 0 < b)
    (hs : s.lower < s.upper) (hStart : 1/b ≤ s.lower) :
    TranslatedTailSeriesCertificate
      (.choose (.affine ⟨.physical,⟨-b,.constant 1⟩,⟨1,.constant 1⟩,⟨0,.constant 1⟩⟩ strict)
        A (.affine ⟨0,.constant 1⟩ ⟨0,.constant 1⟩)) P s where
  series := TailCompiler.onePiece s ⟨TailCompiler.Poly.const 0,TailCompiler.Poly.const 0⟩
  compiled := by
    rw [TailCompiler.scoreSeries,TailCompiler.translated_guardSeries_lower_false P b s strict hP hb hs hStart]
    simp only [Option.bind_eq_bind,Option.bind_some]
    apply TailCompiler.translated_refine_onePiece
    simp [TailCompiler.translated_scoreSeries_affine,Coeff.eval,ICoeff.eval]
  cover := by simp [TailCompiler.onePiece,TailCompiler.checkCover,hs]
  cancel := by
    intro z hz
    simp only [TailCompiler.onePiece,List.mem_singleton] at hz
    subst z
    simp [TailCompiler.Poly.const]

#print axioms TailCompiler.translated_decisions_false
#print axioms translatedTailSeries_lowerGuardZero


/-- A structural tail leaf, including cancellation of its linear growth.
The finite phase sign checks used to select min/max branches are separate. -/
structure TranslatedTailLeafCertificate (E : GExpr) (P : ℚ) (s : TailCompiler.Span) where
  value : TailCompiler.Score
  compiled : TailCompiler.scoreSeries P [] s E = some (TailCompiler.onePiece s value)
  cancel : value.a.q = 0 ∧ value.a.l/P + value.b.q/(P*P) = 0

def TranslatedTailLeafCertificate.seriesCertificate
    {E : GExpr} {P : ℚ} {s : TailCompiler.Span}
    (h : TranslatedTailLeafCertificate E P s) (hs : s.lower < s.upper) :
    TranslatedTailSeriesCertificate E P s where
  series := TailCompiler.onePiece s h.value
  compiled := h.compiled
  cover := by simp [TailCompiler.onePiece,TailCompiler.checkCover,hs]
  cancel := by
    intro z hz
    simp only [TailCompiler.onePiece,List.mem_singleton] at hz
    subst z
    exact h.cancel

def translatedTailLeaf_affine (a b offset : Coeff) (P : ℚ)
    (s : TailCompiler.Span) :
    TranslatedTailLeafCertificate (.affine a b offset) P s where
  value := ⟨TailCompiler.Poly.const (a.eval []),TailCompiler.Poly.const (b.eval [])⟩
  compiled := TailCompiler.translated_scoreSeries_affine P s a b offset
  cancel := by simp [TailCompiler.Poly.const]

def translatedTailLeaf_add {A B : GExpr} {P : ℚ} {s : TailCompiler.Span}
    (a : TranslatedTailLeafCertificate A P s) (b : TranslatedTailLeafCertificate B P s)
    (hs : s.lower < s.upper) : TranslatedTailLeafCertificate (.add A B) P s where
  value := a.value.add b.value
  compiled := by
    simp only [TailCompiler.scoreSeries,a.compiled,b.compiled,
      Option.bind_eq_bind,Option.bind_some]
    rw [TailCompiler.translated_overlay_onePiece s hs]
    rfl
  cancel := by
    dsimp only [TailCompiler.Score.add,TailCompiler.Poly.add]
    refine ⟨by rw [a.cancel.1,b.cancel.1,add_zero],?_⟩
    calc
      _ = (a.value.a.l/P+a.value.b.q/(P*P)) +
          (b.value.a.l/P+b.value.b.q/(P*P)) := by ring
      _ = 0 := by rw [a.cancel.2,b.cancel.2,add_zero]

def translatedTailLeaf_scale (c : ℚ) {A : GExpr} {P : ℚ}
    {s : TailCompiler.Span} (a : TranslatedTailLeafCertificate A P s) :
    TranslatedTailLeafCertificate (.scale c A) P s where
  value := a.value.scale c
  compiled := by simp [TailCompiler.scoreSeries,a.compiled,TailCompiler.mapPieces,TailCompiler.onePiece]
  cancel := by
    dsimp only [TailCompiler.Score.scale,TailCompiler.Poly.scale]
    refine ⟨by rw [a.cancel.1,mul_zero],?_⟩
    calc
      _ = c*(a.value.a.l/P+a.value.b.q/(P*P)) := by ring
      _ = 0 := by rw [a.cancel.2,mul_zero]

namespace TailCompiler

theorem translated_guardSeries_and_const (P : ℚ) (s : Span) (g h : Guard)
    (a b : Bool) (hs : s.lower < s.upper)
    (hg : guardSeries P [] s g = some (onePiece s a))
    (hh : guardSeries P [] s h = some (onePiece s b)) :
    guardSeries P [] s (.and g h) = some (onePiece s (a && b)) := by
  simp only [guardSeries,hg,hh,Option.bind_eq_bind,Option.bind_some]
  rw [translated_overlay_onePiece s hs]
  rfl

theorem translated_guardSeries_or_const (P : ℚ) (s : Span) (g h : Guard)
    (a b : Bool) (hs : s.lower < s.upper)
    (hg : guardSeries P [] s g = some (onePiece s a))
    (hh : guardSeries P [] s h = some (onePiece s b)) :
    guardSeries P [] s (.or g h) = some (onePiece s (a || b)) := by
  simp only [guardSeries,hg,hh,Option.bind_eq_bind,Option.bind_some]
  rw [translated_overlay_onePiece s hs]
  rfl

theorem translated_guardSeries_not_const (P : ℚ) (s : Span) (g : Guard)
    (a : Bool) (hg : guardSeries P [] s g = some (onePiece s a)) :
    guardSeries P [] s (.not g) = some (onePiece s (!a)) := by
  simp [guardSeries,hg,mapPieces,onePiece]

end TailCompiler

def translatedTailLeaf_choose {A B : GExpr} {P : ℚ}
    {s : TailCompiler.Span} (g : Guard) (takeYes : Bool)
    (hg : TailCompiler.guardSeries P [] s g = some (TailCompiler.onePiece s takeYes))
    (a : TranslatedTailLeafCertificate (if takeYes then A else B) P s) :
    TranslatedTailLeafCertificate (.choose g A B) P s where
  value := a.value
  compiled := by
    simp only [TailCompiler.scoreSeries,hg,Option.bind_eq_bind,Option.bind_some]
    apply TailCompiler.translated_refine_onePiece
    cases takeYes <;> exact a.compiled
  cancel := a.cancel

/-- Min/max's finite common-phase decision is the actual compiler's sign test,
separate from coverage and tail cancellation. -/
def translatedTailLeaf_extreme {A B : GExpr} {P : ℚ}
    {s : TailCompiler.Span} (a : TranslatedTailLeafCertificate A P s)
    (b : TranslatedTailLeafCertificate B P s) (maximum takeA : Bool)
    (hs : s.lower < s.upper)
    (hSign : ((a.value.sub b.value).signs P).decisions s false =
      some (TailCompiler.onePiece s takeA)) :
    TranslatedTailLeafCertificate (if maximum then .max A B else .min A B) P s where
  value := if takeA == maximum then a.value else b.value
  compiled := by
    cases maximum <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,
        TailCompiler.scoreSeries,a.compiled,b.compiled,Option.bind_eq_bind,Option.bind_some] <;>
      rw [TailCompiler.translated_overlay_onePiece s hs] <;>
      apply TailCompiler.translated_refine_onePiece <;>
      simp [TailCompiler.chooseExtreme,hSign,TailCompiler.mapPieces,TailCompiler.onePiece]
  cancel := by
    split_ifs <;> first | exact a.cancel | exact b.cancel

#print axioms translatedTailLeaf_add
#print axioms translatedTailLeaf_choose
#print axioms translatedTailLeaf_extreme


namespace TailCompiler

theorem translated_noSeam_of_nonneg (a : PhaseAffine) (s : Span)
    (h : a.nonnegOver s = true) : a.seam s = none := by
  have he : 0 ≤ a.atQ s.lower ∧ 0 ≤ a.atQ s.upper := by
    simpa only [PhaseAffine.nonnegOver,decide_eq_true_eq] using h
  by_cases hslope : a.slope = 0
  · simp [PhaseAffine.seam,hslope]
  · simp only [PhaseAffine.seam,hslope,ite_false]
    change (if s.lower < -a.intercept/a.slope ∧ -a.intercept/a.slope < s.upper
        then some (-a.intercept/a.slope) else none) = none
    by_cases hroot : s.lower < -a.intercept/a.slope ∧ -a.intercept/a.slope < s.upper
    · exfalso
      have hz : a.intercept+a.slope*(-a.intercept/a.slope) = 0 := by
        field_simp [hslope]
        ring
      rcases lt_or_gt_of_ne hslope with hneg | hpos
      · have hm := mul_lt_mul_of_neg_left hroot.2 hneg
        dsimp only [PhaseAffine.atQ] at he
        nlinarith only [hm,hz,he.2]
      · have hm := mul_lt_mul_of_pos_left hroot.1 hpos
        dsimp only [PhaseAffine.atQ] at he
        nlinarith only [hm,hz,he.1]
    · simp [hroot]

theorem translated_decisions_true (a : PhaseSigns) (s : Span) (strict : Bool)
    (hRows : a.rows.all (fun row => row.nonnegOver s) = true)
    (hPositive : a.constant.posInside s = true) :
    a.decisions s strict = some (onePiece s true) := by
  apply translated_decisions_single
  · intro row hrow
    exact translated_noSeam_of_nonneg row s (List.all_eq_true.mp hRows row hrow)
  · simp [PhaseSigns.decision,hRows,hPositive]

/-- A closed affine score has a fixed sign beyond its explicit reciprocal
crossing bound. All coefficients of the period polynomial then share it. -/
theorem translated_affine_signs_stable (a b P : ℚ) (s : Span)
    (hP : 0 < P) (hs : s.lower < s.upper)
    (hStart : 1 + |b|/|a| ≤ s.lower) :
    ((Score.mk (Poly.const a) (Poly.const b)).signs P).decisions s false =
      some (onePiece s (decide (0 ≤ a ∧ (a = 0 → 0 ≤ b)))) := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : 0 ≤ b
    · apply translated_decisions_single
      · intro row hr
        simp [Score.signs,Poly.const,PhaseSigns.rows] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> simp [PhaseAffine.seam]
      · simp [Score.signs,Poly.const,PhaseSigns.decision,PhaseSigns.rows,
          PhaseAffine.nonnegOver,PhaseAffine.atQ,hb]
    · have hb' : b < 0 := lt_of_not_ge hb
      simp only [le_refl,true_and,implies_true,decide_false,hb]
      apply translated_decisions_false
      · simp [Score.signs,Poly.const,PhaseSigns.rows,PhaseAffine.nonposOver,
          PhaseAffine.atQ,hb'.le]
      · simp [Score.signs,Poly.const,PhaseAffine.negInside,PhaseAffine.nonposOver,
          PhaseAffine.atQ,hb',hb'.le]
  · have haAbs : 0 < |a| := abs_pos.mpr ha
    have hMul : |a| +|b| ≤ |a| *s.lower := by
      have hdiv : |b|/|a| ≤ s.lower-1 := by linarith only [hStart]
      have hm := (div_le_iff₀ haAbs).mp hdiv
      nlinarith only [hm]
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · have hL : b+a*s.lower < 0 := by
        rw [abs_of_neg hneg] at hMul
        nlinarith only [hMul,le_abs_self b,hneg]
      have hU : b+a*s.upper < 0 := by
        have hm := mul_lt_mul_of_neg_left hs hneg
        linarith only [hL,hm]
      have hPa : P*a < 0 := mul_neg_of_pos_of_neg hP hneg
      have hd := translated_decisions_false
        ((Score.mk (Poly.const a) (Poly.const b)).signs P) s false
        (by simp [Score.signs,Poly.const,PhaseSigns.rows,PhaseAffine.nonposOver,
          PhaseAffine.atQ,hL.le,hU.le,hPa.le])
        (by simp [Score.signs,Poly.const,PhaseAffine.negInside,
          PhaseAffine.nonposOver,PhaseAffine.atQ,hL,hU,hL.le,hU.le])
      simpa [not_le_of_gt hneg] using hd
    · have hL : 0 < b+a*s.lower := by
        rw [abs_of_pos hpos] at hMul
        nlinarith only [hMul,neg_abs_le b,hpos]
      have hU : 0 < b+a*s.upper := by
        have hm := mul_lt_mul_of_pos_left hs hpos
        linarith only [hL,hm]
      have hPa : 0 < P*a := mul_pos hP hpos
      have hd := translated_decisions_true
        ((Score.mk (Poly.const a) (Poly.const b)).signs P) s false
        (by simp [Score.signs,Poly.const,PhaseSigns.rows,PhaseAffine.nonnegOver,
          PhaseAffine.atQ,hL.le,hU.le,hPa.le])
        (by simp [Score.signs,Poly.const,PhaseAffine.posInside,
          PhaseAffine.nonnegOver,PhaseAffine.atQ,hL,hU,hL.le,hU.le])
      simpa [hpos.le,ha] using hd

end TailCompiler


/-- Finite structural data for a score which is a single closed affine leaf
after an explicit reciprocal cutoff, at every positive common period. -/
structure TranslatedEventuallyAffineTail (E : GExpr) where
  start : ℚ
  intercept : ℚ
  slope : ℚ
  compiled : ∀ (P : ℚ) (s : TailCompiler.Span), 0 < P → s.lower < s.upper →
    start ≤ s.lower → TailCompiler.scoreSeries P [] s E =
      some (TailCompiler.onePiece s
        ⟨TailCompiler.Poly.const intercept,TailCompiler.Poly.const slope⟩)

def TranslatedEventuallyAffineTail.leaf
    {E : GExpr} (h : TranslatedEventuallyAffineTail E) (P : ℚ)
    (s : TailCompiler.Span) (hP : 0 < P) (hs : s.lower < s.upper)
    (hStart : h.start ≤ s.lower) : TranslatedTailLeafCertificate E P s where
  value := ⟨TailCompiler.Poly.const h.intercept,TailCompiler.Poly.const h.slope⟩
  compiled := h.compiled P s hP hs hStart
  cancel := by simp [TailCompiler.Poly.const]

def translatedEventuallyAffineTail_affine (a b offset : Coeff) :
    TranslatedEventuallyAffineTail (.affine a b offset) where
  start := 0
  intercept := a.eval []
  slope := b.eval []
  compiled := by
    intro P s _ _ _
    exact TailCompiler.translated_scoreSeries_affine P s a b offset

def translatedEventuallyAffineTail_add {A B : GExpr}
    (a : TranslatedEventuallyAffineTail A) (b : TranslatedEventuallyAffineTail B) :
    TranslatedEventuallyAffineTail (.add A B) where
  start := max a.start b.start
  intercept := a.intercept+b.intercept
  slope := a.slope+b.slope
  compiled := by
    intro P s hP hs hStart
    let ha := a.leaf P s hP hs ((le_max_left _ _).trans hStart)
    let hb := b.leaf P s hP hs ((le_max_right _ _).trans hStart)
    simpa [translatedTailLeaf_add,TranslatedEventuallyAffineTail.leaf,ha,hb,
      TailCompiler.Score.add,TailCompiler.Poly.add,TailCompiler.Poly.const]
      using (translatedTailLeaf_add ha hb hs).compiled

def translatedEventuallyAffineTail_scale (c : ℚ) {A : GExpr}
    (a : TranslatedEventuallyAffineTail A) :
    TranslatedEventuallyAffineTail (.scale c A) where
  start := a.start
  intercept := c*a.intercept
  slope := c*a.slope
  compiled := by
    intro P s hP hs hStart
    simpa [translatedTailLeaf_scale,TranslatedEventuallyAffineTail.leaf,
      TailCompiler.Score.scale,TailCompiler.Poly.scale,TailCompiler.Poly.const]
      using (translatedTailLeaf_scale c (a.leaf P s hP hs hStart)).compiled

def translatedEventuallyAffineTail_extreme {A B : GExpr}
    (a : TranslatedEventuallyAffineTail A) (b : TranslatedEventuallyAffineTail B)
    (maximum : Bool) :
    TranslatedEventuallyAffineTail (if maximum then .max A B else .min A B) := by
  let da := a.intercept-b.intercept
  let db := a.slope-b.slope
  let takeA := decide (0 ≤ da ∧ (da=0 → 0 ≤ db))
  refine {
    start := max (max a.start b.start) (1+|db|/|da|)
    intercept := if takeA == maximum then a.intercept else b.intercept
    slope := if takeA == maximum then a.slope else b.slope
    compiled := ?_
  }
  intro P s hP hs hStart
  have hab : max a.start b.start ≤ s.lower := (le_max_left _ _).trans hStart
  let ha := a.leaf P s hP hs ((le_max_left _ _).trans hab)
  let hb := b.leaf P s hP hs ((le_max_right _ _).trans hab)
  have hSign : ((ha.value.sub hb.value).signs P).decisions s false =
      some (TailCompiler.onePiece s takeA) := by
    simpa [ha,hb,TranslatedEventuallyAffineTail.leaf,TailCompiler.Score.sub,
      TailCompiler.Score.add,TailCompiler.Score.scale,TailCompiler.Poly.add,
      TailCompiler.Poly.scale,TailCompiler.Poly.const,da,db,takeA,sub_eq_add_neg]
      using TailCompiler.translated_affine_signs_stable da db P s hP hs
        ((le_max_right _ _).trans hStart)
  have hc := (translatedTailLeaf_extreme ha hb maximum takeA hs hSign).compiled
  by_cases hcnd : (takeA == maximum) = true
  · simpa [translatedTailLeaf_extreme,hcnd,ha,hb,TranslatedEventuallyAffineTail.leaf] using hc
  · simpa [translatedTailLeaf_extreme,hcnd,ha,hb,TranslatedEventuallyAffineTail.leaf] using hc

/-- The padding is syntax only; its period also supplies the proved start. -/
theorem TranslatedEventuallyAffineTail.padded_tail_ok {E : GExpr}
    (h : TranslatedEventuallyAffineTail E) (N : ℕ) (X : ℚ)
    (hStart : h.start ≤ (N : ℚ)) :
    (translatedPeriodPad N E).tailEmit X ≠ none := by
  apply translatedPadded_tail_ok
  let P := translatedTailPeriod (translatedPeriodPad N E)
  let s := translatedTailSpan (translatedPeriodPad N E) X
  have hP : 0 < P := by
    dsimp [P,translatedTailPeriod]
    exact_mod_cast (Nat.zero_lt_one.trans_le (le_max_left 1
      (TailCompiler.scorePeriod (translatedPeriodPad N E))))
  have hs : s.lower < s.upper := by
    dsimp [s,translatedTailSpan]
    linarith only [hP]
  have hN : (N : ℚ) ≤ s.lower := by
    exact translatedPeriodPad_start_ge N E X
  exact (h.leaf P s hP hs (hStart.trans hN)).seriesCertificate hs

#print axioms translatedEventuallyAffineTail_extreme
#print axioms TranslatedEventuallyAffineTail.padded_tail_ok


namespace TailCompiler
theorem translated_affine_signs_stable_strict (a b P : ℚ) (s : Span) (strict : Bool)
    (hP : 0 < P) (hs : s.lower < s.upper)
    (hStart : 1 + |b|/|a| ≤ s.lower) :
    ((Score.mk (Poly.const a) (Poly.const b)).signs P).decisions s strict =
      some (onePiece s (decide (0 ≤ a ∧ (a = 0 → if strict then 0 < b else 0 ≤ b)))) := by
  by_cases ha : a = 0
  · subst a
    apply translated_decisions_single
    · intro row hr
      simp [Score.signs,Poly.const,PhaseSigns.rows] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp [PhaseAffine.seam]
    · cases strict
      · by_cases hb : 0 ≤ b
        · simp [Score.signs,Poly.const,PhaseSigns.decision,PhaseSigns.rows,
            PhaseAffine.nonnegOver,PhaseAffine.nonposOver,
            PhaseAffine.posInside,PhaseAffine.negInside,PhaseAffine.atQ,hb]
        · have hb' : b < 0 := lt_of_not_ge hb
          simp [Score.signs,Poly.const,PhaseSigns.decision,PhaseSigns.rows,
            PhaseAffine.nonnegOver,PhaseAffine.nonposOver,
            PhaseAffine.posInside,PhaseAffine.negInside,PhaseAffine.atQ,hb,hb',hb'.le]
      · by_cases hb : 0 < b
        · simp [Score.signs,Poly.const,PhaseSigns.decision,PhaseSigns.rows,
            PhaseAffine.nonnegOver,PhaseAffine.nonposOver,
            PhaseAffine.posInside,PhaseAffine.negInside,PhaseAffine.atQ,hb,hb.le]
        · have hb' : b ≤ 0 := le_of_not_gt hb
          simp [Score.signs,Poly.const,PhaseSigns.decision,PhaseSigns.rows,
            PhaseAffine.nonnegOver,PhaseAffine.nonposOver,
            PhaseAffine.posInside,PhaseAffine.negInside,PhaseAffine.atQ,hb,hb']
  · have haAbs : 0 < |a| := abs_pos.mpr ha
    have hMul : |a| +|b| ≤ |a| *s.lower := by
      have hdiv : |b|/|a| ≤ s.lower-1 := by linarith only [hStart]
      have hm := (div_le_iff₀ haAbs).mp hdiv
      nlinarith only [hm]
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · have hL : b+a*s.lower < 0 := by
        rw [abs_of_neg hneg] at hMul
        nlinarith only [hMul,le_abs_self b,hneg]
      have hU : b+a*s.upper < 0 := by
        have hm := mul_lt_mul_of_neg_left hs hneg
        linarith only [hL,hm]
      have hPa : P*a < 0 := mul_neg_of_pos_of_neg hP hneg
      have hd := translated_decisions_false
        ((Score.mk (Poly.const a) (Poly.const b)).signs P) s strict
        (by simp [Score.signs,Poly.const,PhaseSigns.rows,PhaseAffine.nonposOver,
          PhaseAffine.atQ,hL.le,hU.le,hPa.le])
        (by simp [Score.signs,Poly.const,PhaseAffine.negInside,
          PhaseAffine.nonposOver,PhaseAffine.atQ,hL,hU,hL.le,hU.le])
      simpa [not_le_of_gt hneg] using hd
    · have hL : 0 < b+a*s.lower := by
        rw [abs_of_pos hpos] at hMul
        nlinarith only [hMul,neg_abs_le b,hpos]
      have hU : 0 < b+a*s.upper := by
        have hm := mul_lt_mul_of_pos_left hs hpos
        linarith only [hL,hm]
      have hPa : 0 < P*a := mul_pos hP hpos
      have hd := translated_decisions_true
        ((Score.mk (Poly.const a) (Poly.const b)).signs P) s strict
        (by simp [Score.signs,Poly.const,PhaseSigns.rows,PhaseAffine.nonnegOver,
          PhaseAffine.atQ,hL.le,hU.le,hPa.le])
        (by simp [Score.signs,Poly.const,PhaseAffine.posInside,
          PhaseAffine.nonnegOver,PhaseAffine.atQ,hL,hU,hL.le,hU.le])
      simpa [hpos.le,ha] using hd

end TailCompiler

structure TranslatedEventuallyGuard (g : Guard) where
  start : ℚ
  value : Bool
  compiled : ∀ (P : ℚ) (s : TailCompiler.Span), 0 < P → s.lower < s.upper →
    start ≤ s.lower → TailCompiler.guardSeries P [] s g =
      some (TailCompiler.onePiece s value)

def translatedEventuallyGuard_affine (a b offset : Coeff) (strict : Bool) :
    TranslatedEventuallyGuard (.affine ⟨.physical,a,b,offset⟩ strict) where
  start := 1+|b.eval []|/|a.eval []|
  value := decide (0 ≤ a.eval [] ∧ (a.eval []=0 →
    if strict then 0 < b.eval [] else 0 ≤ b.eval []))
  compiled := by
    intro P s hP hs hStart
    simp only [TailCompiler.guardSeries,TailCompiler.guardScore,
      TailCompiler.translated_coeffPoly_nil,Option.bind_eq_bind,Option.bind_some]
    exact TailCompiler.translated_affine_signs_stable_strict
      (a.eval []) (b.eval []) P s strict hP hs hStart

def translatedEventuallyGuard_and {g h : Guard}
    (a : TranslatedEventuallyGuard g) (b : TranslatedEventuallyGuard h) :
    TranslatedEventuallyGuard (.and g h) where
  start := max a.start b.start
  value := a.value && b.value
  compiled := by
    intro P s hP hs hStart
    exact TailCompiler.translated_guardSeries_and_const P s g h a.value b.value hs
      (a.compiled P s hP hs ((le_max_left _ _).trans hStart))
      (b.compiled P s hP hs ((le_max_right _ _).trans hStart))

def translatedEventuallyGuard_or {g h : Guard}
    (a : TranslatedEventuallyGuard g) (b : TranslatedEventuallyGuard h) :
    TranslatedEventuallyGuard (.or g h) where
  start := max a.start b.start
  value := a.value || b.value
  compiled := by
    intro P s hP hs hStart
    exact TailCompiler.translated_guardSeries_or_const P s g h a.value b.value hs
      (a.compiled P s hP hs ((le_max_left _ _).trans hStart))
      (b.compiled P s hP hs ((le_max_right _ _).trans hStart))

def translatedEventuallyGuard_not {g : Guard}
    (a : TranslatedEventuallyGuard g) : TranslatedEventuallyGuard (.not g) where
  start := a.start
  value := !a.value
  compiled := by
    intro P s hP hs hStart
    exact TailCompiler.translated_guardSeries_not_const P s g a.value
      (a.compiled P s hP hs hStart)

/-- The branch which is inactive after the cutoff is completely unrestricted. -/
def translatedEventuallyAffineTail_choose (g : Guard) (A B : GExpr)
    (guard : TranslatedEventuallyGuard g)
    (a : TranslatedEventuallyAffineTail (if guard.value then A else B)) :
    TranslatedEventuallyAffineTail (.choose g A B) where
  start := max guard.start a.start
  intercept := a.intercept
  slope := a.slope
  compiled := by
    intro P s hP hs hStart
    exact (translatedTailLeaf_choose g guard.value
      (guard.compiled P s hP hs ((le_max_left _ _).trans hStart))
      (a.leaf P s hP hs ((le_max_right _ _).trans hStart))).compiled

#print axioms translatedEventuallyGuard_affine
#print axioms translatedEventuallyAffineTail_choose


namespace TailCompiler

theorem translated_polySigns_const (q : ℚ) (s : Span) (strict : Bool) :
    (polySigns (Poly.const q)).decisions s strict =
      some (onePiece s (decide (if strict then 0 < q else 0 ≤ q))) := by
  apply translated_decisions_single
  · intro row hr
    simp [polySigns,Poly.const,PhaseSigns.rows] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [PhaseAffine.seam]
  · cases strict
    · by_cases hq : 0 ≤ q
      · simp [polySigns,Poly.const,PhaseSigns.decision,PhaseSigns.rows,
          PhaseAffine.nonnegOver,PhaseAffine.nonposOver,
          PhaseAffine.posInside,PhaseAffine.negInside,PhaseAffine.atQ,hq]
      · have hn : q < 0 := lt_of_not_ge hq
        simp [polySigns,Poly.const,PhaseSigns.decision,PhaseSigns.rows,
          PhaseAffine.nonnegOver,PhaseAffine.nonposOver,
          PhaseAffine.posInside,PhaseAffine.negInside,PhaseAffine.atQ,hq,hn,hn.le]
    · by_cases hq : 0 < q
      · simp [polySigns,Poly.const,PhaseSigns.decision,PhaseSigns.rows,
          PhaseAffine.nonnegOver,PhaseAffine.nonposOver,
          PhaseAffine.posInside,PhaseAffine.negInside,PhaseAffine.atQ,hq,hq.le]
      · have hn : q ≤ 0 := le_of_not_gt hq
        simp [polySigns,Poly.const,PhaseSigns.decision,PhaseSigns.rows,
          PhaseAffine.nonnegOver,PhaseAffine.nonposOver,
          PhaseAffine.posInside,PhaseAffine.negInside,PhaseAffine.atQ,hq,hn]

end TailCompiler

def translatedEventuallyGuard_integer (a b : ℤ) (strict : Bool) :
    TranslatedEventuallyGuard
      (.integer (.coefficient (.constant a)) (.coefficient (.constant b)) strict) where
  start := 0
  value := decide (if strict then a < b else a ≤ b)
  compiled := by
    intro P s hP hs hStart
    simp only [TailCompiler.guardSeries,TailCompiler.integerSeries,TailCompiler.indexPoly,
      Option.map_some,Option.bind_eq_bind,Option.bind_some]
    rw [TailCompiler.translated_overlay_onePiece s hs]
    apply TailCompiler.translated_refine_onePiece
    simpa [TailCompiler.Poly.sub,TailCompiler.Poly.add,TailCompiler.Poly.scale,
      TailCompiler.Poly.const,sub_eq_add_neg] using
      TailCompiler.translated_polySigns_const ((b:ℚ)-(a:ℚ)) s strict

/-- Arbitrary inactive branches are permitted. Guard constructors supply their
actual eventual decision; no desired tail result is part of this grammar. -/
inductive TranslatedAffineTailGrammar : GExpr → Prop
  | affine (a b offset : Coeff) : TranslatedAffineTailGrammar (.affine a b offset)
  | add {A B : GExpr} : TranslatedAffineTailGrammar A → TranslatedAffineTailGrammar B →
      TranslatedAffineTailGrammar (.add A B)
  | scale (c : ℚ) {A : GExpr} : TranslatedAffineTailGrammar A →
      TranslatedAffineTailGrammar (.scale c A)
  | min {A B : GExpr} : TranslatedAffineTailGrammar A → TranslatedAffineTailGrammar B →
      TranslatedAffineTailGrammar (.min A B)
  | max {A B : GExpr} : TranslatedAffineTailGrammar A → TranslatedAffineTailGrammar B →
      TranslatedAffineTailGrammar (.max A B)
  | choose (g : Guard) (A B : GExpr) (guard : TranslatedEventuallyGuard g) :
      TranslatedAffineTailGrammar (if guard.value then A else B) →
      TranslatedAffineTailGrammar (.choose g A B)

theorem TranslatedAffineTailGrammar.nonempty_data {E : GExpr}
    (h : TranslatedAffineTailGrammar E) : Nonempty (TranslatedEventuallyAffineTail E) := by
  induction h with
  | affine a b c => exact ⟨translatedEventuallyAffineTail_affine a b c⟩
  | add _ _ ihA ihB =>
    exact ⟨translatedEventuallyAffineTail_add (Classical.choice ihA) (Classical.choice ihB)⟩
  | scale c _ ih => exact ⟨translatedEventuallyAffineTail_scale c (Classical.choice ih)⟩
  | min _ _ ihA ihB =>
    exact ⟨translatedEventuallyAffineTail_extreme (Classical.choice ihA) (Classical.choice ihB) false⟩
  | max _ _ ihA ihB =>
    exact ⟨translatedEventuallyAffineTail_extreme (Classical.choice ihA) (Classical.choice ihB) true⟩
  | choose g A B guard _ ih =>
    exact ⟨translatedEventuallyAffineTail_choose g A B guard (Classical.choice ih)⟩

noncomputable def TranslatedAffineTailGrammar.data {E : GExpr}
    (h : TranslatedAffineTailGrammar E) : TranslatedEventuallyAffineTail E :=
  Classical.choice h.nonempty_data

theorem TranslatedAffineTailGrammar.tail_ok {E : GExpr}
    (h : TranslatedAffineTailGrammar E) (N : ℕ) (X : ℚ)
    (hStart : h.data.start ≤ (N:ℚ)) :
    (translatedPeriodPad N E).tailEmit X ≠ none :=
  h.data.padded_tail_ok N X hStart

noncomputable def translatedBoundedScaled_wfCore (E : GExpr) (X : ℚ) (hX : 0 < X)
    (hTie : E.ZeroTies X [])
    (hBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → x ≤ (X:ℝ) → |E.cont x| ≤ C)
    (hScale : ∀ n p : ℕ, 0 < n → 0 < p → E.disc n p = (n:ℝ)*E.cont ((p:ℝ)/n)) :
    E.WFCore X := by
  have hCore : GExprCore E X := by
    refine ⟨hTie,?_,hBound⟩
    intro t ht
    obtain ⟨N,hN⟩ := translatedGExpr_compact E [] t (X:ℝ) ht
    exact ⟨N,fun K hK x htx hxX =>
      translatedGExpr_floorBound_mono E hK [] x (hN x htx hxX)⟩
  exact hCore.toWFCore hX hScale

#print axioms translatedEventuallyGuard_integer
#print axioms TranslatedAffineTailGrammar.tail_ok
#print axioms translatedBoundedScaled_wfCore

end CatalanCore.Uniform.Content.Generic.UR
