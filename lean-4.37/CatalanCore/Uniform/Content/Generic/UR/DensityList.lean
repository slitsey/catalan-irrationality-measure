module

public import CatalanCore.Uniform.Content.Generic.UR.DensityKey
public import CatalanCore.Uniform.Content.Generic.UR.DensityBridgeCount

@[expose] public section

/-!
# Density, the read-off lists by key (C01 step 8, item A)

The rung list of a class is a function of its datum shape (`readRungs_shape`), and the shape is a function of
the key `(q, s)` of the label (`datum_shape_eq_of_ty`).  So `LstOf F q s h` (the rung list read at any witness
label of the key; `[]` if there is none) is the list of every label of the key, at every `n`, `p`.  The
valuation `v` only types the table, so a fixed one (`v0`) is used: `classRungs_eq`.

* `readN_decomp`: `readN = ∞-count + ram-count + Σ_s #(labels of type s) · rcnt (LstOf (qvec x) s h)`,
  at `x = p/n`, for every family (one-sided and reflected).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset Classical

namespace CatalanCore.Uniform.Content.Generic.UR

/-- A fixed valuation, only to type the table (its rows read no valuation). -/
noncomputable def v0 : AddValuation ℚ_[2] (WithTop ℤ) := Padic.addValuation

/-- The rung list of a class of kind `k` with datum `d` (the table read at any valuation). -/
noncomputable def rungsRead (k : ClassKind) (F : NodeFamily) (d : NodeDatum) (h : ℕ) : List ℤ :=
  readRungs (URTable v0) k F 0 0 d h

lemma classRungs_eq {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ)) (F : NodeFamily) (n p h : ℕ)
    (r : ℤ) : classRungs (URTable v) F n p h r = rungsRead (classKind F r) F (F.rdatum n p r) h := rfl

lemma rungsRead_shape (k : ClassKind) (F : NodeFamily) {d d' : NodeDatum} (hs : d'.shape = d.shape)
    (h : ℕ) : rungsRead k F d' h = rungsRead k F d h :=
  readRungs_shape (URTable v0) k F 0 0 h hs

lemma rowFam_reflection (F : NodeFamily) : F.rowFam.reflection = F.reflection := by
  unfold NodeFamily.rowFam
  split_ifs with h
  · simp [h]
  · rfl

/-- The kind of the non-ramified classes. -/
def kindOf (F : NodeFamily) : ClassKind := if F.reflection = true then .refl else .plain

/-- A key is realised by a label. -/
def Witness (F : NodeFamily) (q : QVec F.rowFam) (s : TyBits F.rowFam) : Prop :=
  ∃ x β : ℚ, 0 < x ∧ Gen F.reflection x β ∧ qvec F.rowFam x = q ∧ tyOf F.rowFam x β = s

/-- **The read-off list of the key `(q, s)`** (at test size `h`): that of any label of the key. -/
noncomputable def LstOf (F : NodeFamily) (q : QVec F.rowFam) (s : TyBits F.rowFam) (h : ℕ) : List ℤ :=
  if hw : Witness F q s then
    rungsRead (kindOf F) F (F.rowFam.datum 0 hw.choose hw.choose_spec.choose) h
  else []

/-- **The list of a label is the list of its key.** -/
theorem rungsRead_eq_LstOf {F : NodeFamily} {x β : ℚ} (n : ℕ) (hx : 0 < x) (hg : Gen F.reflection x β)
    (h : ℕ) :
    rungsRead (kindOf F) F (F.rowFam.datum n x β) h =
      LstOf F (qvec F.rowFam x) (tyOf F.rowFam x β) h := by
  have hw : Witness F (qvec F.rowFam x) (tyOf F.rowFam x β) := ⟨x, β, hx, hg, rfl, rfl⟩
  unfold LstOf
  rw [dif_pos hw]
  obtain ⟨hx', hg', hq', hty'⟩ := hw.choose_spec.choose_spec
  refine rungsRead_shape _ F ?_ h
  refine datum_shape_eq_of_ty F.rowFam hx hx' (by rwa [rowFam_reflection]) (by rwa [rowFam_reflection]) ?_
    hty'.symm
  intro T hT
  have := congrFun hq' ⟨T, hT⟩
  simp only [qvec] at this
  exact this.symm

/-! ### The labels of a row family -/

/-- The labels `j` of a row family, as natural numbers. -/
noncomputable def validSet (G : NodeFamily) (p : ℕ) : Finset ℕ := (range p).filter (ValidLab G p)

lemma typeSet_eq (G : NodeFamily) (n p : ℕ) (s : TyBits G) :
    typeSet G n p s = (validSet G p).filter (fun j : ℕ => tyOf G ((p : ℚ) / n) ((j : ℚ) / n) = s) := by
  unfold typeSet validSet
  rw [Finset.filter_filter]

lemma sum_rcnt_types_nat {ι : Type} [Fintype ι] [DecidableEq ι] (R : Finset ℕ) (τ : ℕ → ι)
    (Lst : ι → List ℤ) (w : ℤ) :
    ∑ r ∈ R, rcnt (Lst (τ r)) w = ∑ s, (R.filter fun r => τ r = s).card * rcnt (Lst s) w := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := τ) (t := Finset.univ) (fun r _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [(Finset.mem_filter.mp hr).2]

/-- **One-sided labels**: the classes `-ρ`, `0 ≤ ρ < p`, are the labels `j/n`, `0 ≤ j < p`. -/
theorem sum_plain_labels {M : Type*} [AddCommMonoid M] {F : NodeFamily} (hF : F.reflection = false)
    {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (f : NodeDatum → M) :
    ∑ r ∈ classLabels F p, f (F.rdatum n p r) =
      ∑ j ∈ range p, f (F.datum n ((p : ℚ) / n) ((j : ℚ) / n)) := by
  have hlab : classLabels F p = (labels p).image (fun ρ => -ρ) := by
    unfold classLabels; rw [if_neg (by simp [hF])]
  rw [hlab, Finset.sum_image (fun a _ b _ h => neg_inj.mp h)]
  have hx : (0 : ℚ) < (p : ℚ) / n := by
    have h1 : (0 : ℚ) < p := by exact_mod_cast hp
    have h2 : (0 : ℚ) < n := by exact_mod_cast hn
    positivity
  unfold labels
  refine Finset.sum_bij (fun ρ _ => if ρ = 0 then 0 else ((p : ℤ) - ρ).toNat) ?_ ?_ ?_ ?_
  · intro ρ hρ
    rw [Finset.mem_Ico] at hρ
    rw [Finset.mem_range]
    split_ifs with h0 <;> omega
  · intro a ha b hb hab
    rw [Finset.mem_Ico] at ha hb
    split_ifs at hab <;> omega
  · intro j hj
    rw [Finset.mem_range] at hj
    by_cases h0 : j = 0
    · exact ⟨0, by rw [Finset.mem_Ico]; omega, by simp [h0]⟩
    · refine ⟨(p : ℤ) - j, ?_, ?_⟩
      · rw [Finset.mem_Ico]; omega
      · rw [if_neg (by omega)]
        omega
  · intro ρ hρ
    rw [Finset.mem_Ico] at hρ
    rw [rdatum_plain hF]
    by_cases h0 : ρ = 0
    · subst h0; simp
    · simp only [if_neg h0]
      have h4 : ((((p : ℤ) - ρ).toNat : ℕ) : ℤ) = (p : ℤ) - ρ := Int.toNat_of_nonneg (by omega)
      have h3 : ((((p : ℤ) - ρ).toNat : ℕ) : ℚ) = (p : ℚ) - (ρ : ℚ) := by
        have : ((((p : ℤ) - ρ).toNat : ℕ) : ℚ) = (((((p : ℤ) - ρ).toNat : ℕ) : ℤ) : ℚ) := by norm_cast
        rw [this, h4]; push_cast; ring
      have hshift := F.datum_shift n hx (((-ρ : ℤ) : ℚ) / n) 1
      rw [← hshift]
      congr 2
      rw [h3]
      push_cast
      field_simp
      ring

/-- **Reflected labels**: the classes `0 ≤ r ≤ (p-1)/2`: the ramified class `0` and the labels `r`,
`1 ≤ r`, `2 r < p`. -/
theorem sum_refl_labels {M : Type*} [AddCommMonoid M] {F : NodeFamily} (hF : F.reflection = true)
    {p : ℕ} (hp : 0 < p) (G : ℤ → M) :
    ∑ r ∈ classLabels F p, G r = G 0 + ∑ j ∈ validSet F.rowFam p, G (j : ℤ) := by
  have hlab : classLabels F p = Finset.Icc (0 : ℤ) (((p : ℤ) - 1) / 2) := by
    unfold classLabels; rw [if_pos hF]
  rw [hlab]
  have hs : Finset.Icc (0 : ℤ) (((p : ℤ) - 1) / 2) = insert 0 (Finset.Icc (1 : ℤ) (((p : ℤ) - 1) / 2)) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hs, Finset.sum_insert (by simp)]
  congr 1
  refine Finset.sum_bij (fun r _ => r.toNat) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_Icc] at hr
    unfold validSet
    rw [Finset.mem_filter, Finset.mem_range]
    have hr0 : 0 ≤ r := by omega
    lift r to ℕ using hr0
    simp only [Int.toNat_natCast]
    refine ⟨by omega, fun _ => ⟨by omega, by omega⟩⟩
  · intro a ha b hb hab
    rw [Finset.mem_Icc] at ha hb
    omega
  · intro j hj
    unfold validSet at hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    have hv := hj.2 (by rw [rowFam_reflection]; exact hF)
    exact ⟨j, by rw [Finset.mem_Icc]; omega, by simp⟩
  · intro r hr
    rw [Finset.mem_Icc] at hr
    congr 1
    omega

/-- **The pooled count by types.** -/
theorem readN_decomp {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} (kind : InfKind K)
    (F : NodeFamily) {n p : ℕ} (h : ℕ) (hn : 0 < n) (hp : 0 < p) (w : ℤ) :
    readN (URTable v) (URInfTable v) kind F n p h w =
      rcnt (readInfRungs (URInfTable v) kind F n p h) w +
        (if F.reflection = true then rcnt (classRungs (URTable v) F n p h 0) w else 0) +
        ∑ s : TyBits F.rowFam, (typeSet F.rowFam n p s).card *
          rcnt (LstOf F (qvec F.rowFam ((p : ℚ) / n)) s h) w := by
  have hx : (0 : ℚ) < (p : ℚ) / n := by
    have h1 : (0 : ℚ) < p := by exact_mod_cast hp
    have h2 : (0 : ℚ) < n := by exact_mod_cast hn
    positivity
  have hty : ∀ s : TyBits F.rowFam, (typeSet F.rowFam n p s).card =
      ((validSet F.rowFam p).filter fun j : ℕ => tyOf F.rowFam ((p : ℚ) / n) ((j : ℚ) / n) = s).card :=
    fun s => by rw [typeSet_eq]
  simp only [hty]
  rw [add_assoc]
  unfold readN
  congr 1
  rw [← sum_rcnt_types_nat (validSet F.rowFam p) (fun j => tyOf F.rowFam ((p : ℚ) / n) ((j : ℚ) / n))
    (fun s => LstOf F (qvec F.rowFam ((p : ℚ) / n)) s h) w]
  by_cases hF : F.reflection = true
  · rw [sum_refl_labels hF hp, if_pos hF]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold validSet at hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    have hv := hj.2 (by rw [rowFam_reflection]; exact hF)
    have hj0 : (j : ℤ) ≠ 0 := by omega
    rw [classRungs_eq, ← rungsRead_eq_LstOf n hx]
    · have hk : classKind F (j : ℤ) = kindOf F := by simp [classKind, kindOf, hF]; omega
      rw [hk]
      have hd : F.rdatum n p (j : ℤ) = F.rowFam.datum n ((p : ℚ) / n) ((j : ℚ) / n) := by
        unfold NodeFamily.rdatum NodeFamily.rowFam; simp [hF]
      rw [hd]
    · refine ⟨?_, fun _ => ⟨?_, ?_⟩⟩
      · intro hc; simp [hF] at hc
      · have : (0 : ℚ) < j := by exact_mod_cast hv.1
        have h2 : (0 : ℚ) < n := by exact_mod_cast hn
        positivity
      · have h3 : (2 * j : ℚ) < p := by exact_mod_cast hv.2
        have h2 : (0 : ℚ) < n := by exact_mod_cast hn
        rw [← mul_div_assoc, div_lt_div_iff_of_pos_right h2]
        exact h3
  · have hF' : F.reflection = false := by simpa using hF
    rw [if_neg hF, zero_add]
    have hfun : ∀ r : ℤ, rcnt (classRungs (URTable v) F n p h r) w =
        (fun d => rcnt (rungsRead (kindOf F) F d h) w) (F.rdatum n p r) := fun r => by
      rw [classRungs_eq]
      have hk : classKind F r = kindOf F := by simp [classKind, kindOf, hF']
      rw [hk]
    rw [Finset.sum_congr rfl (fun r _ => hfun r)]
    refine (sum_plain_labels hF' hn hp (fun d => rcnt (rungsRead (kindOf F) F d h) w)).trans ?_
    have hvs : validSet F.rowFam p = range p := by
      unfold validSet
      refine Finset.filter_true_of_mem fun j _ => ?_
      intro hc; rw [rowFam_reflection] at hc; simp [hF'] at hc
    rw [hvs]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hrf : F.rowFam = F := by unfold NodeFamily.rowFam; simp [hF']
    rw [← rungsRead_eq_LstOf n hx]
    · rw [hrf]
    · refine ⟨fun _ => ⟨by positivity, ?_⟩, fun hc => by simp [hF'] at hc⟩
      have h2 : (0 : ℚ) < n := by exact_mod_cast hn
      rw [div_lt_div_iff_of_pos_right h2]
      exact_mod_cast hj

end CatalanCore.Uniform.Content.Generic.UR
