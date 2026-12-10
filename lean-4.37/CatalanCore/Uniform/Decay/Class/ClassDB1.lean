module

public import CatalanCore.Uniform.Decay.Class.ClassDCarrier
public import CatalanCore.Decay.WeakDecay
public import CatalanCore.Uniform.Decay.Machine.Lowner.WeightedMapPi

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class

open Filter Finset MeasureTheory
open CatalanCore.Decay.ComplexEnergy CatalanCore.Decay.SignedEnergy
open CatalanCore.Decay.TheoremA CatalanCore.Decay.WeakGas
open CatalanCore.Zeta5.Energy
open CatalanLambda.Decay (cexpr log_norm_cexpr sum_double_Ioi)
open CatalanCore.Uniform.Decay.Nodes (EscB neg_log_cexpr_scaledB)
open scoped BigOperators ENNReal Topology

private theorem lintegral_fin_prod {X : Type*} [MeasurableSpace X]
    {k : ℕ} (m : Fin k → Measure X) [∀ i, SigmaFinite (m i)]
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x : Fin k → X, ∏ i, f (x i) ∂(Measure.pi m) = ∏ i, ∫⁻ x, f x ∂(m i) := by
  exact CatalanCore.Carried.Pi.lintegral_fintype_prod_eq_prod m (fun _ => hf)
private theorem fin_pi_withDensity {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (f : X → ℝ≥0∞) (hf : Measurable f) (hfin : ∀ x, f x ≠ ∞) (k : ℕ) :
    Measure.pi (fun _ : Fin k => μ.withDensity f) =
      (Measure.pi fun _ : Fin k => μ).withDensity (fun x => ∏ i, f (x i)) := by
  haveI : SigmaFinite (μ.withDensity f) := SigmaFinite.withDensity_of_ne_top' hfin
  exact CatalanCore.Carried.Pi.pi_withDensity (fun _ : Fin k => μ) (fun _ => hf)
private theorem fin_measure_pi_mono {X : Type*} [MeasurableSpace X] {k : ℕ}
    {μ ν : Fin k → Measure X} [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (h : ∀ i, μ i ≤ ν i) : Measure.pi μ ≤ Measure.pi ν := by
  induction k with
  | zero =>
    have he : μ = ν := funext (fun i => Fin.elim0 i)
    rw [he]
  | succ k ih =>
    rw [← (measurePreserving_piFinSuccAbove μ 0).symm.map_eq,
      ← (measurePreserving_piFinSuccAbove ν 0).symm.map_eq]
    exact Measure.map_mono (Measure.prod_mono (h 0) (ih (fun i => h i.succ)))
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => X) 0).symm.measurable

private theorem measure_pi_smul {I X : Type*} [Fintype I] [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (c : ℝ≥0∞) (hc : c ≠ ∞) :
    Measure.pi (fun _ : I => c • μ) = c ^ Fintype.card I • Measure.pi (fun _ : I => μ) := by
  letI : SigmaFinite (c • μ) := by
    rw [← withDensity_const]
    exact SigmaFinite.withDensity_of_ne_top' (fun _ => hc)
  apply Measure.pi_eq
  intro s hs
  simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi _ s]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

private theorem lintegral_weighted_push_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {k : ℕ} (μ : Measure X) [SigmaFinite μ] (ν : Measure Y) [SigmaFinite ν]
    (p : X → Y) (hp : Measurable p) (g : X → ℝ≥0∞) (hg : Measurable g) (hgfin : ∀ x, g x ≠ ∞)
    (h : (μ.withDensity g).map p ≤ ν) (F : (Fin k → Y) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x : Fin k → X, (∏ i, g (x i)) * F (p ∘ x) ∂(Measure.pi fun _ => μ)) ≤
      ∫⁻ y, F y ∂(Measure.pi fun _ => ν) := by
  let μg := μ.withDensity g
  haveI : SigmaFinite μg := SigmaFinite.withDensity_of_ne_top' hgfin
  haveI : SigmaFinite (μg.map p) := Measure.sigmaFinite_of_le ν h
  have he := CatalanCore.Uniform.Decay.Machine.Lowner.weighted_map_pi_lintegral
    (I := Fin k) μ (μg.map p) p hp.aemeasurable g hg hgfin rfl F hF
  calc
    _ = ∫⁻ y, F y ∂Measure.pi (fun _ : Fin k => μg.map p) := by
      simpa only [Function.comp_def] using he
    _ ≤ _ := lintegral_mono' (fin_measure_pi_mono (fun _ => h)) le_rfl
/-- Expanding the product of the continuum measure plus its discrete
components gives one term for each assignment of coordinate labels. -/
private theorem pi_sum_components {I K X : Type*} [Fintype I] [Fintype K] [MeasurableSpace X]
    (m : K → Measure X) [∀ k, SigmaFinite (m k)] :
    Measure.pi (fun _ : I => Measure.sum m) =
      Measure.sum (fun σ : I → K => Measure.pi (fun i => m (σ i))) := by
  classical
  apply Measure.pi_eq
  intro s hs
  have hm : MeasurableSet (Set.univ.pi s) :=
    MeasurableSet.pi Set.countable_univ (fun i _ => hs i)
  have he (i : I) : Measure.sum m (s i) = ∑ k, m k (s i) := by
    rw [Measure.sum_apply _ (hs i), tsum_fintype]
  rw [Measure.sum_apply _ hm]
  simp_rw [Measure.pi_pi, he, tsum_fintype]
  exact (Fintype.prod_sum (fun i k => m k (s i))).symm

private def fillFixed {I X : Type*} [DecidableEq I] (S : Finset I) (v : S → X)
    (u : {j : I // j ∉ S} → X) (i : I) : X :=
  if hi : i ∈ S then v ⟨i, hi⟩ else u ⟨i, hi⟩

private theorem measurable_fillFixed {I X : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace X] (S : Finset I) (v : S → X) : Measurable (fillFixed S v) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i ∈ S
  · simpa only [fillFixed, dif_pos hi] using
      (measurable_const : Measurable (fun _ : {j : I // j ∉ S} → X => v ⟨i, hi⟩))
  · simpa only [fillFixed, dif_neg hi] using
      (measurable_pi_apply (⟨i, hi⟩ : {j : I // j ∉ S}))

/-- A product with deterministic slots is the pushforward of the free
product. This keeps the counting and integration measures exact. -/
private theorem pi_with_fixed {I X : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace X] (m : Measure X) [SigmaFinite m] (S : Finset I) (v : S → X) :
    Measure.pi (fun i : I => if hi : i ∈ S then Measure.dirac (v ⟨i, hi⟩) else m) =
      Measure.map (fillFixed S v) (Measure.pi fun _ : {j : I // j ∉ S} => m) := by
  classical
  let μ (i : I) : Measure X := if hi : i ∈ S then Measure.dirac (v ⟨i, hi⟩) else m
  letI : ∀ i, SigmaFinite (μ i) := fun i => by
    unfold μ
    split <;> infer_instance
  change Measure.pi μ = _
  apply Measure.pi_eq
  intro s hs
  have hrect : MeasurableSet (Set.univ.pi s) :=
    MeasurableSet.pi Set.countable_univ (fun i _ => hs i)
  rw [Measure.map_apply (measurable_fillFixed S v) hrect]
  by_cases h : ∀ i : S, v i ∈ s i
  · have he : fillFixed S v ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i : {j : I // j ∉ S} => s i) := by
      ext u
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro hu i
        simpa only [fillFixed, dif_neg i.2] using hu i
      · intro hu i
        by_cases hi : i ∈ S
        · simpa only [fillFixed, dif_pos hi] using h ⟨i, hi⟩
        · simpa only [fillFixed, dif_neg hi] using hu ⟨i, hi⟩
    rw [he, Measure.pi_pi, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ S)]
    have hin : (∏ i ∈ Finset.univ.filter (fun i => i ∈ S), μ i (s i)) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      simp only [μ, dif_pos hi']
      exact Measure.dirac_apply_of_mem (h ⟨i, hi'⟩)
    rw [hin, one_mul]
    let S' := Finset.univ.filter (fun i => i ∉ S)
    have hout : (∏ i ∈ S', μ i (s i)) = ∏ i ∈ S', m (s i) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [μ, dif_neg (Finset.mem_filter.mp hi).2]
    rw [hout]
    have he' : (∏ i ∈ S', m (s i)) = ∏ i : {j : I // j ∉ S}, m (s i) := by
      rw [← Finset.prod_coe_sort S' (fun i => m (s i))]
      let e : S' ≃ {j : I // j ∉ S} :=
        Equiv.subtypeEquivRight (fun i => by simp [S'])
      exact Equiv.prod_comp e (fun i => m (s i))
    exact he'.symm
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    have he : fillFixed S v ⁻¹' Set.univ.pi s = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro u hu
      exact hi (by simpa only [fillFixed, dif_pos i.2] using (Set.mem_univ_pi.mp hu) i)
    rw [he, measure_empty, Finset.prod_eq_zero (Finset.mem_univ (i : I))]
    simp only [μ, dif_pos i.2]
    rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem hi]

/-- In the one-plane unit-charge gas, the logarithm counts each ordered
pair once. The omitted diagonal may be restored in the sum. -/
private theorem log_unit_interaction {I : Type*} [Fintype I] [DecidableEq I]
    (z : I → ℂ) (hz : Function.Injective z) :
    Real.log (interaction (fun (_ : Unit) (_ : I) => (1 : ℝ)) (fun _ => z)) =
      ∑ i, ∑ j, Real.log ‖z i - z j‖ := by
  unfold interaction
  simp only [Finset.univ_unique, Finset.prod_singleton, mul_one, Real.rpow_one]
  have h (i j : I) (hij : j ∈ Finset.univ.erase i) : ‖z i - z j‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun e => (Finset.mem_erase.mp hij).1 (hz e).symm)
  rw [Real.log_prod (fun i _ => Finset.prod_ne_zero_iff.mpr (h i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.log_prod (h i), ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp

theorem unit_interaction_all_pairs {I : Type*} [Fintype I] [DecidableEq I] (z : I → ℂ) :
    interaction (fun (_ : Unit) (_ : I) => (1 : ℝ)) (fun _ => z) =
      ∏ i, ∏ j, if j = i then 1 else ‖z i - z j‖ := by
  unfold interaction
  simp only [Finset.univ_unique, Finset.prod_singleton, mul_one, Real.rpow_one]
  apply Finset.prod_congr rfl
  intro i _
  let f (j : I) := if j = i then (1 : ℝ) else ‖z i - z j‖
  change (∏ j ∈ Finset.univ.erase i, ‖z i - z j‖) = ∏ j, f j
  rw [← Finset.prod_erase_mul Finset.univ f (Finset.mem_univ i)]
  simp only [f, eq_self, ite_true, mul_one]
  exact Finset.prod_congr rfl fun j hj => by simp only [if_neg (Finset.mem_erase.mp hj).1]

theorem unit_interaction_equiv {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) (z : J → ℂ) :
    interaction (fun (_ : Unit) (_ : I) => (1 : ℝ)) (fun _ => z ∘ e) =
      interaction (fun (_ : Unit) (_ : J) => (1 : ℝ)) (fun _ => z) := by
  rw [unit_interaction_all_pairs, unit_interaction_all_pairs]
  simp only [Function.comp_apply, ← e.injective.eq_iff]
  have h (i : I) :
      (∏ j : I, if e j = e i then (1 : ℝ) else ‖z (e i) - z (e j)‖) =
        ∏ j : J, if j = e i then 1 else ‖z (e i) - z j‖ :=
    Equiv.prod_comp e (fun j => if j = e i then 1 else ‖z (e i) - z j‖)
  simp_rw [h]
  exact Equiv.prod_comp e (fun i => ∏ j : J, if j = i then (1 : ℝ) else ‖z i - z j‖)

private def unitPartEquiv {X : Type} (k : ℕ) (S : Finset X) :
    Part (fun _ : Unit => X) (fun _ => k) (fun _ => S) ≃ Fin k ⊕ S where
  toFun := Sigma.snd
  invFun := fun b => ⟨(), b⟩
  left_inv := fun ⟨⟨⟩, b⟩ => rfl
  right_inv := fun _ => rfl

theorem unit_partInteraction {X : Type} [DecidableEq X] {k : ℕ} (S : Finset X)
    (point : X → ℂ) (u : Unit → (Fin k → X)) :
    interaction (fun (_ : Unit) (_ : Part (fun _ : Unit => X) (fun _ => k) (fun _ => S)) => (1 : ℝ))
        (fun _ q => point (ptOf u q)) =
      interaction (fun (_ : Unit) (_ : Fin k ⊕ S) => (1 : ℝ))
        (fun _ => point ∘ Sum.elim (u ()) Subtype.val) := by
  have h := unit_interaction_equiv (unitPartEquiv k S) (point ∘ Sum.elim (u ()) Subtype.val)
  convert h using 2
  ext p q
  rcases q with ⟨⟨⟩, q | q⟩ <;> rfl

set_option maxHeartbeats 1200000 in
private theorem unit_partition_summand_le {X : Type} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (point : X → ℂ) (v w : X → ℝ)
    (hv : ∀ a, 0 ≤ v a) (hw : ∀ a, 0 ≤ w a)
    (N : ℕ) (Λ S : Finset X) (hS : S ⊆ Λ) (hc : S.card ≤ N) :
    letI := Classical.decEq X
    (∏ a ∈ S, w a) * (∫ u : Fin (N - S.card) → X, (∏ i, v (u i)) *
      interaction (fun (_ : Unit) (_ : Fin (N - S.card) ⊕ S) => (1 : ℝ))
        (fun _ => point ∘ Sum.elim u Subtype.val) ∂(Measure.pi fun _ => μ)) ≤
      partitionZ (κ := Unit) (P := Unit) (X := fun _ => X) (fun _ => μ)
        (fun _ _ => point) (fun _ _ => 1) (fun _ => v) (fun _ => w) (fun _ => N) (fun _ => Λ) := by
  classical
  let f (A : Unit → Finset X) := (∏ k, ∏ a ∈ A k, w a) *
    (∫ u : (∀ k : Unit, Fin (N - (A k).card) → X),
      (∏ k, ∏ i, v (u k i)) *
       interaction (fun (_ : Unit) (_ : Part (fun _ : Unit => X) (fun k => N - (A k).card) A) => (1 : ℝ))
        (fun _ q => point (ptOf u q)) ∂(Measure.pi fun _ => Measure.pi fun _ => μ))
  let A : Unit → Finset X := fun _ => S
  have hm : A ∈ Fintype.piFinset (fun _ : Unit => Λ.powerset.filter (fun s => s.card ≤ N)) :=
    Fintype.mem_piFinset.mpr fun _ =>
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, hc⟩
  have hnonneg (B : Unit → Finset X) : 0 ≤ f B := by
    unfold f
    exact mul_nonneg
      (Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun a _ => hw a)
      (integral_nonneg fun u => mul_nonneg
        (Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun i _ => hv (u k i))
        (interaction_nonneg _ _))
  have hterm : f A ≤ ∑ B ∈ Fintype.piFinset (fun _ : Unit =>
      Λ.powerset.filter (fun s => s.card ≤ N)), f B :=
    Finset.single_le_sum (fun B _ => hnonneg B) hm
  change _ ≤ ∑ B ∈ Fintype.piFinset (fun _ : Unit =>
    Λ.powerset.filter (fun s => s.card ≤ N)), f B
  apply le_trans _ hterm
  apply le_of_eq
  unfold f
  simp only [A, Finset.univ_unique, Finset.prod_singleton]
  congr 1
  rw [← (measurePreserving_funUnique (Measure.pi fun _ : Fin (N - S.card) => μ) Unit).integral_comp']
  apply integral_congr_ae (ae_of_all _ fun u => ?_)
  rw [unit_partInteraction S point u] <;> rfl

noncomputable def unitGasTerm {X : Type} {k : ℕ} (point : X → ℂ)
    (v w : X → ℝ) (S : Finset X) (u : Fin k → X) : ℝ := by
  classical
  exact (∏ a ∈ S, w a) * (∏ i, v (u i)) *
    interaction (fun (_ : Unit) (_ : Fin k ⊕ S) => (1 : ℝ))
      (fun _ => point ∘ Sum.elim u Subtype.val)

theorem unitGasTerm_nonneg {X : Type} {k : ℕ} (point : X → ℂ)
    (v w : X → ℝ) (hv : ∀ a, 0 ≤ v a) (hw : ∀ a, 0 ≤ w a) (S : Finset X) (u : Fin k → X) :
    0 ≤ unitGasTerm point v w S u := by
  classical
  unfold unitGasTerm
  exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => hw _)
    (Finset.prod_nonneg fun _ _ => hv _)) (interaction_nonneg _ _)

theorem measurable_unitGasTerm {X : Type} [MeasurableSpace X] {k : ℕ}
    (point : X → ℂ) (v w : X → ℝ) (hp : Measurable point) (hv : Measurable v) (S : Finset X) :
    Measurable (unitGasTerm (k := k) point v w S) := by
  classical
  have hz (q : Fin k ⊕ S) : Measurable (fun u : Fin k → X => point (Sum.elim u Subtype.val q)) := by
    rcases q with q | q
    · exact hp.comp (measurable_pi_apply q)
    · exact (measurable_const : Measurable (fun _ : Fin k → X => point (q : X)))
  unfold unitGasTerm
  apply Measurable.mul (measurable_const.mul (Finset.measurable_prod _ fun i _ => hv.comp (measurable_pi_apply i)))
  simp_rw [unit_interaction_all_pairs]
  refine Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun j _ => ?_
  by_cases h : j = i
  · simpa only [if_pos h] using (measurable_const : Measurable (fun _ : Fin k → X => (1 : ℝ)))
  · simp only [if_neg h]
    exact ((hz i).sub (hz j)).norm

private theorem unit_interaction_eq_zero {I : Type*} [Fintype I] [DecidableEq I] (z : I → ℂ)
    {i j : I} (h : j ≠ i) (hz : z i = z j) :
    interaction (fun (_ : Unit) (_ : I) => (1 : ℝ)) (fun _ => z) = 0 := by
  rw [unit_interaction_all_pairs]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simp [h, hz]

private theorem unitGasTerm_fixed_eq {X : Type} {k : ℕ} (point : X → ℂ)
    (v w : X → ℝ) (S : Finset X) (F : Finset (Fin k)) (b : F → X)
    (hb : ∀ i, v (b i) = w (b i)) (ha : Function.Injective (Sum.elim b (Subtype.val : S → X))) :
    letI := Classical.decEq X
    let a := Sum.elim b (Subtype.val : S → X)
    let L := Finset.univ.image a
    ∃ e : {i : Fin k // i ∉ F} ≃ Fin (k + S.card - L.card),
      ∀ u, unitGasTerm point v w S (fillFixed F b u) =
        unitGasTerm point v w L (u ∘ e.symm) := by
  classical
  dsimp only
  let J := {i : Fin k // i ∉ F}
  let a := Sum.elim b (Subtype.val : S → X)
  let L := Finset.univ.image a
  change ∃ e : J ≃ Fin (k + S.card - L.card), _
  let eL : (F ⊕ S) ≃ L := Equiv.ofBijective (fun i => ⟨a i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ hi => ha (congrArg Subtype.val hi), fun x => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.2
      exact ⟨i, Subtype.ext hi⟩⟩
  have hL : L.card = F.card + S.card := by
    dsimp [L]
    rw [Finset.card_image_of_injective Finset.univ ha, Finset.card_univ, Fintype.card_sum]
    simp
  have ecard : Fintype.card J = k + S.card - L.card := by
    rw [hL]
    have hj := Fintype.card_subtype_compl (fun i : Fin k => i ∈ F)
    simpa [J, Nat.add_sub_add_right] using hj
  let e := Fintype.equivFinOfCardEq ecard
  refine ⟨e, fun u => ?_⟩
  let eI : J ⊕ F ≃ Fin k := (Equiv.sumComm J F).trans (Equiv.sumCompl (fun i => i ∈ F))
  let eA : (Fin (k + S.card - L.card) ⊕ L) ≃ Fin k ⊕ S :=
    (e.symm.sumCongr eL.symm).trans
      ((Equiv.sumAssoc J F S).symm.trans (eI.sumCongr (Equiv.refl S)))
  have hZ : (point ∘ Sum.elim (fillFixed F b u) Subtype.val) ∘ eA =
      point ∘ Sum.elim (u ∘ e.symm) Subtype.val := by
    funext t
    rcases t with j | x
    · change point (fillFixed F b u (e.symm j)) = point (u (e.symm j))
      simp only [fillFixed, dif_neg (e.symm j).2]
      rfl
    · obtain ⟨i, rfl⟩ := eL.surjective x
      rw [Function.comp_apply, show eA (Sum.inr (eL i)) =
        (eI.sumCongr (Equiv.refl S)) ((Equiv.sumAssoc J F S).symm (Sum.inr i)) by
          simp [eA]]
      rcases i with i | i
      · change point (fillFixed F b u i) = point (b i)
        simp only [fillFixed, dif_pos i.2]
      · rfl
  have hn := unit_interaction_equiv eA (point ∘ Sum.elim (fillFixed F b u) Subtype.val)
  rw [hZ] at hn
  have hfree : (∏ j : J, v (u j)) = ∏ j : Fin (k + S.card - L.card), v ((u ∘ e.symm) j) :=
    (e.symm.prod_comp (fun j => v (u j))).symm
  have hweights : (∏ i : Fin k, v (fillFixed F b u i)) =
      (∏ j : J, v (u j)) * ∏ j : F, w (b j) := by
    rw [← eI.prod_comp, Fintype.prod_sum_type]
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      change v (fillFixed F b u i) = v (u i)
      rw [fillFixed, dif_neg i.2]
    · apply Finset.prod_congr rfl
      intro i _
      change v (fillFixed F b u i) = w (b i)
      rw [fillFixed, dif_pos i.2]
      exact hb i
  have hatoms : (∏ x ∈ L, w x) = (∏ i : F, w (b i)) * ∏ i : S, w i := by
    rw [← Finset.prod_coe_sort L, ← eL.prod_comp, Fintype.prod_sum_type]
    rfl
  unfold unitGasTerm
  rw [← hn, hweights, hatoms, ← Finset.prod_coe_sort S, ← hfree]
  ac_rfl

private theorem lintegral_gasTerm_le_partition {X : Type} [MeasurableSpace X] {k : ℕ}
    (μ : Measure X) [SigmaFinite μ] (point : X → ℂ) (v w : X → ℝ)
    (hv : ∀ a, 0 ≤ v a) (hw : ∀ a, 0 ≤ w a) (Λ L : Finset X) (hL : L ⊆ Λ)
    (hN : L.card ≤ k) (hI : Integrable (unitGasTerm (k := k - L.card) point v w L)
      (Measure.pi fun _ => μ)) :
    (∫⁻ u : Fin (k - L.card) → X, ENNReal.ofReal (unitGasTerm point v w L u) ∂(Measure.pi fun _ => μ)) ≤
      ENNReal.ofReal (partitionZ (κ := Unit) (P := Unit) (X := fun _ => X) (fun _ => μ)
        (fun _ _ => point) (fun _ _ => 1) (fun _ => v) (fun _ => w) (fun _ => k) (fun _ => Λ)) := by
  classical
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (unitGasTerm_nonneg point v w hv hw L))]
  apply ENNReal.ofReal_le_ofReal
  unfold unitGasTerm
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  exact unit_partition_summand_le μ point v w hv hw k Λ L hL hN

/-- Each discrete assignment either collides or becomes one summand of
the same gas, with its free coordinates permuted. -/
theorem lintegral_unitGasTerm_mixed_le {X : Type} [MeasurableSpace X] {k : ℕ}
    (μ : Measure X) [SigmaFinite μ] (c : ℝ≥0∞) (hc : 1 ≤ c) (hcf : c ≠ ∞)
    (point : X → ℂ) (v w : X → ℝ) (hp : Measurable point) (hmv : Measurable v)
    (hv : ∀ a, 0 ≤ v a) (hw : ∀ a, 0 ≤ w a)
    (Λ A S : Finset X) (hA : A ⊆ Λ) (hS : S ⊆ Λ)
    (hwv : ∀ a ∈ A, v a = w a)
    (hI : ∀ L : Finset X, L.card ≤ k + S.card →
      Integrable (unitGasTerm (k := k + S.card - L.card) point v w L) (Measure.pi fun _ => μ)) :
    (∫⁻ u : Fin k → X, ENNReal.ofReal (unitGasTerm point v w S u)
      ∂(Measure.pi fun _ => c • μ + ∑ a ∈ A, Measure.dirac a)) ≤
      ((A.card + 1 : ℕ) : ℝ≥0∞) ^ k * c ^ k * ENNReal.ofReal
        (partitionZ (κ := Unit) (P := Unit) (X := fun _ => X) (fun _ => μ)
          (fun _ _ => point) (fun _ _ => 1) (fun _ => v) (fun _ => w) (fun _ => k + S.card)
          (fun _ => Λ)) := by
  classical
  letI : SigmaFinite (c • μ) := by
    rw [← withDensity_const]
    exact SigmaFinite.withDensity_of_ne_top' (fun _ => hcf)
  let m : Option A → Measure X := fun a => a.elim (c • μ) (fun a => Measure.dirac (a : X))
  letI : ∀ a, SigmaFinite (m a) := fun a => by cases a <;> dsimp [m] <;> infer_instance
  let G := ENNReal.ofReal ∘ unitGasTerm (k := k) point v w S
  have hG : Measurable G := ENNReal.measurable_ofReal.comp (measurable_unitGasTerm point v w hp hmv S)
  let B := ENNReal.ofReal (partitionZ (κ := Unit) (P := Unit) (X := fun _ => X) (fun _ => μ)
      (fun _ _ => point) (fun _ _ => 1) (fun _ => v) (fun _ => w) (fun _ => k + S.card) (fun _ => Λ))
  have heq : Measure.sum m = c • μ + ∑ a ∈ A, Measure.dirac a := by
    rw [Measure.sum_fintype, Fintype.sum_option]
    change c • μ + (∑ a : A, Measure.dirac (a : X)) = _
    rw [Finset.sum_coe_sort]
  have hper (σ : Fin k → Option A) : (∫⁻ u, G u ∂(Measure.pi fun i => m (σ i))) ≤ c ^ k * B := by
    let F : Finset (Fin k) := Finset.univ.filter (fun i => (σ i).isSome)
    have hsome (i : F) : (σ i).isSome := (Finset.mem_filter.mp i.2).2
    let b (i : F) : X := ((σ i).get (hsome i) : A)
    have hb (i : F) : b i ∈ A := ((σ i).get (hsome i)).2
    have hE (i : Fin k) : m (σ i) = if hi : i ∈ F then Measure.dirac (b ⟨i, hi⟩) else c • μ := by
      split_ifs with hi
      · have h := Option.some_get (hsome ⟨i, hi⟩)
        conv_lhs => rw [← h]
        rfl
      · have hs : ¬(σ i).isSome := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        cases he : σ i <;> simp_all [m]
    simp_rw [hE]
    rw [pi_with_fixed (c • μ) F b, lintegral_map hG (measurable_fillFixed F b),
      measure_pi_smul μ c hcf, lintegral_smul_measure]
    let a := Sum.elim b (Subtype.val : S → X)
    by_cases ha : Function.Injective a
    · let L := Finset.univ.image a
      have hL : L ⊆ Λ := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        rcases i with i | i
        · exact hA (hb i)
        · exact hS i.2
      have hcard : L.card ≤ k + S.card := by
        rw [show L.card = F.card + S.card by
          simpa [L] using Finset.card_image_of_injective Finset.univ ha]
        exact Nat.add_le_add_right (by simpa using F.card_le_univ) _
      obtain ⟨e, he⟩ := unitGasTerm_fixed_eq point v w S F b (fun i => hwv _ (hb i)) ha
      let J := {i : Fin k // i ∉ F}
      let H := ENNReal.ofReal ∘ unitGasTerm (k := k + S.card - L.card) point v w L
      have hH : Measurable H := ENNReal.measurable_ofReal.comp (measurable_unitGasTerm point v w hp hmv L)
      have hmeasure := measurePreserving_piCongrLeft (fun _ : Fin (k + S.card - L.card) => μ) e
      have hmap : (∫⁻ u : J → X, G (fillFixed F b u) ∂(Measure.pi fun _ => μ)) =
          ∫⁻ u, H u ∂(Measure.pi fun _ => μ) := by
        rw [← hmeasure.lintegral_comp hH]
        apply lintegral_congr
        intro u
        have hu : (MeasurableEquiv.piCongrLeft (fun _ => X) e) u = u ∘ e.symm := by
          ext j
          obtain ⟨j, rfl⟩ := e.surjective j
          simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, Function.comp_apply]
          rw [e.symm_apply_apply]
        rw [hu]
        change ENNReal.ofReal (unitGasTerm point v w S (fillFixed F b u)) =
          ENNReal.ofReal (unitGasTerm point v w L (u ∘ e.symm))
        exact congrArg ENNReal.ofReal (he u)
      rw [hmap]
      have hk : Fintype.card J ≤ k := by
        exact (Fintype.card_le_of_injective (Subtype.val : J → Fin k) Subtype.val_injective).trans_eq
          (Fintype.card_fin k)
      exact mul_le_mul' (pow_le_pow_right₀ hc hk)
        (lintegral_gasTerm_le_partition μ point v w hv hw Λ L hL hcard (hI L hcard))
    · obtain ⟨i, j, he, hij⟩ := Function.not_injective_iff.mp ha
      have hzero (u : {i : Fin k // i ∉ F} → X) : G (fillFixed F b u) = 0 := by
        let f : F ⊕ S → Fin k ⊕ S := Sum.map Subtype.val id
        have hf : Function.Injective f := Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩
        let z := point ∘ Sum.elim (fillFixed F b u) (Subtype.val : S → X)
        have heq (q : F ⊕ S) : z (f q) = point (a q) := by
          rcases q with q | q
          · change point (fillFixed F b u q) = point (b q)
            simp only [fillFixed, dif_pos q.2]
          · rfl
        have hz := unit_interaction_eq_zero z (fun h => hij (hf h).symm)
          ((heq i).trans ((congrArg point he).trans (heq j).symm))
        change ENNReal.ofReal (unitGasTerm point v w S (fillFixed F b u)) = 0
        unfold unitGasTerm
        rw [hz, mul_zero, ENNReal.ofReal_zero]
      simp only [Function.comp_apply, hzero, lintegral_zero, smul_zero, zero_le]
  change (∫⁻ u, G u ∂(Measure.pi fun _ : Fin k => c • μ + ∑ a ∈ A, Measure.dirac a)) ≤ _ * _ * B
  rw [← heq, pi_sum_components, lintegral_sum_measure G, tsum_fintype]
  calc
    _ ≤ ∑ _ : Fin k → Option A, c ^ k * B := Finset.sum_le_sum (fun σ _ => hper σ)
    _ = _ := by simp [Fintype.card_fun, Fintype.card_option, nsmul_eq_mul, mul_assoc]

private theorem log_cexpr_with_grid {k : ℕ} (x : ℕ → ℂ) (hx : Function.Injective x)
    (s : Fin k → ℕ) (hs : Function.Injective s) (z : Fin k → ℂ) (hz : Function.Injective z)
    (hclear : ∀ i j, z i ≠ x (s j)) :
    Real.log ‖cexpr z (x ∘ s)‖ =
      (∑ i, ∑ j ∈ Finset.Ioi i, Real.log ‖z j - z i‖) +
        Real.log (absVand x (Finset.univ.image s)) -
        ∑ i, ∑ a ∈ Finset.univ.image s, Real.log ‖z i - x a‖ := by
  classical
  change Real.log ‖cexpr z (fun i => x (s i))‖ = _
  rw [log_norm_cexpr _ _ (fun i j h => sub_ne_zero.mpr (fun he => h.ne (hz he).symm))
    (fun i j h => sub_ne_zero.mpr (fun he => h.ne (hs (hx he))))
    (fun i j => sub_ne_zero.mpr (hclear i j))]
  simp only [Function.comp_apply, Finset.sum_add_distrib]
  have hy :
      (∑ i, ∑ j ∈ Finset.Ioi i, Real.log ‖x (s i) - x (s j)‖) =
        Real.log (absVand x (Finset.univ.image s)) := by
    have h := sum_double_Ioi (fun i j => Real.log ‖x (s i) - x (s j)‖)
      (fun _ _ => by rw [norm_sub_rev]) (fun _ => by simp)
    have h' := two_log_absVand hx (Finset.univ.image s)
    rw [← CatalanCore.Uniform.sum_fin_eq s hs _ rfl] at h'
    simp_rw [← CatalanCore.Uniform.sum_fin_eq s hs _ rfl] at h'
    linarith
  rw [hy]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact CatalanCore.Uniform.sum_fin_eq s hs _ rfl (fun a => Real.log ‖z i - x a‖)

private theorem log_interaction_with_probes {k : ℕ} (z : Fin k → ℂ) (x : ℕ → ℂ)
    (hx : Function.Injective x) (S : Finset ℕ)
    (h : Function.Injective (Sum.elim z (fun j : S => x j))) :
    Real.log (interaction (fun (_ : Unit) (_ : Fin k ⊕ S) => (1 : ℝ))
      (fun _ => Sum.elim z (fun j : S => x j))) =
    2 * (∑ i, ∑ j ∈ Finset.Ioi i, Real.log ‖z j - z i‖) +
      2 * Real.log (absVand x S) +
      2 * (∑ i, ∑ j ∈ S, Real.log ‖z i - x j‖) := by
  classical
  rw [log_unit_interaction _ h]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
  have hfree := sum_double_Ioi (fun i j => Real.log ‖z j - z i‖)
    (fun _ _ => by rw [norm_sub_rev]) (fun _ => by simp)
  have hfree' : (∑ i, ∑ j, Real.log ‖z i - z j‖) =
      2 * (∑ i, ∑ j ∈ Finset.Ioi i, Real.log ‖z j - z i‖) := by
    rw [← hfree, Finset.sum_comm]
  have hdisc : (∑ i : S, ∑ j : S, Real.log ‖x i - x j‖) = 2 * Real.log (absVand x S) := by
    rw [two_log_absVand hx]
    exact (Finset.sum_coe_sort S (fun i => ∑ j : S, Real.log ‖x i - x j‖)).trans
      (Finset.sum_congr rfl fun i _ => Finset.sum_coe_sort S (fun j => Real.log ‖x i - x j‖))
  have hm (i : Fin k) : (∑ j : S, Real.log ‖z i - x j‖) =
      ∑ j ∈ S, Real.log ‖z i - x j‖ :=
    Finset.sum_coe_sort S (fun j => Real.log ‖z i - x j‖)
  have hm' : (∑ i : S, ∑ j : Fin k, Real.log ‖x i - z j‖) =
      ∑ j : Fin k, ∑ i ∈ S, Real.log ‖z j - x i‖ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hm]
    exact Finset.sum_congr rfl fun i _ => by rw [norm_sub_rev]
  rw [hfree', hdisc, hm']
  simp_rw [hm]
  ring

private theorem log_pair_probe_factors (x : ℕ → ℂ) (hx : Function.Injective x)
    (R C S : Finset ℕ) (hR : S ⊆ R) (hC : S ⊆ C) :
    Real.log (absVand x (R \ S)) + Real.log (absVand x (C \ S)) +
      (∑ j ∈ S, (Real.log (nodeDerivAbs x R j) + Real.log (nodeDerivAbs x C j))) =
    Real.log (absVand x R) + Real.log (absVand x C) + 2 * Real.log (absVand x S) := by
  have h := congrArg Real.log (paired_probe_vandermonde x R C S hR hC)
  have hv (A : Finset ℕ) : absVand x A ≠ 0 := (absVand_pos hx A).ne'
  have hd (A : Finset ℕ) (j : ℕ) : nodeDerivAbs x A j ≠ 0 := (nodeDerivAbs_pos hx A j).ne'
  rw [Real.log_mul (mul_ne_zero (hv _) (hv _))
    (Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero (hd R j) (hd C j)),
    Real.log_mul (hv _) (hv _), Real.log_prod (fun j _ => mul_ne_zero (hd R j) (hd C j)),
    Real.log_mul (mul_ne_zero (hv _) (hv _)) (pow_ne_zero _ (hv _)),
    Real.log_mul (hv _) (hv _), Real.log_pow] at h
  simp_rw [Real.log_mul (hd R _) (hd C _)] at h
  norm_num at h
  exact h

/-- Completing the two reduced Cauchy determinants by the selected probes
produces the unit-charge interaction and the two original node fields. -/
private theorem log_cexpr_pair_with_probes {k : ℕ} (z : Fin k → ℂ)
    (x : ℕ → ℂ) (hx : Function.Injective x) (R C S : Finset ℕ)
    (hR : S ⊆ R) (hC : S ⊆ C) (s t : Fin k → ℕ)
    (hs : Function.Injective s) (ht : Function.Injective t)
    (hsR : Finset.univ.image s = R \ S) (htC : Finset.univ.image t = C \ S)
    (hZ : Function.Injective (Sum.elim z (fun q : S => x q)))
    (hclear : ∀ i : Fin k, ∀ a ∈ R ∪ C, z i ≠ x a) :
    Real.log ‖cexpr z (x ∘ s)‖ + Real.log ‖cexpr z (x ∘ t)‖ =
      Real.log (absVand x R) + Real.log (absVand x C) +
        Real.log (interaction (fun (_ : Unit) (_ : Fin k ⊕ S) => (1 : ℝ))
          (fun _ => Sum.elim z (fun q : S => x q))) -
        (∑ i, ((∑ a ∈ R, Real.log ‖z i - x a‖) + ∑ a ∈ C, Real.log ‖z i - x a‖)) -
        ∑ j ∈ S, (Real.log (nodeDerivAbs x R j) + Real.log (nodeDerivAbs x C j)) := by
  have hz : Function.Injective z := fun i j he =>
    Sum.inl.inj (hZ (show Sum.elim z (fun q : S => x q) (Sum.inl i) =
      Sum.elim z (fun q : S => x q) (Sum.inl j) from he))
  have hr (i j : Fin k) : z i ≠ x (s j) :=
    hclear i _ (Finset.mem_union_left _ (Finset.mem_sdiff.mp
      (hsR ▸ Finset.mem_image_of_mem s (Finset.mem_univ j))).1)
  have hc (i j : Fin k) : z i ≠ x (t j) :=
    hclear i _ (Finset.mem_union_right _ (Finset.mem_sdiff.mp
      (htC ▸ Finset.mem_image_of_mem t (Finset.mem_univ j))).1)
  have hsum (A : Finset ℕ) (hA : S ⊆ A) (i : Fin k) :
      (∑ a ∈ A \ S, Real.log ‖z i - x a‖) + (∑ a ∈ S, Real.log ‖z i - x a‖) =
        ∑ a ∈ A, Real.log ‖z i - x a‖ := by
    rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hA]
  have hsum' (A : Finset ℕ) (hA : S ⊆ A) :
      (∑ i, ∑ a ∈ A \ S, Real.log ‖z i - x a‖) + (∑ i, ∑ a ∈ S, Real.log ‖z i - x a‖) =
        ∑ i, ∑ a ∈ A, Real.log ‖z i - x a‖ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hsum A hA i
  rw [log_cexpr_with_grid x hx s hs z hz hr, log_cexpr_with_grid x hx t ht z hz hc, hsR, htC,
    log_interaction_with_probes z x hx S hZ, Finset.sum_add_distrib]
  linarith [log_pair_probe_factors x hx R C S hR hC, hsum' R hR, hsum' C hC]

private theorem log_cexpr_rescale_le {k n : ℕ} (hn : 0 < n) (z w : Fin k → ℂ)
    (hz : Function.Injective z) (hw : Function.Injective w) (hclear : ∀ i j, z i ≠ w j) :
    Real.log ‖cexpr z w‖ ≤
      Real.log ‖cexpr (fun j => z j / (n : ℂ)) (fun j => w j / (n : ℂ))‖ := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have he {a b : ℂ} : a / (n : ℂ) = b / (n : ℂ) ↔ a = b := div_left_inj' hnC
  have h₁ := neg_log_cexpr_scaledB hn z w hz hw hclear
  have h₂ := CatalanLambda.Decay.neg_log_cexpr_sq (fun j => z j / (n : ℂ))
    (fun j => w j / (n : ℂ)) (fun _ _ h => hz (he.mp h)) (fun _ _ h => hw (he.mp h))
    (fun i j h => hclear i j (he.mp h))
  change -Real.log (‖cexpr (fun j => z j / (n : ℂ)) (fun j => w j / (n : ℂ))‖ ^ 2) =
    EscB (fun j => z j / (n : ℂ)) (fun j => w j / (n : ℂ)) at h₂
  rw [Real.log_pow] at h₁ h₂
  norm_num at h₁ h₂
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Real.log_nonneg hn₁)]

private theorem cexpr_eq_zero_of_collision {k : ℕ} (z w : Fin k → ℂ) {i j : Fin k}
    (hne : i ≠ j) (h : z i = z j) : cexpr z w = 0 := by
  have hzero :
      (∏ l, ∏ l' ∈ Finset.Ioi l, ((z l' - z l) * (w l - w l'))) = 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · apply Finset.prod_eq_zero (Finset.mem_univ i)
      apply Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt)
      rw [h, sub_self, zero_mul]
    · apply Finset.prod_eq_zero (Finset.mem_univ j)
      apply Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt)
      rw [h, sub_self, zero_mul]
  rw [cexpr, hzero, zero_div]

private theorem norm_cexpr_pos {k : ℕ} (z w : Fin k → ℂ)
    (hz : Function.Injective z) (hw : Function.Injective w) (h : ∀ i j, z i ≠ w j) :
    0 < ‖cexpr z w‖ := by
  rw [norm_pos_iff, cexpr]
  apply div_ne_zero
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
      mul_ne_zero (sub_ne_zero.mpr (fun e => (Finset.mem_Ioi.mp hj).ne (hz e).symm))
        (sub_ne_zero.mpr (fun e => (Finset.mem_Ioi.mp hj).ne (hw e)))
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (h i j)

private theorem unit_interaction_pos {I : Type*} [Fintype I] [DecidableEq I] (z : I → ℂ)
    (hz : Function.Injective z) :
    0 < interaction (fun (_ : Unit) (_ : I) => (1 : ℝ)) (fun _ => z) := by
  rw [unit_interaction_all_pairs]
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
  by_cases h : j = i
  · simp [h]
  · rw [if_neg h]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr fun e => h (hz e).symm)

private theorem scaled_positions_injective {k n : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (z : Fin k → ℂ) (hz : Function.Injective z) (hclear : ∀ j (b : ℕ), z j ≠ (b : ℂ)) :
    Function.Injective (Sum.elim (fun j => z j / (n : ℂ)) (fun q : S => (q.val : ℂ) / ↑n)) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  intro b c h
  rcases b with b | b <;> rcases c with c | c
  · exact congrArg Sum.inl (hz ((div_left_inj' hnC).mp h))
  · exact False.elim (hclear b c ((div_left_inj' hnC).mp h))
  · exact False.elim (hclear c b ((div_left_inj' hnC).mp h.symm))
  · have he : (b.val : ℂ) = (c.val : ℂ) := (div_left_inj' hnC).mp h
    exact congrArg Sum.inr (Subtype.ext (by exact_mod_cast he))

private noncomputable def cauchyGridError (D : ClassDRationalDesign) (i : D.familyOf.ι)
    (n k j : ℕ) (B a m : ℝ) : ℝ :=
  D.blocks.C4 B * n * (1 + Real.log (1 + n)) / 2 +
    ((D.blocks.geometry n).rows.card + (D.blocks.geometry n).cols.card : ℝ) *
      (D.toClassDDesign.deleted i).card * (Real.log (n : ℝ) + Real.log (1 + B)) +
    k * (D.blocks.E1 n B a m + 2 * D.depthBound *
      (Real.log (n : ℝ) + |Real.log m| + Real.log (1 + a + B))) +
    j * (D.blocks.E3 n B + 2 * D.depthBound * (Real.log (n : ℝ) + Real.log (1 + B)))

private theorem log_physical_cauchy_with_probes (D : ClassDRationalDesign)
    (i : D.familyOf.ι) {n k : ℕ} (hn : 0 < n) (hscale : D.toClassDDesign.nativeScale i = n)
    {B a m : ℝ} (hB : 0 ≤ B) (ha : 1 ≤ a) (hm : 0 < m)
    (hc : ∀ j, ((D.blocks.common.block j).v : ℝ) ≤ B)
    (hr : ∀ j, ((D.blocks.row.block j).v : ℝ) ≤ B)
    (hcol : ∀ j, ((D.blocks.column.block j).v : ℝ) ≤ B)
    (hd : (D.toClassDDesign.deleted i).card ≤ D.depthBound)
    (S : Finset ℕ) (hS : S ⊆ D.toClassDDesign.common i)
    (z : Fin k → ℂ) (hz : Function.Injective z)
    (hgeom : ∀ j, m ≤ -(z j).re ∧ ‖z j‖ ≤ a * n + 2 * |(z j).im|)
    (s t : Fin k → ℕ) (hs : Function.Injective s) (ht : Function.Injective t)
    (hsR : Finset.univ.image s = D.toClassDDesign.rows i \ S)
    (htC : Finset.univ.image t = D.toClassDDesign.cols i \ S) :
    let x : ℕ → ℂ := fun q => (q : ℂ) / (n : ℂ)
    let u : Fin k → ℂ := fun j => z j / (n : ℂ)
    Real.log ‖cexpr z (fun j => (s j : ℂ))‖ + Real.log ‖cexpr z (fun j => (t j : ℂ))‖ ≤
      -(n : ℝ) ^ 2 * D.blocks.nodeEnergy + cauchyGridError D i n k S.card B a m +
        Real.log (interaction (fun (_ : Unit) (_ : Fin k ⊕ S) => (1 : ℝ))
          (fun _ => Sum.elim u (fun q : S => x q))) +
        (∑ j, (-(2 * n : ℝ) * potC D.nodeMeasure (u j) +
          (D.blocks.E2 + 2 * D.depthBound) * |(z j).im| / n)) +
        (∑ q ∈ S, -(2 * n : ℝ) * potC D.nodeMeasure (x q)) := by
  dsimp only
  let x : ℕ → ℂ := fun q => (q : ℂ) / (n : ℂ)
  let u : Fin k → ℂ := fun j => z j / (n : ℂ)
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hx : Function.Injective x := fun _ _ h => by exact_mod_cast (div_left_inj' hnC).mp h
  have hclear (j : Fin k) (b : ℕ) : z j ≠ (b : ℂ) := by
    intro h
    have hb := (hgeom j).1
    rw [h, Complex.natCast_re] at hb
    linarith [Nat.cast_nonneg (α := ℝ) b]
  have hZ : Function.Injective (Sum.elim u (fun q : S => x q)) :=
    scaled_positions_injective hn S z hz hclear
  let R := D.toClassDDesign.rows i
  let C := D.toClassDDesign.cols i
  have hRS : S ⊆ R := fun q hq => Finset.mem_union_left _ (hS hq)
  have hCS : S ⊆ C := fun q hq => Finset.mem_union_left _ (hS hq)
  have hp := log_cexpr_pair_with_probes u x hx R C S hRS hCS s t hs ht hsR htC hZ
    (fun i j _ => fun h => hclear i j ((div_left_inj' hnC).mp h))
  have hs₁ := log_cexpr_rescale_le hn z (fun j => (s j : ℂ)) hz
    (show Function.Injective (fun j : Fin k => (s j : ℂ)) from fun i j h => hs (by
      change (s i : ℂ) = (s j : ℂ) at h
      exact_mod_cast h))
    (fun i j => hclear i (s j))
  have ht₁ := log_cexpr_rescale_le hn z (fun j => (t j : ℂ)) hz
    (show Function.Injective (fun j : Fin k => (t j : ℂ)) from fun i j h => ht (by
      change (t i : ℂ) = (t j : ℂ) at h
      exact_mod_cast h))
    (fun i j => hclear i (t j))
  change _ ≤ Real.log ‖cexpr u (x ∘ s)‖ at hs₁
  change _ ≤ Real.log ‖cexpr u (x ∘ t)‖ at ht₁
  have hv := D.member_vand_log_bound i hscale hn hB hc hr hcol
  dsimp only at hv
  change Real.log (absVand x R * absVand x C) ≤ _ at hv
  rw [Real.log_mul (absVand_pos hx R).ne' (absVand_pos hx C).ne'] at hv
  have hf := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) (fun j _ =>
    D.member_free_log_bound i hscale hn hB hc hr hcol ha hm (z j) (hgeom j).1 (hgeom j).2 hd)
  have hp' := Finset.sum_le_sum (s := S) (fun b hb =>
    D.member_probe_log_bound i hscale hn hB hc hr hcol hd (hS hb))
  simp only [CatalanLambda.Decay.elog, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hf hp' ⊢
  unfold cauchyGridError
  simp only [x, u, R, C, Finset.sum_add_distrib] at hp hv hs₁ ht₁
  nlinarith only [hp, hv, hf, hp', hs₁, ht₁]
private theorem physical_cauchy_with_probes (D : ClassDRationalDesign)
    (i : D.familyOf.ι) {n k : ℕ} (hn : 0 < n) (hscale : D.toClassDDesign.nativeScale i = n)
    {B a m : ℝ} (hB : 0 ≤ B) (ha : 1 ≤ a) (hm : 0 < m)
    (hc : ∀ j, ((D.blocks.common.block j).v : ℝ) ≤ B)
    (hr : ∀ j, ((D.blocks.row.block j).v : ℝ) ≤ B)
    (hcol : ∀ j, ((D.blocks.column.block j).v : ℝ) ≤ B)
    (hd : (D.toClassDDesign.deleted i).card ≤ D.depthBound)
    (S : Finset ℕ) (hS : S ⊆ D.toClassDDesign.common i)
    (z : Fin k → ℂ) (hz : Function.Injective z)
    (hgeom : ∀ j, m ≤ -(z j).re ∧ ‖z j‖ ≤ a * n + 2 * |(z j).im|)
    (s t : Fin k → ℕ) (hs : Function.Injective s) (ht : Function.Injective t)
    (hsR : Finset.univ.image s = D.toClassDDesign.rows i \ S)
    (htC : Finset.univ.image t = D.toClassDDesign.cols i \ S) :
    let x : ℕ → ℂ := fun q => (q : ℂ) / (n : ℂ)
    let u : Fin k → ℂ := fun j => z j / (n : ℂ)
    ‖cexpr z (fun j => (s j : ℂ))‖ * ‖cexpr z (fun j => (t j : ℂ))‖ ≤
      Real.exp (-(n : ℝ) ^ 2 * D.blocks.nodeEnergy + cauchyGridError D i n k S.card B a m) *
        interaction (fun (_ : Unit) (_ : Fin k ⊕ S) => (1 : ℝ))
          (fun _ => Sum.elim u (fun q : S => x q)) *
        (∏ j, Real.exp (-(2 * n : ℝ) * potC D.nodeMeasure (u j) +
          (D.blocks.E2 + 2 * D.depthBound) * |(z j).im| / n)) *
        (∏ q ∈ S, Real.exp (-(2 * n : ℝ) * potC D.nodeMeasure (x q))) := by
  have hclear (j : Fin k) (b : ℕ) : z j ≠ (b : ℂ) := by
    intro h
    have hb := (hgeom j).1
    rw [h, Complex.natCast_re] at hb
    linarith [Nat.cast_nonneg (α := ℝ) b]
  have hinj (f : Fin k → ℕ) (hf : Function.Injective f) : Function.Injective (fun j => (f j : ℂ)) :=
    fun j l he => hf (by
      change (f j : ℂ) = (f l : ℂ) at he
      exact_mod_cast he)
  have hspos := norm_cexpr_pos z (fun j => (s j : ℂ)) hz (hinj s hs) (fun i j => hclear i (s j))
  have htpos := norm_cexpr_pos z (fun j => (t j : ℂ)) hz (hinj t ht) (fun i j => hclear i (t j))
  have hpos := unit_interaction_pos _ (scaled_positions_injective hn S z hz hclear)
  have he := Real.exp_le_exp.mpr (log_physical_cauchy_with_probes D i hn hscale hB ha hm hc hr hcol hd S hS z hz hgeom s t hs ht hsR htC)
  dsimp only at he ⊢
  rw [Real.exp_add, Real.exp_log hspos, Real.exp_log htpos, Real.exp_add, Real.exp_add,
    Real.exp_add, Real.exp_log hpos, Real.exp_sum, Real.exp_sum] at he
  exact he

namespace ClassDTrial

variable {D : ClassDDesign} {ρ contactLoss : ℝ}

local notation "lk" => (fun z w : ℂ => Real.log ‖z - w‖)

local instance mobileFinite (W : ClassDTrial D ρ contactLoss) : IsFiniteMeasure W.mobile := by
  letI := W.oldFinite
  letI := W.probeFinite
  unfold mobile
  infer_instance

private theorem pair_eq_integral_pot {ι : Type} (m : ι → Measure ℂ)
    [∀ j, IsFiniteMeasure (m j)] {b A α : ℝ}
    (hb : ∀ j, BallMajA (m j) b A α) (a c : ι) :
    pairInt m lk a c = ∫ z, potC (m c) z ∂(m a) := by
  unfold pairInt potC
  exact integral_prod _ ((tame_ball (hb a) le_rfl).integrable_prod (tame_ball (hb c) le_rfl))

private theorem integrable_pot_mobile (W : ClassDTrial D ρ contactLoss) (mode : W.Mode)
    (μ : Measure ℂ) [IsFiniteMeasure μ] (hμ : BallMajA μ W.b W.A W.α) :
    Integrable (potC μ) W.mobile := by
  letI : MeasurableSpace W.X := W.space
  have hmobile : BallMajA W.mobile W.b W.A W.α :=
    WeakHyp.ball (X := fun _ => W.X) (W.weakHyp mode) () ()
  exact ((tame_ball hmobile le_rfl).integrable_prod (tame_ball hμ le_rfl)).integral_prod_left

/-- The B1 dual exponent charges the loss from lowering the continuum level. -/
theorem dual_sub_nodeExponent_with_loss (W : ClassDTrial D ρ contactLoss) (mode : W.Mode) :
    W.dual - W.nodeExponent = W.openedEnergy - contactLoss := by
  letI : MeasurableSpace W.X := W.space
  letI := W.nodesFinite
  let m : Bool → Measure ℂ := fun j => if j then W.nodes else W.mobile
  letI : ∀ j, IsFiniteMeasure (m j) := fun j => by
    cases j
    · exact mobileFinite W
    · exact W.nodesFinite
  have hmobile : BallMajA W.mobile W.b W.A W.α :=
    WeakHyp.ball (X := fun _ => W.X) (W.weakHyp mode) () ()
  have hb : ∀ j, BallMajA (m j) W.b W.A W.α := fun j => by
    cases j
    · exact hmobile
    · exact W.nodeBall
  have hmm : pairInt m lk false false = energyC W.mobile :=
    pair_eq_integral_pot m hb false false
  have hnn : pairInt m lk true true = energyC W.nodes :=
    pair_eq_integral_pot m hb true true
  have hmn : pairInt m lk false true = ∫ z, potC W.nodes z ∂W.mobile :=
    pair_eq_integral_pot m hb false true
  have hnm : pairInt m lk true false = pairInt m lk false true :=
    pairInt_swap' m false true
  have hsigned : trialEnergy (fun j : Bool => if j then (-1 : ℝ) else 1) m =
      energyC W.mobile - 2 * (∫ z, potC W.nodes z ∂W.mobile) + energyC W.nodes := by
    unfold trialEnergy
    simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true, hmm, hnn, hnm, hmn]
    ring
  have hsingle : trialEnergy (fun _ : Unit => (1 : ℝ)) (fun _ => W.mobile) =
      energyC W.mobile := by
    unfold trialEnergy
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
    exact pair_eq_integral_pot _ (fun _ : Unit => hmobile) () ()
  have hQ : Integrable (fun z : ℂ => 2 * Real.pi * |z.im|) W.mobile := by
    apply Integrable.mono' (integrable_const (2 * Real.pi * W.b))
      ((continuous_const.mul Complex.continuous_im.abs).aestronglyMeasurable)
    filter_upwards [hmobile.ae_mem] with z hz
    have hnonneg : 0 ≤ 2 * Real.pi * |z.im| := by positivity
    change ‖2 * Real.pi * |z.im|‖ ≤ 2 * Real.pi * W.b
    rw [Real.norm_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm z).trans hz) (by positivity)
  have hn := W.integrable_pot_mobile mode W.nodes W.nodeBall
  have hm := W.integrable_pot_mobile mode W.mobile hmobile
  have hc := W.contact
  change W.mass * W.level - W.deficit =
    (∫ z, 2 * Real.pi * |z.im| + 2 * potC W.nodes z - 2 * potC W.mobile z ∂W.mobile) +
      ρ * W.probe.real Set.univ - contactLoss at hc
  have hsub := integral_sub (hQ.add (hn.const_mul 2)) (hm.const_mul 2)
  change (∫ z, 2 * Real.pi * |z.im| + 2 * potC W.nodes z - 2 * potC W.mobile z ∂W.mobile) =
    (∫ z, 2 * Real.pi * |z.im| + 2 * potC W.nodes z ∂W.mobile) -
      ∫ z, 2 * potC W.mobile z ∂W.mobile at hsub
  have hadd := integral_add hQ (hn.const_mul 2)
  have hn' : (∫ z, 2 * potC W.nodes z ∂W.mobile) =
      2 * (∫ z, potC W.nodes z ∂W.mobile) := integral_const_mul 2 _
  have hm' : (∫ z, 2 * potC W.mobile z ∂W.mobile) =
      2 * energyC W.mobile := integral_const_mul 2 _
  rw [hsub, hadd, hn', hm'] at hc
  unfold dual dualValue Qval nodeExponent
  simp only [Finset.univ_unique, Finset.sum_singleton, hsingle]
  change _ = -trialEnergy _ m + _ + _ - contactLoss
  rw [hsigned]
  linarith

/-- For exact H2 the dual exponent is the signed energy without a field loss. -/
theorem dual_sub_nodeExponent (W : ClassDTrial D ρ) (mode : W.Mode) :
    W.dual - W.nodeExponent = W.openedEnergy := by
  simpa only [sub_zero] using W.dual_sub_nodeExponent_with_loss mode

private theorem modeTerm_integrable (W : ClassDTrial D ρ contactLoss) (mode : W.Mode) :
    letI := W.space
    letI := Classical.decEq W.X
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset W.X, S.card ≤ W.count mode n →
      Integrable (fun u : Fin (W.count mode n - S.card) → W.X =>
        (∏ i, Real.exp (-(n : ℝ) * W.cost (u i))) *
          interaction (fun (_ : Unit) (_ : Fin (W.count mode n - S.card) ⊕ S) => (1 : ℝ))
              (fun _ => W.point ∘ Sum.elim u Subtype.val))
        (Measure.pi fun _ => W.measure mode) := by
  classical
  letI := W.space
  letI := W.measureSigmaFinite
  let c : Unit → Unit → ℝ := fun _ _ => 1
  let φ : Unit → Unit → W.X → ℂ := fun _ _ => W.point
  let ν : Unit → Unit → Measure ℂ := fun _ _ => W.mobile
  let v : Unit → Unit → ℝ := fun _ _ => 1
  let V : Unit → W.X → ℝ := fun _ => W.cost
  letI : ∀ p j, IsFiniteMeasure (ν p j) := fun _ _ => mobileFinite W
  have h := W.weakHyp mode
  obtain ⟨θ, hθ, hint⟩ := h.H3
  have hθn : ∀ᶠ n : ℕ in atTop, θ ≤ (n : ℝ) := by
    apply Filter.eventually_atTop.mpr
    exact ⟨⌈θ⌉₊, fun n hn => (Nat.le_ceil θ).trans (by exact_mod_cast hn)⟩
  filter_upwards [hθn] with n hθn S hS
  have hn : (0 : ℝ) < n := hθ.trans_le hθn
  let N : Unit → ℕ := fun _ => W.count mode n
  let d := defectBound c W.countError
  let γ := gammaDef c N ν v (n : ℝ)
  let g : Unit → W.X → ℝ := siteWt ν v φ c (n : ℝ) γ
  let F (x : W.X) := Real.exp (-(n : ℝ) * W.cost x)
  have hφ : Measurable W.point := h.φ_meas () ()
  have hV : Measurable W.cost := h.V_meas ()
  have hγ : γ ≤ d := gammaDef_le c N ν v hn (fun _ => W.mass) W.countError
    h.neutral (h.N_close n)
  have hF : Integrable (fun x => F x * g () x) (W.measure mode) := by
    refine Integrable.mono' ((hint ()).const_mul (Real.exp (-(n : ℝ) * W.level))) ?_ ?_
    · exact ((Real.measurable_exp.comp (measurable_const.mul hV)).mul
        (measurable_siteWt ν v φ (fun _ _ => hφ) c _ _ ())).aestronglyMeasurable
    · filter_upwards [h.H2 ()] with x hΦ
      have hΦ' : W.level ≤ fieldPhi V c v ν φ () x := hΦ
      have hEq : F x * g () x = Real.exp (-(n : ℝ) * fieldPhi V c v ν φ () x) *
          (1 + ‖W.point x‖) ^ γ := by
        have he := weight_eq ν v φ c V (n : ℝ) γ () x
        simpa only [Finset.univ_unique, Finset.prod_singleton, φ] using he
      rw [hEq, Real.norm_of_nonneg (by positivity)]
      have h₁ : Real.exp (-(n : ℝ) * fieldPhi V c v ν φ () x) ≤
        Real.exp (-(n : ℝ) * W.level) *
          Real.exp (-θ * (fieldPhi V c v ν φ () x - W.level)) := by
        rw [← Real.exp_add]
        have hh := mul_nonneg (sub_nonneg.mpr hθn) (sub_nonneg.mpr hΦ')
        exact Real.exp_le_exp.mpr (by nlinarith)
      have h₂ : (1 + ‖W.point x‖) ^ γ ≤ (1 + ‖W.point x‖) ^ d :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (W.point x)]) hγ
      simp only [Finset.univ_unique, Finset.prod_singleton]
      calc
        _ ≤ _ * _ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
        _ = _ := by
          change _ = Real.exp (-(n : ℝ) * W.level) *
            (Real.exp (-θ * (fieldPhi V c v ν φ () x - W.level)) * (1 + ‖W.point x‖) ^ d)
          ac_rfl
  let k := W.count mode n - S.card
  let B := Real.exp (logB c N ν v W.A W.α (n : ℝ) 1) *
    (1 + W.b + 1) ^ γ * ∏ s ∈ S, g () s
  let G (u : Fin k → W.X) :=
    (∏ i, F (u i)) *
      interaction (fun (_ : Unit) (_ : Fin k ⊕ S) => (1 : ℝ))
        (fun _ => W.point ∘ Sum.elim u Subtype.val)
  change Integrable G (Measure.pi fun _ => W.measure mode)
  have hprod : Integrable (fun u : Fin k → W.X => ∏ i, F (u i) * g () (u i))
      (Measure.pi fun _ => W.measure mode) :=
    Integrable.fintype_prod (f := fun _ x => F x * g () x) (fun _ => hF)
  refine Integrable.mono' (hprod.const_mul B) ?_ ?_
  · have hmF : Measurable F := Real.measurable_exp.comp (measurable_const.mul hV)
    have hp (q : Fin k ⊕ S) :
        Measurable (fun u : Fin k → W.X => W.point (Sum.elim u Subtype.val q)) := by
      rcases q with q | q
      · exact hφ.comp (measurable_pi_apply q)
      · exact (measurable_const : Measurable (fun _ : Fin k → W.X => W.point (q : W.X)))
    apply Measurable.aestronglyMeasurable
    unfold G
    apply Measurable.mul (Finset.measurable_prod _ fun i _ => hmF.comp (measurable_pi_apply i))
    simp_rw [unit_interaction_all_pairs]
    refine Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun j _ => ?_
    by_cases hj : j = i
    · simp only [if_pos hj]
      exact measurable_const
    · simp only [if_neg hj]
      exact ((hp i).sub (hp j)).norm
  · refine ae_of_all _ fun u => ?_
    have hF0 : 0 ≤ ∏ i, F (u i) := Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
    have hG0 : 0 ≤ G u := mul_nonneg hF0 (interaction_nonneg _ _)
    rw [Real.norm_of_nonneg hG0]
    have hbound := integrand_le (M := fun _ : Unit => k) (N := N) (S := fun _ => S)
      (fun _ => Nat.sub_add_cancel hS) c φ ν v h.b_pos h.ball hn (ε := 1) zero_lt_one
      (fun _ _ _ _ _ hh => by norm_num [c] at hh) (fun _ => u)
    rw [unit_partInteraction S W.point, prod_part] at hbound
    simp only [Finset.univ_unique, Finset.prod_singleton] at hbound
    change (∏ i, F (u i)) * _ ≤ _
    refine (mul_le_mul_of_nonneg_left hbound hF0).trans_eq ?_
    simp only [Finset.prod_mul_distrib, B, g, γ]
    ring

/-- Replace the continuum measure and lower its allowed field level by a
fixed tolerance. The measures in the signed energy and the discrete
comparison stay the same. The base trial may use zero continuum measure. -/
noncomputable def withContour (W : ClassDTrial D ρ)
    (m : W.Mode → @Measure W.X W.space)
    (hm : ∀ mode, SigmaFinite (m mode)) (δ : ℝ) (hδ : 0 ≤ δ)
    (h₂ : ∀ mode, ∀ᵐ x ∂m mode,
      W.level - δ ≤ W.cost x - 2 * potC W.mobile (W.point x))
    (h₃ : ∃ θ > 0, ∀ mode,
      Integrable (fun x => Real.exp (-θ * (W.cost x - 2 * potC W.mobile (W.point x) - W.level)) *
        (1 + ‖W.point x‖) ^ defectBound (fun _ _ : Unit => 1) W.countError) (m mode)) :
    ClassDTrial D ρ (W.mass * δ) := by
  letI := W.space
  refine { W with
    measure := m
    measureSigmaFinite := hm
    level := W.level - δ
    weakHyp := fun mode => ?_
    contact := ?_ }
  · have H := W.weakHyp mode
    refine ⟨H.b_pos, H.α_pos, H.A_nonneg, H.ball, H.neutral, H.N_close, H.CN_nonneg,
      H.φ_meas, H.V_meas, ?_, ?_, H.atoms_card, H.C0_nonneg, H.atoms_bdd, ?_, H.d0_pos, H.clear⟩
    · intro k
      simpa only [fieldPhi, trialPot, Finset.univ_unique, Finset.sum_singleton, mul_one, one_mul, ClassDTrial.mobile,
        ClassDTrial.cost] using h₂ mode
    · obtain ⟨θ, hθ, hI⟩ := h₃
      refine ⟨θ, hθ, fun k => ?_⟩
      simp only [fieldPhi, trialPot, Finset.univ_unique, Finset.sum_singleton, Finset.prod_singleton, mul_one, one_mul]
      have he (x : W.X) : -(θ : ℝ) * (W.cost x - 2 * potC W.mobile (W.point x) - (W.level - δ)) =
          -θ * δ + -θ * (W.cost x - 2 * potC W.mobile (W.point x) - W.level) := by ring
      change Integrable (fun x => Real.exp (-θ * (W.cost x - 2 * potC W.mobile (W.point x) - (W.level - δ))) *
        (1 + ‖W.point x‖) ^ defectBound (fun _ _ : Unit => 1) W.countError) (m mode)
      simp_rw [he, Real.exp_add, mul_assoc]
      exact (hI mode).const_mul _
    · intro ε hε
      filter_upwards [H.H4 ε hε] with n hn k
      refine (Finset.sum_le_sum fun s _ => max_le_max ?_ le_rfl).trans (hn k)
      exact sub_le_sub_right (sub_le_self _ hδ) _
  · have hc := W.contact
    rw [sub_zero] at hc
    linarith

@[simp] theorem withContour_openedEnergy (W : ClassDTrial D ρ)
    (m : W.Mode → @Measure W.X W.space)
    (hm : ∀ mode, SigmaFinite (m mode)) (δ : ℝ) (hδ : 0 ≤ δ)
    (h₂ : ∀ mode, ∀ᵐ x ∂m mode,
      W.level - δ ≤ W.cost x - 2 * potC W.mobile (W.point x))
    (h₃ : ∃ θ > 0, ∀ mode,
      Integrable (fun x => Real.exp (-θ * (W.cost x - 2 * potC W.mobile (W.point x) - W.level)) *
        (1 + ‖W.point x‖) ^ defectBound (fun _ _ : Unit => 1) W.countError) (m mode)) :
    (W.withContour m hm δ hδ h₂ h₃).openedEnergy = W.openedEnergy := rfl

end ClassDTrial

private noncomputable def probeSites {D : ClassDRationalDesign} {ρ contactLoss : ℝ}
    {W : ClassDTrial D.toClassDDesign ρ contactLoss} (M : ClassDTrial.MarkedFor D W)
    (r : ℕ) (mode : W.Mode) (S : Finset ℕ) : Finset W.X :=
  letI := Classical.decEq W.X
  S.image (M.probeLabel r mode)

private theorem probeLabel_injOn {D : ClassDRationalDesign} {ρ contactLoss : ℝ}
    {W : ClassDTrial D.toClassDDesign ρ contactLoss} (M : ClassDTrial.MarkedFor D W)
    (r : ℕ) (hr : M.start ≤ r) (mode : W.Mode) (hn : 0 < D.stride * r) :
    Set.InjOn (M.probeLabel r mode) ((D.geometry r).C : Set ℕ) := by
  intro a ha b hb h
  have he := congrArg W.point h
  rw [M.probe_point r hr mode a ha, M.probe_point r hr mode b hb] at he
  have hnc : ((D.stride * r : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hh := (div_left_inj' hnc).mp he
  exact_mod_cast hh

private noncomputable def andreiefIntegrand {D : ClassDRationalDesign}
    (P : ClassDPhysicalPaths D) (r : ℕ) {k : ℕ} (s t : Fin k → ℕ)
    (q : Fin k → ClassDPhysicalPaths.Label D) : ℝ :=
  (∏ l, ‖P.weight r (q l)‖) * ‖(Matrix.of (fun i l => P.rows (s i) (q l))).det‖ *
    ‖(Matrix.of (fun j l => P.rows (t j) (q l))).det‖

private noncomputable def physicalFactor (D : ClassDRationalDesign) {ρ contactLoss : ℝ}
    (W : ClassDTrial D.toClassDDesign ρ contactLoss) (M : ClassDTrial.MarkedFor D W)
    (c₁ c₂ B : ℝ) (i : D.familyOf.ι) (n k j : ℕ) : ℝ :=
  Real.exp ((2 * k : ℝ) * (c₁ + c₂ * Real.log ((k : ℝ) + 1))) * M.amplitude ^ k *
    Real.exp ((n : ℝ) ^ 2 * W.nodeExponent + cauchyGridError D i n k j B M.pathWidth M.leftClearance)

private theorem pointwise_physical_gas (D : ClassDRationalDesign) {ρ contactLoss : ℝ}
    (W : ClassDTrial D.toClassDDesign ρ contactLoss) (M : ClassDTrial.MarkedFor D W)
    (c₁ c₂ : ℝ) (hcompare : M.helperDetBound c₁ c₂)
    (i : D.familyOf.ι) (hstart : M.start ≤ i.1) {n k : ℕ} (hn : 0 < n)
    (hscale : D.toClassDDesign.nativeScale i = n)
    {B : ℝ} (hB : 0 ≤ B) (hc : ∀ j, ((D.blocks.common.block j).v : ℝ) ≤ B)
    (hr : ∀ j, ((D.blocks.row.block j).v : ℝ) ≤ B)
    (hcol : ∀ j, ((D.blocks.column.block j).v : ℝ) ≤ B)
    (hd : (D.toClassDDesign.deleted i).card ≤ D.depthBound)
    (S : Finset ℕ) (hS : S ⊆ D.toClassDDesign.common i)
    (s t : Fin k → ℕ) (hs : Function.Injective s) (ht : Function.Injective t)
    (hsR : Finset.univ.image s = D.toClassDDesign.rows i \ S)
    (htC : Finset.univ.image t = D.toClassDDesign.cols i \ S)
    (h : ℂ) (hh : ‖h‖ ≤ Real.exp (-ρ * (n : ℝ)))
    (q : Fin k → ClassDPhysicalPaths.Label D) :
    let r := i.1
    let mode := W.modeOf i
    let P := M.paths r mode
    ∀ hq : ∀ l, P.active r (q l),
      ‖h‖ ^ S.card * andreiefIntegrand P r s t q ≤
        physicalFactor D W M c₁ c₂ B i n k S.card * (∏ l, M.sourceDensity r mode (q l)) *
          unitGasTerm W.point (fun x => Real.exp (-(n : ℝ) * W.cost x))
            (fun x => Real.exp (-(n : ℝ) * W.atomCost x)) (probeSites M r mode S)
            (fun l => M.sourceLabel r mode (q l)) := by
  classical
  dsimp only
  intro hq
  let r := i.1
  let mode := W.modeOf i
  let P := M.paths r mode
  let z (l : Fin k) := P.helperPoint (M.helper r mode) (q l)
  let L := probeSites M r mode S
  let v (x : W.X) := Real.exp (-(n : ℝ) * W.cost x)
  let w (x : W.X) := Real.exp (-(n : ℝ) * W.atomCost x)
  let u (l : Fin k) := M.sourceLabel r mode (q l)
  let K := Real.exp ((k : ℝ) * (c₁ + c₂ * Real.log ((k : ℝ) + 1)))
  change ‖h‖ ^ S.card * andreiefIntegrand P r s t q ≤
    physicalFactor D W M c₁ c₂ B i n k S.card * (∏ l, M.sourceDensity r mode (q l)) *
      unitGasTerm W.point v w L u
  have hn' : D.stride * r = n := hscale
  have h₁ := hcompare r hstart mode s hs q hq
  have h₂ := hcompare r hstart mode t ht q hq
  change ‖(Matrix.of fun i j => P.rows (s i) (q j)).det‖ ≤ K * ‖cexpr z (fun i => (s i : ℂ))‖ at h₁
  change ‖(Matrix.of fun i j => P.rows (t i) (q j)).det‖ ≤ K * ‖cexpr z (fun i => (t i : ℂ))‖ at h₂
  have hA : 0 ≤ M.amplitude := zero_le_one.trans M.amplitude_ge_one
  by_cases hz : Function.Injective z
  · have hgeom (j : Fin k) : M.leftClearance ≤ -(z j).re ∧
        ‖z j‖ ≤ M.pathWidth * n + 2 * |(z j).im| := by
      simpa only [hn'] using M.physical_envelope r hstart mode (q j) (hq j)
    have hphys := physical_cauchy_with_probes D i hn hscale hB M.pathWidth_le M.leftClearance_pos
      hc hr hcol hd S hS z hz hgeom s t hs ht hsR htC
    dsimp only at hphys
    have hE : W.nodeExponent = -D.blocks.nodeEnergy := by
      rw [ClassDTrial.nodeExponent, M.nodeMeasure_eq, D.nodeEnergy_eq M.row_col_measure_eq, neg_neg]
    have hbase : -(n : ℝ) ^ 2 * D.blocks.nodeEnergy = (n : ℝ) ^ 2 * W.nodeExponent := by
      rw [hE]
      ring
    rw [hbase] at hphys
    let x (j : ℕ) : ℂ := (j : ℂ) / (n : ℂ)
    let ζ (j : Fin k) : ℂ := z j / (n : ℂ)
    let f (j : Fin k) := Real.exp (-(2 * n : ℝ) * potC D.nodeMeasure (ζ j) +
      (D.blocks.E2 + 2 * D.depthBound) * |(z j).im| / n)
    let g (j : ℕ) := Real.exp (-(2 * n : ℝ) * potC D.nodeMeasure (x j))
    let Q := interaction (fun (_ : Unit) (_ : Fin k ⊕ S) => (1 : ℝ))
      (fun _ => Sum.elim ζ (fun j : S => x j))
    let E := Real.exp ((n : ℝ) ^ 2 * W.nodeExponent + cauchyGridError D i n k S.card B M.pathWidth M.leftClearance)
    change ‖cexpr z (fun j => (s j : ℂ))‖ * ‖cexpr z (fun j => (t j : ℂ))‖ ≤
      E * Q * (∏ j, f j) * ∏ j ∈ S, g j at hphys
    have hζ (j : Fin k) : W.point (u j) = ζ j := by
      simpa only [hn'] using M.sourceLabel_point r hstart mode (q j) (hq j)
    let p := M.probeLabel r mode
    have hpc (j : ℕ) (hj : j ∈ S) : j ∈ (D.geometry r).C := D.toClassDDesign.common_subset i (hS hj)
    have hp (j : ℕ) (hj : j ∈ S) : W.point (p j) = x j := by
      simpa only [hn'] using M.probe_point r hstart mode j (hpc j hj)
    have hj (j : ℕ) (hj : j ∈ S) : p j ∈ W.probeSet := (M.probe_site r hstart mode j (hpc j hj)).2
    have hpi : Set.InjOn p (S : Set ℕ) := (probeLabel_injOn M r hstart mode (by rw [hn']; exact hn)).mono
      (fun j hj => hpc j hj)
    let e : S ≃ L := Equiv.ofBijective (fun j => ⟨p j, Finset.mem_image.mpr ⟨j, j.2, rfl⟩⟩)
      ⟨fun j l h => Subtype.ext (hpi j.2 l.2 (congrArg Subtype.val h)), fun y => by
        obtain ⟨j, hj, h⟩ := Finset.mem_image.mp y.2
        exact ⟨⟨j, hj⟩, Subtype.ext h⟩⟩
    have hQ : Q = interaction (fun (_ : Unit) (_ : Fin k ⊕ L) => (1 : ℝ))
        (fun _ => W.point ∘ Sum.elim u Subtype.val) := by
      have he := unit_interaction_equiv ((Equiv.refl (Fin k)).sumCongr e) (W.point ∘ Sum.elim u Subtype.val)
      have hpts : (W.point ∘ Sum.elim u Subtype.val) ∘ ((Equiv.refl (Fin k)).sumCongr e) =
          Sum.elim ζ (fun j : S => x j) := by
        funext j
        rcases j with j | j
        · exact hζ j
        · exact hp j j.2
      rw [hpts] at he
      exact he
    have hnr : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hwgt (j : Fin k) : ‖P.weight r (q j)‖ * f j ≤ M.amplitude * M.sourceDensity r mode (q j) * v (u j) := by
      have hw := M.weight_with_tail_le r hstart mode (q j) (hq j)
      dsimp only at hw
      rw [hn'] at hw
      let F := Real.exp (-(2 * n : ℝ) * potC D.nodeMeasure (ζ j))
      let G := Real.exp ((D.blocks.E2 + 2 * D.depthBound) * |(z j).im| / n)
      have hf : f j = F * G := Real.exp_add _ _
      rw [hf, mul_left_comm]
      change ‖P.weight r (q j)‖ * G ≤ _ at hw
      refine (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le).trans_eq ?_
      have him : |(ζ j).im| = |(z j).im| / (n : ℝ) := by
        simp [ζ, ← Complex.ofReal_natCast, Complex.div_ofReal_im, abs_div, abs_of_nonneg hnr]
      have hv : F * Real.exp (-(2 * Real.pi * |(z j).im|)) = v (u j) := by
        unfold F v ClassDTrial.cost
        rw [M.nodeMeasure_eq, hζ, him, ← Real.exp_add]
        congr 1
        field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
        <;> ring
      rw [← hv]
      ring
    have hprobe (j : ℕ) (hsj : j ∈ S) : Real.exp (-ρ * (n : ℝ)) * g j = w (p j) := by
      have him : (x j).im = 0 := by simp [x, ← Complex.ofReal_natCast, Complex.div_ofReal_im]
      unfold w g ClassDTrial.atomCost CurveSign.shiftProbeField ClassDTrial.cost
      rw [Set.indicator_of_mem (hj j hsj)]
      change _ = Real.exp (-(n : ℝ) * ((2 * Real.pi * |(W.point (p j)).im| +
        2 * potC W.nodes (W.point (p j))) + ρ))
      rw [M.nodeMeasure_eq, hp j hsj, him, abs_zero, mul_zero, zero_add, ← Real.exp_add]
      congr 1
      ring
    have hshift : ‖h‖ ^ S.card * (∏ j ∈ S, g j) ≤ ∏ y ∈ L, w y := by
      have he : (∏ j ∈ S, Real.exp (-ρ * (n : ℝ)) * g j) = ∏ y ∈ L, w y := by
        rw [show L = S.image p from rfl, Finset.prod_image (fun j hj l hl => hpi hj hl)]
        exact Finset.prod_congr rfl hprobe
      rw [← he, Finset.prod_mul_distrib, Finset.prod_const]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hh _) (by positivity)
    have hweight : (∏ j, ‖P.weight r (q j)‖) * (∏ j, f j) ≤
        M.amplitude ^ k * (∏ j, M.sourceDensity r mode (q j)) * (∏ j, v (u j)) := by
      rw [← Finset.prod_mul_distrib]
      calc
        _ ≤ ∏ j, M.amplitude * M.sourceDensity r mode (q j) * v (u j) :=
          Finset.prod_le_prod₀ (fun j _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
            (fun j _ => hwgt j)
        _ = _ := by simp [Finset.prod_mul_distrib]
    have hQ0 : 0 ≤ Q := interaction_nonneg _ _
    have hE0 : 0 ≤ E := (Real.exp_pos _).le
    have hK0 : 0 ≤ K := (Real.exp_pos _).le
    have hdens : 0 ≤ ∏ j, M.sourceDensity r mode (q j) := Finset.prod_nonneg fun j _ => M.sourceDensity_nonneg r mode _
    have hv0 : 0 ≤ ∏ j, v (u j) := Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
    have hw0 : 0 ≤ ∏ j ∈ L, w j := Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
    have hdet : ‖(Matrix.of fun i j => P.rows (s i) (q j)).det‖ *
        ‖(Matrix.of fun i j => P.rows (t i) (q j)).det‖ ≤ K ^ 2 * (E * Q * (∏ j, f j) * ∏ j ∈ S, g j) := by
      calc
        _ ≤ (K * ‖cexpr z (fun j => (s j : ℂ))‖) * (K * ‖cexpr z (fun j => (t j : ℂ))‖) :=
          mul_le_mul h₁ h₂ (norm_nonneg _) (mul_nonneg hK0 (norm_nonneg _))
        _ = K ^ 2 * (‖cexpr z (fun j => (s j : ℂ))‖ * ‖cexpr z (fun j => (t j : ℂ))‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hphys (sq_nonneg K)
    unfold andreiefIntegrand
    calc
      _ ≤ ‖h‖ ^ S.card * ((∏ j, ‖P.weight r (q j)‖) *
          (K ^ 2 * (E * Q * (∏ j, f j) * ∏ j ∈ S, g j))) := by
        rw [mul_assoc (∏ j, ‖P.weight r (q j)‖)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdet (by positivity)) (by positivity)
      _ = K ^ 2 * E * Q * (((∏ j, ‖P.weight r (q j)‖) * (∏ j, f j)) *
          (‖h‖ ^ S.card * (∏ j ∈ S, g j))) := by ring
      _ ≤ K ^ 2 * E * Q * ((M.amplitude ^ k * (∏ j, M.sourceDensity r mode (q j)) *
          (∏ j, v (u j))) * ∏ y ∈ L, w y) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul hweight hshift (by positivity) (by positivity)) (by positivity)
      _ = _ := by
        have hk : K ^ 2 = Real.exp ((2 * k : ℝ) * (c₁ + c₂ * Real.log ((k : ℝ) + 1))) := by
          unfold K
          rw [← Real.exp_nat_mul]
          push_cast
          congr 1
          ring
        unfold physicalFactor unitGasTerm
        rw [hk, hQ]
        dsimp only [E]
        ring
  · obtain ⟨j, l, hzl, hjl⟩ := Function.not_injective_iff.mp hz
    rw [cexpr_eq_zero_of_collision z _ hjl hzl, norm_zero, mul_zero] at h₁
    unfold andreiefIntegrand
    rw [le_antisymm h₁ (norm_nonneg _), mul_zero, zero_mul, mul_zero]
    exact mul_nonneg (mul_nonneg (by unfold physicalFactor; positivity)
      (Finset.prod_nonneg fun j _ => M.sourceDensity_nonneg r mode _))
      (unitGasTerm_nonneg W.point v w (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le) L u)

private noncomputable def chartScale {D : ClassDRationalDesign} {ρ contactLoss : ℝ}
    {W : ClassDTrial D.toClassDDesign ρ contactLoss} (M : ClassDTrial.MarkedFor D W) (n : ℕ) : ℝ :=
  max 1 (2 * (M.chartFactor * ((n : ℝ) + 1) ^ M.chartPower))

private noncomputable def logWindow (n : ℕ) : ℝ := 1 + Real.log (1 + (n : ℝ))

private theorem one_le_logWindow (n : ℕ) : 1 ≤ logWindow n := by
  unfold logWindow
  have : 0 ≤ Real.log (1 + (n : ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  linarith

private theorem log_le_logWindow {n : ℕ} (hn : 0 < n) : Real.log n ≤ logWindow n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.log_le_log hn' (show (n : ℝ) ≤ 1 + (n : ℝ) by linarith)
  unfold logWindow
  linarith

private theorem log_add_le_window {n : ℕ} (hn : 0 < n) (C : ℝ) :
    Real.log (n : ℝ) + C ≤ (1 + |C|) * logWindow n := by
  have hw := one_le_logWindow n
  calc
    _ ≤ logWindow n + |C| * logWindow n := add_le_add (log_le_logWindow hn)
      ((le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg C) hw))
    _ = _ := by ring

private theorem log_linear_le_window {n : ℕ} {x K : ℝ} (hx : 0 < x) (hK : 0 ≤ K)
    (hle : x ≤ (1 + K) * (1 + (n : ℝ))) :
    Real.log x ≤ (1 + |Real.log (1 + K)|) * logWindow n := by
  have h₁ : 0 < 1 + K := by linarith
  have h₂ : 0 < 1 + (n : ℝ) := by positivity
  have h := Real.log_le_log hx hle
  rw [Real.log_mul h₁.ne' h₂.ne'] at h
  have hlog : Real.log (1 + (n : ℝ)) ≤ logWindow n := by unfold logWindow; linarith
  exact h.trans ((add_le_add ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_logWindow n)))
    hlog).trans_eq (by ring))

private theorem chartScale_log_le {D : ClassDRationalDesign} {ρ contactLoss : ℝ}
    {W : ClassDTrial D.toClassDDesign ρ contactLoss} (M : ClassDTrial.MarkedFor D W) (n : ℕ) :
    Real.log (chartScale M n) ≤ (|Real.log (1 + 2 * M.chartFactor)| + M.chartPower) * logWindow n := by
  have h₀ : 0 ≤ M.chartFactor := M.chartFactor_nonneg
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₁ : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ M.chartPower := one_le_pow₀ hn
  have h₂ : 0 < 1 + 2 * M.chartFactor := by positivity
  have hpos : 0 < chartScale M n := zero_lt_one.trans_le (le_max_left _ _)
  have hs : chartScale M n ≤ (1 + 2 * M.chartFactor) * ((n : ℝ) + 1) ^ M.chartPower := by
    unfold chartScale
    refine max_le ?_ ?_
    · exact h₁.trans (le_mul_of_one_le_left (by positivity) (by linarith))
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hl := Real.log_le_log hpos hs
  rw [Real.log_mul h₂.ne' (by positivity), Real.log_pow, add_comm (n : ℝ) 1] at hl
  have hch := le_mul_of_one_le_right (abs_nonneg (Real.log (1 + 2 * M.chartFactor))) (one_le_logWindow n)
  have hlog : Real.log (1 + (n : ℝ)) ≤ logWindow n := by unfold logWindow; linarith
  have hpow := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg M.chartPower : (0 : ℝ) ≤ M.chartPower)
  exact hl.trans ((add_le_add ((le_abs_self _).trans hch) hpow).trans_eq (by ring))

private theorem pow_le_exp_window {n k : ℕ} {a C K : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hlog : Real.log a ≤ C * logWindow n) (hk : (k : ℝ) ≤ K * n) :
    a ^ k ≤ Real.exp (K * C * (n : ℝ) * logWindow n) := by
  rw [← Real.exp_log ha, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hL := zero_le_one.trans (one_le_logWindow n)
  exact ((mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k : (0 : ℝ) ≤ k)).trans
    (mul_le_mul_of_nonneg_right hk (mul_nonneg hC hL))).trans_eq (by ring)

private theorem gridError_le_window (D : ClassDRationalDesign) {ρ contactLoss : ℝ}
    (W : ClassDTrial D.toClassDDesign ρ contactLoss) (M : ClassDTrial.MarkedFor D W)
    (B K : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : D.familyOf.ι) (n k j : ℕ), 0 < n →
      (k : ℝ) ≤ K * n → (j : ℝ) ≤ K * n →
      (D.toClassDDesign.deleted i).card ≤ D.depthBound →
      cauchyGridError D i n k j B M.pathWidth M.leftClearance ≤ C * n * logWindow n := by
  let G := D.blocks
  let a := M.pathWidth
  let m := M.leftClearance
  let d : ℝ := D.depthBound
  let H : ℝ := 2 * (G.totalMass : ℝ) + |(G.rowConst : ℝ)| + |(G.colConst : ℝ)|
  let b := Real.log (1 + B)
  let v := |Real.log m| + Real.log (1 + a + B)
  let Cr := |G.C1 B a m| + 2 * d * (1 + |v|)
  let Cc := |G.C3 B| + 2 * d * (1 + |b|)
  have hH : 0 ≤ H := by unfold H; have := G.totalMass_nonneg'; positivity
  have hCr : 0 ≤ Cr := by unfold Cr d; positivity
  have hCc : 0 ≤ Cc := by unfold Cc d; positivity
  have hC4 := G.C4_nonneg B hB
  refine ⟨G.C4 B / 2 + H * d * (1 + |b|) + K * Cr + K * Cc, by positivity, ?_⟩
  intro i n k j hn hk hj hd
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hL : 0 ≤ logWindow n := zero_le_one.trans (one_le_logWindow n)
  have hb : 0 ≤ b := Real.log_nonneg (by linarith)
  have hlog : 0 ≤ Real.log (n : ℝ) + b := add_nonneg (Real.log_nonneg hnr) hb
  have hrows := (abs_le.mp (G.card_rows_bound n)).2
  have hcols := (abs_le.mp (G.card_cols_bound n)).2
  have hcount : (((G.geometry n).rows.card : ℝ) + (G.geometry n).cols.card) ≤ H * n := by
    have hr := le_abs_self (G.rowConst : ℝ)
    have hc := le_abs_self (G.colConst : ℝ)
    have h1 := le_mul_of_one_le_right (abs_nonneg (G.rowConst : ℝ)) hnr
    have h2 := le_mul_of_one_le_right (abs_nonneg (G.colConst : ℝ)) hnr
    dsimp only [H]
    linarith
  have hdelete : ((D.toClassDDesign.deleted i).card : ℝ) ≤ d := by
    dsimp [d]
    exact_mod_cast hd
  have hδ : (((G.geometry n).rows.card : ℝ) + (G.geometry n).cols.card) *
      (D.toClassDDesign.deleted i).card * (Real.log (n : ℝ) + b) ≤
      H * d * (1 + |b|) * (n : ℝ) * logWindow n := by
    have h₁ := mul_le_mul hcount hdelete (Nat.cast_nonneg _) (mul_nonneg hH hn0)
    calc
      _ ≤ (H * n * d) * ((1 + |b|) * logWindow n) :=
        mul_le_mul h₁ (log_add_le_window hn b) hlog (by dsimp [d]; positivity)
      _ = _ := by ring
  have hr : G.E1 n B a m + 2 * d * (Real.log (n : ℝ) + v) ≤ Cr * logWindow n := by
    have h₁ := (G.E1_le (m0 := m) hn hB M.pathWidth_le).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) hL)
    change G.E1 n B a m ≤ |G.C1 B a m| * logWindow n at h₁
    have h₂ := mul_le_mul_of_nonneg_left (log_add_le_window hn v) (show 0 ≤ 2 * d by dsimp [d]; positivity)
    dsimp only [Cr]
    linarith
  have hc : G.E3 n B + 2 * d * (Real.log (n : ℝ) + b) ≤ Cc * logWindow n := by
    have h₁ := (G.E3_le hn hB).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hL)
    change G.E3 n B ≤ |G.C3 B| * logWindow n at h₁
    have h₂ := mul_le_mul_of_nonneg_left (log_add_le_window hn b) (show 0 ≤ 2 * d by dsimp [d]; positivity)
    dsimp only [Cc]
    linarith
  have hr' := (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg k : (0 : ℝ) ≤ k)).trans
    (mul_le_mul_of_nonneg_right hk (mul_nonneg hCr hL))
  have hc' := (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg j : (0 : ℝ) ≤ j)).trans
    (mul_le_mul_of_nonneg_right hj (mul_nonneg hCc hL))
  unfold cauchyGridError
  change G.C4 B * n * logWindow n / 2 + _ * _ * (Real.log n + b) +
    k * (G.E1 n B a m + 2 * d * (Real.log n + |Real.log m| + Real.log (1 + a + B))) +
    j * (G.E3 n B + 2 * d * (Real.log n + b)) ≤ _
  rw [add_assoc (Real.log (n : ℝ)) |Real.log m| (Real.log (1 + a + B))]
  change G.C4 B * n * logWindow n / 2 + _ * _ * (Real.log n + b) +
    k * (G.E1 n B a m + 2 * d * (Real.log n + v)) + j * (G.E3 n B + 2 * d * (Real.log n + b)) ≤ _
  linarith only [hδ, hr', hc']

private theorem ClassDTrial.partition_nonneg {D : ClassDDesign} {ρ contactLoss : ℝ}
    (W : ClassDTrial D ρ contactLoss) (n : ℕ) (i : D.familyOf.ι) : 0 ≤ W.partition n i := by
  classical
  unfold ClassDTrial.partition partitionZ
  apply Finset.sum_nonneg
  intro S _
  refine mul_nonneg (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) ?_
  exact integral_nonneg fun u => mul_nonneg
    (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    (interaction_nonneg _ _)

private theorem chosen_counts_le {D : ClassDDesign} {ρ contactLoss : ℝ} (W : ClassDTrial D ρ contactLoss)
    (i : D.familyOf.ι) (hi : D.familyOf.Adm i) (T : Finset i.2) {n : ℕ} (hn : 0 < n)
    (hscale : D.nativeScale i = n) :
    max ((T.card + (D.geometry i.1).k : ℕ) : ℝ) (D.probeNodes i T).card ≤
      (1 + |W.mass| + |W.countError|) * n ∧
    (i.2.card : ℝ) ≤ (1 + |W.mass| + |W.countError|) * n := by
  letI := W.space
  have h₁ := (abs_le.mp ((W.weakHyp (W.modeOf i)).N_close n ())).2
  have hN : (((W.count (W.modeOf i) n : ℕ) : ℝ)) ≤ (1 + |W.mass| + |W.countError|) * n := by
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hM := mul_le_mul_of_nonneg_left (le_abs_self W.mass) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have hE := le_mul_of_one_le_right (abs_nonneg W.countError) hnr
    change (W.count (W.modeOf i) n : ℝ) - (n : ℝ) * W.mass ≤ W.countError at h₁
    linarith [le_abs_self W.countError]
  rw [← hscale, W.count_eq i hi, hscale] at hN
  have hT : T.card ≤ i.2.card := by simpa using T.card_le_univ
  have hP : (D.probeNodes i T).card ≤ i.2.card := by rw [D.probeNodes_card]; exact Nat.sub_le _ _
  have hb : (i.2.card : ℝ) ≤ ((i.2.card + (D.geometry i.1).k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
  have hT' : ((T.card + (D.geometry i.1).k : ℕ) : ℝ) ≤ ((i.2.card + (D.geometry i.1).k : ℕ) : ℝ) :=
    by exact_mod_cast Nat.add_le_add_right hT _
  exact ⟨max_le (hT'.trans hN) ((by exact_mod_cast hP : (D.probeNodes i T).card ≤ (i.2.card : ℝ)).trans (hb.trans hN)),
    hb.trans hN⟩

private theorem physicalFactor_le_window (D : ClassDRationalDesign) {ρ contactLoss : ℝ}
    (W : ClassDTrial D.toClassDDesign ρ contactLoss) (M : ClassDTrial.MarkedFor D W)
    (c₁ c₂ B : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : D.familyOf.ι), D.familyOf.Adm i → ∀ (n : ℕ), 0 < n →
      D.toClassDDesign.nativeScale i = n → M.start ≤ i.1 →
      (D.toClassDDesign.deleted i).card ≤ D.depthBound → ∀ T : Finset i.2,
      let k := T.card + (D.geometry i.1).k
      let S := D.toClassDDesign.probeNodes i T
      physicalFactor D W M c₁ c₂ B i n k S.card *
        (((M.oldSites i.1 (W.modeOf i)).card : ℝ) + 1) ^ k * chartScale M n ^ k ≤
          Real.exp ((n : ℝ) ^ 2 * W.nodeExponent + C * n * logWindow n) := by
  letI := W.space
  let K := 1 + |W.mass| + |W.countError|
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨Cg, hCg, hgrid⟩ := gridError_le_window D W M B K hB hK
  let Cl := 1 + |Real.log (1 + K)|
  let Ch := c₁ + c₂ * Cl
  let Ca := |Real.log M.amplitude|
  let Cs := 1 + |Real.log (1 + |W.siteCount|)|
  let Cp := |Real.log (1 + 2 * M.chartFactor)| + (M.chartPower : ℝ)
  have hCl : 0 ≤ Cl := by unfold Cl; positivity
  have hCh : 0 ≤ Ch := by unfold Ch; positivity
  have hCa : 0 ≤ Ca := abs_nonneg _
  have hCs : 0 ≤ Cs := by unfold Cs; positivity
  have hCp : 0 ≤ Cp := by unfold Cp; positivity
  refine ⟨2 * K * Ch + K * Ca + K * Cs + K * Cp + Cg, by positivity, ?_⟩
  intro i hi n hn hscale hstart hd T
  dsimp only
  let k := T.card + (D.geometry i.1).k
  let S := D.toClassDDesign.probeNodes i T
  let A := M.oldSites i.1 (W.modeOf i)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hL : 0 ≤ logWindow n := zero_le_one.trans (one_le_logWindow n)
  have hcount := (chosen_counts_le W i hi T hn hscale).1
  have hk : (k : ℝ) ≤ K * n := (le_max_left _ _).trans hcount
  have hs : (S.card : ℝ) ≤ K * n := (le_max_right _ _).trans hcount
  have hg := hgrid i n k S.card hn hk hs hd
  have hkl : Real.log ((k : ℝ) + 1) ≤ Cl * logWindow n := by
    refine log_linear_le_window (by positivity) hK ?_
    nlinarith
  have hhel : Real.exp ((2 * k : ℝ) * (c₁ + c₂ * Real.log ((k : ℝ) + 1))) ≤
      Real.exp ((2 * K * Ch) * n * logWindow n) := by
    have h₁ := mul_le_mul_of_nonneg_left hkl hc₂
    have h₂ := le_mul_of_one_le_right hc₁ (one_le_logWindow n)
    have h₃ : c₁ + c₂ * Real.log ((k : ℝ) + 1) ≤ Ch * logWindow n := by unfold Ch; nlinarith
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (2 * (k : ℝ)) * (Ch * logWindow n) := mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ ≤ (2 * (K * n)) * (Ch * logWindow n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) (mul_nonneg hCh hL)
      _ = _ := by ring
  have hAmp := pow_le_exp_window (zero_lt_one.trans_le M.amplitude_ge_one) hCa
    ((le_abs_self _).trans (le_mul_of_one_le_right hCa (one_le_logWindow n))) hk
  have hChart := pow_le_exp_window (zero_lt_one.trans_le (le_max_left 1 _)) hCp (chartScale_log_le M n) hk
  change chartScale M n ^ k ≤ _ at hChart
  have hA : A ⊆ W.sites (W.modeOf i) n := by
    intro x hx
    rw [← hscale]
    exact (M.oldSites_valid i.1 hstart (W.modeOf i) hx).1
  have hsites := (W.weakHyp (W.modeOf i)).atoms_card n ()
  change ((W.sites (W.modeOf i) n).card : ℝ) ≤ W.siteCount * n at hsites
  have hAc : (A.card : ℝ) ≤ |W.siteCount| * n :=
    ((by exact_mod_cast Finset.card_le_card hA : (A.card : ℝ) ≤ (W.sites (W.modeOf i) n).card).trans hsites).trans
      (mul_le_mul_of_nonneg_right (le_abs_self W.siteCount) hn0)
  have hAs : ((A.card : ℝ) + 1) ^ k ≤ Real.exp (K * Cs * n * logWindow n) := by
    apply pow_le_exp_window (by positivity) hCs _ hk
    refine log_linear_le_window (by positivity) (abs_nonneg W.siteCount) ?_
    nlinarith [abs_nonneg W.siteCount]
  have hErr : Real.exp ((n : ℝ) ^ 2 * W.nodeExponent + cauchyGridError D i n k S.card B M.pathWidth M.leftClearance) ≤
      Real.exp ((n : ℝ) ^ 2 * W.nodeExponent + Cg * n * logWindow n) :=
    Real.exp_le_exp.mpr (add_le_add le_rfl hg)
  change physicalFactor D W M c₁ c₂ B i n k S.card * ((A.card : ℝ) + 1) ^ k * chartScale M n ^ k ≤ _
  unfold physicalFactor
  calc
    _ ≤ Real.exp ((2 * K * Ch) * n * logWindow n) * Real.exp (K * Ca * n * logWindow n) *
          Real.exp ((n : ℝ) ^ 2 * W.nodeExponent + Cg * n * logWindow n) *
          Real.exp (K * Cs * n * logWindow n) * Real.exp (K * Cp * n * logWindow n) := by
      have ham0 : 0 ≤ M.amplitude := zero_le_one.trans M.amplitude_ge_one
      have hch0 : 0 ≤ chartScale M n := zero_le_one.trans (le_max_left 1 _)
      gcongr
    _ = _ := by simp_rw [← Real.exp_add]; congr 1; ring

private theorem centralMinor_probe_le (D : ClassDRationalDesign) {ρ contactLoss : ℝ}
    (W : ClassDTrial D.toClassDDesign ρ contactLoss) (M : ClassDTrial.MarkedFor D W)
    (c₁ c₂ : ℝ) (hcompare : M.helperDetBound c₁ c₂)
    (i : D.familyOf.ι) (hi : D.familyOf.Adm i) (hstart : M.start ≤ i.1) {n : ℕ} (hn : 0 < n)
    (hscale : D.toClassDDesign.nativeScale i = n)
    {B : ℝ} (hB : 0 ≤ B) (hc : ∀ j, ((D.blocks.common.block j).v : ℝ) ≤ B)
    (hr : ∀ j, ((D.blocks.row.block j).v : ℝ) ≤ B)
    (hcol : ∀ j, ((D.blocks.column.block j).v : ℝ) ≤ B)
    (hd : (D.toClassDDesign.deleted i).card ≤ D.depthBound)
    (hI : letI := W.space
      ∀ L : Finset W.X, L.card ≤ W.count (W.modeOf i) n →
        Integrable (unitGasTerm (k := W.count (W.modeOf i) n - L.card) W.point
          (fun x => Real.exp (-(n : ℝ) * W.cost x)) (fun x => Real.exp (-(n : ℝ) * W.atomCost x)) L)
          (Measure.pi fun _ => W.measure (W.modeOf i)))
    (T : Finset i.2) (h : ℂ) (hh : ‖h‖ ≤ Real.exp (-ρ * (n : ℝ))) :
    let k := T.card + (D.geometry i.1).k
    let S := D.toClassDDesign.probeNodes i T
    ‖h‖ ^ S.card * ‖D.toClassDDesign.centralMinor i T‖ ≤
      physicalFactor D W M c₁ c₂ B i n k S.card *
        (((M.oldSites i.1 (W.modeOf i)).card : ℝ) + 1) ^ k * chartScale M n ^ k * W.partition n i := by
  classical
  letI := W.space
  letI := W.measureSigmaFinite
  dsimp only
  let r := i.1
  let mode := W.modeOf i
  let P := M.paths r mode
  let k := T.card + (D.geometry r).k
  let S := D.toClassDDesign.probeNodes i T
  let L := probeSites M r mode S
  let A := M.oldSites r mode
  let c := ENNReal.ofReal (chartScale M n)
  let ν := c • W.measure mode + ∑ a ∈ A, Measure.dirac a
  let p := M.sourceLabel r mode
  let μ := P.sourceMeasure r
  let g := ENNReal.ofReal ∘ M.sourceDensity r mode
  let v (x : W.X) := Real.exp (-(n : ℝ) * W.cost x)
  let w (x : W.X) := Real.exp (-(n : ℝ) * W.atomCost x)
  let F := ENNReal.ofReal ∘ unitGasTerm (k := k) W.point v w L
  let C := physicalFactor D W M c₁ c₂ B i n k S.card
  have hn' : D.stride * r = n := hscale
  have hS : S ⊆ D.toClassDDesign.common i := by
    rw [show S = D.toClassDDesign.common i \ D.toClassDDesign.retainedNodes i T from D.toClassDDesign.probeNodes_eq_sdiff i T]
    exact Finset.sdiff_subset
  have hSC : S ⊆ (D.geometry r).C := hS.trans (D.toClassDDesign.common_subset i)
  have hpi := (probeLabel_injOn M r hstart mode (by rw [hn']; exact hn)).mono (fun _ hj => hSC hj)
  have hLcard : L.card = S.card := Finset.card_image_of_injOn (fun _ ha _ hb => hpi ha hb)
  have hL : L ⊆ W.sites mode n := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    rw [← hn']
    exact (M.probe_site r hstart mode j (hSC hj)).1
  have hA : A ⊆ W.sites mode n := by
    intro x hx
    rw [← hn']
    exact (M.oldSites_valid r hstart mode hx).1
  have hwa (x : W.X) (hx : x ∈ A) : v x = w x := by
    unfold v w ClassDTrial.atomCost CurveSign.shiftProbeField
    rw [Set.indicator_of_notMem (M.oldSites_valid r hstart mode hx).2, add_zero]
  have hkL : k + L.card = W.count mode n := by
    rw [hLcard, show S.card = i.2.card - T.card from D.toClassDDesign.probeNodes_card i T,
      ← hscale, W.count_eq i hi]
    have ht : T.card ≤ i.2.card := by simpa using T.card_le_univ
    dsimp [k, r]
    omega
  have hchart : 1 ≤ chartScale M n := le_max_left _ _
  have hc1 : 1 ≤ c := by exact_mod_cast ENNReal.ofReal_le_ofReal hchart
  have hcfin : c ≠ ∞ := ENNReal.ofReal_ne_top
  letI : SigmaFinite (c • W.measure mode) := by
    rw [← withDensity_const]
    exact SigmaFinite.withDensity_of_ne_top' (fun _ => hcfin)
  letI : SigmaFinite ν := by
    change SigmaFinite (c • W.measure mode + ∑ a ∈ A, Measure.dirac a)
    rw [← Finset.sum_coe_sort A (Measure.dirac : W.X → Measure W.X), ← Measure.sum_fintype]
    infer_instance
  have hdom : (μ.withDensity g).map p ≤ ν := by
    have H := M.weighted_source_le r hstart mode
    dsimp only at H
    rw [hn'] at H
    apply H.trans
    apply add_le_add_left
    have hle : 2 * ENNReal.ofReal (M.chartFactor * ((n : ℝ) + 1) ^ M.chartPower) ≤ c := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    apply Measure.le_iff.mpr
    intro s _
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' hle le_rfl
  have hp := M.measurable_sourceLabel r mode
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (M.measurable_sourceDensity r mode)
  have hpoint : Measurable W.point := (W.weakHyp mode).φ_meas () ()
  have hv : Measurable v := Real.measurable_exp.comp (measurable_const.mul ((W.weakHyp mode).V_meas ()))
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (measurable_unitGasTerm W.point v w hpoint hv L)
  have hCp : 0 ≤ C := by unfold C physicalFactor; have := M.amplitude_ge_one; positivity
  have hGas := lintegral_unitGasTerm_mixed_le (W.measure mode) c hc1 hcfin W.point v w hpoint hv
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le) (W.sites mode n) A L hA hL hwa
    (fun S hS => by rw [hkL] at hS ⊢; exact hI S hS)
  change (∫⁻ y, F y ∂(Measure.pi fun _ => ν)) ≤ _ at hGas
  rw [hkL] at hGas
  change _ ≤ ((A.card + 1 : ℕ) : ℝ≥0∞) ^ k * c ^ k * ENNReal.ofReal (W.partition n i) at hGas
  obtain ⟨s, t, hs, ht, hsR, htC, hdet⟩ := D.exists_centralMinor_nodes i T
  change ‖h‖ ^ S.card * ‖D.toClassDDesign.centralMinor i T‖ ≤ C * ((A.card : ℝ) + 1) ^ k * chartScale M n ^ k * W.partition n i
  rw [hdet]
  let R := andreiefIntegrand P r s t
  have hR (q : Fin k → ClassDPhysicalPaths.Label D) : 0 ≤ R q := by unfold R andreiefIntegrand; positivity
  have hRint : Integrable R (Measure.pi fun _ => μ) := P.integrable_andreief_norm r s t
  have hdet2 : ‖(Matrix.of fun a b => (D.entry r (s a) (t b) : ℂ)).det‖ ≤ ∫ q, R q ∂(Measure.pi fun _ => μ) := by
    refine (P.norm_entry_det_le_andreief r s t).trans ?_
    exact mul_le_of_le_one_left (integral_nonneg hR) (div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_pos k) (by positivity))
  refine (mul_le_mul_of_nonneg_left hdet2 (by positivity)).trans ?_
  rw [← integral_const_mul]
  have hnon : 0 ≤ᵐ[Measure.pi fun _ => μ] fun q => ‖h‖ ^ S.card * R q :=
    ae_of_all _ fun q => mul_nonneg (by positivity) (hR q)
  have hpart := W.partition_nonneg n i
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C * ((A.card : ℝ) + 1) ^ k * chartScale M n ^ k * W.partition n i)).mp
  rw [ofReal_integral_eq_lintegral_ofReal (hRint.const_mul _) hnon]
  have hwq : ∀ᵐ q : Fin k → ClassDPhysicalPaths.Label D ∂Measure.pi (fun _ => μ), ∀ l, P.active r (q l) :=
    P.ae_active_pi r k
  have hstep : (∫⁻ q, ENNReal.ofReal (‖h‖ ^ S.card * R q) ∂(Measure.pi fun _ => μ)) ≤
      ∫⁻ q, ENNReal.ofReal C * ((∏ j, g (q j)) * F (p ∘ q)) ∂(Measure.pi fun _ => μ) := by
    apply lintegral_mono_ae
    filter_upwards [hwq] with q hq
    have H := pointwise_physical_gas D W M c₁ c₂ hcompare i hstart hn hscale hB hc hr hcol hd S hS s t hs ht hsR htC h hh q hq
    change ‖h‖ ^ S.card * R q ≤ C * (∏ j, M.sourceDensity r mode (q j)) * unitGasTerm W.point v w L (p ∘ q) at H
    have hdq (j : Fin k) : 0 ≤ M.sourceDensity r mode (q j) := M.sourceDensity_nonneg r mode _
    have hdprod : 0 ≤ ∏ j, M.sourceDensity r mode (q j) := Finset.prod_nonneg fun j _ => hdq j
    apply (ENNReal.ofReal_le_ofReal H).trans_eq
    rw [ENNReal.ofReal_mul (mul_nonneg hCp hdprod), ENNReal.ofReal_mul hCp,
      ENNReal.ofReal_prod_of_nonneg (fun j _ => hdq j), mul_assoc]
    rfl
  refine hstep.trans ?_
  have hFW : Measurable (fun q : Fin k → ClassDPhysicalPaths.Label D => (∏ j, g (q j)) * F (p ∘ q)) :=
    (Finset.measurable_prod _ fun j _ => hg.comp (measurable_pi_apply j)).mul
      (hF.comp (measurable_pi_lambda fun j => hp.comp (measurable_pi_apply j)))
  rw [lintegral_const_mul _ hFW]
  refine (mul_le_mul' (a := ENNReal.ofReal C) le_rfl
    ((lintegral_weighted_push_le μ ν p hp g hg (fun _ => ENNReal.ofReal_ne_top) hdom F hF).trans hGas)).trans_eq ?_
  have hc0 : 0 ≤ chartScale M n := zero_le_one.trans hchart
  simp only [c, ENNReal.ofReal_mul (by positivity : 0 ≤ C), ENNReal.ofReal_mul (by positivity : 0 ≤ C * ((A.card : ℝ) + 1) ^ k),
    ENNReal.ofReal_mul (by positivity : 0 ≤ C * ((A.card : ℝ) + 1) ^ k * chartScale M n ^ k),
    ENNReal.ofReal_pow (by positivity : 0 ≤ (A.card : ℝ) + 1), ENNReal.ofReal_pow hc0,
    ← Nat.cast_add_one, ENNReal.ofReal_natCast, mul_assoc]
  rw [ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _), ENNReal.ofReal_mul (pow_nonneg hc0 _),
    ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_pow hc0, ENNReal.ofReal_natCast]

private theorem physical_rep (D : ClassDRationalDesign) {ρ contactLoss : ℝ}
    (W : ClassDTrial D.toClassDDesign ρ contactLoss) (M : ClassDTrial.MarkedFor D W)
    (c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hcompare : M.helperDetBound c₁ c₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ i : D.familyOf.ι,
      D.familyOf.Adm i → D.toClassDDesign.nativeScale i = n → ∀ h : ℂ,
        ‖h‖ ≤ Real.exp (-ρ * (n : ℝ)) →
        ‖Polynomial.aeval ((D.centre : ℂ) + h) (D.familyOf.Q i)‖ ≤
          Real.exp ((n : ℝ) ^ 2 * W.nodeExponent + C * n * logWindow n) * W.partition n i := by
  classical
  letI := W.modeFinite
  letI := W.space
  letI := W.measureSigmaFinite
  obtain ⟨B, hB, hc, hr, hcol⟩ := D.exists_nodeBound
  obtain ⟨C, hC, hfactor⟩ := physicalFactor_le_window D W M c₁ c₂ B hc₁ hc₂ hB
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp D.toClassDDesign.depth_le
  let K := 1 + |W.mass| + |W.countError|
  have hK : 0 ≤ K := by unfold K; positivity
  let C' := K * |Real.log (2 : ℝ)| + C
  refine ⟨C', by unfold C'; positivity, ?_⟩
  have hInt := Filter.eventually_all.2 (fun mode => W.modeTerm_integrable mode)
  filter_upwards [hInt, eventually_ge_atTop (D.stride * max r₀ M.start), eventually_ge_atTop 1]
    with n hnI hnr hn i hi hscale h hh
  have hni : 0 < n := hn
  have hnr' : max r₀ M.start ≤ i.1 := by
    rw [← hscale] at hnr
    exact Nat.le_of_mul_le_mul_left hnr D.toClassDDesign.stride_pos
  have hdepth := hr₀ i.1 ((le_max_left _ _).trans hnr')
  have hst : M.start ≤ i.1 := (le_max_right _ _).trans hnr'
  have hd := (D.toClassDDesign.deleted_card_le i hi).trans hdepth
  have hIg (L : Finset W.X) (hL : L.card ≤ W.count (W.modeOf i) n) :
      Integrable (unitGasTerm (k := W.count (W.modeOf i) n - L.card) W.point
        (fun x => Real.exp (-(n : ℝ) * W.cost x)) (fun x => Real.exp (-(n : ℝ) * W.atomCost x)) L)
        (Measure.pi fun _ => W.measure (W.modeOf i)) := by
    have H := (hnI (W.modeOf i) L hL).const_mul (∏ x ∈ L, Real.exp (-(n : ℝ) * W.atomCost x))
    unfold unitGasTerm
    simp only [mul_assoc]
    exact H
  let F := Real.exp ((n : ℝ) ^ 2 * W.nodeExponent + C * n * logWindow n)
  let Z := W.partition n i
  have hZ : 0 ≤ Z := W.partition_nonneg n i
  have hterm (T : Finset i.2) : ‖h ^ (i.2.card - T.card) * D.toClassDDesign.centralMinor i T‖ ≤ F * Z := by
    have HM := centralMinor_probe_le D W M c₁ c₂ hcompare i hi hst hni hscale hB hc hr hcol hd hIg T h hh
    have HF := hfactor i hi n hni hscale hst hd T
    dsimp only at HM HF
    rw [norm_mul, norm_pow, ← D.toClassDDesign.probeNodes_card i T]
    exact HM.trans (mul_le_mul_of_nonneg_right HF hZ)
  have hN := (chosen_counts_le W i hi (∅ : Finset i.2) hni hscale).2
  have hcount : (2 : ℝ) ^ i.2.card ≤ Real.exp (K * |Real.log (2 : ℝ)| * n * logWindow n) :=
    pow_le_exp_window (by norm_num) (abs_nonneg _)
      ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_logWindow n))) hN
  rw [eval_add_eq_sum_probes D.toClassDDesign i h]
  calc
    _ ≤ ∑ T ∈ (Finset.univ : Finset i.2).powerset, ‖h ^ (i.2.card - T.card) * D.toClassDDesign.centralMinor i T‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _T ∈ (Finset.univ : Finset i.2).powerset, F * Z := Finset.sum_le_sum fun T _ => hterm T
    _ = (2 : ℝ) ^ i.2.card * (F * Z) := by
      rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      push_cast
      rfl
    _ ≤ Real.exp (K * |Real.log (2 : ℝ)| * n * logWindow n) * (F * Z) :=
      mul_le_mul_of_nonneg_right hcount (mul_nonneg (Real.exp_pos _).le hZ)
    _ = _ := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      unfold C'
      ring

private theorem eventually_logWindow_le {C : ℝ} (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * n * logWindow n ≤ ε * (n : ℝ) ^ 2 := by
  filter_upwards [eventually_remainder_le C (C * (1 + Real.log 2)) 0 hε, eventually_ge_atTop 1] with n h hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := Real.log_le_log (show 0 < 1 + (n : ℝ) by positivity)
    (show 1 + (n : ℝ) ≤ 2 * n by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at hlog
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog) (mul_nonneg hC (by positivity))).trans ?_
  unfold logWindow at *
  linarith

/-- The exact opened displacement is bounded by the single weak gas of its
solved trial, with the native node exponent and a subquadratic prefactor. -/
theorem classD_opened_partition_rep (D : ClassDDesign) (ρ : ℝ) {contactLoss : ℝ}
    (W : ClassDTrial D ρ contactLoss) (carrier : ClassDCarrier D W) :
    ∃ κn An : ℕ → ℝ,
      (∀ n, 0 ≤ An n) ∧
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop, κn n ≤ W.nodeExponent + ε) ∧
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop, An n ≤ Real.exp (ε * (n : ℝ) ^ 2)) ∧
      ∀ᶠ n : ℕ in atTop, ∀ i : D.familyOf.ι,
        D.familyOf.Adm i → D.nativeScale i = n → ∀ h : ℂ,
        ‖h‖ ≤ Real.exp (-ρ * (n : ℝ)) →
        ‖Polynomial.aeval ((D.centre : ℂ) + h) (D.familyOf.Q i)‖ ≤
          Real.exp (κn n * (n : ℝ) ^ 2) * An n * W.partition n i := by
  cases carrier with
  | ofPhysical R W M c₁ c₂ hc₁ hc₂ hcompare =>
    obtain ⟨C, hC, hrep⟩ := physical_rep R W M c₁ c₂ hc₁ hc₂ hcompare
    refine ⟨fun _ => W.nodeExponent, fun n => Real.exp (C * n * logWindow n),
      fun _ => (Real.exp_pos _).le, fun ε hε => Filter.Eventually.of_forall fun _ => by linarith,
      fun ε hε => (eventually_logWindow_le hC hε).mono fun _ hn => Real.exp_le_exp.mpr hn, ?_⟩
    filter_upwards [hrep] with n hn i hi hs h hh
    rw [← Real.exp_add, mul_comm W.nodeExponent]
    exact hn i hi hs h hh

private theorem openedDisc_of_partition (D : ClassDDesign) (ρ : ℝ) {contactLoss : ℝ} (W : ClassDTrial D ρ contactLoss)
    (κn An : ℕ → ℝ) (hA0 : ∀ n, 0 ≤ An n)
    (hκ : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, κn n ≤ W.nodeExponent + ε)
    (hA : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, An n ≤ Real.exp (ε * (n : ℝ) ^ 2))
    (hrep : ∀ᶠ n : ℕ in atTop, ∀ i, D.familyOf.Adm i → D.nativeScale i = n →
      ∀ h : ℂ, ‖h‖ ≤ Real.exp (-ρ * (n : ℝ)) →
        ‖Polynomial.aeval ((D.centre : ℂ) + h) (D.familyOf.Q i)‖ ≤
          Real.exp (κn n * (n : ℝ) ^ 2) * An n * W.partition n i) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ i, D.familyOf.Adm i → D.nativeScale i = n →
      ∀ h : ℂ, ‖h‖ ≤ Real.exp (-ρ * (n : ℝ)) →
        ‖Polynomial.aeval ((D.centre : ℂ) + h) (D.familyOf.Q i)‖ ≤
          Real.exp (-(W.openedEnergy - contactLoss - ε) * (n : ℝ) ^ 2) := by
  intro ε hε
  letI := W.modeFinite
  letI := W.space
  letI := W.measureSigmaFinite
  obtain ⟨n₀, hrep₀⟩ := eventually_atTop.mp hrep
  let Δ : ℕ → D.familyOf.ι × ℂ → ℝ := fun _ u =>
    ‖Polynomial.aeval ((D.centre : ℂ) + u.2) (D.familyOf.Q u.1)‖
  let Dom (mode : W.Mode) (n : ℕ) (u : D.familyOf.ι × ℂ) : Prop :=
    n₀ ≤ n ∧ W.modeOf u.1 = mode ∧ D.familyOf.Adm u.1 ∧ D.nativeScale u.1 = n ∧
      ‖u.2‖ ≤ Real.exp (-ρ * (n : ℝ))
  have hm (mode : W.Mode) : ∀ᶠ n : ℕ in atTop, ∀ u, Dom mode n u →
      ‖Δ n u‖ ≤ Real.exp (-(W.openedEnergy - contactLoss - ε) * (n : ℝ) ^ 2) := by
    let applyB1 := @weak_duality_vector Unit Unit Unit _ _ _ _ (fun _ => W.X)
      (fun _ => W.space) (fun _ => W.measure mode) (fun _ => W.measureSigmaFinite mode)
      (fun _ _ => W.point) (fun _ _ => 1) (fun _ => W.cost) (fun _ => W.atomCost)
      (fun _ _ => W.mobile) (fun _ _ => ClassDTrial.mobileFinite W)
    have he := applyB1 (fun _ _ => 1)
      (fun _ => W.mass) (fun _ => W.level) (fun _ => W.deficit)
      (fun n _ => W.count mode n) (fun n _ => W.sites mode n) (W.weakHyp mode)
      Δ (Dom mode) κn An W.nodeExponent hκ hA hA0 (by
        intro n u hu
        rcases hu with ⟨h₀, hmode, hi, hn, hh⟩
        have hr := hrep₀ n h₀ u.1 hi hn u.2 hh
        change ‖Δ n u‖ ≤ _
        rw [show ‖Δ n u‖ = Δ n u from Real.norm_of_nonneg (norm_nonneg _)]
        simpa only [Δ, ClassDTrial.partition, hmode] using hr)
      ε hε
    change ∀ᶠ n : ℕ in atTop, ∀ u, Dom mode n u →
      ‖Δ n u‖ ≤ Real.exp (-(W.dual - W.nodeExponent - ε) * (n : ℝ) ^ 2) at he
    simpa only [W.dual_sub_nodeExponent_with_loss mode] using he
  have hAll := Filter.eventually_all.2 hm
  filter_upwards [hAll, eventually_ge_atTop n₀] with n hn h₀ i hi hs h hh
  have hu := hn (W.modeOf i) (i, h) ⟨h₀, rfl, hi, hs, hh⟩
  simpa only [Δ, Real.norm_of_nonneg (norm_nonneg _)] using hu

private theorem scaledDecayD_of_openedDisc (D : ClassDDesign) (ρ e : ℝ)
    (hdisc : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ i, D.familyOf.Adm i → D.nativeScale i = n →
      ∀ h : ℂ, ‖h‖ ≤ Real.exp (-ρ * (n : ℝ)) →
        ‖Polynomial.aeval ((D.centre : ℂ) + h) (D.familyOf.Q i)‖ ≤
          Real.exp (-(e - ε) * (n : ℝ) ^ 2)) :
    HasScaledDecayD D.familyOf D.nativeScale 2 e ρ := by
  apply CatalanCore.Decay.WeakDecay.hasScaledDecayD_of_uniform
  intro ε hε
  refine (hdisc ε hε).mono fun n hn u hu => ?_
  rcases hu with ⟨hi, hs, ha⟩
  have hnorm : ‖(u.2 : ℂ)‖ ≤ Real.exp (-ρ * (n : ℝ)) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using ha
  have h := hn u.1 hi hs (u.2 : ℂ) hnorm
  let f : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have hf := Polynomial.aeval_algHom_apply f (D.centre + u.2) (D.familyOf.Q u.1)
  change Polynomial.aeval ((↑(D.centre + u.2) : ℂ)) (D.familyOf.Q u.1) =
    (↑(D.familyOf.evalR u.1 (D.familyOf.const + u.2)) : ℂ) at hf
  rw [Complex.ofReal_add] at hf
  rwa [hf, Complex.norm_real] at h

private theorem classD_openedDisc_with_loss (D : ClassDDesign) (ρ : ℝ) {contactLoss : ℝ}
    (W : ClassDTrial D ρ contactLoss) (carrier : ClassDCarrier D W) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ i : D.familyOf.ι,
      D.familyOf.Adm i → D.nativeScale i = n → ∀ h : ℂ,
      ‖h‖ ≤ Real.exp (-ρ * (n : ℝ)) →
      ‖Polynomial.aeval ((D.centre : ℂ) + h) (D.familyOf.Q i)‖ ≤
        Real.exp (-(W.openedEnergy - contactLoss - ε) * (n : ℝ) ^ 2) := by
  obtain ⟨κn, An, hA0, hκ, hA, hrep⟩ := classD_opened_partition_rep D ρ W carrier
  exact openedDisc_of_partition D ρ W κn An hA0 hκ hA hrep

/-- B1 on the complex opened disc when a tail of the rounded charts has
arbitrarily small contact loss. Each tail uses the same signed energy. -/
theorem classD_openedDisc_approxH2 (D : ClassDDesign) (ρ energy mass : ℝ)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (tail : ∀ N, Nonempty (Σ W : ClassDTrial D ρ (mass * δ N),
      {carrier : ClassDCarrier D W // W.openedEnergy = energy})) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ i : D.familyOf.ι,
      D.familyOf.Adm i → D.nativeScale i = n → ∀ h : ℂ,
      ‖h‖ ≤ Real.exp (-ρ * (n : ℝ)) →
      ‖Polynomial.aeval ((D.centre : ℂ) + h) (D.familyOf.Q i)‖ ≤
        Real.exp (-(energy - ε) * (n : ℝ) ^ 2) := by
  intro ε hε
  have hlim : Tendsto (fun N => mass * δ N) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hδ
  obtain ⟨N, hN⟩ := Eventually.exists (hlim.eventually_lt_const (by positivity : 0 < ε / 2))
  obtain ⟨⟨W, carrier, henergy⟩⟩ := tail N
  filter_upwards [classD_openedDisc_with_loss D ρ W carrier (ε / 2) (by positivity)] with n hn i hi hs h hh
  refine (hn i hi hs h hh).trans (Real.exp_le_exp.mpr ?_)
  rw [henergy]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- B1 on the complex opened disc of the rationally recentered pencil. -/
theorem classD_openedDisc (D : ClassDDesign) (ρ : ℝ) (_hρ : 0 < ρ)
    (W : ClassDTrial D ρ) (carrier : ClassDCarrier D W) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ i : D.familyOf.ι,
      D.familyOf.Adm i → D.nativeScale i = n → ∀ h : ℂ,
      ‖h‖ ≤ Real.exp (-ρ * (n : ℝ)) →
      ‖Polynomial.aeval ((D.centre : ℂ) + h) (D.familyOf.Q i)‖ ≤
        Real.exp (-(W.openedEnergy - ε) * (n : ℝ) ^ 2) := by
  simpa only [sub_zero] using classD_openedDisc_with_loss D ρ W carrier

/-- The real restriction of the vanishing-loss estimate at the original energy. -/
theorem classD_hasScaledDecayD_approxH2 (D : ClassDDesign) (ρ energy mass : ℝ)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (tail : ∀ N, Nonempty (Σ W : ClassDTrial D ρ (mass * δ N),
      {carrier : ClassDCarrier D W // W.openedEnergy = energy})) :
    HasScaledDecayD D.familyOf D.nativeScale 2 energy ρ :=
  scaledDecayD_of_openedDisc D ρ energy (classD_openedDisc_approxH2 D ρ energy mass δ hδ tail)

/-- The real restriction feeds the existing native-scale decay interface. -/
theorem classD_hasScaledDecayD (D : ClassDDesign) (ρ : ℝ) (_hρ : 0 < ρ)
    (W : ClassDTrial D ρ) (carrier : ClassDCarrier D W) :
    HasScaledDecayD D.familyOf D.nativeScale 2 W.openedEnergy ρ := by
  refine classD_hasScaledDecayD_approxH2 D ρ W.openedEnergy 1 (fun _ => 0) tendsto_const_nhds (fun _ => ?_)
  rw [mul_zero]
  exact ⟨⟨W, carrier, rfl⟩⟩

/-- A design and its marked solved trial supply the carrier to B1. -/
theorem classD_openedDisc_of_design (D : ClassDRationalDesign) (ρ : ℝ) (hρ : 0 < ρ)
    (W : ClassDTrial D.toClassDDesign ρ) (M : ClassDTrial.MarkedFor D W) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ i : D.familyOf.ι,
      D.familyOf.Adm i → D.toClassDDesign.nativeScale i = n → ∀ h : ℂ,
      ‖h‖ ≤ Real.exp (-ρ * (n : ℝ)) →
      ‖Polynomial.aeval ((D.centre : ℂ) + h) (D.familyOf.Q i)‖ ≤
        Real.exp (-(W.openedEnergy - ε) * (n : ℝ) ^ 2) := by
  obtain ⟨carrier⟩ := classDCarrier_of_design D ρ W M
  exact classD_openedDisc D.toClassDDesign ρ hρ W carrier

end CatalanCore.Uniform.Decay.Class



