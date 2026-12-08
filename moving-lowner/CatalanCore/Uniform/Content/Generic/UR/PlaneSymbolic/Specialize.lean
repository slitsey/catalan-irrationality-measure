module

public import CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic.Encode
public import CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic.FieldHeld
public import CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic.FieldRead
public import CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic.Dominate
public import CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic.FrameRegression
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.Early
import all CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic.FieldHeld
import all CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic.FieldRead
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffinePoly
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.Windows
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.IndexBounds
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.Actual
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.Binding
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform.Early
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineWindowNative
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineRawWindow
import all CatalanCore.Uniform.Content.Generic.UR.ArmCountedWindowRead

/-!
# N6: the specialization theorem of the generic plane read

For every support-preserving `T` and every window of a live index, the encoded generic counts are
dominated, side by side, by the actual counts of the specialized design at `T` (design §2.5, §2.6,
§2.8).  The proof is "rank only drops under evaluation" (Lemma R) applied to the block, the
level-bordered block and the mass-bordered block of each window.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic

open HOL LownerAffinePoly Matrix

/-- The field of rational functions over `ℚ`, in which generic levels live. -/
abbrev PlaneL : Type := FractionRing (Polynomial ℚ)

noncomputable def planeIota : Polynomial ℚ →+* PlaneL := algebraMap (Polynomial ℚ) PlaneL

/-- Integer polynomials into `ℚ(X)`. -/
noncomputable def planePhi : Polynomial ℤ →+* PlaneL :=
  planeIota.comp (Polynomial.mapRingHom (Int.castRingHom ℚ))

theorem planeIota_injective : Function.Injective planeIota :=
  IsFractionRing.injective (Polynomial ℚ) PlaneL

theorem planePhi_injective : Function.Injective planePhi := by
  intro a b h
  have h1 : Polynomial.mapRingHom (Int.castRingHom ℚ) a = Polynomial.mapRingHom (Int.castRingHom ℚ) b :=
    planeIota_injective h
  exact Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _) h1

/-! ### Theorem S -/

/-- Theorem S, one block: the generic kernel is no larger than the kernel at `t`, and the generic
held count on every reduced line is at most the held count at `t` on the evaluated line. -/
theorem planeWindow_specialize {r c dg da : ℕ} (B : Matrix (Fin r) (Fin c) (Polynomial ℚ))
    (load : Fin c → Polynomial ℚ × Polynomial ℚ) (t : ℚ)
    (eg : (Fin dg → PlaneL) ≃ₗ[PlaneL] (B.map planeIota).mulVecLin.ker)
    (ea : (Fin da → ℚ) ≃ₗ[ℚ] (B.map (Polynomial.evalRingHom t)).mulVecLin.ker) :
    (lownerJointKernelMomentsField (B.map planeIota)
        (fun j => (planeIota (load j).1, planeIota (load j).2)) eg).length ≤
      (lownerJointKernelMomentsField (B.map (Polynomial.evalRingHom t))
        (fun j => ((load j).1.eval t, (load j).2.eval t)) ea).length ∧
    ∀ P Q : Polynomial ℚ,
      planeHeldLine (lownerJointKernelMomentsField (B.map planeIota)
          (fun j => (planeIota (load j).1, planeIota (load j).2)) eg) (-(planeIota P)) (planeIota Q) ≤
        planeHeldLine (lownerJointKernelMomentsField (B.map (Polynomial.evalRingHom t))
          (fun j => ((load j).1.eval t, (load j).2.eval t)) ea) (-(P.eval t)) (Q.eval t) := by
  have hRank := planeRank_map_le planeIota planeIota_injective (Polynomial.evalRingHom t) B
  refine ⟨?_, ?_⟩
  · rw [planeKernel_length_rank, planeKernel_length_rank]
    omega
  · intro P Q
    rw [planeHeldLine_rank, planeHeldLine_rank]
    let Baug : Matrix (Fin (r + 1)) (Fin c) (Polynomial ℚ) :=
      Matrix.of fun i j => Fin.snoc (α := fun _ : Fin (r + 1) => Polynomial ℚ) (fun k => B k j)
        ((-P) * (load j).1 + Q * (load j).2) i
    have h1 : planeLineAugment (B.map planeIota) (fun j => (planeIota (load j).1, planeIota (load j).2))
        (-(planeIota P)) (planeIota Q) = Baug.map planeIota := by
      ext i j
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp [planeLineAugment, Baug, map_add, map_mul, map_neg]
      · simp [planeLineAugment, Baug]
    have h2 : planeLineAugment (B.map (Polynomial.evalRingHom t))
        (fun j => ((load j).1.eval t, (load j).2.eval t)) (-(P.eval t)) (Q.eval t) =
        Baug.map (Polynomial.evalRingHom t) := by
      ext i j
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp [planeLineAugment, Baug]
      · simp [planeLineAugment, Baug]
    rw [h1, h2]
    have := planeRank_map_le planeIota planeIota_injective (Polynomial.evalRingHom t) Baug
    omega

#print axioms planeWindow_specialize

/-! ### Generic levels, decoded moments and lines -/

/-- The decoded symbolic moment `(mass, moment) / tag` of a tagged pair, in `ℚ(X)`. -/
noncomputable def planeDecode (v : AffineTaggedMoments) : PlaneL × PlaneL :=
  (planePhi v.2.1.poly / planePhi v.1.poly, planePhi v.2.2.poly / planePhi v.1.poly)

/-- The level `num/den` of a classified side, in `ℚ(X)`. -/
noncomputable def planeLevelOf (num den : LownerAffinePoly) : PlaneL :=
  planePhi (denote num) / planePhi (denote den)

/-- The generic level carrying the natural label `z` (level `0` for the label `0` and for every
non-label). -/
noncomputable def planeLevelAt (levels : List (LownerAffinePoly × LownerAffinePoly)) (z : ℚ) :
    PlaneL :=
  if z = 0 then 0 else
    match (if z.den = 1 ∧ 0 < z.num then levels[z.num.toNat - 1]? else none) with
    | some p => planeLevelOf p.1 p.2
    | none => 0

/-- The level-to-line map of the specialization at `t`: the reduced line of the generic level. -/
noncomputable def planeLineMap (levels : List (LownerAffinePoly × LownerAffinePoly)) (t : ℚ)
    (z : ℚ) : ℚ × ℚ :=
  planeReducedLine (planeLevelAt levels z) t

theorem planeLineMap_ne (levels : List (LownerAffinePoly × LownerAffinePoly)) (t z : ℚ) :
    (planeLineMap levels t z).1 ≠ 0 ∨ (planeLineMap levels t z).2 ≠ 0 :=
  planeReducedLine_ne _ _

theorem planeLineMap_zero (levels : List (LownerAffinePoly × LownerAffinePoly)) (t : ℚ) :
    planeLineMap levels t 0 = (0, 1) := by
  unfold planeLineMap planeLevelAt
  simp only [if_true]
  exact planeReducedLine_zero t

/-! ### Shape properties of the decoded moments -/

private theorem plane_normal_ne_zero {a : Normal} (h : a ≠ 0) : planePhi a.poly ≠ 0 := by
  intro h0
  apply h
  rw [← Normal.poly_eq_zero_iff]
  apply planePhi_injective
  rw [h0, map_zero]

private theorem plane_normal_eq_zero {a : Normal} (h : a = 0) : planePhi a.poly = 0 := by
  rw [h, Normal.poly_zero, map_zero]

theorem planeSymShape_zero_prop (ts : List AffineTaggedMoments)
    (h : planeSymShape ts = .zero) : ∀ v ∈ ts, planeDecode v = (0, 0) := by
  intro v hv
  unfold planeSymShape at h
  cases hf : ts.find? (fun t => t.2.1 != 0) with
  | some t => simp only [hf] at h; split_ifs at h
  | none =>
    simp only [hf] at h
    have hmass : v.2.1 = 0 := by
      have := List.find?_eq_none.mp hf v hv
      simpa using this
    by_cases hall : ts.all (fun t => t.2.2 == 0) = true
    · have hm : v.2.2 = 0 := by
        have := List.all_eq_true.mp hall v hv
        simpa using this
      simp only [planeDecode, plane_normal_eq_zero hmass, plane_normal_eq_zero hm, zero_div]
    · simp only [hall, if_false] at h
      cases h

theorem planeSymShape_infinity_prop (ts : List AffineTaggedMoments)
    (h : planeSymShape ts = .infinity) : 1 ≤ ts.length ∧ ∀ v ∈ ts, (planeDecode v).1 = 0 := by
  unfold planeSymShape at h
  cases hf : ts.find? (fun t => t.2.1 != 0) with
  | some t => simp only [hf] at h; split_ifs at h
  | none =>
    simp only [hf] at h
    by_cases hall : ts.all (fun t => t.2.2 == 0) = true
    · simp only [hall, if_true] at h
      cases h
    · refine ⟨?_, ?_⟩
      · rcases ts with _ | ⟨a, as⟩
        · exact absurd (by simp) hall
        · simp
      · intro v hv
        have hmass : v.2.1 = 0 := by
          have := List.find?_eq_none.mp hf v hv
          simpa using this
        simp only [planeDecode, plane_normal_eq_zero hmass, zero_div]

theorem planeSymShape_level_prop (ts : List AffineTaggedMoments) (num den : LownerAffinePoly)
    (h : planeSymShape ts = .level num den) :
    1 ≤ ts.length ∧ denote den ≠ 0 ∧
      ∀ v ∈ ts, (planeDecode v).2 = planeLevelOf num den * (planeDecode v).1 := by
  unfold planeSymShape at h
  cases hf : ts.find? (fun t => t.2.1 != 0) with
  | none =>
    simp only [hf] at h
    split_ifs at h
  | some t =>
    simp only [hf] at h
    have htmem : t ∈ ts := List.mem_of_find?_eq_some hf
    have htne : t.2.1 ≠ 0 := by
      have := List.find?_some hf
      simpa using this
    by_cases hall : ts.all (fun s => productsEqual s.2.2.1 t.2.1.1 t.2.2.1 s.2.1.1) = true
    · simp only [hall, if_true] at h
      injection h with h1 h2
      subst h1 h2
      have hta : planePhi t.2.1.poly ≠ 0 := plane_normal_ne_zero htne
      have hne1 : trim t.2.1.1 ≠ [] := by
        intro h0
        apply htne
        apply Subtype.ext
        rw [← t.2.1.property, h0]
        rfl
      have hden := planeLevelNormal_den_ne t.2.2.1 t.2.1.1 hne1
      have hd0 : denote (planeLevelNormal t.2.2.1 t.2.1.1).2 ≠ 0 := by
        intro h0
        exact hden (denote_zero_iff _ |>.mp h0)
      refine ⟨List.length_pos_of_mem htmem, hd0, ?_⟩
      intro v hv
      have e1 := (productsEqual_iff _ _ _ _).mp (List.all_eq_true.mp hall v hv)
      have e1' : planePhi v.2.2.poly * planePhi t.2.1.poly =
          planePhi t.2.2.poly * planePhi v.2.1.poly := by
        have := congrArg planePhi e1
        rw [map_mul, map_mul] at this
        exact this
      have e2 := planeLevelNormal_ratio t.2.2.1 t.2.1.1
      have e2' : planePhi (denote (planeLevelNormal t.2.2.1 t.2.1.1).1) * planePhi t.2.1.poly =
          planePhi t.2.2.poly * planePhi (denote (planeLevelNormal t.2.2.1 t.2.1.1).2) := by
        have := congrArg planePhi e2
        rw [map_mul, map_mul] at this
        exact this
      have hd : planePhi (denote (planeLevelNormal t.2.2.1 t.2.1.1).2) ≠ 0 := by
        intro h0
        apply hd0
        apply planePhi_injective
        rw [h0, map_zero]
      have key : planePhi v.2.2.poly * planePhi (denote (planeLevelNormal t.2.2.1 t.2.1.1).2) =
          planePhi (denote (planeLevelNormal t.2.2.1 t.2.1.1).1) * planePhi v.2.1.poly := by
        apply mul_left_cancel₀ hta
        calc planePhi t.2.1.poly * (planePhi v.2.2.poly *
              planePhi (denote (planeLevelNormal t.2.2.1 t.2.1.1).2))
            = (planePhi v.2.2.poly * planePhi t.2.1.poly) *
              planePhi (denote (planeLevelNormal t.2.2.1 t.2.1.1).2) := by ring
          _ = (planePhi t.2.2.poly * planePhi v.2.1.poly) *
              planePhi (denote (planeLevelNormal t.2.2.1 t.2.1.1).2) := by rw [e1']
          _ = planePhi v.2.1.poly * (planePhi t.2.2.poly *
              planePhi (denote (planeLevelNormal t.2.2.1 t.2.1.1).2)) := by ring
          _ = planePhi v.2.1.poly * (planePhi (denote (planeLevelNormal t.2.2.1 t.2.1.1).1) *
              planePhi t.2.1.poly) := by rw [e2']
          _ = planePhi t.2.1.poly * (planePhi (denote (planeLevelNormal t.2.2.1 t.2.1.1).1) *
              planePhi v.2.1.poly) := by ring
      by_cases hq0 : planePhi v.1.poly = 0
      · simp [planeDecode, planeLevelOf, hq0]
      · simp only [planeDecode, planeLevelOf]
        rw [div_mul_div_comm, div_eq_div_iff hq0 (mul_ne_zero hd hq0)]
        calc planePhi v.2.2.poly * (planePhi (denote (planeLevelNormal t.2.2.1 t.2.1.1).2) *
              planePhi v.1.poly)
            = (planePhi v.2.2.poly * planePhi (denote (planeLevelNormal t.2.2.1 t.2.1.1).2)) *
              planePhi v.1.poly := by ring
          _ = (planePhi (denote (planeLevelNormal t.2.2.1 t.2.1.1).1) * planePhi v.2.1.poly) *
              planePhi v.1.poly := by rw [key]
          _ = _ := by ring
    · simp only [hall, if_false] at h
      cases h

theorem planeSymShape_free_prop (ts : List AffineTaggedMoments)
    (h : planeSymShape ts = .free) : 2 ≤ ts.length := by
  unfold planeSymShape at h
  cases hf : ts.find? (fun t => t.2.1 != 0) with
  | none =>
    simp only [hf] at h
    split_ifs at h
  | some t =>
    simp only [hf] at h
    have htmem : t ∈ ts := List.mem_of_find?_eq_some hf
    by_cases hall : ts.all (fun s => productsEqual s.2.2.1 t.2.1.1 t.2.2.1 s.2.1.1) = true
    · simp only [hall, if_true] at h
      cases h
    · have hex : ∃ s ∈ ts, ¬ (productsEqual s.2.2.1 t.2.1.1 t.2.2.1 s.2.1.1 = true) := by
        by_contra hno
        push_neg at hno
        exact hall (List.all_eq_true.mpr hno)
      obtain ⟨s, hs, hsn⟩ := hex
      have hst : s ≠ t := by
        rintro rfl
        apply hsn
        rw [productsEqual_iff]
      rcases ts with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · exact absurd htmem (by simp)
      · simp only [List.mem_singleton] at htmem hs
        exact absurd (hs.trans htmem.symm) hst
      · simp

/-! ### The encoded side against the decoded moments (Lemma E) -/

private theorem plane_any_replicate_zero (n : ℕ) (f : ℚ × ℚ → Bool) (hf : f (0, 0) = false) :
    (List.replicate n ((0 : ℚ), (0 : ℚ))).any f = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, hf, ih]

private theorem plane_held_cons (a b z : ℚ) (n e : ℕ) :
    (⟨(a, b) :: List.replicate n (0, 0), e⟩ : LownerArmSide).held z =
      (n + 1) - (if b != z * a then 1 else 0) := by
  unfold LownerArmSide.held
  have h0 : (List.replicate n ((0 : ℚ), (0 : ℚ))).any (fun (a, b) => b != z * a) = false :=
    plane_any_replicate_zero n _ (by simp)
  simp [List.any_cons, h0]

private theorem plane_heldInf_cons (a b : ℚ) (n e : ℕ) :
    (⟨(a, b) :: List.replicate n (0, 0), e⟩ : LownerArmSide).heldInf =
      (n + 1) - (if a != 0 then 1 else 0) := by
  unfold LownerArmSide.heldInf
  have h0 : (List.replicate n ((0 : ℚ), (0 : ℚ))).any (fun (a, _) => a != 0) = false :=
    plane_any_replicate_zero n _ (by simp)
  simp [List.any_cons, h0]

private theorem plane_planeHeldLine_ge {K : Type} [Field K] (ms : List (K × K)) (μ ν : K) :
    ms.length - 1 ≤ planeHeldLine ms μ ν := by
  unfold planeHeldLine
  split_ifs <;> omega

private theorem plane_planeHeldLine_all {K : Type} [Field K] (ms : List (K × K)) (μ ν : K)
    (h : ∀ m ∈ ms, μ * m.1 + ν * m.2 = 0) : planeHeldLine ms μ ν = ms.length := by
  unfold planeHeldLine
  rw [if_neg]
  · rfl
  · rintro ⟨m, hm, hne⟩
    exact hne (h m hm)

theorem planeLevelAt_label (levels : List (LownerAffinePoly × LownerAffinePoly))
    (num den : LownerAffinePoly) (hlev : ∀ z ∈ levels, denote z.2 ≠ 0) (hden : denote den ≠ 0)
    (hm : ¬ num.isEmpty → ∃ z ∈ levels, productsEqual num z.2 z.1 den = true) :
    planeLevelAt levels ((planeSymLabel levels num den : ℕ) : ℚ) = planeLevelOf num den := by
  by_cases hne : num.isEmpty = true
  · have hnum : num = [] := List.isEmpty_iff.mp hne
    have hl : planeSymLabel levels num den = 0 := by simp [planeSymLabel, hne]
    rw [hl]
    simp only [Nat.cast_zero, planeLevelAt, if_true, planeLevelOf, hnum, denote, map_zero, zero_div]
  · have hne' : ¬ num.isEmpty := by simpa using hne
    obtain ⟨z, hz, hz2⟩ := hm hne'
    have hex : ∃ x ∈ levels, productsEqual num x.2 x.1 den = true := ⟨z, hz, hz2⟩
    have hlt : levels.findIdx (fun z => productsEqual num z.2 z.1 den) < levels.length :=
      List.findIdx_lt_length_of_exists hex
    have hsat := List.findIdx_getElem (xs := levels) (p := fun z => productsEqual num z.2 z.1 den)
      (w := hlt)
    set idx := levels.findIdx (fun z => productsEqual num z.2 z.1 den) with hidx
    have hlab : planeSymLabel levels num den = 1 + idx := by simp [planeSymLabel, hne', hidx]
    rw [hlab]
    have hz0 : ((1 + idx : ℕ) : ℚ) ≠ 0 := by positivity
    have hden' : ((1 + idx : ℕ) : ℚ).den = 1 := Rat.den_natCast _
    have hnum' : ((1 + idx : ℕ) : ℚ).num = ((1 + idx : ℕ) : ℤ) := Rat.num_natCast _
    have hget : levels[((1 + idx : ℕ) : ℚ).num.toNat - 1]? = some levels[idx] := by
      rw [hnum', Int.toNat_natCast, show 1 + idx - 1 = idx from by omega]
      exact List.getElem?_eq_getElem hlt
    have hpos : 0 < ((1 + idx : ℕ) : ℚ).num := by rw [hnum']; omega
    unfold planeLevelAt
    simp only [hz0, if_false, hden', hpos, and_self, if_true, hget]
    -- the matched level equals `num/den`
    have e1 := (productsEqual_iff _ _ _ _).mp hsat
    have e1' : planePhi (denote num) * planePhi (denote levels[idx].2) =
        planePhi (denote levels[idx].1) * planePhi (denote den) := by
      have := congrArg planePhi e1
      simpa only [map_mul] using this
    have hd2 : planePhi (denote levels[idx].2) ≠ 0 := by
      intro h0
      apply hlev _ (List.getElem_mem hlt)
      apply planePhi_injective
      rw [h0, map_zero]
    have hd1 : planePhi (denote den) ≠ 0 := by
      intro h0
      apply hden
      apply planePhi_injective
      rw [h0, map_zero]
    unfold planeLevelOf
    rw [div_eq_div_iff hd2 hd1]
    linear_combination -e1'

private theorem plane_held_zeros (n e : ℕ) (z : ℚ) :
    (⟨List.replicate n (0, 0), e⟩ : LownerArmSide).held z = n := by
  unfold LownerArmSide.held
  rw [plane_any_replicate_zero n _ (by simp)]
  simp

private theorem plane_heldInf_zeros (n e : ℕ) :
    (⟨List.replicate n (0, 0), e⟩ : LownerArmSide).heldInf = n := by
  unfold LownerArmSide.heldInf
  rw [plane_any_replicate_zero n _ (by simp)]
  simp

private theorem plane_held_free (k e : ℕ) (z : ℚ) :
    (⟨((1 : ℚ), (0 : ℚ)) :: ((1 : ℚ), (1 : ℚ)) :: List.replicate k (0, 0), e⟩ :
      LownerArmSide).held z = k + 1 := by
  unfold LownerArmSide.held
  by_cases hz : z = 0
  · subst hz
    simp [List.any_cons]
  · have h0 : (0 : ℚ) ≠ z := fun h => hz h.symm
    simp [List.any_cons, h0]

private theorem plane_heldInf_free (k e : ℕ) :
    (⟨((1 : ℚ), (0 : ℚ)) :: ((1 : ℚ), (1 : ℚ)) :: List.replicate k (0, 0), e⟩ :
      LownerArmSide).heldInf = k + 1 := by
  unfold LownerArmSide.heldInf
  simp [List.any_cons]

theorem planeEncode_spec (levels : List (LownerAffinePoly × LownerAffinePoly))
    (ts : List AffineTaggedMoments) (e : ℕ)
    (hlev : ∀ z ∈ levels, denote z.2 ≠ 0)
    (hmat : ∀ num den, planeSymShape ts = .level num den → ¬ num.isEmpty →
      ∃ z ∈ levels, productsEqual num z.2 z.1 den = true) :
    (planeSymEncode levels (planeSymSide ts e)).moments.length = (ts.map planeDecode).length ∧
    (planeSymEncode levels (planeSymSide ts e)).early = e ∧
    (∀ z : ℚ, (planeSymEncode levels (planeSymSide ts e)).held z ≤
      planeHeldLine (ts.map planeDecode) (-(planeLevelAt levels z)) 1) ∧
    (planeSymEncode levels (planeSymSide ts e)).heldInf ≤
      planeHeldLine (ts.map planeDecode) 1 0 := by
  have key : ∀ sh : PlaneSymShape, planeSymShape ts = sh →
      (planeSymEncode levels ⟨ts.length, e, sh⟩).moments.length = (ts.map planeDecode).length ∧
      (planeSymEncode levels ⟨ts.length, e, sh⟩).early = e ∧
      (∀ z : ℚ, (planeSymEncode levels ⟨ts.length, e, sh⟩).held z ≤
        planeHeldLine (ts.map planeDecode) (-(planeLevelAt levels z)) 1) ∧
      (planeSymEncode levels ⟨ts.length, e, sh⟩).heldInf ≤
        planeHeldLine (ts.map planeDecode) 1 0 := by
    intro sh hsh
    cases sh with
    | zero =>
      have hz := planeSymShape_zero_prop ts hsh
      have hG : ∀ (μ ν : PlaneL), ∀ m ∈ ts.map planeDecode, μ * m.1 + ν * m.2 = 0 := by
        intro μ ν m hm
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
        rw [hz v hv]
        simp
      refine ⟨by simp [planeSymEncode], rfl, fun z => ?_, ?_⟩
      · rw [plane_planeHeldLine_all _ _ _ (hG _ _)]
        simp only [planeSymEncode]
        rw [plane_held_zeros]
        simp
      · rw [plane_planeHeldLine_all _ _ _ (hG _ _)]
        simp only [planeSymEncode]
        rw [plane_heldInf_zeros]
        simp
    | level num den =>
      obtain ⟨hlen, hd0, hprop⟩ := planeSymShape_level_prop ts num den hsh
      have hm := hmat num den hsh
      refine ⟨?_, rfl, fun z => ?_, ?_⟩
      · simp only [planeSymEncode, List.length_cons, List.length_replicate, List.length_map]
        omega
      · simp only [planeSymEncode]
        rw [plane_held_cons]
        by_cases hz : ((planeSymLabel levels num den : ℕ) : ℚ) = z
        · subst hz
          rw [planeLevelAt_label levels num den hlev hd0 hm]
          rw [plane_planeHeldLine_all]
          · simp only [List.length_map]
            omega
          · intro m hmem
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hmem
            rw [hprop v hv]
            ring
        · have h1 : ((planeSymLabel levels num den : ℕ) : ℚ) != z * 1 := by
            simpa using hz
          have := plane_planeHeldLine_ge (ts.map planeDecode) (-(planeLevelAt levels z)) 1
          simp only [List.length_map] at this
          simp only [h1, if_true, List.length_map]
          omega
      · simp only [planeSymEncode]
        rw [plane_heldInf_cons]
        have := plane_planeHeldLine_ge (ts.map planeDecode) 1 0
        simp only [List.length_map] at this ⊢
        simp
        omega
    | infinity =>
      obtain ⟨hlen, hinf⟩ := planeSymShape_infinity_prop ts hsh
      refine ⟨?_, rfl, fun z => ?_, ?_⟩
      · simp only [planeSymEncode, List.length_cons, List.length_replicate, List.length_map]
        omega
      · simp only [planeSymEncode]
        rw [plane_held_cons]
        have := plane_planeHeldLine_ge (ts.map planeDecode) (-(planeLevelAt levels z)) 1
        simp only [List.length_map] at this ⊢
        simp
        omega
      · simp only [planeSymEncode]
        rw [plane_heldInf_cons, plane_planeHeldLine_all]
        · simp only [List.length_map]
          simp
          omega
        · intro m hmem
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hmem
          rw [hinf v hv]
          ring
    | free =>
      have hlen := planeSymShape_free_prop ts hsh
      refine ⟨?_, rfl, fun z => ?_, ?_⟩
      · simp only [planeSymEncode, List.length_cons, List.length_replicate, List.length_map]
        omega
      · simp only [planeSymEncode]
        rw [plane_held_free]
        have := plane_planeHeldLine_ge (ts.map planeDecode) (-(planeLevelAt levels z)) 1
        simp only [List.length_map] at this ⊢
        omega
      · simp only [planeSymEncode]
        rw [plane_heldInf_free]
        have := plane_planeHeldLine_ge (ts.map planeDecode) 1 0
        simp only [List.length_map] at this ⊢
        omega
  exact key _ rfl

/-! ### One side against its kernel (Lemma E + Theorem S) -/

theorem plane_heldLine_eq (s : LownerArmSide) (μ ν : ℚ) :
    s.heldLine μ ν = planeHeldLine s.moments μ ν := by
  rw [LownerArmSide.heldLine_eq]
  unfold planeHeldLine
  by_cases h : ∃ m ∈ s.moments, μ * m.1 + ν * m.2 ≠ 0 <;> simp [h]

private theorem plane_level_eq_aux (G : List (PlaneL × PlaneL)) (ζ : PlaneL) (P Q : Polynomial ℚ)
    (hQ' : planeIota Q ≠ 0) (hζ : ζ = planeIota P / planeIota Q) :
    planeHeldLine G (-ζ) 1 = planeHeldLine G (-(planeIota P)) (planeIota Q) := by
  have h := planeHeldLine_smul G (-ζ) 1 (planeIota Q) hQ'
  rw [← h]
  have hm : planeIota Q * ζ = planeIota P := by
    rw [hζ]
    field_simp
  rw [mul_neg, hm, mul_one]

/-- The heldLine of a generic level against `planeLineMap`: the reduced-line form of `H(z)`. -/
theorem planeHeldLine_level_eq (G : List (PlaneL × PlaneL)) (ζ : PlaneL) :
    planeHeldLine G (-ζ) 1 =
      planeHeldLine G (-(planeIota (planeReducedPair ζ).1)) (planeIota (planeReducedPair ζ).2) := by
  obtain ⟨hQ, -, -, hζ⟩ := planeReducedPair_spec ζ
  have hQ' : planeIota (planeReducedPair ζ).2 ≠ 0 :=
    (map_ne_zero_iff _ planeIota_injective).mpr hQ
  exact plane_level_eq_aux G ζ _ _ hQ' hζ

theorem plane_side_countLe {r c dg da : ℕ} (B : Matrix (Fin r) (Fin c) (Polynomial ℚ))
    (load : Fin c → Polynomial ℚ × Polynomial ℚ) (T : ℚ)
    (eg : (Fin dg → PlaneL) ≃ₗ[PlaneL] (B.map planeIota).mulVecLin.ker)
    (ea : (Fin da → ℚ) ≃ₗ[ℚ] (B.map (Polynomial.evalRingHom T)).mulVecLin.ker)
    (ts : List AffineTaggedMoments) (e0 : ℕ)
    (levels : List (LownerAffinePoly × LownerAffinePoly))
    (hlev : ∀ z ∈ levels, denote z.2 ≠ 0)
    (hmat : ∀ num den, planeSymShape ts = .level num den → ¬ num.isEmpty →
      ∃ z ∈ levels, productsEqual num z.2 z.1 den = true)
    (hG : ts.map planeDecode = lownerJointKernelMomentsField (B.map planeIota)
      (fun j => (planeIota (load j).1, planeIota (load j).2)) eg)
    (act : LownerArmSide)
    (hact : act.moments = lownerJointKernelMomentsField (B.map (Polynomial.evalRingHom T))
      (fun j => ((load j).1.eval T, (load j).2.eval T)) ea)
    (he : e0 ≤ act.early) :
    (planeSymEncode levels (planeSymSide ts e0)).moments.length ≤ act.moments.length ∧
    (planeSymEncode levels (planeSymSide ts e0)).early ≤ act.early ∧
    (∀ z : ℚ, (planeSymEncode levels (planeSymSide ts e0)).held z ≤
      act.heldLine (planeLineMap levels T z).1 (planeLineMap levels T z).2) ∧
    (planeSymEncode levels (planeSymSide ts e0)).heldInf ≤ act.heldInf := by
  obtain ⟨hlen, hearly, hheld, hinf⟩ := planeEncode_spec levels ts e0 hlev hmat
  obtain ⟨hS1, hS2⟩ := planeWindow_specialize B load T eg ea
  rw [hG] at hlen hheld hinf
  refine ⟨?_, ?_, fun z => ?_, ?_⟩
  · rw [hlen, hact]
    exact hS1
  · rw [hearly]
    exact he
  · refine (hheld z).trans ?_
    rw [planeHeldLine_level_eq, plane_heldLine_eq, hact]
    exact hS2 _ _
  · have h1 := hS2 (-1) 0
    simp only [map_neg, map_one, neg_neg, map_zero, Polynomial.eval_neg, Polynomial.eval_one,
      Polynomial.eval_zero] at h1
    refine hinf.trans ?_
    rw [← LownerArmSide.heldLine_zero_right act 1 one_ne_zero, plane_heldLine_eq, hact]
    exact h1

/-! ### Level table invariants -/

/-- A side that is the classification of some tagged moment list. -/
def PlaneSideOK (s : PlaneSymSide) : Prop :=
  ∃ (ts : List AffineTaggedMoments) (e : ℕ), s = planeSymSide ts e

private def planeLevelStep (seen : List (LownerAffinePoly × LownerAffinePoly)) (s : PlaneSymShape) :
    List (LownerAffinePoly × LownerAffinePoly) :=
  match s with
  | .level num den =>
    if num.isEmpty || seen.any (fun z => productsEqual num z.2 z.1 den) then seen
    else seen ++ [(num, den)]
  | _ => seen

private theorem planeSymLevels_eq (table : List (LownerArmReadKey × (PlaneSymSide × PlaneSymSide))) :
    planeSymLevels table =
      (table.flatMap fun e => [e.2.1.shape, e.2.2.shape]).foldl planeLevelStep [] := rfl

private theorem planeLevelStep_mem (seen : List (LownerAffinePoly × LownerAffinePoly)) (s : PlaneSymShape)
    (z : LownerAffinePoly × LownerAffinePoly) (hz : z ∈ planeLevelStep seen s) :
    z ∈ seen ∨ ∃ num den, s = .level num den ∧ z = (num, den) := by
  cases s with
  | level num den =>
    simp only [planeLevelStep] at hz
    split_ifs at hz
    · exact Or.inl hz
    · rcases List.mem_append.mp hz with h | h
      · exact Or.inl h
      · exact Or.inr ⟨num, den, rfl, List.mem_singleton.mp h⟩
  | zero => exact Or.inl hz
  | infinity => exact Or.inl hz
  | free => exact Or.inl hz

private theorem planeLevelStep_sub (seen : List (LownerAffinePoly × LownerAffinePoly)) (s : PlaneSymShape)
    (z : LownerAffinePoly × LownerAffinePoly) (hz : z ∈ seen) : z ∈ planeLevelStep seen s := by
  cases s with
  | level num den =>
    simp only [planeLevelStep]
    split_ifs
    · exact hz
    · exact List.mem_append_left _ hz
  | zero => exact hz
  | infinity => exact hz
  | free => exact hz

private theorem planeLevels_foldl_sub (ss : List PlaneSymShape)
    (seen : List (LownerAffinePoly × LownerAffinePoly)) (z : LownerAffinePoly × LownerAffinePoly)
    (hz : z ∈ seen) : z ∈ ss.foldl planeLevelStep seen := by
  induction ss generalizing seen with
  | nil => exact hz
  | cons s ss ih => exact ih _ (planeLevelStep_sub seen s z hz)

private theorem planeLevels_foldl_inv (P : LownerAffinePoly × LownerAffinePoly → Prop)
    (ss : List PlaneSymShape) (seen : List (LownerAffinePoly × LownerAffinePoly))
    (hseen : ∀ z ∈ seen, P z) (hss : ∀ num den, PlaneSymShape.level num den ∈ ss → P (num, den)) :
    ∀ z ∈ ss.foldl planeLevelStep seen, P z := by
  induction ss generalizing seen with
  | nil => exact hseen
  | cons s ss ih =>
    apply ih
    · intro z hz
      rcases planeLevelStep_mem seen s z hz with h | ⟨num, den, rfl, rfl⟩
      · exact hseen z h
      · exact hss num den List.mem_cons_self
    · intro num den hm
      exact hss num den (List.mem_cons_of_mem _ hm)

private theorem planeLevels_foldl_cover (ss : List PlaneSymShape)
    (seen : List (LownerAffinePoly × LownerAffinePoly)) (num den : LownerAffinePoly)
    (hne : ¬ num.isEmpty) (hm : PlaneSymShape.level num den ∈ ss) :
    ∃ z ∈ ss.foldl planeLevelStep seen, productsEqual num z.2 z.1 den = true := by
  induction ss generalizing seen with
  | nil => simp at hm
  | cons s ss ih =>
    rcases List.mem_cons.mp hm with h | h
    · subst h
      by_cases hany : seen.any (fun z => productsEqual num z.2 z.1 den) = true
      · obtain ⟨z, hz, hz2⟩ := List.any_eq_true.mp hany
        exact ⟨z, planeLevels_foldl_sub ss _ z (planeLevelStep_sub seen _ z hz), hz2⟩
      · refine ⟨(num, den), planeLevels_foldl_sub ss _ _ ?_, ?_⟩
        · simp only [planeLevelStep]
          have hne' : num.isEmpty = false := by simpa using hne
          simp only [hne', hany, Bool.false_or, Bool.false_eq_true, if_false]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        · rw [productsEqual_iff]
    · exact ih _ h

theorem planeSymLevels_den (table : List (LownerArmReadKey × (PlaneSymSide × PlaneSymSide)))
    (hok : ∀ e ∈ table, PlaneSideOK e.2.1 ∧ PlaneSideOK e.2.2) :
    ∀ z ∈ planeSymLevels table, denote z.2 ≠ 0 := by
  rw [planeSymLevels_eq]
  apply planeLevels_foldl_inv
  · intro z hz; simp at hz
  · intro num den hm
    obtain ⟨e, he, hs⟩ := List.mem_flatMap.mp hm
    have key : ∀ s : PlaneSymSide, PlaneSideOK s → s.shape = .level num den → denote den ≠ 0 := by
      rintro s ⟨ts, e0, rfl⟩ hsh
      exact (planeSymShape_level_prop ts num den hsh).2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with hs | hs
    · exact key _ (hok e he).1 hs.symm
    · exact key _ (hok e he).2 hs.symm

theorem planeSymLevels_cover (table : List (LownerArmReadKey × (PlaneSymSide × PlaneSymSide)))
    (e : LownerArmReadKey × (PlaneSymSide × PlaneSymSide)) (he : e ∈ table)
    (s : PlaneSymSide) (hs : s = e.2.1 ∨ s = e.2.2) (num den : LownerAffinePoly)
    (hsh : s.shape = .level num den) (hne : ¬ num.isEmpty) :
    ∃ z ∈ planeSymLevels table, productsEqual num z.2 z.1 den = true := by
  rw [planeSymLevels_eq]
  apply planeLevels_foldl_cover _ [] num den hne
  apply List.mem_flatMap.mpr
  refine ⟨e, he, ?_⟩
  rcases hs with rfl | rfl <;> simp [hsh]

/-! ### The generic table -/

private theorem plane_mapM_zip_mem {α β : Type} (f : α → Option β) (ks : List α) (rs : List β)
    (h : ks.mapM f = some rs) : ∀ e ∈ ks.zip rs, f e.1 = some e.2 := by
  induction ks generalizing rs with
  | nil => simp
  | cons a as ih =>
    obtain ⟨b, hb, bs, hbs, rfl⟩ : ∃ b, f a = some b ∧ ∃ bs, as.mapM f = some bs ∧ rs = b :: bs := by
      cases hfa : f a with
      | none => simp [List.mapM_cons, hfa] at h
      | some b =>
        cases hbs : as.mapM f with
        | none => simp [List.mapM_cons, hfa, hbs] at h
        | some bs =>
          simp [List.mapM_cons, hfa, hbs] at h
          exact ⟨b, rfl, bs, rfl, h.symm⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hb
    · exact ih bs hbs e he

private theorem plane_find_zip {α β : Type} [DecidableEq α] (f : α → Option β) (ks : List α)
    (rs : List β) (h : ks.mapM f = some rs) (k : α) (hk : k ∈ ks) :
    ∃ r, f k = some r ∧ (ks.zip rs).find? (fun e => decide (e.1 = k)) = some (k, r) := by
  induction ks generalizing rs with
  | nil => simp at hk
  | cons a as ih =>
    obtain ⟨b, hb, bs, hbs, rfl⟩ : ∃ b, f a = some b ∧ ∃ bs, as.mapM f = some bs ∧ rs = b :: bs := by
      cases hfa : f a with
      | none => simp [List.mapM_cons, hfa] at h
      | some b =>
        cases hbs : as.mapM f with
        | none => simp [List.mapM_cons, hfa, hbs] at h
        | some bs =>
          simp [List.mapM_cons, hfa, hbs] at h
          exact ⟨b, rfl, bs, rfl, h.symm⟩
    by_cases hak : a = k
    · subst hak
      exact ⟨b, hb, by simp⟩
    · have hk' : k ∈ as := by
        rcases List.mem_cons.mp hk with h | h
        · exact absurd h.symm hak
        · exact h
      obtain ⟨r, hr, hf⟩ := ih bs hbs hk'
      refine ⟨r, hr, ?_⟩
      simp only [List.zip_cons_cons, List.find?_cons, hak, decide_false]
      exact hf

private theorem plane_read_exact (ap : PlaneSymbolic.LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) :
    planeGenericRead ap (planeGenericKey ap i w) =
      (lownerAffineJointRead (PlaneSymbolic.affineRawWindowFrame ap i w)).map (fun (c, r) =>
        (planeSymSide c (PlaneSymbolic.affineRawWindowEarly ap i w
            ((PlaneSymbolic.armCountedWindowBounds i w).labels 0)
            ((PlaneSymbolic.armCountedWindowBounds i w).labels 1)),
          planeSymSide r (PlaneSymbolic.affineRawWindowEarly ap i w
            ((PlaneSymbolic.armCountedWindowBounds i w).labels 1)
            ((PlaneSymbolic.armCountedWindowBounds i w).labels 0)))) :=
  planeSymWindowRead_exact ap i w

private theorem plane_read_sides (ap : PlaneSymbolic.LownerAffineClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) (r : PlaneSymSide × PlaneSymSide)
    (h : planeGenericRead ap (planeGenericKey ap i w) = some r) :
    PlaneSideOK r.1 ∧ PlaneSideOK r.2 := by
  rw [plane_read_exact] at h
  obtain ⟨⟨c, rr⟩, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨⟨c, _, rfl⟩, ⟨rr, _, rfl⟩⟩

theorem planeGenericKeys_mem (ap : PlaneSymbolic.LownerAffineClass) (k : LownerArmReadKey)
    (hk : k ∈ planeGenericKeys ap) :
    ∃ i ∈ planeGenericIndices ap, ∃ w ∈ i.groups.windows, k = planeGenericKey ap i w := by
  unfold planeGenericKeys at hk
  rw [List.mem_eraseDups] at hk
  obtain ⟨i, hi, hk⟩ := List.mem_flatMap.mp hk
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hk
  exact ⟨i, hi, w, hw, rfl⟩

theorem planeGenericKeys_mem_of (ap : PlaneSymbolic.LownerAffineClass) (i : LownerFormulaIndex)
    (hi : i ∈ planeGenericIndices ap) (w : LownerFormulaWindow) (hw : w ∈ i.groups.windows) :
    planeGenericKey ap i w ∈ planeGenericKeys ap := by
  unfold planeGenericKeys
  rw [List.mem_eraseDups]
  exact List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨w, hw, rfl⟩⟩

theorem planeGenericTable_ok (ap : PlaneSymbolic.LownerAffineClass)
    (table : List (LownerArmReadKey × (PlaneSymSide × PlaneSymSide)))
    (h : planeGenericTable ap = some table) :
    ∀ e ∈ table, PlaneSideOK e.2.1 ∧ PlaneSideOK e.2.2 := by
  unfold planeGenericTable at h
  obtain ⟨reads, hreads, rfl⟩ := Option.map_eq_some_iff.mp h
  intro e he
  have hread := plane_mapM_zip_mem _ _ _ hreads e he
  obtain ⟨hk, -⟩ := List.of_mem_zip he
  obtain ⟨i, -, w, -, hkw⟩ := planeGenericKeys_mem ap e.1 hk
  rw [hkw] at hread
  exact plane_read_sides ap i w e.2 hread

/-! ### The actual window at `T` under `PreservesSupport` -/

private theorem plane_actual_bounds (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (M : TranslatedArmMode) (hM : M ∈ A.modes) (u : ℕ) (i : LownerFormulaIndex)
    (hi : i ∈ lownerLiveIndices (UR.lownerAffineClass A M u).geometry.lowerEnd
      (UR.lownerAffineClass A M u).geometry.upperEnd (UR.lownerAffineClass A M u).geometry.cuts [])
    (w : LownerFormulaWindow) (hw : w ∈ i.groups.windows)
    (t : ℚ) (hs : A.PreservesSupport t) :
    (UR.armCountedWindowBounds i w).lower ≤ (UR.armCountedWindowBounds i w).upper := by
  have hmc : M.Covers (A.specialize t).shifts := by
    rw [A.specialize_shifts t hs]
    exact hA.2.2.2.2.2.2 M hM
  have hg := congrArg (fun a : LownerArmClass => lownerLiveIndices a.lowerEnd a.upperEnd a.cuts [])
    (au_geometry_specialize A t hs M u)
  change lownerLiveIndices (lownerArmClass (A.specialize t) M u).lowerEnd
    (lownerArmClass (A.specialize t) M u).upperEnd (lownerArmClass (A.specialize t) M u).cuts [] = _ at hg
  apply au_live_bounds (A.specialize t) M u hmc i _ w hw
  rw [hg]
  exact hi

private theorem plane_actual_early_eq (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (M : TranslatedArmMode) (hM : M ∈ A.modes) (u : ℕ) (i : LownerFormulaIndex)
    (hi : i ∈ lownerLiveIndices (UR.lownerAffineClass A M u).geometry.lowerEnd
      (UR.lownerAffineClass A M u).geometry.upperEnd (UR.lownerAffineClass A M u).geometry.cuts [])
    (w : LownerFormulaWindow) (hw : w ∈ i.groups.windows) (t : ℚ) (hs : A.PreservesSupport t) :
    let ar := lownerArmClass (A.specialize t) M u
    let b := UR.armCountedWindowBounds i w
    let V := armCountedWindowDigit i w ar.periods ar.prefixes
    let early := armCountedWindowEarly i w
      ((UR.lownerAffineClass A M u).geometry.heads.map LownerArmHead.label)
    ((au_actualCount A M u i w t).columns.early, (au_actualCount A M u i w t).rows.early) =
      (lownerArmEarlyCount V early (b.labels 0) (b.labels 1),
        lownerArmEarlyCount V early (b.labels 1) (b.labels 0)) := by
  dsimp only
  let ar := lownerArmClass (A.specialize t) M u
  have h := congrArg (fun s : LownerArmWindowCount => (s.columns.early, s.rows.early))
    (armCountedWindow_count_eq i w ar.periods (ar.heads.map LownerArmHead.label) ar.prefixes
      (plane_actual_bounds A hA M hM u i hi w hw t hs))
  dsimp only at h
  have hEarly := congrArg (fun heads : List LownerArmHead =>
    armCountedWindowEarly i w (heads.map LownerArmHead.label))
    (affineCovers_heads A t hs M u).symm
  rw [hEarly] at h
  exact h

private theorem plane_early_le (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (M : TranslatedArmMode) (u : ℕ) (i : LownerFormulaIndex) (w : LownerFormulaWindow)
    (hUpper : (UR.armCountedWindowBounds i w).upper ≤
      ⌈(UR.lownerAffineClass A M u).geometry.upper /
        (UR.lownerAffineClass A M u).geometry.lowerEnd⌉₊)
    (t : ℚ) (hs : A.PreservesSupport t) (rows cols : List ℕ)
    (hr : ∀ j ∈ rows, j < (UR.armCountedWindowBounds i w).upper)
    (hc : ∀ j ∈ cols, j < (UR.armCountedWindowBounds i w).upper) :
    UR.affineRawWindowEarly (UR.lownerAffineClass A M u) i w rows cols ≤
      lownerArmEarlyCount
        (armCountedWindowDigit i w (lownerArmClass (A.specialize t) M u).periods
          (lownerArmClass (A.specialize t) M u).prefixes)
        (armCountedWindowEarly i w
          ((UR.lownerAffineClass A M u).geometry.heads.map LownerArmHead.label)) rows cols := by
  unfold UR.affineRawWindowEarly lownerArmEarlyCount
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro j hj hp
  have hjc := hc j hj
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hp ⊢
  refine ⟨?_, ?_⟩
  · -- the early bit
    unfold armCountedWindowEarly
    simp only [decide_eq_true_eq]
    exact hp.1
  · intro k hk
    have hkr := hr k hk
    have h0 := hp.2 k hk
    have hev := au_actual_entry_eval A hA M u i w hUpper k j hkr hjc t hs
    have hz : (au_poly (UR.affineRawWindowEntry (UR.lownerAffineClass A M u) i w k j)).eval t = 0 := by
      rw [h0]
      simp [au_poly]
    rw [hev] at hz
    exact (mul_eq_zero.mp hz).resolve_left (au_window_scale_ne_zero A M u)

/-! ### The window theorem (design §2.8) -/

private theorem plane_actualCount_weight (A : TranslatedArmAffineDesign) (M : TranslatedArmMode)
    (u : ℕ) (i : LownerFormulaIndex) (w : LownerFormulaWindow) (T : ℚ) :
    (au_actualCount A M u i w T).weight = w.weight := rfl

theorem planeGeneric_window_countLe (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (M : TranslatedArmMode) (hM : M ∈ A.modes) (u : ℕ) (i : LownerFormulaIndex)
    (hi : i ∈ planeGenericIndices (PlaneSymbolic.lownerAffineClass A M u))
    (w : LownerFormulaWindow) (hw : w ∈ i.groups.windows)
    (T : ℚ) (hT : A.PreservesSupport T)
    (table : List (LownerArmReadKey × (PlaneSymSide × PlaneSymSide)))
    (htable : planeGenericTable (PlaneSymbolic.lownerAffineClass A M u) = some table) :
    LownerArmCountLe (planeLineMap (planeSymLevels table) T)
      (lownerApplyWindowRead true w
        ((((planeSymEncodeTable table).find?
          fun e => decide (e.1 = planeGenericKey (PlaneSymbolic.lownerAffineClass A M u) i w)).map
            Prod.snd).getD (⟨[], 0⟩, ⟨[], 0⟩)))
      (au_actualCount A M u i w T) := by
  classical
  set ap := PlaneSymbolic.lownerAffineClass A M u with hap
  have hao : toOldClass ap = UR.lownerAffineClass A M u := lownerAffineClass_eq A M u
  have hi' : i ∈ lownerLiveIndices (UR.lownerAffineClass A M u).geometry.lowerEnd
      (UR.lownerAffineClass A M u).geometry.upperEnd
      (UR.lownerAffineClass A M u).geometry.cuts [] := by
    rw [← hao]
    exact hi
  have hok := planeGenericTable_ok ap table htable
  have hkey := planeGenericKeys_mem_of ap i hi w hw
  have htable' := htable
  unfold planeGenericTable at htable'
  obtain ⟨reads, hreads, htab⟩ := Option.map_eq_some_iff.mp htable'
  obtain ⟨r, hr, hfind⟩ := plane_find_zip (planeGenericRead ap) (planeGenericKeys ap) reads hreads
    (planeGenericKey ap i w) hkey
  have hfind' : table.find? (fun e => decide (e.1 = planeGenericKey ap i w)) =
      some (planeGenericKey ap i w, r) := by
    rw [← htab]
    exact hfind
  have hmem : (planeGenericKey ap i w, r) ∈ table := List.mem_of_find?_eq_some hfind'
  have hencfind : (planeSymEncodeTable table).find?
        (fun e => decide (e.1 = planeGenericKey ap i w)) =
      some (planeGenericKey ap i w, (planeSymEncode (planeSymLevels table) r.1,
        planeSymEncode (planeSymLevels table) r.2)) := by
    change (table.map fun e => (e.1, (planeSymEncode (planeSymLevels table) e.2.1,
      planeSymEncode (planeSymLevels table) e.2.2))).find? _ = _
    rw [List.find?_map]
    have hp : ((fun e : LownerArmReadKey × (LownerArmSide × LownerArmSide) =>
          decide (e.1 = planeGenericKey ap i w)) ∘
        fun e : LownerArmReadKey × (PlaneSymSide × PlaneSymSide) =>
          (e.1, (planeSymEncode (planeSymLevels table) e.2.1,
            planeSymEncode (planeSymLevels table) e.2.2))) =
        fun e => decide (e.1 = planeGenericKey ap i w) := rfl
    rw [hp, hfind']
    rfl
  rw [hencfind]
  simp only [Option.map_some, Option.getD_some]
  -- the symbolic read of the window
  rw [plane_read_exact] at hr
  obtain ⟨⟨cts, rts⟩, hread, hrdef⟩ := Option.map_eq_some_iff.mp hr
  subst hrdef
  set eC := PlaneSymbolic.affineRawWindowEarly ap i w
    ((PlaneSymbolic.armCountedWindowBounds i w).labels 0)
    ((PlaneSymbolic.armCountedWindowBounds i w).labels 1) with heC
  set eR := PlaneSymbolic.affineRawWindowEarly ap i w
    ((PlaneSymbolic.armCountedWindowBounds i w).labels 1)
    ((PlaneSymbolic.armCountedWindowBounds i w).labels 0) with heR
  have hF : PlaneSymbolic.affineRawWindowFrame ap i w =
      UR.affineRawWindowFrame (UR.lownerAffineClass A M u) i w := by
    rw [affineRawWindowFrame_eq, hao]
  rw [hF] at hread
  -- symbolic side: the generic moments are L-kernel moments
  have hWF := au_rawFrame_WF (UR.lownerAffineClass A M u) i w
  have hsound := lownerAffineJointRead_sound_hom (L := PlaneL) planePhi planePhi_injective
    _ (cts, rts) hread
  have hborder := planeBorderFrame_field planeIota
    (UR.affineRawWindowFrame (UR.lownerAffineClass A M u) i w) hWF
  obtain ⟨moments, hmom, dc, dr, ec, er, hmeq⟩ := lownerJointMomentsReference_kernelField
    ((au_core (au_border (UR.affineRawWindowFrame (UR.lownerAffineClass A M u) i w))).map planeIota)
    (fun j => (planeIota (au_bottomMass
        (au_border (UR.affineRawWindowFrame (UR.lownerAffineClass A M u) i w)).transpose j),
      planeIota (au_bottomValue
        (au_border (UR.affineRawWindowFrame (UR.lownerAffineClass A M u) i w)).transpose j)))
    (fun j => (planeIota (au_bottomMass
        (au_border (UR.affineRawWindowFrame (UR.lownerAffineClass A M u) i w)) j),
      planeIota (au_bottomValue
        (au_border (UR.affineRawWindowFrame (UR.lownerAffineClass A M u) i w)) j)))
  rw [hborder] at hmom
  have hmom' : lownerJointMomentsReferenceField
      ((UR.affineRawWindowFrame (UR.lownerAffineClass A M u) i w).mapValues
        (fun a : Normal => planePhi a.poly)) = some moments := hmom
  have hdec := Option.some.inj (hsound.symm.trans hmom')
  rw [hmeq] at hdec
  have hGc := congrArg Prod.fst hdec
  have hGr := congrArg Prod.snd hdec
  -- actual side
  have hBounds := plane_actual_bounds A hA M hM u i hi' w hw T hT
  have hUpper := au_actual_upper A hA M hM u i hi' w
  obtain ⟨dc', dr', ec', er', hact⟩ := au_actual_meaning A hA M u i w hBounds hUpper T hT
  have hActC := congrArg Prod.fst hact
  have hActR := congrArg Prod.snd hact
  -- early counts
  have hearly := plane_actual_early_eq A hA M hM u i hi' w hw T hT
  have hlt (j : ℕ) (k : ℕ) (hj : j ∈ (UR.armCountedWindowBounds i w).labels k) :
      j < (UR.armCountedWindowBounds i w).upper :=
    (((UR.armCountedWindowBounds i w).mem_labels k j hBounds).mp hj).1
  have heCo : eC ≤ (au_actualCount A M u i w T).columns.early := by
    have h1 := congrArg Prod.fst hearly
    simp only at h1
    rw [h1]
    have h2 := plane_early_le A hA M u i w hUpper T hT
      ((UR.armCountedWindowBounds i w).labels 0) ((UR.armCountedWindowBounds i w).labels 1)
      (fun j hj => hlt j 0 hj) (fun j hj => hlt j 1 hj)
    rw [heC, affineRawWindowEarly_eq, hao]
    exact h2
  have heRo : eR ≤ (au_actualCount A M u i w T).rows.early := by
    have h1 := congrArg Prod.snd hearly
    simp only at h1
    rw [h1]
    have h2 := plane_early_le A hA M u i w hUpper T hT
      ((UR.armCountedWindowBounds i w).labels 1) ((UR.armCountedWindowBounds i w).labels 0)
      (fun j hj => hlt j 1 hj) (fun j hj => hlt j 0 hj)
    rw [heR, affineRawWindowEarly_eq, hao]
    exact h2
  -- the level table
  have hlev := planeSymLevels_den table hok
  have hmatC : ∀ num den, planeSymShape cts = .level num den → ¬ num.isEmpty →
      ∃ z ∈ planeSymLevels table, productsEqual num z.2 z.1 den = true := by
    intro num den hsh hne
    exact planeSymLevels_cover table _ hmem (planeSymSide cts eC) (Or.inl rfl) num den hsh hne
  have hmatR : ∀ num den, planeSymShape rts = .level num den → ¬ num.isEmpty →
      ∃ z ∈ planeSymLevels table, productsEqual num z.2 z.1 den = true := by
    intro num den hsh hne
    exact planeSymLevels_cover table _ hmem (planeSymSide rts eR) (Or.inr rfl) num den hsh hne
  have HC := plane_side_countLe
    (au_core (au_border (UR.affineRawWindowFrame (UR.lownerAffineClass A M u) i w)))
    (fun j => (au_bottomMass
        (au_border (UR.affineRawWindowFrame (UR.lownerAffineClass A M u) i w)) j,
      au_bottomValue (au_border (UR.affineRawWindowFrame (UR.lownerAffineClass A M u) i w)) j))
    T ec ec' cts eC (planeSymLevels table) hlev hmatC hGc (au_actualCount A M u i w T).columns
    hActC heCo
  have HR := plane_side_countLe
    (au_core (au_border (UR.affineRawWindowFrame (UR.lownerAffineClass A M u) i w))).transpose
    (fun j => (au_bottomMass
        (au_border (UR.affineRawWindowFrame (UR.lownerAffineClass A M u) i w)).transpose j,
      au_bottomValue (au_border (UR.affineRawWindowFrame (UR.lownerAffineClass A M u) i w)).transpose j))
    T er er' rts eR (planeSymLevels table) hlev hmatR hGr (au_actualCount A M u i w T).rows
    hActR heRo
  obtain ⟨C1, C2, C3, C4⟩ := HC
  obtain ⟨R1, R2, R3, R4⟩ := HR
  exact ⟨(plane_actualCount_weight A M u i w T).symm, C1, R1, C2, R2, C3, R3, C4, R4,
    (au_actual_paired A hA M u i w T hT).symm⟩

/-- The generic window counts of an index, read from the encoded table. -/
def planeGenericCounts (ap : PlaneSymbolic.LownerAffineClass)
    (table : List (LownerArmReadKey × (PlaneSymSide × PlaneSymSide))) (i : LownerFormulaIndex) :
    List LownerArmWindowCount :=
  i.groups.windows.map fun w =>
    lownerApplyWindowRead true w
      ((((planeSymEncodeTable table).find?
        fun e => decide (e.1 = planeGenericKey ap i w)).map Prod.snd).getD (⟨[], 0⟩, ⟨[], 0⟩))

private theorem plane_forall2_map {α β γ : Type} (R : β → γ → Prop) (f : α → β) (g : α → γ)
    (l : List α) (h : ∀ x ∈ l, R (f x) (g x)) : List.Forall₂ R (l.map f) (l.map g) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih =>
    exact List.Forall₂.cons (h a List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

/-- Window by window, the encoded generic counts of an index are dominated by the actual counts
at `T` (design §2.8). -/
theorem planeGeneric_forall2 (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (M : TranslatedArmMode) (hM : M ∈ A.modes) (u : ℕ) (i : LownerFormulaIndex)
    (hi : i ∈ planeGenericIndices (PlaneSymbolic.lownerAffineClass A M u))
    (T : ℚ) (hT : A.PreservesSupport T)
    (table : List (LownerArmReadKey × (PlaneSymSide × PlaneSymSide)))
    (htable : planeGenericTable (PlaneSymbolic.lownerAffineClass A M u) = some table) :
    List.Forall₂ (LownerArmCountLe (planeLineMap (planeSymLevels table) T))
      (planeGenericCounts (PlaneSymbolic.lownerAffineClass A M u) table i)
      (i.groups.windows.map fun w => au_actualCount A M u i w T) := by
  unfold planeGenericCounts
  exact plane_forall2_map _ _ _ _ (fun w hw =>
    planeGeneric_window_countLe A hA M hM u i hi w hw T hT table htable)

#print axioms planeGeneric_window_countLe
#print axioms planeGeneric_forall2

end CatalanCore.Uniform.Content.Generic.UR.PlaneSymbolic
