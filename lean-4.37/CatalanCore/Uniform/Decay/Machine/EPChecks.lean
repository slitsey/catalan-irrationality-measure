module

public import CatalanCore.Uniform.Decay.Machine.Cluster
public import CatalanCore.Uniform.Decay.Machine.EP

@[expose] public section

/-!# DF08 (trial): the structural checks of an EP, from the cluster root cover

`sitesCheck` certifies that every map `φ_pk` of the EP has no pole on the supports of the species' cosets,
by reusing `Cluster`'s ball cover of the roots of the denominator (Pellet count check, `clusterCover_sound`):
every root lies in a certified disc, and every disc is off every support interval. Hence the maps are
continuous, so bounded, on the (compact) supports, which bound the lattice sites.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign (ClosedFormComplexPolynomial)
open CatalanCore.Uniform.Decay.Machine.Eval

/-- The `CFP 0` of a coefficient list (low degree first): the computable form of `ratCFP` that the five EP
checks read from a presentation (`EPPresent`, definition node `EPComputable`). -/
def listCFP (l : List ℚ) : CFP 0 :=
  ⟨(List.range l.length).map fun i =>
    (⟨l.getD i 0, fun j => if j = none then i else 0⟩ : CandidateMonomial (CandidateKept 0)), []⟩

/-- A polynomial over `ℚ` as a closed-form polynomial in `z` (no parameters). -/
def ratCFP (p : Polynomial ℚ) : CFP 0 :=
  ⟨(List.range (p.natDegree + 1)).map fun i =>
    (⟨p.coeff i, fun j => if j = none then i else 0⟩ : CandidateMonomial (CandidateKept 0)), []⟩

/-- **`ListCFPEq`** (leaf of the definition node `EPComputable`). The list form and the polynomial form of a
presentation's coefficient list are the same polynomial. *Size: about 60 lines.* -/
def ListCFPEq : Prop :=
  ∀ (l : List ℚ) (x : Fin 0 → ℝ), (listCFP l).toPolynomial x = (ratCFP (listPoly l)).toPolynomial x

theorem foldl_max_range (a d : ℕ) : (List.range (d + 1)).foldl max a = max a d := by
  induction d with
  | zero => simp
  | succ d ih => rw [List.range_succ, List.foldl_append, ih]; simp

theorem ratCFP_zdeg (p : Polynomial ℚ) : (ratCFP p).zdeg = p.natDegree := by
  simp only [CFP.zdeg, ratCFP, List.append_nil, List.foldl_map]
  simpa using foldl_max_range 0 p.natDegree

theorem filter_range_eq (d k : ℕ) (hk : k < d + 1) :
    (List.range (d + 1)).filter (fun i => decide (i = k)) = [k] := by
  induction d with
  | zero => simp at hk; subst hk; simp
  | succ d ih =>
    rw [List.range_succ, List.filter_append]
    by_cases h : k = d + 1
    · subst h
      have : (List.range (d + 1)).filter (fun i => decide (i = d + 1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro i hi
        have := List.mem_range.mp hi
        simp; omega
      rw [this]; simp
    · have hk' : k < d + 1 := by omega
      rw [ih hk']
      simp [h]
      omega

theorem ratCFP_zCoeff (p : Polynomial ℚ) (k : ℕ) (hk : k < p.natDegree + 1) (x : Fin 0 → ℝ) :
    cpolyAt ((ratCFP p).zCoeff k) x 0 = ((p.coeff k : ℚ) : ℂ) := by
  have hf := filter_range_eq p.natDegree k hk
  simp [CFP.zCoeff, ratCFP, cpolyAt, List.filter_map, Function.comp_def, hf, CandidatePolynomial.eval,
    CandidatePolynomial.evalMonomial, Fintype.prod_option]
  exact fun h1 _ => absurd rfl h1

theorem ratCFP_toPolynomial (p : Polynomial ℚ) (x : Fin 0 → ℝ) :
    (ratCFP p).toPolynomial x = p.map (algebraMap ℚ ℂ) := by
  refine Polynomial.ext (fun k => ?_)
  rw [Polynomial.coeff_map]
  by_cases hk : k < p.natDegree + 1
  · rw [toPolynomial_coeff _ x k (by rw [ratCFP_zdeg]; exact hk), ratCFP_zCoeff p k hk]
    simp
  · have hk' : p.natDegree < k := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) hk']
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (toPolynomial_natDegree_le (ratCFP p) x) (by rw [ratCFP_zdeg]; exact hk'))]
    simp

/-! ## The sites check -/

/-- The disc is disjoint from the real interval `[a, b]`. -/
def discOffInterval (S : ℕ) (d : FBall) (a b : ℚ) : Bool :=
  decide ((d.rad : ℚ) < |(d.im : ℚ)|) || decide ((d.re : ℚ) + d.rad < a * S) ||
    decide (b * S < (d.re : ℚ) - d.rad)

theorem discOffInterval_sound {S : ℕ} (hS : 0 < S) {d : FBall} {a b : ℚ}
    (h : discOffInterval S d a b = true) {x : ℝ} (hxa : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ)) :
    ¬ d.Contains S (x : ℂ) := by
  intro hc
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  unfold FBall.Contains at hc
  have h1 := Complex.abs_re_le_norm ((x : ℂ) - d.cen S)
  have h2 := Complex.abs_im_le_norm ((x : ℂ) - d.cen S)
  simp only [Complex.sub_re, Complex.ofReal_re, FBall.cen_re, Complex.sub_im, Complex.ofReal_im,
    FBall.cen_im, zero_sub, abs_neg] at h1 h2
  unfold discOffInterval at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · have h' : (d.rad : ℝ) < |(d.im : ℝ)| := by exact_mod_cast h
    have : |(d.im : ℝ) / S| ≤ (d.rad : ℝ) / S := h2.trans hc
    rw [abs_div, abs_of_pos hS', div_le_div_iff_of_pos_right hS'] at this
    linarith
  · have h' : (d.re : ℝ) + d.rad < (a : ℝ) * S := by exact_mod_cast h
    have := (le_abs_self _).trans (h1.trans hc)
    rw [le_div_iff₀ hS'] at this
    have e : (x - (d.re : ℝ) / S) * S = x * S - d.re := by field_simp
    have hxs : (a : ℝ) * S ≤ x * S := mul_le_mul_of_nonneg_right hxa hS'.le
    nlinarith
  · have h' : (b : ℝ) * S < (d.re : ℝ) - d.rad := by exact_mod_cast h
    have := (neg_le_abs _).trans (h1.trans hc)
    rw [le_div_iff₀ hS'] at this
    have e : (x - (d.re : ℝ) / S) * S = x * S - d.re := by field_simp
    have hxs : x * S ≤ (b : ℝ) * S := mul_le_mul_of_nonneg_right hxb hS'.le
    nlinarith

/-- The denominator of a rational function as a closed-form polynomial. -/
noncomputable def RatFun.denomCFP (f : RatFun) : CFP 0 := ratCFP (RatFunc.denom f)

theorem RatFun.denomCFP_toPolynomial (f : RatFun) (x : Fin 0 → ℝ) :
    (f.denomCFP).toPolynomial x = f.denomC := ratCFP_toPolynomial _ x

/-- Every root of the denominator of `f` lies in a certified disc (Pellet count check, `clusterCover`), and
every disc is off every interval of `ivs`. -/
noncomputable def RatFun.offIntervals (S : ℕ) (st : Settings) (f : RatFun) (ivs : List (ℚ × ℚ)) : Bool :=
  let W := f.denomCFP
  let xs : Fin 0 → FBall := fun j => j.elim0
  let cs := clustersOf S st xs W
  clusterCover.check S xs W cs && cs.all fun cl => ivs.all fun iv => discOffInterval S cl.disc iv.1 iv.2

theorem RatFun.offIntervals_sound {S : ℕ} (hS : 0 < S) {st : Settings} {f : RatFun} {ivs : List (ℚ × ℚ)}
    (h : f.offIntervals S st ivs = true) {iv : ℚ × ℚ} (hiv : iv ∈ ivs) {x : ℝ} (hxa : (iv.1 : ℝ) ≤ x)
    (hxb : x ≤ (iv.2 : ℝ)) : f.denomC.eval (x : ℂ) ≠ 0 := by
  intro h0
  unfold RatFun.offIntervals at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hcov, hoff⟩ := h
  have hxs : ∀ j, ((fun j : Fin 0 => j.elim0 : Fin 0 → FBall) j).Contains S ((fun j : Fin 0 => (0 : ℝ)) j) :=
    fun j => j.elim0
  have hsound := clusterCover_sound hS (x := fun j : Fin 0 => (0 : ℝ)) hxs hcov
  rw [RatFun.denomCFP_toPolynomial] at hsound
  obtain ⟨cl, hcl, hcont⟩ := hsound.1 (x : ℂ) (by simpa [Polynomial.IsRoot] using h0)
  exact discOffInterval_sound hS (List.all_eq_true.mp (List.all_eq_true.mp hoff cl hcl) iv hiv) hxa hxb hcont

/-- The rational hull `(lower end of the first end's enclosure, upper end of the second end's enclosure)` of a
support interval, read from `Endpoint.encl enc` (DESIGN-TS4B-FEET A3); `none` if an end has no enclosure. For a
rational end the enclosure is the end itself, so for a support with rational ends the hull is the support. -/
def Endpoint.hull (enc : ℕ → Option RatInterval) (iv : Endpoint × Endpoint) : Option (ℚ × ℚ) :=
  (iv.1.encl enc).bind fun a => (iv.2.encl enc).map fun b => (a.lo, b.hi)

/-- The resolved interval lies in its hull. -/
theorem Endpoint.hull_sound {enc : ℕ → Option RatInterval} {pt : ℕ → ℝ} (hE : Endpoint.EnclSound enc pt)
    {iv : Endpoint × Endpoint} {h : ℚ × ℚ} (hh : Endpoint.hull enc iv = some h) :
    (h.1 : ℝ) ≤ iv.1.val pt ∧ iv.2.val pt ≤ (h.2 : ℝ) := by
  unfold Endpoint.hull at hh
  cases h1 : iv.1.encl enc with
  | none => simp [h1] at hh
  | some a =>
    cases h2 : iv.2.encl enc with
    | none => simp [h1, h2] at hh
    | some b =>
      simp only [h1, h2, Option.bind_some, Option.map_some, Option.some.injEq] at hh
      subst hh
      exact ⟨(Endpoint.contains_of_encl hE h1).1, (Endpoint.contains_of_encl hE h2).2⟩

/-- Every root of every map's denominator lies in a certified disc, off every support interval (read through
its hull) of every coset of the species the map acts on. -/
noncomputable def EP.mapsOffSupports (S : ℕ) (st : Settings) (ep : EP) (enc : ℕ → Option RatInterval) : Bool :=
  (List.finRange ep.nPl).all fun p => (List.finRange ep.nSp).all fun k =>
    match ep.maps p k with
    | none => true
    | some f =>
      ((ep.species k).cosets.flatMap (·.support)).all (fun iv => (Endpoint.hull enc iv).isSome) &&
        f.offIntervals S st (((ep.species k).cosets.flatMap (·.support)).filterMap (Endpoint.hull enc))

/-- The sites check (fixed precision). -/
noncomputable def EP.sitesCheck (ep : EP) (enc : ℕ → Option RatInterval) : Bool :=
  EP.mapsOffSupports (scaleOf 128) (Settings.ofBits 128) ep enc

theorem EP.mapsOffSupports_sound {S : ℕ} (hS : 0 < S) {st : Settings} {ep : EP} {enc : ℕ → Option RatInterval}
    (h : EP.mapsOffSupports S st ep enc = true) (p : Fin ep.nPl) (k : Fin ep.nSp) {f : RatFun}
    (hf : ep.maps p k = some f) {c : Coset} (hc : c ∈ (ep.species k).cosets) {iv : Endpoint × Endpoint}
    (hiv : iv ∈ c.support) (pt : ℕ → ℝ) (hE : Endpoint.EnclSound enc pt) {x : ℝ}
    (hxa : iv.1.val pt ≤ x) (hxb : x ≤ iv.2.val pt) :
    f.denomC.eval (x : ℂ) ≠ 0 := by
  unfold EP.mapsOffSupports at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at h
  have h1 := h p k
  simp only [hf, Bool.and_eq_true, List.all_eq_true] at h1
  obtain ⟨hsome, hoff⟩ := h1
  have hmem : iv ∈ (ep.species k).cosets.flatMap (·.support) := List.mem_flatMap.mpr ⟨c, hc, hiv⟩
  obtain ⟨hh, hhe⟩ : ∃ hh, Endpoint.hull enc iv = some hh := by
    cases hq : Endpoint.hull enc iv with
    | none => have := hsome iv hmem; simp [hq] at this
    | some hh => exact ⟨hh, rfl⟩
  obtain ⟨hl, hr⟩ := Endpoint.hull_sound hE hhe
  exact RatFun.offIntervals_sound hS hoff (List.mem_filterMap.mpr ⟨iv, hmem, hhe⟩) (hl.trans hxa) (hxb.trans hr)

/-- The atom check: no pole of the atom field of a coset lies on a support interval of the coset (read
through its hull), so the atom field is continuous on the supports (`EP.atomCheck_sound`). -/
noncomputable def EP.atomCheck (ep : EP) (enc : ℕ → Option RatInterval) : Bool :=
  (List.finRange ep.nSp).all fun k => (ep.species k).cosets.all fun c =>
    (c.support.all fun iv => (Endpoint.hull enc iv).isSome) &&
      c.atomField.Vpp.offIntervals (scaleOf 128) (Settings.ofBits 128)
        (c.support.filterMap (Endpoint.hull enc))

theorem EP.atomCheck_sound {ep : EP} {enc : ℕ → Option RatInterval} (h : ep.atomCheck enc = true)
    {k : Fin ep.nSp} {cs : Coset}
    (hcs : cs ∈ (ep.species k).cosets) {iv : Endpoint × Endpoint} (hiv : iv ∈ cs.support) (pt : ℕ → ℝ)
    (hE : Endpoint.EnclSound enc pt)
    {x : ℝ} (hxa : iv.1.val pt ≤ x) (hxb : x ≤ iv.2.val pt) : ∀ a ∈ cs.atomField.Vpp.poles, (x : ℂ) ≠ a := by
  intro a ha hxa'
  rw [RatFun.mem_poles_iff] at ha
  subst hxa'
  unfold EP.atomCheck at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at h
  have h1 := h k cs hcs
  simp only [Bool.and_eq_true, List.all_eq_true] at h1
  obtain ⟨hsome, hoff⟩ := h1
  obtain ⟨hh, hhe⟩ : ∃ hh, Endpoint.hull enc iv = some hh := by
    cases hq : Endpoint.hull enc iv with
    | none => have := hsome iv hiv; simp [hq] at this
    | some hh => exact ⟨hh, rfl⟩
  obtain ⟨hl, hr⟩ := Endpoint.hull_sound hE hhe
  exact RatFun.offIntervals_sound (scaleOf_pos 128) hoff (List.mem_filterMap.mpr ⟨iv, hiv, hhe⟩)
    (hl.trans hxa) (hxb.trans hr) ha

/-- The maps are continuous on the supports of the species. -/
theorem EP.image_continuousOn (ep : EP) (enc : ℕ → Option RatInterval) (h : ep.sitesCheck enc = true)
    (pt : ℕ → ℝ) (hE : Endpoint.EnclSound enc pt) (p : Fin ep.nPl)
    (k : Fin ep.nSp) (a b : ℕ) :
    ContinuousOn (fun x : ℝ => ep.image p k ((x : ℂ), a, b))
      (⋃ iv ∈ (ep.species k).cosets.flatMap (·.support), Set.Icc (iv.1.val pt) (iv.2.val pt)) := by
  have hS : 0 < scaleOf 128 := scaleOf_pos 128
  have hmo : EP.mapsOffSupports (scaleOf 128) (Settings.ofBits 128) ep enc = true := h
  have hmemU : ∀ x ∈ (⋃ iv ∈ (ep.species k).cosets.flatMap (·.support), Set.Icc (iv.1.val pt) (iv.2.val pt)),
      ∃ c ∈ (ep.species k).cosets, ∃ iv ∈ c.support, iv.1.val pt ≤ x ∧ x ≤ iv.2.val pt := by
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop] at hx
    obtain ⟨iv, hiv, hx1, hx2⟩ := hx
    obtain ⟨c, hc, hiv'⟩ := List.mem_flatMap.mp hiv
    exact ⟨c, hc, iv, hiv', hx1, hx2⟩
  unfold EP.image
  cases hm : ep.maps p k with
  | none => exact Complex.continuous_ofReal.continuousOn
  | some f =>
    have e : (fun x : ℝ => f.evalC (x : ℂ)) =
        fun x : ℝ => f.numC.eval (x : ℂ) / f.denomC.eval (x : ℂ) := funext fun x => f.evalC_eq (x : ℂ)
    show ContinuousOn (fun x : ℝ => f.evalC (x : ℂ)) _
    rw [e]
    refine ContinuousOn.div ?_ ?_ ?_
    · exact ((Polynomial.continuous _).comp Complex.continuous_ofReal).continuousOn
    · exact ((Polynomial.continuous _).comp Complex.continuous_ofReal).continuousOn
    · intro x hx
      obtain ⟨c, hc, iv, hiv, h1, h2⟩ := hmemU x hx
      exact EP.mapsOffSupports_sound hS hmo p k hm hc hiv pt hE h1 h2

theorem Coset.mem_sites {cs : Coset} {pt : ℕ → ℝ} {n : ℕ} {q : ℚ} (h : q ∈ cs.sites pt n) :
    ∃ iv ∈ cs.support, iv.1.val pt ≤ q ∧ (q : ℝ) ≤ iv.2.val pt := by
  by_cases hn : n = 0
  · simp [Coset.sites, hn] at h
  · simp only [Coset.sites, hn, ↓reduceIte, Finset.mem_filter] at h
    exact h.2

theorem EP.mem_sites {ep : EP} {pt : ℕ → ℝ} {m : ℕ} {k : Fin ep.nSp} {s : Site} (hs : s ∈ ep.sites pt m k) :
    ∃ c : Fin (ep.species k).cosets.length, ∃ q : ℚ, ∃ iv ∈ ((ep.species k).cosets.get c).support,
      s = (((q : ℝ) : ℂ), c.val, 0) ∧ iv.1.val pt ≤ q ∧ (q : ℝ) ≤ iv.2.val pt := by
  unfold EP.sites at hs
  simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_finRange, true_and, Finset.mem_image] at hs
  obtain ⟨c, q, hq, rfl⟩ := hs
  obtain ⟨iv, hiv, h1, h2⟩ := Coset.mem_sites hq
  exact ⟨c, q, iv, hiv, rfl, h1, h2⟩

/-- (atoms_bdd) Sites are bounded and the maps are bounded on them: the maps have no pole on the supports. -/
theorem EP.sites_bdd (ep : EP) (enc : ℕ → Option RatInterval) (h : ep.sitesCheck enc = true) (pt : ℕ → ℝ)
    (hE : Endpoint.EnclSound enc pt) :
    ∃ RΛ : ℝ, ∀ (m : ℕ) k s, s ∈ ep.sites pt m k → ∀ p, ‖ep.image p k s‖ ≤ RΛ := by
  have key : ∀ (p : Fin ep.nPl) (k : Fin ep.nSp), ∃ C : ℝ, ∀ x : ℝ, x ∈ (⋃ iv ∈ (ep.species k).cosets.flatMap
      (·.support), Set.Icc (iv.1.val pt) (iv.2.val pt)) → ‖ep.image p k ((x : ℂ), 0, 0)‖ ≤ C := by
    intro p k
    have hU : IsCompact (⋃ iv ∈ (ep.species k).cosets.flatMap (·.support), Set.Icc (iv.1.val pt) (iv.2.val pt)) :=
      (List.finite_toSet _).isCompact_biUnion fun iv _ => isCompact_Icc
    have hcont := EP.image_continuousOn ep enc h pt hE p k 0 0
    exact hU.exists_bound_of_continuousOn hcont
  choose C hC using key
  refine ⟨∑ p, ∑ k, |C p k|, fun m k s hs p => ?_⟩
  obtain ⟨c, q, iv, hiv, rfl, h1, h2⟩ := EP.mem_sites hs
  have hmem : ((q : ℝ)) ∈ ⋃ iv ∈ (ep.species k).cosets.flatMap (·.support), Set.Icc (iv.1.val pt) (iv.2.val pt) := by
    simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop]
    exact ⟨iv, List.mem_flatMap.mpr ⟨_, List.get_mem _ _, hiv⟩, h1, h2⟩
  have hb := hC p k _ hmem
  calc ‖ep.image p k (((q : ℝ) : ℂ), c.val, 0)‖ ≤ C p k := hb
    _ ≤ |C p k| := le_abs_self _
    _ ≤ ∑ k', |C p k'| :=
        Finset.single_le_sum (f := fun k' => |C p k'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    _ ≤ ∑ p', ∑ k', |C p' k'| :=
        Finset.single_le_sum (f := fun p' => ∑ k', |C p' k'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)

end CatalanCore.Uniform.Decay.Machine
