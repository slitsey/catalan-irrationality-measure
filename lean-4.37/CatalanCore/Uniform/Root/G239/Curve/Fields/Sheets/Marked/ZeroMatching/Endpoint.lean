module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.ZeroMatching.Extremal
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.RepeatedFiber
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.SortedEndpoint
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.BoundaryReality
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem zeroMatching_cb_limits {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k,AnalyticOnNhd ℂ (r k) {z:ℂ | 0<z.im})
    (hrq : ∀ k z,0<z.im → d.G (r k z) z=0)
    (hri : ∀ z,0<z.im → z≠d.w → Function.Injective (fun k => r k z))
    (horder : ∀ x∈e.interval 2,(boundaryValue (r 2) x).re<(boundaryValue (r 3) x).re ∧
      (boundaryValue (r 3) x).re<(boundaryValue (r 1) x).re ∧
      (boundaryValue (r 1) x).re<(boundaryValue (r 0) x).re) :
    ∃ (v : Fin 4 → ℂ) (y : ℝ),
      (∀ i,d.G (v i) e.cb=0 ∧ (v i).im=0 ∧
        Tendsto (r i) (𝓝[{z:ℂ | 0<z.im}] (e.cb:ℂ)) (𝓝 (v i))) ∧
      (∀ i,v i=(y:ℂ) ↔ i=0 ∨ i=1) ∧ d.G y e.cb=0 ∧ d.Gy y e.cb=0 ∧
      (v 2).re<(v 3).re := by
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  have ha0 : e.cb≠0 := by linarith
  have ha1 : e.cb≠1 := by linarith
  have ham : e.cb≠-1 := by linarith
  have h0 : ∀ x∈Ioo (-1:ℝ) e.cb,x≠0 := by intro x hx he; rcases hx with ⟨hl,hu⟩; rw [he] at hu; linarith
  have hca : ∀ x∈Ioo (-1:ℝ) e.cb,x≠d.ca := by
    intro x hx he; have hh:=h.ca_between.1; rw [he] at hx; linarith [hx.2]
  obtain ⟨v,hv,hf⟩ := upper_roots_real_limit_factorization h e.cb ha0 ha1 ham r
    (fun i => (hra i).continuousOn) hrq hri
  haveI : NeBot (𝓝[Ioo (-1:ℝ) e.cb] e.cb) := right_nhdsWithin_Ioo_neBot ho1
  have hb (i : Fin 4) : Tendsto (fun x:ℝ => boundaryValue (r i) x)
      (𝓝[Ioo (-1:ℝ) e.cb] e.cb) (𝓝 (v i)) := by
    have hl : Tendsto (fun z:ℂ => (1:ℂ)*r i z)
        (𝓝[{z:ℂ | 0<z.im}] (e.cb:ℂ)) (𝓝 (v i)) := by simpa only [one_mul] using (hv i).2
    simpa only [one_mul] using boundary_profile_limit (S:=Ioo (-1:ℝ) e.cb) hl
      (fun x hx => exists_upper_boundary_germ h 2 (by simpa [Ends.interval] using hx) (h0 x hx) (r i) (hra i) (hrq i))
      (fun _ _ => continuousAt_const)
  have hre (i : Fin 4) : (v i).im=0 := by
    have hr := (show ∀ᶠ x in 𝓝[Ioo (-1:ℝ) e.cb] e.cb,x∈Ioo (-1:ℝ) e.cb from self_mem_nhdsWithin).mono
      (fun x hx => boundary_all_real_of_count_four_core h r hra hrq hri 2 hx (h0 x hx) (hca x hx) rfl i)
    exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp (hb i))
      (tendsto_const_nhds.congr' (hr.mono (fun x hx => hx.symm)))
  have hle (i j : Fin 4) (hij : ∀ x∈Ioo (-1:ℝ) e.cb,
      (boundaryValue (r i) x).re<(boundaryValue (r j) x).re) : (v i).re≤(v j).re := by
    apply le_of_tendsto_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (hb i))
      (Complex.continuous_re.continuousAt.tendsto.comp (hb j))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hij x hx).le
  obtain ⟨y,hy,hdy,hmax⟩ := h.rank_cb
  have hyy := ranked_double_is_simple_end h e.cb (by simp) y hy hdy
  have hd := h.degree (e.cb:ℂ) (by exact_mod_cast ha0) (by exact_mod_cast ha1) (by exact_mod_cast ham)
  have hp : d.GPolynomial e.cb≠0 := by intro he; rw [he,natDegree_zero] at hd; norm_num at hd
  have hl : (d.GPolynomial e.cb).coeff 4≠0 := by rw [←hd,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hp
  have hmaxv (i : Fin 4) : (v i).re≤y := by
    apply hmax
    have he : ((v i).re:ℂ)=v i := Complex.ext (by simp) (by simp only [Complex.ofReal_im,hre])
    rw [he]; exact (hv i).1
  have h23 := hle 2 3 (fun x hx => (horder x hx).1)
  have h31 := hle 3 1 (fun x hx => (horder x hx).2.1)
  have h10 := hle 1 0 (fun x hx => (horder x hx).2.2)
  have hpair := zeroMatching_maximum_double_pair hl v hf hre h23 h31 h10 y hmaxv
    (by simpa only [Polynomial.IsRoot.def,AlgebraicData.G] using hy)
    (by simpa only [Polynomial.IsRoot.def,AlgebraicData.Gy] using hdy)
    (by simpa only [AlgebraicData.Gyy] using hyy.1)
  have hneq : v 2≠v 3 := by
    intro he
    have hn : v 2≠(y:ℂ) := by intro hy2; have hh:=(hpair 2).mp hy2; omega
    have hsp := simple_end_other_roots_simple h e.cb (by simp) y hy hdy hn (hv 2).1
    exact hsp (by simpa only [Polynomial.IsRoot.def,AlgebraicData.Gy] using
      repeated_fiber_derivative hl v hf 2 3 (by decide) he)
  have hlt : (v 2).re<(v 3).re := lt_of_le_of_ne h23 (by
    intro he; exact hneq (Complex.ext he (by rw [hre,hre])))
  exact ⟨v,y,fun i => ⟨(hv i).1,hre i,(hv i).2⟩,hpair,hy,hdy,hlt⟩

#print axioms zeroMatching_cb_limits
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked


