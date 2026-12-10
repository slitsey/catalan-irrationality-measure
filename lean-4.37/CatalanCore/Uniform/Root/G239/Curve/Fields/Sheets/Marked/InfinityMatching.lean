module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.InfinityFactorized
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.InfinityOrder
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OrderedResidues
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.DoubleFiber
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryRoots
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Polynomial Bornology CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem infinity_residue_separation {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) : 0 < AlgebraicData.a1 P ∧ AlgebraicData.a1 P < AlgebraicData.beta P := by
  have hn : (0 : ℝ) < P.n0 := by exact_mod_cast h.n_pos
  have hb : (0 : ℝ) < P.b0 := by exact_mod_cast h.positive_parameters.1
  have hq : (0 : ℝ) < P.q0 := by exact_mod_cast h.positive_parameters.2.1
  have hg : 2*(P.g0 : ℝ) < P.n0 := by exact_mod_cast h.positive_parameters.2.2.2
  have ha : 0 < AlgebraicData.a1 P := by unfold AlgebraicData.a1; apply div_pos _ hn; positivity
  have he : AlgebraicData.beta P-AlgebraicData.a1 P=((P.n0 : ℝ)-2*P.g0)/P.n0 := by
    unfold AlgebraicData.beta AlgebraicData.b1 AlgebraicData.b2 AlgebraicData.a1
    field_simp [ne_of_gt hn]
    <;> ring
  have hh : 0 < AlgebraicData.beta P-AlgebraicData.a1 P := by rw [he]; exact div_pos (by linarith) hn
  exact ⟨ha,by linarith⟩

theorem sorted_infinity_marks {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ i, AnalyticOnNhd ℂ (r i) {z | 0 < z.im})
    (hrq : ∀ i z, 0 < z.im → d.G (r i z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z))
    (hs : ∀ x < e.uL, StrictMono (fun i => (boundaryValue (r i) x).re)) :
    ∀ i, Tendsto (fun z : ℂ => z*r i z) (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im})
      (𝓝 (((![0,-AlgebraicData.a1 P,-AlgebraicData.beta P,-AlgebraicData.beta P] : Fin 4 → ℝ) i : ℝ) : ℂ)) := by
  classical
  obtain ⟨c,hc,hf⟩ := infinity_residues_factorized h r (fun i => (hra i).continuousOn) hrq hri
  have hn : P.n0 ≠ 0 := Nat.ne_of_gt h.n_pos
  have hvals (i : Fin 4) := infinity_residue_values d hn (hc i).1
  have him (i : Fin 4) : (c i).im=0 := by rcases hvals i with he|he|he <;> simp [he]
  have h0 (x : ℝ) (hx : x < e.uL) : x ≠ 0 := by have ho := e.order.1; intro he; rw [he] at hx; linarith
  have hanti := infinity_residues_antitone r c e.uL (fun i => (hc i).2)
    (fun i x hx => exists_upper_boundary_germ h 0 hx (h0 x hx) (r i) (hra i) (hrq i)) hs
  have hv (i : Fin 4) : (c i).re=0 ∨ (c i).re= -AlgebraicData.a1 P ∨ (c i).re= -AlgebraicData.beta P := by
    rcases hvals i with he|he|he
    · left; simpa only [he,Complex.zero_re]
    · right; left; simp only [he,Complex.neg_re,Complex.ofReal_re]
    · right; right; simp only [he,Complex.neg_re,Complex.ofReal_re]
  have hex (z : ℂ) (hz : (d.infinityPolynomial 0).IsRoot z) : ∃ i, c i=z := by
    rw [hf] at hz
    obtain ⟨i,_,hi⟩ := (Polynomial.isRoot_prod Finset.univ (fun i => X-C (c i)) z).mp hz
    refine ⟨i,?_⟩
    have hh : z-c i=0 := by simpa only [Polynomial.IsRoot.def,eval_sub,eval_X,eval_C] using hi
    exact (sub_eq_zero.mp hh).symm
  have hz : ∃ i, (c i).re=0 := by
    obtain ⟨i,hi⟩ := hex 0 (by change (d.infinityPolynomial 0).eval 0=0; rw [infinity_polynomial_at_zero d hn]; ring)
    exact ⟨i,by simp only [hi,Complex.zero_re]⟩
  have ha : ∃ i, (c i).re= -AlgebraicData.a1 P := by
    obtain ⟨i,hi⟩ := hex (-(AlgebraicData.a1 P : ℂ))
      (by change (d.infinityPolynomial 0).eval (-(AlgebraicData.a1 P : ℂ))=0; rw [infinity_polynomial_at_zero d hn]; ring)
    exact ⟨i,by simp only [hi,Complex.neg_re,Complex.ofReal_re]⟩
  have hbeta : (Finset.univ.filter (fun i => (c i).re= -AlgebraicData.beta P)).card=2 := by
    have he (i : Fin 4) : (c i).re= -AlgebraicData.beta P ↔ c i= -(AlgebraicData.beta P : ℂ) := by
      constructor
      · intro hi; apply Complex.ext <;> simp only [hi,him,Complex.neg_re,Complex.ofReal_re,Complex.neg_im,Complex.ofReal_im,neg_zero]
      · intro hi; simp only [hi,Complex.neg_re,Complex.ofReal_re]
    simp_rw [he]
    exact double_root_fiber_card (L := 1) one_ne_zero c
      (by simpa only [Polynomial.C_1,one_mul] using hf)
      h.local_infinity.1 h.local_infinity.2.1 h.local_infinity.2.2.2.1
  have hsep := infinity_residue_separation h
  have hvec := antitone_three_value_vector (fun i => (c i).re) hanti
    (-AlgebraicData.a1 P) (-AlgebraicData.beta P) (by linarith [hsep.1]) (by linarith [hsep.2]) hv hz ha hbeta
  intro i
  have he : c i= (((![0,-AlgebraicData.a1 P,-AlgebraicData.beta P,-AlgebraicData.beta P] : Fin 4 → ℝ) i : ℝ) : ℂ) := by
    apply Complex.ext
    · simpa only [Complex.ofReal_re] using congrFun hvec i
    · simp only [him,Complex.ofReal_im]
  simpa only [he] using (hc i).2

#print axioms infinity_residue_separation
#print axioms sorted_infinity_marks
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
