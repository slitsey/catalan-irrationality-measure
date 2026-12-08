module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhasePartition
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseSigns

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase

open Complex Set Filter Topology Polynomial CoverAux Band NumbersAlgebra.PhaseChain
open CatalanCore.Uniform.Decay.Class
variable {D : ClassDRationalDesign}

/-- Algebraic facts at a cut block. All neighborhoods, gap patterns and phase
derivations are deliberately absent; the ordered-cut constructor derives them. -/
inductive CutFacts (n : NumbersAlgebra D) (iv : ℝ × ℝ) : Event → Prop where
  | charge (m : ℕ) (pole : Bool) (R : Polynomial ℝ) (heq : iv.1=iv.2)
      (ha : ∀ r∈n.data.roots,iv.1≠r) (hE : n.data.E=(X-C iv.1)^m*R) (hR : R.eval iv.1≠0)
      (hs : if pole then 0<chargeProduct n.data iv.1 else chargeProduct n.data iv.1<0) :
      CutFacts n iv (.charge m pole)
  | ordinary (heq : iv.1=iv.2) (hu : iv.1∈baseUncharged n.data) : CutFacts n iv .ordinary
  | band (a : ℤ) (up top : Bool) (A : ℚ) (right : Bool)
      (AL AR : ℚ) (sL sR old selected : Bool) (t : ℝ)
      (hi : iv∈n.intervals) (ht : t∈Ioo iv.1 iv.2)
      (hs : if up then 0<algebraicSine n.data a t else algebraicSine n.data a t<0)
      (hp : if top then algebraicParity n.data (stripLower a up) iv.2<0
        else 0<algebraicParity n.data (stripLower a up) iv.2)
      (hA : (A : ℝ)=1+nodeDensity n.data.e iv.1)
      (hside : (if right then (-1 : ℝ) else 1)=(if n.J ≤ iv.1 then -1 else 1))
      (hAL : (AL : ℝ)=1+nodeDensity n.data.e iv.1)
      (hAR : (AR : ℝ)=1+nodeDensity n.data.e iv.2)
      (hSL : (if sL then (1 : ℝ) else -1)=(if iv.1<n.J then 1 else -1))
      (hSR : (if sR then (1 : ℝ) else -1)=(if iv.2<n.J then 1 else -1))
      (hold : old=true ↔ n.oldBand=true ∧ iv=n.old)
      (hselected : old=true → if selected then n.J=iv.2 else n.J=iv.1) :
      CutFacts n iv (.band a up top A right AL AR sL sR old selected)

theorem CutFacts.span (n : NumbersAlgebra D) {iv : ℝ × ℝ} {e : Event} (h : CutFacts n iv e) : iv.1≤ iv.2 := by
  cases h with
  | charge _ _ _ heq => exact heq.le
  | ordinary heq => exact heq.le
  | band a up top A right AL AR sL sR old selected t hi => exact n.interval_order iv hi

theorem CutFacts.kind (n : NumbersAlgebra D) {iv : ℝ × ℝ} {e : Event} (h : CutFacts n iv e) :
    iv.1=iv.2 ∨ iv∈n.intervals := by
  cases h with
  | charge _ _ _ heq => exact Or.inl heq
  | ordinary heq => exact Or.inl heq
  | band a up top A right AL AR sL sR old selected t hi => exact Or.inr hi

theorem CutFacts.isBand (n : NumbersAlgebra D) {iv : ℝ × ℝ} {e : Event} (h : CutFacts n iv e)
    (hi : iv∈n.intervals) : e.isBand=true := by
  have hlr := NumbersAlgebra.PhaseChain.interval_positive n hi
  cases h with
  | charge _ _ _ heq => exact (ne_of_lt hlr heq).elim
  | ordinary heq => exact (ne_of_lt hlr heq).elim
  | band => rfl

theorem interval_right_lt_one (n : NumbersAlgebra D) {iv : ℝ × ℝ} (hi : iv∈n.intervals) : iv.2<1 := by
  rw [n.interval_layout] at hi
  rcases List.mem_append.mp hi with ho | hp
  · by_cases hb : n.oldBand=true
    · have he : iv=n.old := by simpa [hb] using ho
      rw [he]
      linarith [n.old_negative]
    · simp [hb] at ho
  · by_cases hb : n.openedProbe=true
    · have he : iv=n.probe := by simpa [hb] using hp
      rw [he]
      exact n.probe_order.2.2
    · simp [hb] at hp

theorem CutFacts.to_step (n : NumbersAlgebra D) (he : 1≤n.data.e)
    {iv : ℝ × ℝ} {e : Event} (h : CutFacts n iv e) {g q : Finset ℝ}
    (hl : (∀ᶠ x in 𝓝[<] iv.1,x∈gapCell n.data n.certificate n.J g) ∧
      iv.1∈closure (gapCell n.data n.certificate n.J g))
    (hr : (∀ᶠ x in 𝓝[>] iv.2,x∈gapCell n.data n.certificate n.J q) ∧
      iv.2∈closure (gapCell n.data n.certificate n.J q)) : StepFacts n g q iv e := by
  cases h with
  | charge m pole R heq ha hE hR hs =>
    exact StepFacts.charge m pole iv.1 R ha hE hR hs hl.1 (by simpa only [heq] using hr.1)
  | ordinary heq hu =>
    exact StepFacts.ordinary iv.1 hu hl.2 (by simpa only [heq] using hr.2)
  | band a up top A right AL AR sL sR old selected t hi ht hs hp hA hside hAL hAR hSL hSR hold hselected =>
    have hx1 := interval_right_lt_one n hi
    have hsNodes : Signs.RootOrder iv.2 [1,n.data.e] [true,true] :=
      List.Forall₂.cons hx1 (List.Forall₂.cons (hx1.trans_le he) List.Forall₂.nil)
    have hz := endpoint_exponential_im_zero n.data n.admissible.η_pos
      (n.certificate.endpoint_roots hi).2 hsNodes (by decide)
    exact StepFacts.band a up top A right AL AR sL sR old selected t hi ht hl.2 hr.2 hs hz hp
      hA hside hAL hAR hSL hSR hold hselected

structure OrderedFacts (n : NumbersAlgebra D) (bs : List (ℝ × ℝ)) (p : Plan bs.length) where
  order : bs.Pairwise (fun iv jv => iv.2 < jv.1)
  cut_set : endpoints bs=densityCuts n.data n.J
  bands_mem : ∀ iv∈n.intervals,iv∈bs
  samples : Fin (bs.length+1) → ℝ
  before : ∀ i,∀ iv∈bs.take i.val,iv.2<samples i
  after : ∀ i,∀ iv∈bs.drop i.val,samples i < iv.1
  baseline : ∀ i,(p.baselines i : ℝ)=1+nodeDensity n.data.e (samples i)
  side : ∀ i,(if p.left i then (1 : ℝ) else -1)=(if samples i<n.J then 1 else -1)
  cuts : ∀ i : Fin bs.length,CutFacts n (bs.get i) (p.events i)
  e_ge_one : 1≤n.data.e
  taylorCoefficients : List ℝ
  taylor_identity : n.data.N.comp (X+C 1)=Numbers.NamedPoints.coefficientPolynomial taylorCoefficients
  taylor_enclosed : List.Forall₂ (fun b c => b.Holds c) p.taylorBoxes taylorCoefficients

theorem OrderedFacts.span (n : NumbersAlgebra D) {bs : List (ℝ × ℝ)} {p : Plan bs.length}
    (h : OrderedFacts n bs p) : ∀ iv∈bs,iv.1≤ iv.2 := by
  intro iv hi
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hi
  rw [← hi]
  exact (h.cuts i).span n

#print axioms CutFacts.to_step

end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase
