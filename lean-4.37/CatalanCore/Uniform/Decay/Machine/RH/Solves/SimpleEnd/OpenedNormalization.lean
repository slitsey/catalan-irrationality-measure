module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.OpenedFrame
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FrameAlgebra
@[expose] public section
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem openedActive_factor (k : Fin 6) (upper : Bool) (j : ℕ) (N κ : ℂ)
    (f G A w d₀ d₁ : ℂ → ℂ) (z g₀ g₁ φ : ℂ) (hG : G z = g₀+g₁)
    (hφ : φ = N/2*(g₁-g₀-A z)) :
    openedActive k upper j N κ f G A w d₀ d₁ z =
      (rowDilation j*openedMatrix (bandRight k) upper
        (AiryProof.upper ((airyScale j : ℂ)*f z)) (AiryProof.lower ((airyScale j : ℂ)*f z))*expPair φ (-φ)*
        (if upper then upperGauge k κ (w z) (d₀ z) (d₁ z) else lowerGauge k κ (w z) (d₀ z) (d₁ z))) *
      (expPair (N*g₀) (N*g₁)*activeFree k κ) := by
  have hc : expPair (N*g₀) (N*g₁)*
      (if upper then upperGauge k κ (w z) (d₀ z) (d₁ z) else lowerGauge k κ (w z) (d₀ z) (d₁ z)) =
      (if upper then upperGauge k κ (w z) (d₀ z) (d₁ z) else lowerGauge k κ (w z) (d₀ z) (d₁ z))*
        expPair (N*g₀) (N*g₁) := by
    cases upper <;> exact expPair_diagonal_commute _ _ _ _
  unfold openedActive
  rw [hG,exponentialGauge_split N g₀ g₁ (A z) φ hφ]
  calc
    _ = rowDilation j*openedMatrix (bandRight k) upper
        (AiryProof.upper ((airyScale j : ℂ)*f z)) (AiryProof.lower ((airyScale j : ℂ)*f z))*expPair φ (-φ)*
        (expPair (N*g₀) (N*g₁)*
          (if upper then upperGauge k κ (w z) (d₀ z) (d₁ z) else lowerGauge k κ (w z) (d₀ z) (d₁ z)))*activeFree k κ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hc]; simp only [Matrix.mul_assoc]

theorem outer_placed_side {P : Parameters} (C : Curve P) (k : Fin 6) (j : ℕ) (side : Bool) (x : ℝ) :
    Seams.outerSide C j side x = place (sheetPlacement k)
      (expPair ((P.n0*j : ℝ)*(if side then C.g (activeSecond k) x else star (C.g (activeSecond k) x)))
        ((P.n0*j : ℝ)*(if side then C.g (activeFirst k) x else star (C.g (activeFirst k) x)))*activeFree k (gapPhase C j))
      (expPair ((P.n0*j : ℝ)*(if side then C.g (passiveSheet k 0) x else star (C.g (passiveSheet k 0) x)))
        ((P.n0*j : ℝ)*(if side then C.g (passiveSheet k 1) x else star (C.g (passiveSheet k 1) x)))*spectatorFree k (gapPhase C j)) := by
  rw [← place_mul,placed_exp k (fun a => ((P.n0*j : ℝ) : ℂ)*(if side then C.g a x else star (C.g a x))),placed_free,
    Matrix.diagonal_mul_diagonal]
  simp only [Seams.outerSide,Seams.freePhase_eq_gapPhase_inv]

theorem EndDisc.openedLower_factor_boundary {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) (j : ℕ) (t : ℂ) (o : Offset P) {x : ℝ}
    (hx : (x : ℂ) ∈ Metric.ball (endpointCentre C k : ℂ) B.radius) :
    finiteOpenedLower E j t o x =
      place (sheetPlacement k)
        (rowDilation j*openedMatrix (bandRight k) false
          (AiryProof.upper ((airyScale j : ℂ)*E.f x)) (AiryProof.lower ((airyScale j : ℂ)*E.f x))*
          expPair (((P.n0*j : ℝ) : ℂ)/2*(star (C.g (activeFirst k) x)-star (C.g (activeSecond k) x)-star (E.A x)))
            (-(((P.n0*j : ℝ) : ℂ)/2*(star (C.g (activeFirst k) x)-star (C.g (activeSecond k) x)-star (E.A x))))*
          lowerGauge k (gapPhase C j) (physicalBandWeight P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ t x k)
            (endpointD k P o 0 x) (endpointD k P o 1 x)) (spectatorLower (gapPhase C j) k)*
      Seams.outerSide C j false x := by
  have hp := B.phases (x : ℂ) hx
  have hG : reflectedScalar E.G x = star (C.g (activeSecond k) x)+star (C.g (activeFirst k) x) := by
    simpa [reflectedScalar,add_comm] using congrArg star (hp.sum_eq (by simp)) |>.symm
  rw [outer_placed_side C k j false x,place_mul]
  unfold finiteOpenedLower
  apply congrArg₂ (place (sheetPlacement k))
  · exact openedActive_factor k false j _ _ _ _ _ _ _ _ x _ _ _ hG (by simp [reflectedScalar])
  · unfold openedSpectators
    have hH (a : Fin 2) : reflectedScalar (E.H a) x = star (C.g (passiveSheet k a) x) := by
      simpa [reflectedScalar] using congrArg star (hp.passive_eq a (by simp)) |>.symm
    dsimp only [Bool.false_eq_true,ite_false]
    rw [hH 0,hH 1]
    exact Matrix.mul_assoc _ _ _

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
