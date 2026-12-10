module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.PieceCheck
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Projection
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelPointSign
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.PieceFunctions
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.PieceProof
open Set MeasureTheory

theorem payload_value (q : CoefficientData×ℚ) (hv : (packedFactor q).valid=true) (u : ℂ) :
    Packed.polyValue (packedFactor q) u=(factorPayloadBall q).eval u := by
  rw [←KernelPoint.packedFactor_meaning]
  unfold Packed.polyValue KernelPoint.meaning
  rw [Packed.loadPolynomial_valid _ hv]

theorem payload_values {a h : ℚ} (ps : List (CoefficientData×ℚ)) (fs : List (ℝ→ℂ))
    (hf : List.Forall₂ (Ball.Encloses a h) (ps.map factorPayloadBall) fs)
    (hv : (ps.map packedFactor).all Kernel.Poly.valid=true)
    (t : ℝ) (ht : t∈Icc (a:ℝ) ((a+h:ℚ):ℝ)) (u : ℂ) (hu : ‖u‖=1)
    (he : (t:ℂ)=(a:ℂ)+(h:ℂ)/2+(h:ℂ)*(u+u⁻¹)/4) :
    List.Forall₂ (fun p z=>‖z-Packed.polyValue p u‖≤(p.radius:ℝ))
      (ps.map packedFactor) (fs.map (fun f=>f t)) := by
  induction ps generalizing fs with
  | nil => cases hf; exact .nil
  | cons p ps ih =>
    cases hf with
    | cons hp hs =>
      simp only [List.map_cons,List.all_cons,Bool.and_eq_true] at hv
      refine .cons ?_ (ih _ hs hv.2)
      rw [payload_value p hv.1]
      have hr : 0≤p.2 := (Packed.polyFacts_of_valid (packedFactor p) hv.1).radius_nonneg
      have hb := hp t ht u hu he
      simpa only [factorPayloadBall,packedFactor,max_eq_left hr] using hb

def signedNumerator (I : IntegralData) (negate : Bool) (t : ℝ) : ℂ :=
  if negate then -I.numerator t else I.numerator t
def signedPayloads (ps : List (CoefficientData×ℚ)) (negate : Bool) :=
  (if negate then [negativePayload] else [])++ps

theorem signedPayloads_enclose {a h : ℚ} (I : IntegralData) (ps : List (CoefficientData×ℚ))
    (hf : FactorProductEncloses a h (ps.map factorPayloadBall) I.numerator) (negate : Bool) :
    FactorProductEncloses a h ((signedPayloads ps negate).map factorPayloadBall) (signedNumerator I negate) := by
  cases negate
  · change FactorProductEncloses a h (ps.map factorPayloadBall) (fun t=>I.numerator t)
    exact hf
  · change FactorProductEncloses a h ((negativePayload::ps).map factorPayloadBall) (fun t=> -I.numerator t)
    exact negativePayload_factors hf

#print axioms payload_values

end CatalanCore.Uniform.Decay.Machine.Direct.PieceProof
