module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.PackedFactorPoint
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Factory
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open SolveAux Lowner.Integrals Lowner.Numbers.Enclosures.Sheet
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true
namespace KernelSigns

private theorem midpoint_norm {a h : ℚ} {b : Ball} {f : ℝ → ℂ}
    (hf : Ball.Encloses a h b f) (hh : 0≤h) :
    ‖f ((a+h/2 : ℚ) : ℝ)-b.eval Complex.I‖≤(b.rad : ℝ) := by
  apply hf
  · have hh' : 0≤(h : ℝ) := by exact_mod_cast hh
    constructor <;> push_cast <;> linarith
  · exact Complex.norm_I
  · simp only [Complex.inv_I,add_neg_cancel,mul_zero,zero_div,add_zero]
    push_cast
    ring

private theorem payload_point {a h : ℚ} (p : CoefficientData×ℚ) (f : ℝ → ℂ)
    (hf : Ball.Encloses a h (factorPayloadBall p) f) (hh : 0≤h)
    (hv : (packedFactor p).valid=true) :
    (toSheet (packedFactor p).pointDisk).Contains (f ((a+h/2 : ℚ) : ℝ)) := by
  have hr : 0≤p.2 := (Packed.polyFacts_of_valid (packedFactor p) hv).radius_nonneg
  change ‖f ((a+h/2 : ℚ) : ℝ)-Coefficients.normalizer (packedFactor p).point‖≤(p.2 : ℝ)
  rw [KernelPoint.packedFactor_point]
  have hm := midpoint_norm hf hh
  change ‖f ((a+h/2 : ℚ) : ℝ)-(factorPayloadBall p).eval Complex.I‖≤((max p.2 0 : ℚ) : ℝ) at hm
  simpa only [max_eq_left hr] using hm

private theorem payload_points {a h : ℚ} (ps : List (CoefficientData×ℚ)) (fs : List (ℝ → ℂ))
    (hs : List.Forall₂ (Ball.Encloses a h) (ps.map factorPayloadBall) fs) (hh : 0≤h)
    (hv : (ps.map packedFactor).all Kernel.Poly.valid=true) :
    List.Forall₂ (fun p z => (toSheet p.pointDisk).Contains z) (ps.map packedFactor)
      (fs.map (fun f => f ((a+h/2 : ℚ) : ℝ))) := by
  induction ps generalizing fs with
  | nil => cases hs; exact .nil
  | cons p ps ih =>
    cases hs with
    | cons hp hs =>
      simp only [List.map_cons,List.all_cons,Bool.and_eq_true] at hv
      exact .cons (payload_point p _ hp hh hv.1) (ih _ hs hv.2)

/-- The frozen kernel's own root/sign checks bind the actual radical of any
finite or infinity factor source. No external point Boolean is assumed. -/
theorem kernelPiece_pointSign (pc : PieceCertificate) (factors : RowFactorTriple) (I : IntegralData)
    (imaginary negate : Bool) (hf : FactorsEnclose pc.a pc.h factors I)
    (hc : (kernelPiece pc factors imaginary negate).check=true) : PointSign pc I := by
  let p := kernelPiece pc factors imaginary negate
  have hcheck := hc
  simp only [Kernel.Piece.check,Bool.and_eq_true,decide_eq_true_eq] at hcheck
  have hh : 0≤pc.h := by
    have hp : 0<p.h := by tauto
    exact hp.le
  have hvalid : (p.v::p.D++p.S++p.K).all Kernel.Poly.valid=true := by tauto
  have hvparts : p.v.valid=true ∧ p.D.all Kernel.Poly.valid=true ∧ p.S.all Kernel.Poly.valid=true := by
    simp only [List.all_cons,List.all_append,Bool.and_eq_true] at hvalid
    tauto
  have hv0 : pc.v.kernel.valid=true := hvparts.1
  have hv : (toSheet p.v.pointDisk).Contains (pc.v.eval Complex.I) := by
    dsimp only [p,kernelPiece,Kernel.Poly.pointDisk,toSheet,Disk.Contains]
    change ‖pc.v.eval Complex.I-Coefficients.normalizer pc.v.kernel.point‖≤(pc.v.kernel.radius : ℝ)
    rw [KernelPoint.packedV_point pc.v hv0]
    simp only [PackedV.kernel,sub_self,norm_zero,Rat.cast_zero,le_refl]
  obtain ⟨df,hdf,hdprod⟩ := hf.2.1
  obtain ⟨sf,hsf,hsprod⟩ := hf.2.2
  have hd := payload_points factors.2.1 df hdf hh hvparts.2.1
  have hs := payload_points factors.2.2 sf hsf hh hvparts.2.2
  have hd' : List.Forall₂ (fun d z => (toSheet d.pointDisk).Contains z) p.D
      (df.map (fun f => f ((pc.a+pc.h/2 : ℚ) : ℝ))) := by
    simpa only [p,kernelPiece] using hd
  have hs' : List.Forall₂ (fun d z => (toSheet d.pointDisk).Contains z) p.S
      (sf.map (fun f => f ((pc.a+pc.h/2 : ℚ) : ℝ))) := by
    simpa only [p,kernelPiece] using hs
  have he := sign_sound p (pc.v.eval Complex.I)
    (df.map (fun f => f ((pc.a+pc.h/2 : ℚ) : ℝ)))
    (sf.map (fun f => f ((pc.a+pc.h/2 : ℚ) : ℝ))) hv hd' hs' (check_of_piece p hc)
  rw [hdprod,(hsprod ((pc.a+pc.h/2 : ℚ) : ℝ)).2] at he
  simpa only [PointSign,p,kernelPiece] using he

#print axioms kernelPiece_pointSign
end KernelSigns
end CatalanCore.Uniform.Decay.Machine.Direct
