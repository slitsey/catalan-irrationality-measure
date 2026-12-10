module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical.Evaluation
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open Polynomial
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem chart_horner_weighted (bases : Powers) (x u w : ℂ) (cs : List ℂ) (n : ℕ) :
    Program.horner (scalarOperations bases x) u ((cs.zipIdx n).map (fun ci => ci.1*w^(2*ci.2)))=
      w^(2*n)*Program.horner (scalarOperations bases x) (w^2*u) cs := by
  induction cs generalizing n with
  | nil => simp [Program.horner,scalar_integer]
  | cons c cs ih =>
    simp only [List.zipIdx_cons,List.map_cons,Program.horner]
    change c*w^(2*n)+u*Program.horner (scalarOperations bases x) u
      ((cs.zipIdx (n+1)).map (fun ci => ci.1*w^(2*ci.2)))=
      w^(2*n)*(c+(w^2*u)*Program.horner (scalarOperations bases x) (w^2*u) cs)
    rw [ih]
    rw [show 2*(n+1)=2*n+2 by omega,pow_add]
    ring

theorem chart_horner_map_mul (bases : Powers) (x u a : ℂ) (cs : List ℂ) :
    Program.horner (scalarOperations bases x) u (cs.map (fun c => a*c))=
      a*Program.horner (scalarOperations bases x) u cs := by
  induction cs with
  | nil => simp [Program.horner,scalar_integer]
  | cons c cs ih =>
    simp only [List.map_cons,Program.horner]
    change a*c+u*Program.horner (scalarOperations bases x) u (cs.map (fun c => a*c))=
      a*(c+u*Program.horner (scalarOperations bases x) u cs)
    rw [ih]
    ring

theorem scalar_weighted_homogeneous_evaluation (bases : Powers) (x Z Q Zi u : ℂ) (hQ : Q ≠ 0)
    (degree : ℕ) (cs : List (List ℂ)) (hcs : ∀ row ∈ cs, row.length≤degree+1)
    (hlen : cs.length≤5) :
    Program.horner (scalarOperations bases x) u
      ((homogeneous (scalarOperations bases x) Z Q degree cs).zipIdx.map (fun ci =>
        ci.1*(scalarPowers (scalarOperations bases x) Zi 8).getD (2*ci.2) 0))=
      Q^degree*Program.horner (scalarOperations bases x) (Zi^2*u)
        (cs.map (fun row => (hornerPolynomial row).eval (Z/Q))) := by
  let ds := homogeneous (scalarOperations bases x) Z Q degree cs
  have hds : ds.length≤5 := by simpa only [ds,homogeneous,List.length_map] using hlen
  have he : ∀ ci ∈ ds.zipIdx,
      ci.1*(scalarPowers (scalarOperations bases x) Zi 8).getD (2*ci.2) 0=ci.1*Zi^(2*ci.2) := by
    intro ci hci
    have hi := List.snd_lt_of_mem_zipIdx hci
    rw [scalar_scalarPowers bases x Zi 8 (2*ci.2) (by omega)]
  change Program.horner (scalarOperations bases x) u ((ds.zipIdx).map _)=_
  rw [List.map_congr_left he,chart_horner_weighted]
  simp only [Nat.mul_zero,pow_zero,one_mul]
  dsimp only [ds]
  rw [scalar_homogeneous_evaluation bases x Z Q hQ degree cs hcs]
  simpa only [List.map_map,Function.comp_def] using
    chart_horner_map_mul bases x (Zi^2*u) (Q^degree) (cs.map (fun row => (hornerPolynomial row).eval (Z/Q)))

#print axioms scalar_weighted_homogeneous_evaluation
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source