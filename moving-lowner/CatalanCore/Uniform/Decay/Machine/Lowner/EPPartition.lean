module
public import CatalanCore.Uniform.Decay.Machine.Lowner.GasDensity
public import CatalanCore.Decay.Confluent.Gas
public import CatalanCore.Uniform.Decay.Machine.Lowner.Instances
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class CatalanCore.Decay.Confluent
open CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false in
theorem epZ_eq_partition (D : ClassDRationalDesign) (pt : ℕ → ℝ) (Γ : Contour)
    (m : Mode D) (n : ℕ) (ρ : ℝ) :
    (ep D).Z pt (fun _ => Γ) (N D m) 1 n ρ =
      Real.exp (-(n : ℝ)^2*(frozen D).energy pt)*
      partitionZConf (κ := Fin 1) (P := Fin 1) (X := fun _ => Site) (((n : ℝ)^2)⁻¹)
        (fun _ => Γ.measure) (fun _ _ => Prod.fst) (fun _ _ => 1)
        (fun _ => continuumDensity D pt n) (fun _ => atomWeight D ρ n 0)
        (fun _ => count D m n) (fun _ => (ep D).sites pt n 0) (fun _ => ∅) := by
  have hsites : (ep D).sites pt n = fun _ => (ep D).sites pt n 0 := by
    funext k
    exact congrArg ((ep D).sites pt n) (Subsingleton.elim k 0)
  have hconf : (ep D).confSites pt n = fun _ => ∅ := funext (confSites_empty D pt n)
  have hV : (fun k s => Real.exp (-(n : ℝ)*(ep D).gasV pt k s)) =
      (fun _ : Fin 1 => continuumDensity D pt n) := by
    funext k s
    have hk : k=0 := Subsingleton.elim _ _
    subst k
    rfl
  have hA : (fun k s => (ep D).fugMod k s*Real.exp (-(n : ℝ)*(ep D).gasA ρ k s)) =
      (fun _ : Fin 1 => atomWeight D ρ n 0) := by
    funext k s
    have hk : k=0 := Subsingleton.elim _ _
    subst k
    rfl
  have hφ : (ep D).image=(fun (_ : Fin 1) (_ : Fin 1) => (Prod.fst : Site → ℂ)) := by
    funext p k s
    simp [EP.image,EP.maps,ep]
  have hc : (ep D).chargeR=(fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) := by
    funext p k
    simp [EP.chargeR,ep]
  have hE : (∑ p,((ep D).frozen p).energy pt)=(frozen D).energy pt := by
    change (∑ _ : Fin 1,(frozen D).energy pt)=(frozen D).energy pt
    simp
  have hN : (N D m) n=(fun _ : Fin 1 => count D m n) := rfl
  rw [EP.Z,hsites,hconf,hV,hA,hφ,hc,hE,hN]
  norm_num [Real.rpow_two]
  dsimp only [ep]
#print axioms epZ_eq_partition
end CatalanCore.Uniform.Decay.Machine.Lowner





