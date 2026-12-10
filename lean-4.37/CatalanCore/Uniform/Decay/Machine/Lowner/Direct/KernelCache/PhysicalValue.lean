module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.Data
public import Mathlib.Data.List.Indexes
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
open Lowner.Integrals Polynomial
open scoped BigOperators

theorem sum_zipIdx_ofFn {α : Type*} {n : ℕ} (cs : Fin n → α) (f : ℕ → α → ℂ) :
    (((List.ofFn cs).zipIdx).map (fun p => f p.2 p.1)).sum=∑i : Fin n,f i.val (cs i) := by
  rw [←List.mapIdx_eq_zipIdx_map,List.mapIdx_eq_ofFn,List.sum_ofFn]
  simp only [List.get_ofFn]
  simpa [finCongr] using (Equiv.sum_comp (finCongr (show (List.ofFn cs).length=n from List.length_ofFn)) (fun i : Fin n => f i.val (cs i)))

theorem homogeneous_coefficient_list (K Z D : Polynomial ℂ) (degree : ℕ) (t : ℂ) :
    let cs := List.ofFn (fun j : Fin (degree+1) => K.coeff j.val)
    ((cs.zipIdx).map (fun p => p.1*(Z.eval t)^p.2*(D.eval t)^(cs.length-1-p.2))).sum=
      (homogeneousAlong K degree Z D).eval t := by
  dsimp only
  simp only [List.length_ofFn,Nat.add_sub_cancel]
  rw [sum_zipIdx_ofFn (fun j : Fin (degree+1) => K.coeff j.val) (fun j c => c*(Z.eval t)^j*(D.eval t)^(degree-j)),homogeneousAlong_eval]
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ => K.coeff i*(Z.eval t)^i*(D.eval t)^(degree-i)) (degree+1)

#print axioms sum_zipIdx_ofFn
#print axioms homogeneous_coefficient_list
end CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
