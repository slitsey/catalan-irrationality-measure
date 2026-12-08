module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.IntegralSymmetric
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.HelpInput
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Complex Fast.Packing
 theorem foldr_horner_sum {α : Type*} (cs : List α) (e : α→ℂ) (u : ℂ) :
    cs.foldr (fun a v=>e a+u*v) 0=∑i:Fin cs.length,e (cs.get i)*u^i.val := by
  induction cs with
  | nil => simp
  | cons a cs ih =>
    simp only [List.foldr_cons,ih,List.length_cons,Fin.sum_univ_succ,Fin.val_zero,pow_zero,
      mul_one,List.get_cons_zero,List.get_cons_succ',Fin.val_succ,pow_succ]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring
 theorem foldr_horner_ofFn {n : ℕ} {α : Type*} (c : Fin n→α) (e : α→ℂ) (u : ℂ) :
    (List.ofFn c).foldr (fun a v=>e a+u*v) 0=∑i:Fin n,e (c i)*u^i.val := by
  rw [foldr_horner_sum]
  exact Fintype.sum_equiv (finCongr (List.length_ofFn (f:=c))) _ _ (fun i=>by
    simp [List.get_ofFn]
    left
    apply congrArg (fun j:Fin n=>e (c j))
    apply Fin.ext
    rfl)
 def symmetricLaurent (p bits : ℕ) (c : Fin (2*p+1)→ℤ×ℤ) : Laurent :=
  ⟨coefficientCircuit (List.ofFn c),p,bits⟩
 noncomputable def scaledCoefficient (bits : ℕ) (z : ℤ×ℤ) : ℂ :=
  ((z.1:ℂ)+(z.2:ℂ)*I)/(2^bits:ℂ)
 theorem symmetricLaurent_eval (p bits : ℕ) (c : Fin (2*p+1)→ℤ×ℤ)
    (u : ℂ) (hu : u≠0) :
    (symmetricLaurent p bits c).eval u=
      ∑i,scaledCoefficient bits (c i)*u^((i.val:ℤ)-(p:ℤ)) := by
  simp only [symmetricLaurent,Laurent.eval,coefficientCircuit_value]
  rw [foldr_horner_ofFn]
  rw [Finset.sum_div,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [zpow_sub₀ hu,zpow_natCast,zpow_natCast]
  dsimp only [scaledCoefficient]
  ring
 theorem symmetricLaurent_coordinate (p bits : ℕ) (c : Fin (2*p+1)→ℤ×ℤ)
    (hc : ∀i,c i.rev=c i) (a h t : ℝ) (hh : h≠0) (u : ℂ) (hu : u≠0)
    (he : (t:ℂ)=(a:ℂ)+(h:ℂ)/2+(h:ℂ)*(u+u⁻¹)/4) :
    (symmetricLaurent p bits c).eval u=
      symmetricCurve p (fun i=>scaledCoefficient bits (c i)) a h t := by
  rw [symmetricLaurent_eval p bits c u hu]
  symm
  exact symmetricCurve_coordinate p _ (fun i=>congrArg (scaledCoefficient bits) (hc i)) a h t hh u hu he
#print axioms foldr_horner_sum
#print axioms symmetricLaurent_eval
#print axioms symmetricLaurent_coordinate
end CatalanCore.Uniform.Decay.Machine.Direct
