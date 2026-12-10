module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.KernelPolynomial
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.KernelAux
open SolveAux Polynomial Complex DivisionLists
open scoped BigOperators
noncomputable def simpleProduct (S : Finset ℚ) : Polynomial ℂ := ∏b∈S,(X-C (b : ℂ))
noncomputable def removedProduct (S : Finset ℚ) (b : ℚ) : Polynomial ℂ := ∏c∈S.erase b,(X-C (c : ℂ))
 theorem linear_removed (S : Finset ℚ) {b : ℚ} (hb : b∈S) :
    (X-C (b : ℂ))*removedProduct S b=simpleProduct S :=
  Finset.mul_prod_erase S (fun c=>X-C (c : ℂ)) hb
noncomputable def headProduct (hs : List (ℚ×ℕ)) : Polynomial ℂ :=
  (hs.map (fun h=>(X-C (h.1 : ℂ))^h.2)).prod
noncomputable def weightedRemoved (S : Finset ℚ) (hs : List (ℚ×ℕ)) : Polynomial ℂ :=
  removedProduct S 0+(hs.map (fun h=>C (h.2 : ℂ)*removedProduct S h.1)).sum
 theorem weightedRemoved_cons (S : Finset ℚ) (h : ℚ×ℕ) (hs : List (ℚ×ℕ)) :
    weightedRemoved S (h::hs)=weightedRemoved S hs+C (h.2 : ℂ)*removedProduct S h.1 := by
  simp only [weightedRemoved,List.map_cons,List.sum_cons]
  ring
 theorem multiply_pole_identity (S : Finset ℚ) (P T : Polynomial ℂ)
    (h : T*P=simpleProduct S*P.derivative) {b : ℚ} (hb : b∈S) (m : ℕ) :
    (T+C (m : ℂ)*removedProduct S b)*(P*(X-C (b : ℂ))^m)=
      simpleProduct S*(P*(X-C (b : ℂ))^m).derivative := by
  cases m with
  | zero => simpa using h
  | succ m =>
    calc
      _ = (T*P)*(X-C (b : ℂ))^(m+1)+
        (C ((m+1 : ℕ) : ℂ)*P*(X-C (b : ℂ))^m)*((X-C (b : ℂ))*removedProduct S b) := by ring
      _ = _ := by
        rw [h,linear_removed S hb]
        simp only [derivative_mul,derivative_pow,derivative_X_sub_C,mul_one,Nat.add_sub_cancel]
        ring
 theorem weighted_pole_identity (S : Finset ℚ) (h0 : 0∈S) (hs : List (ℚ×ℕ))
    (hm : ∀h∈hs,h.1∈S) :
    weightedRemoved S hs*(X*headProduct hs)=simpleProduct S*(X*headProduct hs).derivative := by
  induction hs with
  | nil =>
    simpa [weightedRemoved,headProduct,mul_comm] using linear_removed S h0
  | cons h hs ih =>
    have he := multiply_pole_identity S (X*headProduct hs) (weightedRemoved S hs)
      (ih (fun a ha=>hm a (by simp [ha]))) (hm h (by simp)) h.2
    have hp : X*headProduct (h::hs)=(X*headProduct hs)*(X-C (h.1 : ℂ))^h.2 := by
      simp only [headProduct,List.map_cons,List.prod_cons]
      ring
    rw [weightedRemoved_cons,hp]
    exact he

def poleWeight (hs : List (ℚ×ℕ)) (b : ℚ) : ℕ :=
  (if b=0 then 1 else 0)+((hs.filter (fun h=>decide (h.1=b))).map Prod.snd).sum
 theorem poleWeight_cons (h : ℚ×ℕ) (hs : List (ℚ×ℕ)) (b : ℚ) :
    poleWeight (h::hs) b=poleWeight hs b+(if h.1=b then h.2 else 0) := by
  by_cases hb : h.1=b <;> simp [poleWeight,hb] <;> omega
 theorem poleWeight_sum (S : Finset ℚ) (h0 : 0∈S) (hs : List (ℚ×ℕ))
    (hm : ∀h∈hs,h.1∈S) :
    (∑b∈S,C (poleWeight hs b : ℂ)*removedProduct S b)=weightedRemoved S hs := by
  induction hs with
  | nil => simp [poleWeight,weightedRemoved,h0]
  | cons h hs ih =>
    simp only [poleWeight_cons,Nat.cast_add,map_add,add_mul,Finset.sum_add_distrib]
    rw [ih (fun a ha=>hm a (by simp [ha])),weightedRemoved_cons]
    congr 1
    have he (b : ℚ) : C ((if h.1=b then h.2 else 0 : ℕ) : ℂ)*removedProduct S b=
        if b=h.1 then C (h.2 : ℂ)*removedProduct S h.1 else 0 := by
      by_cases hh : b=h.1 <;> simp [hh,eq_comm]
    simp_rw [he]
    simp [hm h (by simp)]
#print axioms weighted_pole_identity
#print axioms poleWeight_sum
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.KernelAux
