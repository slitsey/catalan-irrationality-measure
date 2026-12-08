module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Coordinates
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Factored

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open SolveAux CoverAux Band Polynomial Integrals
open CatalanCore.Uniform.Decay.Class

noncomputable def scalarPolynomial {n : ℕ} (cs : List (Scalar n)) (x : Fin n→ℝ) : Polynomial ℝ :=
  match cs with
  | [] => 0
  | a::cs => C (a.eval x)+X*scalarPolynomial cs x

 theorem scalarPolynomial_degree {n : ℕ} (cs : List (Scalar n)) (x : Fin n→ℝ) :
    (scalarPolynomial cs x).natDegree≤cs.length-1 := by
  induction cs with
  | nil => simp [scalarPolynomial]
  | cons a cs ih =>
    cases cs with
    | nil => simp [scalarPolynomial]
    | cons b cs =>
      have hm : (X*scalarPolynomial (b::cs) x).natDegree≤1+(scalarPolynomial (b::cs) x).natDegree := by
        simpa only [natDegree_X] using (natDegree_mul_le (p := (X : Polynomial ℝ)) (q := scalarPolynomial (b::cs) x))
      apply (natDegree_add_le (C (a.eval x)) (X*scalarPolynomial (b::cs) x)).trans
      apply max_le
      · simp
      · simp only [List.length_cons] at ih ⊢
        omega

 theorem poles_natDegree (hs : List (ℝ×ℕ)) :
    (poles hs).natDegree=1+(hs.map Prod.snd).sum := by
  have hmon : ∀ bs : List (ℝ×ℕ), ((bs.map fun h : ℝ×ℕ=>(X-C h.1)^h.2).prod).Monic := by
    intro bs
    induction bs with
    | nil => simpa using (monic_one : Monic (1 : Polynomial ℝ))
    | cons b bs ih => simpa only [List.map_cons,List.prod_cons] using ((monic_X_sub_C b.1).pow b.2).mul ih
  have hd : ∀ bs : List (ℝ×ℕ), ((bs.map fun h : ℝ×ℕ=>(X-C h.1)^h.2).prod).natDegree=(bs.map Prod.snd).sum := by
    intro bs
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons,List.prod_cons,List.sum_cons]
      rw [natDegree_mul (pow_ne_zero b.2 (X_sub_C_ne_zero b.1)) (hmon bs).ne_zero,
        natDegree_pow,natDegree_X_sub_C,ih]
      omega
  rw [poles,natDegree_mul (X_ne_zero : (X : Polynomial ℝ)≠0) (hmon hs).ne_zero,natDegree_X,hd]

/-- Computable scalar expressions for every varying coefficient and endpoint.
The real polynomial data are evaluated only after the solver supplies x. -/
structure AlgebraicFamily (n : ℕ) where
  coordinates : CoordinateLayout n
  xi : Scalar n
  eta : Scalar n
  leading : Scalar n
  endpoint : ℚ
  heads : List (ℚ×ℕ)
  numerator : List (Scalar n)
  hRoots : List (Scalar n)

namespace AlgebraicFamily
variable {n : ℕ} (f : AlgebraicFamily n)
noncomputable def data (x : Fin n→ℝ) : Data where
  ξ := f.xi.eval x
  η := f.eta.eval x
  A := f.leading.eval x
  e := f.endpoint
  heads := f.heads.map (fun p=>((p.1 : ℝ),p.2))
  roots := f.coordinates.roots x
  N := scalarPolynomial f.numerator x
  H := branches (f.hRoots.map (fun p=>p.eval x))

def poleDegree : ℕ := 1+(f.heads.map Prod.snd).sum

def degreeCheck : Bool := decide (f.numerator.length-1≤f.poleDegree+1 ∧
  2*f.hRoots.length+2+2*(if f.coordinates.oldBand then 1 else 0)+
    2*(if f.coordinates.openedProbe then 1 else 0)≤2*f.poleDegree-2)

 theorem P_degree (x : Fin n→ℝ) : (f.data x).P.natDegree=f.poleDegree := by
  rw [Data.P,data,poles_natDegree]
  simp only [poleDegree,List.map_map,Function.comp_def]

 theorem N_degree (x : Fin n→ℝ) (h : f.degreeCheck=true) :
    (f.data x).N.natDegree≤(f.data x).P.natDegree+1 := by
  have hh : f.numerator.length-1≤f.poleDegree+1 ∧
    2*f.hRoots.length+2+2*(if f.coordinates.oldBand then 1 else 0)+
      2*(if f.coordinates.openedProbe then 1 else 0)≤2*f.poleDegree-2 := of_decide_eq_true h
  exact (scalarPolynomial_degree f.numerator x).trans (by rw [P_degree]; exact hh.1)

 theorem H_real (x : Fin n→ℝ) : HRootsReal (f.data x) :=
  HRootsReal_factored (f.data x) (f.hRoots.map (fun p=>p.eval x)) rfl

 theorem H_tip (x : Fin n→ℝ) (heta : 0<f.eta.eval x) :
    CoverAux.eval (f.data x).H (((f.data x).ξ : ℂ)+((f.data x).η : ℂ)*Complex.I)≠0 :=
  H_tip_factored (f.data x) (f.hRoots.map (fun p=>p.eval x)) rfl heta

 theorem discriminant_degree (x : Fin n→ℝ) (ha : (f.data x).Admissible) (h : f.degreeCheck=true) :
    ((f.data x).N^2-(f.data x).E).natDegree≤2*(f.data x).P.natDegree-2 := by
  apply discriminant_degree_of_factored_H (f.data x) ha (f.hRoots.map (fun p=>p.eval x)) rfl
  have hh : f.numerator.length-1≤f.poleDegree+1 ∧
    2*f.hRoots.length+2+2*(if f.coordinates.oldBand then 1 else 0)+
      2*(if f.coordinates.openedProbe then 1 else 0)≤2*f.poleDegree-2 := of_decide_eq_true h
  rw [List.length_map,P_degree]
  change 2*f.hRoots.length+2+(f.coordinates.roots x).length≤2*f.poleDegree-2
  cases hb : f.coordinates.oldBand <;> cases hp : f.coordinates.openedProbe <;>
    simpa [CoordinateLayout.roots,CoordinateLayout.bands,hb,hp] using hh.2
end AlgebraicFamily
#print axioms scalarPolynomial_degree
#print axioms poles_natDegree
#print axioms AlgebraicFamily.N_degree
#print axioms AlgebraicFamily.discriminant_degree
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box

