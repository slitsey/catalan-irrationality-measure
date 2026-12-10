module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.InfinityValues
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Chain
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

def point (e : Ends) : ℕ → ℝ
  | 0 => e.uL - 1
  | 1 => e.uL
  | 2 => -1
  | 3 => e.cb
  | 4 => e.s₁
  | 5 => e.s₂
  | 6 => 1
  | 7 => e.m₁
  | 8 => e.m₂
  | _ => e.m₂ + 1

theorem interval_closure (e : Ends) (I : Fin 9) :
    closure (e.interval I) =
      (![Iic e.uL,Icc e.uL (-1),Icc (-1) e.cb,Icc e.cb e.s₁,Icc e.s₁ e.s₂,
        Icc e.s₂ 1,Icc 1 e.m₁,Icc e.m₁ e.m₂,Ici e.m₂] : Fin 9 → Set ℝ) I := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := e.order
  have hc : e.cb < e.s₁ := lt_trans h2 h3
  fin_cases I <;> simp [Ends.interval,closure_Ioo (ne_of_lt h0),closure_Ioo (ne_of_lt h1),
    closure_Ioo (ne_of_lt hc),closure_Ioo (ne_of_lt h4),closure_Ioo (ne_of_lt h5),
    closure_Ioo (ne_of_lt h6),closure_Ioo (ne_of_lt h7)]

theorem point_mem (e : Ends) (I : Fin 9) :
    point e I.val ∈ closure (e.interval I) ∧ point e (I.val+1) ∈ closure (e.interval I) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := e.order
  rw [interval_closure]
  fin_cases I <;> simp [point] <;> linarith

/-- All imaginary seam constants, with the sole free gap constant read at its midpoint. -/
theorem imaginary_sums {P : Parameters} (C : Curve P) :
    ∀ I : Fin 9, ∀ x ∈ C.interval I, ∀ a : Fin 4,
      imaginary C a x + imaginary C (Ends.sheet I a) x =
        sums (P.g0 / P.n0) (imaginary C 2 ((1+C.m₁)/2)) I a := by
  let γ : ℝ := P.g0 / P.n0
  let B : ℝ := imaginary C 2 ((1+C.m₁)/2)
  let v : ℕ → Fin 4 → ℝ := fun n a => imaginary C a (point C.toEnds n)
  have hleft : ∀ a, v 0 a = (![ (1-γ)*Real.pi,γ*Real.pi,0,-Real.pi] : Fin 4 → ℝ) a := by
    intro a
    have hh := imaginary_left C a (x := C.uL-1) (by linarith)
    fin_cases a <;> simpa [v,point,power,coefficient,γ] using hh
  have hright : ∀ a, v 9 a = 0 := by
    intro a
    change imaginary C a (C.m₂+1) = 0
    exact imaginary_right C a (by linarith)
  have hsegment : ∀ I : Fin 9, ∀ a : Fin 4,
      v (I.val+1) a + v (I.val+1) (Ends.sheet I a) = v I.val a + v I.val (Ends.sheet I a) := by
    intro I a
    exact imaginary_pair_eq_closure C I a (point_mem C.toEnds I).2 (point_mem C.toEnds I).1
  have hm : 1 < C.m₁ := C.order.2.2.2.2.2.2.1
  have hmid : (1+C.m₁)/2 ∈ C.interval 6 := by change 1 < _ ∧ _ < C.m₁; constructor <;> linarith
  have hB : v 6 2 = B := by
    have hh := imaginary_pair_eq_closure C 6 2 (subset_closure hmid) (point_mem C.toEnds 6).1
    change B+B = v 6 2 + v 6 2 at hh
    linarith
  have hchain := sums_of_chain v γ B hleft hright hsegment hB
  intro I x hx a
  have hh := imaginary_pair_eq_closure C I a (subset_closure hx) (point_mem C.toEnds I).1
  exact hh.trans (hchain I a)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
