module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Arithmetic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open SolveAux

def inflate (p : Ball) (r : ℚ) (hr : 0≤r) : Ball :=
  ⟨p.poly,p.rad+r,add_nonneg p.rad_nonneg hr⟩

theorem inflate_encloses {a h : ℚ} {p : Ball} {f g : ℝ → ℂ}
    (hf : Ball.Encloses a h p f) (r : ℚ) (hr : 0≤r)
    (he : ∀t∈Set.Icc (a : ℝ) ((a+h : ℚ) : ℝ),‖g t-f t‖≤(r : ℝ)) :
    Ball.Encloses a h (inflate p r hr) g := by
  intro t ht u hu htu
  have h0 := hf t ht u hu htu
  have h1 := he t ht
  change ‖g t-p.eval u‖≤((p.rad+r : ℚ) : ℝ)
  calc
    ‖g t-p.eval u‖=‖(g t-f t)+(f t-p.eval u)‖ := by congr 1; ring
    _ ≤ ‖g t-f t‖+‖f t-p.eval u‖ := norm_add_le _ _
    _ ≤ (r : ℝ)+(p.rad : ℝ) := add_le_add h1 h0
    _ = ((p.rad+r : ℚ) : ℝ) := by push_cast; ring

namespace Arithmetic

def parameter (A : Arithmetic) (lo hi : ℚ) : Ball :=
  inflate (A.rational ((lo+hi)/2)) (|hi-lo|/2) (div_nonneg (abs_nonneg _) (by norm_num))

def parameters {n : ℕ} (A : Arithmetic) (lo hi : Fin n → ℚ) : Fin n → Ball :=
  fun j => A.parameter (lo j) (hi j)

theorem Sound.parameter {A : Arithmetic} (H : A.Sound) (lo hi : ℚ) (x : ℝ)
    (hx : (lo : ℝ)≤x ∧ x≤(hi : ℝ)) (a h : ℚ) :
    Ball.Encloses a h (A.parameter lo hi) (fun _ => (x : ℂ)) := by
  apply inflate_encloses (H.rational a h ((lo+hi)/2))
  intro t ht
  have horder : (lo : ℝ)≤hi := hx.1.trans hx.2
  have hh : (|hi-lo|/2 : ℚ)= (hi-lo)/2 := by
    congr 1
    exact abs_of_nonneg (by exact_mod_cast sub_nonneg.mpr horder)
  rw [hh]
  rw [←Complex.ofReal_ratCast,←Complex.ofReal_sub,Complex.norm_real]
  simp only [Real.norm_eq_abs]
  push_cast
  exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem Sound.parameters {n : ℕ} {A : Arithmetic} (H : A.Sound) (lo hi : Fin n → ℚ)
    (x : Fin n → ℝ) (hx : InBox lo hi x) (a h : ℚ) :
    ∀j,Ball.Encloses a h (A.parameters lo hi j) (fun _ => (x j : ℂ)) :=
  fun j => H.parameter (lo j) (hi j) (x j) (hx j) a h

#print axioms Sound.parameter
#print axioms Sound.parameters
end Arithmetic
#print axioms inflate_encloses
end CatalanCore.Uniform.Decay.Machine.Direct
