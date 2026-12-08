module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Arithmetic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct

def Ball.zero : Ball := ⟨Laurent.zero,0,le_rfl⟩
def Ball.one : Ball := ⟨Laurent.one,0,le_rfl⟩

def Ball.add (p q : Ball) : Ball :=
  ⟨p.poly.add q.poly,p.rad+q.rad,add_nonneg p.rad_nonneg q.rad_nonneg⟩
def Ball.neg (p : Ball) : Ball := ⟨p.poly.neg,p.rad,p.rad_nonneg⟩
def Ball.sub (p q : Ball) : Ball := p.add q.neg
def Ball.roundTo (p : Ball) (q : Laurent) : Ball :=
  ⟨q,p.rad+(p.poly.sub q).mass,add_nonneg p.rad_nonneg (p.poly.sub q).mass_nonneg⟩
def Ball.mul (p q : Ball) : Ball :=
  ⟨p.poly.mul q.poly,p.mass*q.rad+q.mass*p.rad+p.rad*q.rad,by
    exact add_nonneg (add_nonneg (mul_nonneg p.poly.mass_nonneg q.rad_nonneg)
      (mul_nonneg q.poly.mass_nonneg p.rad_nonneg)) (mul_nonneg p.rad_nonneg q.rad_nonneg)⟩

def Ball.Contains (p : Ball) (u z : ℂ) : Prop := ‖z-p.eval u‖ ≤ (p.rad : ℝ)

theorem Ball.norm_le_at (p : Ball) (u z : ℂ) (hu : ‖u‖=1) (hz : p.Contains u z) :
    ‖z‖ ≤ (p.bound : ℝ) := by
  have hp := p.poly.eval_bound u hu
  have he := norm_add_le (z-p.eval u) (p.eval u)
  rw [sub_add_cancel] at he
  change ‖z-p.eval u‖ ≤ (p.rad : ℝ) at hz
  simp only [Ball.bound,Rat.cast_add]
  change ‖p.eval u‖ ≤ (p.mass : ℝ) at hp
  linarith

theorem Ball.add_contains (p q : Ball) (u z w : ℂ) (hu : u≠0)
    (hz : p.Contains u z) (hw : q.Contains u w) : (p.add q).Contains u (z+w) := by
  change ‖z+w-(p.poly.add q.poly).eval u‖ ≤ ((p.rad+q.rad : ℚ) : ℝ)
  rw [Laurent.add_eval _ _ _ hu,Rat.cast_add]
  have he : z+w-(p.poly.eval u+q.poly.eval u)=(z-p.eval u)+(w-q.eval u) := by
    dsimp only [Ball.eval]
    ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hz hw)

theorem Ball.neg_contains (p : Ball) (u z : ℂ) (hz : p.Contains u z) :
    p.neg.Contains u (-z) := by
  change ‖-z-p.poly.neg.eval u‖ ≤ (p.rad : ℝ)
  rw [Laurent.neg_eval]
  have he : -z- -p.poly.eval u= -(z-p.poly.eval u) := by ring
  rw [he,norm_neg]
  exact hz

theorem Ball.mul_contains (p q : Ball) (u z w : ℂ) (hu : ‖u‖=1)
    (hz : p.Contains u z) (hw : q.Contains u w) : (p.mul q).Contains u (z*w) := by
  have hp := p.poly.eval_bound u hu
  have hq := q.poly.eval_bound u hu
  have ep : 0 ≤ (p.rad : ℝ) := Rat.cast_nonneg.mpr p.rad_nonneg
  have eq : 0 ≤ (q.rad : ℝ) := Rat.cast_nonneg.mpr q.rad_nonneg
  change ‖z-p.eval u‖ ≤ (p.rad : ℝ) at hz
  change ‖w-q.eval u‖ ≤ (q.rad : ℝ) at hw
  change ‖p.eval u‖ ≤ (p.mass : ℝ) at hp
  change ‖q.eval u‖ ≤ (q.mass : ℝ) at hq
  change ‖z*w-(p.poly.mul q.poly).eval u‖ ≤ _
  rw [Laurent.mul_eval]
  have he : z*w-p.poly.eval u*q.poly.eval u=
      p.eval u*(w-q.eval u)+q.eval u*(z-p.eval u)+(z-p.eval u)*(w-q.eval u) := by
    dsimp only [Ball.eval]
    ring
  rw [he]
  have h1 := norm_mul_le_of_le hp hw
  have h2 := norm_mul_le_of_le hq hz
  have h3 := norm_mul_le_of_le hz hw
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by
    simpa only [Ball.mul,Rat.cast_add,Rat.cast_mul] using add_le_add (add_le_add h1 h2) h3)

theorem Ball.add_encloses {a h : ℚ} {p q : Ball} {f g : ℝ → ℂ}
    (hf : Ball.Encloses a h p f) (hg : Ball.Encloses a h q g) :
    Ball.Encloses a h (p.add q) (fun t => f t+g t) := by
  intro t ht u hu he
  apply Ball.add_contains _ _ _ _ _ (by intro hz; simpa [hz] using hu) (hf t ht u hu he) (hg t ht u hu he)

theorem Ball.neg_encloses {a h : ℚ} {p : Ball} {f : ℝ → ℂ}
    (hf : Ball.Encloses a h p f) : Ball.Encloses a h p.neg (fun t => -f t) := by
  intro t ht u hu he
  exact Ball.neg_contains _ _ _ (hf t ht u hu he)

theorem Ball.mul_encloses {a h : ℚ} {p q : Ball} {f g : ℝ → ℂ}
    (hf : Ball.Encloses a h p f) (hg : Ball.Encloses a h q g) :
    Ball.Encloses a h (p.mul q) (fun t => f t*g t) := by
  intro t ht u hu he
  exact Ball.mul_contains _ _ _ _ _ hu (hf t ht u hu he) (hg t ht u hu he)

theorem Ball.roundTo_encloses {a h : ℚ} {p : Ball} {f : ℝ → ℂ}
    (hf : Ball.Encloses a h p f) (q : Laurent) : Ball.Encloses a h (p.roundTo q) f := by
  intro t ht u hu he
  have hu0 : u≠0 := by intro hz; simpa [hz] using hu
  have hq := (p.poly.sub q).eval_bound u hu
  rw [Laurent.sub_eval _ _ _ hu0] at hq
  have hp := hf t ht u hu he
  change ‖f t-q.eval u‖ ≤ ((p.rad+(p.poly.sub q).mass : ℚ) : ℝ)
  rw [Rat.cast_add]
  have heq : f t-q.eval u=(f t-p.eval u)+(p.poly.eval u-q.eval u) := by
    dsimp only [Ball.eval]
    ring
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add hp hq)

end CatalanCore.Uniform.Decay.Machine.Direct
