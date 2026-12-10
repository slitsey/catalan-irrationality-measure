module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.TimeOperations
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.UnitChecker
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.IntegralCoordinates

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Set
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct

theorem compose_operations_rel {A B C : Type*} {o : Operations A} {v : Operations B} {w : Operations C}
    {R : A → B → Prop} {S : B → C → Prop} (h : o.Relates v R) (k : v.Relates w S) :
    o.Relates w (fun a c => ∃ b, R a b ∧ S b c) where
  constant := fun a den => ⟨v.constant a den,h.constant a den,k.constant a den⟩
  add := by
    rintro a b c d ⟨f,hf,kf⟩ ⟨g,hg,kg⟩
    exact ⟨v.add f g,h.add hf hg,k.add kf kg⟩
  neg := by
    rintro a b ⟨f,hf,kf⟩
    exact ⟨v.neg f,h.neg hf,k.neg kf⟩
  mul := by
    rintro a b c d ⟨f,hf,kf⟩ ⟨g,hg,kg⟩
    exact ⟨v.mul f g,h.mul hf hg,k.mul kf kg⟩
  coordinate := ⟨v.coordinate,h.coordinate,k.coordinate⟩
  normalize := by
    rintro a b ⟨f,hf,kf⟩
    exact ⟨v.normalize f,h.normalize hf,k.normalize kf⟩

def CurveRealizes (bases : Powers) (width : ℕ) (p : Poly) (f : ℝ → ℂ) : Prop :=
  ∃ g, Realizes bases width p g ∧ CoordinateCompatible g f

theorem curve_operations_rel (bases : Powers) (width : ℕ)
    (ha : 0 < bases.a) (hb : 0 < bases.b) (hc : 0 < bases.c) (hd : 0 < bases.d)
    (ha2 : bases.a = 2) :
    (polyOperations bases width).Relates (timeOperations bases) (CurveRealizes bases width) :=
  compose_operations_rel (polyOperations_relates bases width ha hb hc hd ha2)
    (coordinate_operations_rel bases)

theorem CurveRealizes.congr {bases : Powers} {width : ℕ} {p : Poly} {f g : ℝ → ℂ}
    (h : CurveRealizes bases width p f) (he : ∀ s ∈ Icc (0 : ℝ) 1, g s = f s) :
    CurveRealizes bases width p g := by
  obtain ⟨v,hv,hf⟩ := h
  exact ⟨v,hv,fun s hs z hz hc => (hf s hs z hz hc).trans (he s hs).symm⟩

theorem CurveRealizes.norm_le_cap {bases : Powers} {width : ℕ} {p : Poly} {f : ℝ → ℂ}
    (h : CurveRealizes bases width p f) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖f s‖ ≤ (p.cap : ℝ)/(p.denominator.value bases : ℝ) := by
  obtain ⟨g,hg,hf⟩ := h
  obtain ⟨z,hz,he⟩ := unitCircle_representation (a := 0) (h := 1) (by norm_num) (by simpa using hs)
  have hc : (s : ℂ) = 1/2+(z+z⁻¹)/4 := by simpa using he
  rw [← hf s hs z hz hc]
  exact hg.norm_le_cap z hz

theorem CurveRealizes.norm_le_check {bases : Powers} {width : ℕ} {p : Poly} {f : ℝ → ℂ}
    (h : CurveRealizes bases width p f) (hD : 0 < p.denominator.value bases)
    {num den : ℕ} (hcheck : Arithmetic.massCheck bases width p (num,den) = true)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ‖f s‖ ≤ (num : ℝ)/(den : ℝ) := by
  obtain ⟨g,⟨P,hP,hg⟩,hf⟩ := h
  obtain ⟨z,hz,he⟩ := unitCircle_representation (a := 0) (h := 1) (by norm_num) (by simpa using hs)
  have hc : (s : ℂ) = 1/2+(z+z⁻¹)/4 := by simpa using he
  rw [← hf s hs z hz hc,hg z hz]
  exact Poly.boundCheck_sound bases width p.readDepth p num den P hP hD hcheck z hz

#print axioms curve_operations_rel
#print axioms CurveRealizes.norm_le_check
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
