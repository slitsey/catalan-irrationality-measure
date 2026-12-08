module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures.SheetFactor
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner.Integrals Lowner.Numbers.Enclosures.Sheet

/-- A point argument disk and a proposed disk for its principal square root. -/
structure PrincipalPoint where
  argument : Disk
  root : Disk
  side : Lowner.Numbers.Enclosures.Sheet.Side

def PrincipalPoint.residual (p : PrincipalPoint) : ℚ×ℚ :=
  (p.argument.centre.1-(qmul p.root.centre p.root.centre).1,
   p.argument.centre.2-(qmul p.root.centre p.root.centre).2)
def PrincipalPoint.sideCheck (p : PrincipalPoint) : Bool :=
  match p.side with
  | .real => true
  | .upper => decide (0≤p.argument.centre.2-p.argument.radius)
  | .lower => decide (p.argument.centre.2+p.argument.radius<0)
def PrincipalPoint.check (p : PrincipalPoint) : Bool :=
  decide (0≤p.root.radius ∧ 0<p.side.rationalComponent p.root.centre ∧
    p.argument.radius+qsize p.residual≤p.side.rationalComponent p.root.centre*p.root.radius) && p.sideCheck

private theorem disk_component {d : Disk} {z : ℂ} (hz : d.Contains z) :
    |z.im-(d.centre.2 : ℝ)|≤(d.radius : ℝ) := by
  have hi : |z.im-(d.centre.2 : ℝ)|≤‖z-Coefficients.normalizer d.centre‖ := by
    simpa [Coefficients.normalizer] using Complex.abs_im_le_norm (z-Coefficients.normalizer d.centre)
  exact hi.trans hz

theorem PrincipalPoint.check_sound (p : PrincipalPoint) {z : ℂ}
    (hz : p.argument.Contains z) (hc : p.check=true) : p.root.Contains (Complex.sqrt z) := by
  have hh : (0≤p.root.radius ∧ 0<p.side.rationalComponent p.root.centre ∧
      p.argument.radius+qsize p.residual≤p.side.rationalComponent p.root.centre*p.root.radius) ∧ p.sideCheck=true := by
    simpa only [PrincipalPoint.check,Bool.and_eq_true,decide_eq_true_eq] using hc
  have hr : 0≤(p.root.radius : ℝ) := by exact_mod_cast hh.1.1
  have hs : 0<p.side.component (Coefficients.normalizer p.root.centre) := by
    rw [←Lowner.Numbers.Enclosures.Sheet.Side.rationalComponent_value]; exact_mod_cast hh.1.2.1
  have ha : p.side.Allows z := by
    have him := abs_le.mp (disk_component hz)
    cases he : p.side with
    | real => trivial
    | upper =>
      have hb : 0≤p.argument.centre.2-p.argument.radius := by
        simpa [PrincipalPoint.sideCheck,he] using hh.2
      have hb' : 0≤(p.argument.centre.2 : ℝ)-(p.argument.radius : ℝ) := by exact_mod_cast hb
      change 0≤z.im
      linarith
    | lower =>
      have hb : p.argument.centre.2+p.argument.radius<0 := by
        simpa [PrincipalPoint.sideCheck,he] using hh.2
      have hb' : (p.argument.centre.2 : ℝ)+(p.argument.radius : ℝ)<0 := by exact_mod_cast hb
      change z.im<0
      linarith
  have he : Coefficients.normalizer p.residual=Coefficients.normalizer p.argument.centre-
      (Coefficients.normalizer p.root.centre)^2 := by
    rw [pow_two,←normalizer_qmul]
    apply Complex.ext <;> simp [PrincipalPoint.residual,Coefficients.normalizer]
  have hres : ‖z-(Coefficients.normalizer p.root.centre)^2‖≤
      p.side.component (Coefficients.normalizer p.root.centre)*(p.root.radius : ℝ) := by
    calc
      _ = ‖(z-Coefficients.normalizer p.argument.centre)+Coefficients.normalizer p.residual‖ := by rw [he]; congr 1; ring
      _ ≤ ‖z-Coefficients.normalizer p.argument.centre‖+‖Coefficients.normalizer p.residual‖ := norm_add_le _ _
      _ ≤ (p.argument.radius : ℝ)+(qsize p.residual : ℝ) := add_le_add hz (normalizer_qsize _)
      _ ≤ _ := by
        rw [←Lowner.Numbers.Enclosures.Sheet.Side.rationalComponent_value]
        exact_mod_cast hh.1.2.2
  exact sqrt_disk p.side z _ _ hr hs ha hres

/-- The sign of vDR is checked from a product of point disks. -/
def pointSignCheck (v D R : Disk) (negative : Bool) : Bool :=
  let w := (v.mul D).mul R
  decide (if negative then w.centre.1+w.radius<0 else 0<w.centre.1-w.radius)
theorem pointSignCheck_sound (v D R : Disk) (negative : Bool) (z d r : ℂ)
    (hv : v.Contains z) (hd : D.Contains d) (hr : R.Contains r)
    (hc : pointSignCheck v D R negative=true) :
    if negative then (z*d*r).re<0 else 0<(z*d*r).re := by
  let w := (v.mul D).mul R
  have hw : w.Contains (z*d*r) := Disk.mul_contains _ _ _ _ (Disk.mul_contains _ _ _ _ hv hd) hr
  have hb0 : |(z*d*r).re-(w.centre.1 : ℝ)|≤‖z*d*r-Coefficients.normalizer w.centre‖ := by
    simpa [Coefficients.normalizer] using Complex.abs_re_le_norm (z*d*r-Coefficients.normalizer w.centre)
  have hb := (hb0.trans hw)
  have hb' := abs_le.mp hb
  have hh : (if negative then w.centre.1+w.radius<0 else 0<w.centre.1-w.radius) := by
    simpa only [pointSignCheck,decide_eq_true_eq] using hc
  cases negative
  · have ht : 0<(w.centre.1 : ℝ)-(w.radius : ℝ) := by exact_mod_cast hh
    simp only [Bool.false_eq_true,↓reduceIte]
    linarith
  · have ht : (w.centre.1 : ℝ)+(w.radius : ℝ)<0 := by exact_mod_cast hh
    simp only [↓reduceIte]
    linarith
theorem principalPoints_sound (ps : List PrincipalPoint) (zs : List ℂ)
    (hs : List.Forall₂ (fun p z => p.argument.Contains z) ps zs)
    (hc : ps.all PrincipalPoint.check=true) :
    List.Forall₂ Disk.Contains (ps.map PrincipalPoint.root) (zs.map Complex.sqrt) := by
  induction hs with
  | nil => exact .nil
  | cons hp hs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hc
    exact .cons (PrincipalPoint.check_sound _ hp hc.1) (ih hc.2)

/-- Convert a certified point disk into the shared Ball interface. -/
theorem disk_encloses {a h : ℚ} (p : Ball) (d : Disk) (z : ℂ)
    (hz : d.Contains z) (he : ∀u : ℂ, ‖u‖=1 → p.eval u=Coefficients.normalizer d.centre)
    (hr : d.radius≤p.rad) : Ball.Encloses a h p (fun _ => z) := by
  intro t ht u hu heq
  rw [he u hu]
  exact hz.trans (by exact_mod_cast hr)

/-- Read a point argument disk from an already enclosed Laurent ball. -/
theorem point_disk_of_encloses {a h : ℚ} {p : Ball} {f : ℝ → ℂ}
    (hf : Ball.Encloses a h p f) (t : ℝ) (ht : t∈Set.Icc (a : ℝ) ((a+h : ℚ) : ℝ))
    (u : ℂ) (hu : ‖u‖=1)
    (heq : (t : ℂ)=(a : ℂ)+(h : ℂ)/2+(h : ℂ)*(u+u⁻¹)/4)
    (d : Disk) (he : p.eval u=Coefficients.normalizer d.centre)
    (hr : p.rad≤d.radius) : d.Contains (f t) := by
  have hb := hf t ht u hu heq
  rw [he] at hb
  exact hb.trans (by exact_mod_cast hr)

def pointProduct : List Disk → Disk
  | [] => Disk.one
  | d::ds => d.mul (pointProduct ds)
theorem pointProduct_contains (ds : List Disk) (zs : List ℂ)
    (hs : List.Forall₂ Disk.Contains ds zs) : (pointProduct ds).Contains zs.prod := by
  induction hs with
  | nil => exact Disk.one_contains
  | cons hp hs ih => exact Disk.mul_contains _ _ _ _ hp ih

#print axioms PrincipalPoint.check_sound
#print axioms pointSignCheck_sound
end CatalanCore.Uniform.Decay.Machine.Direct

