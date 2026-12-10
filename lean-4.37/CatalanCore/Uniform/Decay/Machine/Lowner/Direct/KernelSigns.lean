module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Kernel
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.PrincipalPoint
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelSigns
open Lowner.Integrals Lowner.Numbers.Enclosures.Sheet
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true

def toSheet (d : Kernel.Disk) : Disk := ⟨d.centre,d.radius⟩
private theorem qabs_eq (q : ℚ) : Kernel.qabs q=|q| := by
  unfold Kernel.qabs
  split
  · exact (abs_of_nonneg ‹0≤q›).symm
  · exact (abs_of_neg (by linarith : q<0)).symm
private theorem qsize_eq (z : ℚ×ℚ) : Kernel.qsize z=qsize z := by
  simp only [Kernel.qsize,qsize,qabs_eq]

theorem rootCheck_sound (argument root : Kernel.Disk) (z : ℂ)
    (hz : (toSheet argument).Contains z) (hc : Kernel.rootCheck argument root=true) :
    (toSheet root).Contains (Complex.sqrt z) := by
  have hh : 0≤argument.radius ∧ 0≤root.radius ∧ 0<root.centre.1 ∧
      argument.radius+Kernel.qsize (argument.centre.1-(Kernel.qmul root.centre root.centre).1,
        argument.centre.2-(Kernel.qmul root.centre root.centre).2)≤root.centre.1*root.radius :=
    of_decide_eq_true hc
  let p : PrincipalPoint := ⟨toSheet argument,toSheet root,.real⟩
  have hp : p.check=true := by
    simp only [p,PrincipalPoint.check,PrincipalPoint.sideCheck,PrincipalPoint.residual,
      toSheet,Lowner.Numbers.Enclosures.Sheet.Side.rationalComponent,Bool.and_true,decide_eq_true_eq]
    refine ⟨hh.2.1,hh.2.2.1,?_⟩
    simpa only [qsize_eq,Kernel.qmul,Lowner.Numbers.Enclosures.Sheet.qmul] using hh.2.2.2
  exact p.check_sound hz hp

theorem toSheet_mul (a b : Kernel.Disk) : toSheet (a.mul b)=(toSheet a).mul (toSheet b) := by
  cases a
  cases b
  simp only [toSheet,Kernel.Disk.mul,Disk.mul,qsize_eq,Kernel.qmul,Lowner.Numbers.Enclosures.Sheet.qmul]
theorem toSheet_product (ds : List Kernel.Disk) : toSheet (Kernel.disksProduct ds)=pointProduct (ds.map toSheet) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [Kernel.disksProduct,toSheet_mul,pointProduct,List.map_cons,ih]

private theorem product_contains (ds : List Kernel.Disk) (zs : List ℂ)
    (hs : List.Forall₂ (fun d z => (toSheet d).Contains z) ds zs) :
    (toSheet (Kernel.disksProduct ds)).Contains zs.prod := by
  rw [toSheet_product]
  apply pointProduct_contains
  induction hs with
  | nil => exact .nil
  | cons hd hs ih => exact .cons hd ih

private theorem roots_contain (arguments roots : List Kernel.Disk) (zs : List ℂ)
    (hs : List.Forall₂ (fun d z => (toSheet d).Contains z) arguments zs)
    (hlen : roots.length=arguments.length)
    (hc : (arguments.zip roots).all (fun q => Kernel.rootCheck q.1 q.2)=true) :
    List.Forall₂ Disk.Contains (roots.map toSheet) (zs.map Complex.sqrt) := by
  induction hs generalizing roots with
  | nil => cases roots <;> simp_all
  | cons hz hs ih =>
    cases roots with
    | nil => simp at hlen
    | cons r rs =>
      simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at hc
      exact .cons (rootCheck_sound _ r _ hz hc.1) (ih rs (by simpa using hlen) hc.2)

def roots (p : Kernel.Piece) : List Kernel.Disk :=
  ((p.S.map Kernel.Poly.pointDisk).zip p.roots).map (fun q => Kernel.principalDisk q.1 q.2 p.precision)
def wDisk (p : Kernel.Piece) : Kernel.Disk :=
  ((p.v.pointDisk).mul (Kernel.disksProduct (p.D.map Kernel.Poly.pointDisk))).mul (Kernel.disksProduct (roots p))
def check (p : Kernel.Piece) : Bool :=
  decide (p.roots.length=p.S.length) &&
    ((p.S.map Kernel.Poly.pointDisk).zip (roots p)).all (fun q => Kernel.rootCheck q.1 q.2) &&
    decide (if p.positive then 0<(wDisk p).centre.1-(wDisk p).radius else (wDisk p).centre.1+(wDisk p).radius<0)

theorem check_of_piece (p : Kernel.Piece) (hp : p.check=true) : check p=true := by
  simp only [Kernel.Piece.check,check,roots,wDisk,Bool.and_eq_true,decide_eq_true_eq] at *
  tauto

private theorem point_disks (ps : List Kernel.Poly) (zs : List ℂ)
    (hs : List.Forall₂ (fun p z => (toSheet p.pointDisk).Contains z) ps zs) :
    List.Forall₂ (fun d z => (toSheet d).Contains z) (ps.map Kernel.Poly.pointDisk) zs := by
  induction hs with
  | nil => exact .nil
  | cons hp hs ih => exact .cons hp ih

theorem sign_sound (p : Kernel.Piece) (v : ℂ) (ds ss : List ℂ)
    (hv : (toSheet p.v.pointDisk).Contains v)
    (hd : List.Forall₂ (fun d z => (toSheet d.pointDisk).Contains z) p.D ds)
    (hs : List.Forall₂ (fun s z => (toSheet s.pointDisk).Contains z) p.S ss)
    (hc : check p=true) :
    if p.positive then 0<(v*ds.prod*(ss.map Complex.sqrt).prod).re
      else (v*ds.prod*(ss.map Complex.sqrt).prod).re<0 := by
  have hh : (p.roots.length=p.S.length ∧
      ((p.S.map Kernel.Poly.pointDisk).zip (roots p)).all (fun q => Kernel.rootCheck q.1 q.2)=true) ∧
      (if p.positive then 0<(wDisk p).centre.1-(wDisk p).radius else (wDisk p).centre.1+(wDisk p).radius<0) := by
    simpa only [check,Bool.and_eq_true,decide_eq_true_eq] using hc
  have hd0 := point_disks _ _ hd
  have hs0 := point_disks _ _ hs
  have hlen : (roots p).length=(p.S.map Kernel.Poly.pointDisk).length := by simp [roots,hh.1.1]
  have hroots := roots_contain _ _ _ hs0 hlen hh.1.2
  have hR : (toSheet (Kernel.disksProduct (roots p))).Contains (ss.map Complex.sqrt).prod := by
    rw [toSheet_product]
    exact pointProduct_contains _ _ hroots
  have hD := product_contains _ _ hd0
  have hw : toSheet (wDisk p)=((toSheet p.v.pointDisk).mul (toSheet (Kernel.disksProduct (p.D.map Kernel.Poly.pointDisk)))).mul
      (toSheet (Kernel.disksProduct (roots p))) := by simp only [wDisk,toSheet_mul]
  have hsign : pointSignCheck (toSheet p.v.pointDisk) (toSheet (Kernel.disksProduct (p.D.map Kernel.Poly.pointDisk)))
      (toSheet (Kernel.disksProduct (roots p))) (!p.positive)=true := by
    dsimp only [pointSignCheck]
    rw [←hw]
    cases hpos : p.positive <;>
      simpa only [hpos,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq,toSheet] using hh.2
  have he := pointSignCheck_sound _ _ _ (!p.positive) v _ _ hv hD hR hsign
  cases hpos : p.positive <;> simpa only [hpos,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte] using he

#print axioms rootCheck_sound
#print axioms check_of_piece
#print axioms sign_sound
end CatalanCore.Uniform.Decay.Machine.Direct.KernelSigns
