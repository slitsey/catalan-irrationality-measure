module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Kernel
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.Types
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Concrete
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Point
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open SolveAux Lowner.Numbers.Enclosures.Sheet

namespace KernelCache

def coefficientDisk (bits : ℕ) (c : (ℤ×ℤ)×ℚ) : Disk :=
  ⟨((c.1.1 : ℚ)/2^bits,(c.1.2 : ℚ)/2^bits),c.2⟩

def disks (p : KernelCache) : List Disk := p.coefficients.map (coefficientDisk p.bits)

def valid (p : KernelCache) : Bool := p.coefficients.all (fun c => decide (0≤c.2))

def sourceCoefficients (geometry : GeometryFormat) : CoefficientPolynomial geometry.unknownCount :=
  List.ofFn (fun j : Fin (geometry.kernelDegree+1) => geometry.kernel.getD j.val ComplexScalar.zero)

/-- This expensive geometric expression pass is checked once per row only. -/
def sourceDisks (bits : ℕ) (geometry : GeometryFormat)
    (lo hi : Fin geometry.unknownCount → ℚ) : List Disk :=
  let A := packedArithmetic bits
  let parameters := A.parameters lo hi
  (sourceCoefficients geometry).map (fun c => (A.complex parameters c).pointI)

def checkDisks (bits : ℕ) : List ((ℤ×ℤ)×ℚ) → List Disk → Bool
  | [],[] => true
  | c::cs,d::ds => decide (d.centre=(coefficientDisk bits c).centre ∧ 0≤c.2 ∧ d.radius≤c.2) && checkDisks bits cs ds
  | _,_ => false

def check (p : KernelCache) (geometry : GeometryFormat) (lo hi : Fin geometry.unknownCount → ℚ) : Bool :=
  checkDisks p.bits p.coefficients (sourceDisks p.bits geometry lo hi)

/-- Untrusted proposer; exported centres and radii still require check=true. -/
def propose (bits : ℕ) (geometry : GeometryFormat) (lo hi : Fin geometry.unknownCount → ℚ) : KernelCache :=
  ⟨bits,(sourceDisks bits geometry lo hi).map (fun d =>
    (((d.centre.1*(2^bits : ℚ)).floor,(d.centre.2*(2^bits : ℚ)).floor),d.radius))⟩

theorem sourceDisks_contains (bits : ℕ) (geometry : GeometryFormat)
    (lo hi : Fin geometry.unknownCount → ℚ) (x : Fin geometry.unknownCount → ℝ) (hx : InBox lo hi x) :
    List.Forall₂ Disk.Contains (sourceDisks bits geometry lo hi) ((sourceCoefficients geometry).map (fun c => c.eval x)) := by
  let A := packedArithmetic bits
  let parameters := A.parameters lo hi
  have H : A.Sound := packedArithmetic_sound bits
  have hp := H.parameters lo hi x hx (0 : ℚ) (0 : ℚ)
  have hc (c : ComplexScalar geometry.unknownCount) :
      (A.complex parameters c).pointI.Contains (c.eval x) := by
    apply Ball.pointI_contains
    exact (H.complex parameters x 0 0 hp c) 0 (by simp) Complex.I Complex.norm_I (by simp)
  have hm (cs : CoefficientPolynomial geometry.unknownCount) :
      List.Forall₂ Disk.Contains (cs.map (fun c => (A.complex parameters c).pointI)) (cs.map (fun c => c.eval x)) := by
    induction cs with
    | nil => exact .nil
    | cons c cs ih => exact .cons (hc c) ih
  exact hm (sourceCoefficients geometry)

theorem checkDisks_sound (bits : ℕ) (cs : List ((ℤ×ℤ)×ℚ)) (ds : List Disk)
    (hc : checkDisks bits cs ds=true) :
    List.Forall₂ (fun d e => d.centre=e.centre ∧ d.radius≤e.radius ∧ 0≤e.radius)
      ds (cs.map (coefficientDisk bits)) := by
  induction cs generalizing ds with
  | nil => cases ds with
    | nil => exact .nil
    | cons d ds => cases hc
  | cons c cs ih => cases ds with
    | nil => cases hc
    | cons d ds =>
      have hh : (d.centre=(coefficientDisk bits c).centre ∧ 0≤c.2 ∧ d.radius≤c.2) ∧ checkDisks bits cs ds=true := by
        simpa only [checkDisks,Bool.and_eq_true,decide_eq_true_eq] using hc
      exact .cons ⟨hh.1.1,hh.1.2.2,hh.1.2.1⟩ (ih ds hh.2)

theorem checkDisks_valid (bits : ℕ) (cs : List ((ℤ×ℤ)×ℚ)) (ds : List Disk)
    (hc : checkDisks bits cs ds=true) : cs.all (fun c => decide (0≤c.2))=true := by
  induction cs generalizing ds with
  | nil => rfl
  | cons c cs ih => cases ds with
    | nil => cases hc
    | cons d ds =>
      have hh : (d.centre=(coefficientDisk bits c).centre ∧ 0≤c.2 ∧ d.radius≤c.2) ∧ checkDisks bits cs ds=true := by
        simpa only [checkDisks,Bool.and_eq_true,decide_eq_true_eq] using hc
      simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨hh.1.2.1,ih ds hh.2⟩

theorem disks_transfer (ds es : List Disk) (zs : List ℂ)
    (he : List.Forall₂ (fun d e => d.centre=e.centre ∧ d.radius≤e.radius ∧ 0≤e.radius) ds es)
    (hs : List.Forall₂ Disk.Contains ds zs) : List.Forall₂ Disk.Contains es zs := by
  induction he generalizing zs with
  | nil => cases hs; exact .nil
  | cons h he ih => cases hs with
    | cons hz hs =>
      apply List.Forall₂.cons ?_ (ih _ hs)
      unfold Disk.Contains at hz ⊢
      rw [←h.1]
      exact hz.trans (by exact_mod_cast h.2.1)

theorem check_sound (p : KernelCache) (geometry : GeometryFormat)
    (lo hi : Fin geometry.unknownCount → ℚ) (x : Fin geometry.unknownCount → ℝ) (hx : InBox lo hi x)
    (hc : p.check geometry lo hi=true) :
    p.valid=true ∧ List.Forall₂ Disk.Contains p.disks ((sourceCoefficients geometry).map (fun c => c.eval x)) := by
  exact ⟨checkDisks_valid _ _ _ hc,
    disks_transfer _ _ _ (checkDisks_sound _ _ _ hc) (sourceDisks_contains p.bits geometry lo hi x hx)⟩

theorem check_length (p : KernelCache) (geometry : GeometryFormat)
    (lo hi : Fin geometry.unknownCount → ℚ) (hc : p.check geometry lo hi=true) :
    p.coefficients.length=geometry.kernelDegree+1 := by
  have he := (checkDisks_sound _ _ _ hc).length_eq
  simpa only [sourceDisks,sourceCoefficients,List.length_map,List.length_ofFn] using he.symm

theorem check_physical {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (p : KernelCache) (B : Lowner.Numbers.Box.BoxFormat D) (lo hi : Fin B.dimension → ℚ)
    (x : Fin B.dimension → ℝ) (hx : InBox lo hi x)
    (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (ha : B.algebraCheck lo hi=true) (hheads : ∀q∈B.geometry.heads,0<q.2)
    (hc : p.check B.geometry lo hi=true) :
    p.valid=true ∧ List.Forall₂ Disk.Contains p.disks
      (List.ofFn (fun j : Fin (B.geometry.kernelDegree+1) =>
        ((Lowner.Integrals.canceledCritical (B.family.data x)).map (algebraMap ℝ ℂ)).coeff j.val)) := by
  have hs := p.check_sound B.geometry lo hi x hx hc
  have he := B.kernel_polynomial lo hi x hx hrows ha hheads
  simpa only [sourceCoefficients,List.map_ofFn,Function.comp_def,←Lowner.Numbers.Box.DivisionLists.interpret_coeff,he] using hs

theorem check_physical_at {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (p : KernelCache) (B : Lowner.Numbers.Box.BoxFormat D)
    (sourceLo sourceHi lo hi : Fin B.dimension → ℚ) (x : Fin B.dimension → ℝ)
    (hsource : InBox sourceLo sourceHi x) (hx : InBox lo hi x)
    (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (ha : B.algebraCheck lo hi=true) (hheads : ∀q∈B.geometry.heads,0<q.2)
    (hc : p.check B.geometry sourceLo sourceHi=true) :
    p.valid=true ∧ List.Forall₂ Disk.Contains p.disks
      (List.ofFn (fun j : Fin (B.geometry.kernelDegree+1) =>
        ((Lowner.Integrals.canceledCritical (B.family.data x)).map (algebraMap ℝ ℂ)).coeff j.val)) := by
  have hs := p.check_sound B.geometry sourceLo sourceHi x hsource hc
  have he := B.kernel_polynomial lo hi x hx hrows ha hheads
  simpa only [sourceCoefficients,List.map_ofFn,Function.comp_def,←Lowner.Numbers.Box.DivisionLists.interpret_coeff,he] using hs

#print axioms check_physical_at
#print axioms check_length
#print axioms check_physical

#print axioms sourceDisks_contains
#print axioms check_sound
end KernelCache
end CatalanCore.Uniform.Decay.Machine.Direct

