module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.CoefficientArrays
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.DirectionalSample
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Program

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux

open CatalanCore.Uniform.Decay.CurveSign MeasureTheory Set Filter
open scoped Topology

namespace CoefficientSlot

def sample {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ) (p : Params) : Option RatInterval :=
  let X := S.boxArray lo hi
  (SolveAux.sample S.descriptor (fun k => (X[k.val]?.getD (RatInterval.point 0)).lo) (fun k => (X[k.val]?.getD (RatInterval.point 0)).hi) p).map
    (fun I => I.scale S.amplitude)

noncomputable def value {n : ℕ} (S : CoefficientSlot n) (Y : (Fin n → ℝ) → ℝ → ℂ) (x : Fin n → ℝ) : ℝ :=
  (S.amplitude : ℝ)*(∫ t in Ioo (0 : ℝ) 1,S.descriptor.integrand (S.map x) (Y x) t).re

/-- A normalized coefficient kernel has its real integral in [-1,1]. Scaling gives
this free box enclosure, so linear integral equations need no whole-box value evaluation. -/
def coarse {n : ℕ} (S : CoefficientSlot n) : RatInterval := ⟨-S.amplitude,S.amplitude⟩

def zeroDirection {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ) (j : Fin n) : Bool :=
  let D := S.directionArray lo hi j
  (List.finRange S.layout.parameterCount).all fun k =>
    let I := D[k.val]?.getD (RatInterval.point 0)
    decide (I.lo=0 ∧ I.hi=0)

/-- Exact zero directions bypass the integral evaluator. -/
def sampleDirection {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ) (j : Fin n) (p : Params) : Option RatInterval :=
  if S.zeroDirection lo hi j then some (RatInterval.point 0) else S.sampleDirectionData lo hi j p

 theorem sample_sound {n : ℕ} (S : CoefficientSlot n) (lo hi : Fin n → ℚ) (p : Params)
    {I : RatInterval} (h : S.sample lo hi p=some I) {x : Fin n → ℝ} (hx : InBox lo hi x)
    {Y : (Fin n → ℝ) → ℝ → ℂ} (hy : S.descriptor.IsBranch (S.map x) (Y x))
    (hb : S.descriptor.Bounded (S.map x) (Y x)) : I.Contains (S.value Y x) := by
  cases he : SolveAux.sample S.descriptor
      (fun k => ((S.boxArray lo hi)[k.val]?.getD (RatInterval.point 0)).lo)
      (fun k => ((S.boxArray lo hi)[k.val]?.getD (RatInterval.point 0)).hi) p with
  | none => simp [sample,he] at h
  | some J =>
    simp only [sample,he,Option.map_some,Option.some.injEq] at h
    subst I
    exact RatInterval.contains_scale
      (SolveAux.sample_sound S.descriptor _ _ p he (fun k => S.boxArray_contains lo hi hx k) hy hb) S.amplitude

end CoefficientSlot

/-- Polynomial equations in heterogeneous coefficient kernels, each composed with
its own polynomial map from the shared root unknowns. -/
structure MappedSystem (n m : ℕ) where
  slots : Fin m → CoefficientSlot n
  equations : Fin n → Expr n m

structure MappedSettings (n m : ℕ) where
  centre : Fin m → Params
  values : Fin m → Option Params
  derivatives : Fin m → Fin n → Params
  contraction : ℚ

def mappedCertificate {n m : ℕ} (S : MappedSystem n m) (lo hi : Fin n → ℚ)
    (A B : Matrix (Fin n) (Fin n) ℚ) (p : MappedSettings n m) : Option (KrawczykCert n) := do
  let vc ← gather m (fun j => (S.slots j).sample (centre lo hi) (centre lo hi) (p.centre j))
  let vb ← gather m (fun j => match p.values j with
    | none => some (S.slots j).coarse
    | some q => (S.slots j).sample lo hi q)
  let db ← gather m (fun j => gather n (fun k => (S.slots j).sampleDirection lo hi k (p.derivatives j k)))
  let res := fun i => ((S.equations i).jet (fun k => RatInterval.point (centre lo hi k)) vc
    (fun _ _ => RatInterval.point 0)).value
  let jac := fun i j => ((S.equations i).jet (fun k => ⟨lo k,hi k⟩) vb db).column j
  return boxCertificate lo hi A B res jac p.contraction

/-- The supplied matrix is the only matrix input; its rational inverse is computed
and checked. No symbolic expansion in the root unknowns occurs in an evaluator object. -/
def mappedSolveCheck {n m : ℕ} (S : MappedSystem n m) (lo hi : Fin n → ℚ)
    (A : Matrix (Fin n) (Fin n) ℚ) (p : MappedSettings n m) : Bool :=
  match mappedCertificate S lo hi A (rationalInverse A) p with
  | none => false
  | some C => krawczykCheck C

noncomputable def MappedSystem.integralValue {n m : ℕ} (S : MappedSystem n m)
    (Y : Fin m → (Fin n → ℝ) → ℝ → ℂ) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun j => (S.slots j).value (Y j) x

noncomputable def MappedSystem.value {n m : ℕ} (S : MappedSystem n m)
    (Y : Fin m → (Fin n → ℝ) → ℝ → ℂ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (S.equations i).value x (S.integralValue Y x)

/-- One validity hypothesis: only the actual geometric directions require bounds. -/
def MappedSystem.Valid {n m : ℕ} (S : MappedSystem n m) (lo hi : Fin n → ℚ)
    (Y : Fin m → (Fin n → ℝ) → ℝ → ℂ) : Prop :=
  ∀ x,InBox lo hi x → ∀ j,∀ᶠ u in 𝓝 x,
    (S.slots j).descriptor.IsBranch ((S.slots j).map u) (Y j u) ∧
    (S.slots j).descriptor.Bounded ((S.slots j).map u) (Y j u) ∧
    ∀ k,((S.slots j).directional k).descriptor.Bounded (((S.slots j).directional k).map u) (Y j u)

#print axioms CoefficientSlot.sample_sound

end CatalanCore.Uniform.Decay.Machine.SolveAux
