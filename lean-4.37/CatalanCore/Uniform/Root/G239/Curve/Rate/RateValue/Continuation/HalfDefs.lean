module

public import CatalanCore.Uniform.Root.G239.Curve.FamilyBase
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.InfinityPath
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.H0Data
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.H1Data
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.H2Data
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Z3Data
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Function

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Filter Topology Bornology Set
open CatalanCore.Uniform.Decay.Machine.Direct
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

/-- Endpoint evaluation of an approximation input, with no stored output value. -/
noncomputable def halfSeed (p : Kernel.Poly) : ℂ :=
  Packed.kernelFunction p 0 1 1/(2*(unitScale:ℂ))

/-- The fourth centre is derived by the quartic Vieta identity. -/
noncomputable def halfRootCentre (k : Fin 4) : ℂ :=
  let z : ℂ := 1/2
  let P := CatalanCore.GNV.g239
  let c0 := -(AlgebraicData.a1 P:ℂ)/(z+Complex.I)+halfSeed Arithmetic.H0.approximation
  let c1 := -(AlgebraicData.beta P:ℂ)/(z+Complex.I)+halfSeed Arithmetic.H1.approximation
  let c2 := halfSeed Arithmetic.H2.approximation
  let total := ((AlgebraicData.a2 P-AlgebraicData.b2 P:ℝ):ℂ)/(z-1)-
    ((2*AlgebraicData.a3 P+AlgebraicData.b1 P:ℝ):ℂ)/z
  (![c0,c1,c2,total-c0-c1-c2] : Fin 4 → ℂ) k

noncomputable def seedFunction (p : Kernel.Poly) (s : ℝ) : ℂ :=
  Packed.kernelFunction p 0 1 s/(2*(unitScale:ℂ))

noncomputable def halfApprox (i : Fin 3) (s : ℝ) : ℂ :=
  seedFunction ((![Arithmetic.H0.approximation,Arithmetic.H1.approximation,
    Arithmetic.H2.approximation] : Fin 3 → Kernel.Poly) i) s

noncomputable def halfReference (i : Fin 3) (z : ℂ) : ℂ :=
  ((![-AlgebraicData.a1 CatalanCore.GNV.g239,-AlgebraicData.beta CatalanCore.GNV.g239,0] :
    Fin 3 → ℝ) i : ℂ)/(z+Complex.I)

noncomputable def rootSum (z : ℂ) : ℂ :=
  ((AlgebraicData.a2 CatalanCore.GNV.g239-AlgebraicData.b2 CatalanCore.GNV.g239:ℝ):ℂ)/(z-1)-
    ((2*AlgebraicData.a3 CatalanCore.GNV.g239+AlgebraicData.b1 CatalanCore.GNV.g239:ℝ):ℂ)/z

/-- The first three physical roots are the input-chart roots; the fourth is Vieta. -/
noncomputable def halfPhysical (u : Fin 3 → ℝ → ℂ) (k : Fin 4) (s : ℝ) : ℂ :=
  let z := infinityPath (1/2) (5/4) 1 s
  let y : Fin 3 → ℂ := fun i => halfReference i z+(s:ℂ)^2*u i s
  if hk : k.val<3 then y ⟨k.val,hk⟩ else rootSum z-∑ i, y i

noncomputable def halfMiddleCentre (k : Fin 4) : ℂ := halfPhysical halfApprox k (1/2)

noncomputable def zeroApprox (s : ℝ) : ℂ := seedFunction Arithmetic.Z3.approximation s

noncomputable def zeroReference (z : ℂ) : ℂ :=
  -(AlgebraicData.b1 CatalanCore.GNV.g239:ℂ)/z-
    (AlgebraicData.b2 CatalanCore.GNV.g239:ℂ)/(z-1)-1/(z+Complex.I)

noncomputable def zeroPhysical (u : ℝ → ℂ) (s : ℝ) : ℂ :=
  zeroReference (infinityPath 0 (5/4) 2 s)+(s:ℂ)^4*u s

noncomputable def zeroMiddleCentre : ℂ := zeroPhysical zeroApprox (1/2)

/-- continuous chart roots, physical formulas, infinity residues and
uniqueness on the half-anchor path. No QuarticRegular premise is used. -/
structure HalfChartRoots (t : NodeParameter) where
  u : Fin 3 → ℝ → ℂ
  continuous : ∀ i, ContinuousOn (u i) (Icc (0:ℝ) 1)
  close : ∀ i s, s∈Icc (0:ℝ) 1 → ‖u i s-halfApprox i s‖≤1/1000000
  quartic : ∀ k s, s∈Ioo (0:ℝ) 1 →
    (familyData t).G (halfPhysical u k s) (infinityPath (1/2) (5/4) 1 s)=0
  physical_continuous : ∀ k, ContinuousOn (halfPhysical u k) (Ioo (0:ℝ) 1)
  injective : ∀ s∈Ioo (0:ℝ) 1, Function.Injective (fun k => halfPhysical u k s)
  infinity : ∀ k, Tendsto (fun s : ℝ => infinityPath (1/2) (5/4) 1 s*halfPhysical u k s)
    (𝓝[>] 0) (𝓝 ((![-AlgebraicData.a1 CatalanCore.GNV.g239,
      -AlgebraicData.beta CatalanCore.GNV.g239,0,-AlgebraicData.beta CatalanCore.GNV.g239] :
        Fin 4 → ℝ) k : ℂ))
  unique : ∀ (i : Fin 3) s, s∈Ioo (0:ℝ) 1 → ∀ y : ℂ,
    (familyData t).G y (infinityPath (1/2) (5/4) 1 s)=0 →
    ‖(y-halfReference i (infinityPath (1/2) (5/4) 1 s))/(s:ℂ)^2-halfApprox i s‖≤1/10000 →
    y=halfPhysical u i.castSucc s
  middle_disc : ∀ k, ‖halfPhysical u k (1/2)-halfMiddleCentre k‖≤1/1000000
  middle_unique : ∀ k (y : ℂ), (familyData t).G y ((1/2:ℂ)+5/4*Complex.I)=0 →
    ‖y-halfMiddleCentre k‖≤1/1000000 → y=halfPhysical u k (1/2)

/-- the corrected last-sheet chart is labelled at zero by residue -b1. -/
structure ZeroChartRoot (t : NodeParameter) where
  u : ℝ → ℂ
  continuous : ContinuousOn u (Icc (0:ℝ) 1)
  close : ∀ s∈Icc (0:ℝ) 1, ‖u s-zeroApprox s‖≤1/1000000
  quartic : ∀ s∈Ioo (0:ℝ) 1,
    (familyData t).G (zeroPhysical u s) (infinityPath 0 (5/4) 2 s)=0
  physical_continuous : ContinuousOn (zeroPhysical u) (Ioo (0:ℝ) 1)
  infinity : Tendsto (fun s : ℝ => infinityPath 0 (5/4) 2 s*zeroPhysical u s)
    (𝓝[>] 0) (𝓝 (-(AlgebraicData.beta CatalanCore.GNV.g239):ℂ))
  zero : Tendsto (fun s : ℝ => infinityPath 0 (5/4) 2 s*zeroPhysical u s)
    (𝓝[<] 1) (𝓝 (-(AlgebraicData.b1 CatalanCore.GNV.g239):ℂ))
  unique : ∀ s∈Ioo (0:ℝ) 1, ∀ y : ℂ,
    (familyData t).G y (infinityPath 0 (5/4) 2 s)=0 →
    ‖(y-zeroReference (infinityPath 0 (5/4) 2 s))/(s:ℂ)^4-zeroApprox s‖≤1/10000 →
    y=zeroPhysical u s
  middle_disc : ‖zeroPhysical u (1/2)-zeroMiddleCentre‖≤1/1000000
  middle_unique : ∀ y : ℂ, (familyData t).G y (5/4*Complex.I)=0 →
    ‖y-zeroMiddleCentre‖≤1/1000000 → y=zeroPhysical u (1/2)


end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
