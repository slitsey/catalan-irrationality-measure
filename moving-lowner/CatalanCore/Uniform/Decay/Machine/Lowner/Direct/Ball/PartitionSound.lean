module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.PartitionCore
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.ValueSound
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open MeasureTheory Set
open CatalanCore.Uniform.Decay.CurveSign
/-- The sole remaining per-piece mathematical bridge. It is uniform in all
factor payloads, leaves and curves; no row provides this hypothesis. -/
def PackedPieceSound : Prop :=
  ∀{n : ℕ} (leaf : Lowner.Numbers.Box.ValueLeaf n) (pc : PieceCertificate)
    (factors : RowFactorTriple) (I : IntegralData), I.Regular →
    FactorsEnclose pc.a pc.h factors I → 0≤pc.a → pc.a+pc.h≤1 →
    (kernelPiece pc factors (leafImaginary leaf) (leafNegate leaf)).check=true →
    (let target := pieceTarget pc (leafNegate leaf)
     RatInterval.mk target.1 target.2).Contains
       ((leafComponent leaf).value (∫t in (pc.a:ℝ)..((pc.a+pc.h:ℚ):ℝ),I.integrand t))

theorem packedNumericSound_of_pieceSound (hpiece : PackedPieceSound) : NumericSound packedNumericTest := by
  intro n leaf certificate factors target I hI hfactor hchecked
  let prepared := certificate.pieces.map (fun p=>kernelPiece p (factors p) (leafImaginary leaf) (leafNegate leaf))
  have hparts : (prepared.all Kernel.Piece.check=true ∧ Kernel.partitionCheck 0 prepared=true) ∧
      (target.lo≤(kernelTarget prepared).lo ∧ (kernelTarget prepared).hi≤target.hi) := by
    simpa only [packedNumericTest,prepared,Kernel.checkIntegral,Bool.and_eq_true,decide_eq_true_eq,kernelTarget] using hchecked
  have hpos : ∀p∈prepared,0<p.h := fun p hp=>kernelPiece_positive p (List.all_eq_true.mp hparts.1.1 p hp)
  have hbound : ∀p∈prepared,0≤p.a → p.a+p.h≤1 →
      (RatInterval.mk p.target.1 p.target.2).Contains
        ((leafComponent leaf).value (∫t in (p.a:ℝ)..((p.a+p.h:ℚ):ℝ),I.integrand t)) := by
    intro p hp ha hb
    obtain ⟨pc,hpc,rfl⟩ := List.mem_map.mp hp
    exact hpiece leaf pc (factors pc) I hI (hfactor pc hpc) ha hb
      (List.all_eq_true.mp hparts.1.1 _ (List.mem_map.mpr ⟨pc,hpc,rfl⟩))
  have hh := kernel_partition_contains I hI (leafComponent leaf) prepared 0 (by norm_num) hparts.1.2 hpos hbound
  have he : (∫t in (0:ℝ)..1,I.integrand t)=I.value := by
    rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
    rfl
  simp only [Rat.cast_zero] at hh
  rw [he] at hh
  exact ⟨(Rat.cast_le.mpr hparts.2.1).trans hh.1,hh.2.trans (Rat.cast_le.mpr hparts.2.2)⟩

#print axioms packedNumericSound_of_pieceSound
end CatalanCore.Uniform.Decay.Machine.Direct
