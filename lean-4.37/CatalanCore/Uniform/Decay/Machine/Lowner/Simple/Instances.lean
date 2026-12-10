module
 public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Certificates
 @[expose] public section
 set_option maxRecDepth 100000
 set_option maxHeartbeats 0
 namespace CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Rows
 
 def row11Ranges : CoordinateRanges where
  radLo := (69854306582692917703/250000000000000000000)
  radHi := (2794172263307716708121/10000000000000000000000)
  vLo := (-3509880333002162707/10000000000000000000)
  vHi := (-35098803330021627069/100000000000000000000)
  ALo := (7090053442414628387/10000000000000000000)
  AHi := (7090053442414628389/10000000000000000000)
  xiLo := (-359268847703739119/1000000000000000000)
  xiHi := (-179634423851869559/500000000000000000)
  etaSqLo := (3857867899378471/25000000000000000)
  etaSqHi := (3086294319502777/20000000000000000)
  etaLo := (3928291180337053/10000000000000000)
  etaHi := (785658236067411/2000000000000000)

theorem row11Certificate : CoordinateCertificate row11 row11Bracket row11Ranges := by
  constructor <;> decide +kernel

theorem row11_shape : ∃ t : ℝ, t ∈ Set.Icc (row11Bracket.lo:ℝ) row11Bracket.hi ∧ Shape row11 (coordinates row11 t) :=
  certified_shape row11 row11Bracket row11Ranges row11Certificate

#print axioms row11_shape

def row15Ranges : CoordinateRanges where
  radLo := (1405588131762280054069/5000000000000000000000)
  radHi := (2811176263524560108139/10000000000000000000000)
  vLo := (-36696445725828524051/100000000000000000000)
  vHi := (-733928914516570481/2000000000000000000)
  ALo := (372455975129595869/500000000000000000)
  AHi := (7449119502591917381/10000000000000000000)
  xiLo := (-357566330406647713/1000000000000000000)
  xiHi := (-11173947825207741/31250000000000000)
  etaSqLo := (15908645814248481/100000000000000000)
  etaSqHi := (7954322907124241/50000000000000000)
  etaLo := (997141095026441/2500000000000000)
  etaHi := (797712876021153/2000000000000000)

theorem row15Certificate : CoordinateCertificate row15 row15Bracket row15Ranges := by
  constructor <;> decide +kernel

theorem row15_shape : ∃ t : ℝ, t ∈ Set.Icc (row15Bracket.lo:ℝ) row15Bracket.hi ∧ Shape row15 (coordinates row15 t) :=
  certified_shape row15 row15Bracket row15Ranges row15Certificate

#print axioms row15_shape

end CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Rows
