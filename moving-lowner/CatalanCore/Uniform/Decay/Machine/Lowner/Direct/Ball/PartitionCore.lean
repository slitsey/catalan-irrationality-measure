module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Backend
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Regular
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Component
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open MeasureTheory Set
open CatalanCore.Uniform.Decay.CurveSign

noncomputable def IntegralData.integrand (I : IntegralData) (t : ℝ) : ℂ :=
  I.numerator t/(I.denominator t*I.radical t)

theorem IntegralData.Regular.integrable (I : IntegralData) (hI : I.Regular)
    {a b : ℝ} (hab : a≤b) (ha : 0≤a) (hb : b≤1) :
    IntervalIntegrable I.integrand volume a b := by
  have hc : ContinuousOn I.integrand (Icc 0 1) :=
    hI.numerator.div (hI.denominator.mul hI.radical) hI.nonzero
  exact (hc.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab

theorem Component.add_value (c : Component) (x y : ℂ) : c.value (x+y)=c.value x+c.value y := by
  cases c <;> simp [Component.value,Complex.add_re,Complex.add_im] <;> ring

theorem kernelPiece_positive (p : Kernel.Piece) (hp : p.check=true) : 0<p.h := by
  simp only [Kernel.Piece.check,Bool.and_eq_true,decide_eq_true_eq] at hp
  tauto

def kernelTarget (ps : List Kernel.Piece) : RatInterval :=
  ⟨(ps.map (fun p=>p.target.1)).sum,(ps.map (fun p=>p.target.2)).sum⟩

theorem kernel_partition_end (ps : List Kernel.Piece) (cursor : ℚ)
    (hc : Kernel.partitionCheck cursor ps=true) : cursor+(ps.map Kernel.Piece.h).sum=1 := by
  induction ps generalizing cursor with
  | nil => simpa [Kernel.partitionCheck] using hc
  | cons p ps ih =>
    simp only [Kernel.partitionCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
    have ht := ih (cursor+p.h) hc.2
    simpa only [List.map_cons,List.sum_cons,add_assoc] using ht

theorem kernel_partition_contains (I : IntegralData) (hI : I.Regular) (component : Component)
    (ps : List Kernel.Piece) (cursor : ℚ) (hcursor : 0≤cursor)
    (hc : Kernel.partitionCheck cursor ps=true)
    (hpos : ∀p∈ps,0<p.h)
    (hp : ∀p∈ps,0≤p.a → p.a+p.h≤1 →
      (RatInterval.mk p.target.1 p.target.2).Contains
        (component.value (∫t in (p.a:ℝ)..((p.a+p.h:ℚ):ℝ),I.integrand t))) :
    (kernelTarget ps).Contains (component.value (∫t in (cursor:ℝ)..1,I.integrand t)) := by
  induction ps generalizing cursor with
  | nil =>
    have he : cursor=1 := by simpa [Kernel.partitionCheck] using hc
    subst cursor
    cases component <;> simp [kernelTarget,RatInterval.Contains,Component.value]
  | cons p ps ih =>
    have hparts : p.a=cursor ∧ Kernel.partitionCheck (cursor+p.h) ps=true := by
      simpa only [Kernel.partitionCheck,Bool.and_eq_true,decide_eq_true_eq] using hc
    have hph := hpos p (by simp)
    have htailpos : ∀q∈ps,0<q.h := fun q hq=>hpos q (by simp [hq])
    have hsum : 0≤(ps.map Kernel.Piece.h).sum := List.sum_nonneg (by
      intro x hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
      exact (htailpos q hq).le)
    have hend := kernel_partition_end ps (cursor+p.h) hparts.2
    have hmid : cursor+p.h≤1 := by linarith
    have hmid0 : 0≤cursor+p.h := by linarith
    have hcursor1 : cursor≤1 := by linarith
    have hhead := hp p (by simp) (by simpa [hparts.1] using hcursor) (by simpa [hparts.1] using hmid)
    have htail := ih (cursor+p.h) hmid0 hparts.2 htailpos
      (fun q hq=>hp q (by simp [hq]))
    have hh : IntervalIntegrable I.integrand volume (cursor:ℝ) ((cursor+p.h:ℚ):ℝ) :=
      IntegralData.Regular.integrable I hI (by exact_mod_cast (le_add_of_nonneg_right hph.le : cursor≤cursor+p.h))
        (by exact_mod_cast hcursor) (by exact_mod_cast hmid)
    have ht : IntervalIntegrable I.integrand volume ((cursor+p.h:ℚ):ℝ) 1 :=
      IntegralData.Regular.integrable I hI (by exact_mod_cast hmid) (by exact_mod_cast hmid0) le_rfl
    rw [hparts.1] at hhead
    rw [←intervalIntegral.integral_add_adjacent_intervals hh ht,Component.add_value]
    constructor
    · simpa only [kernelTarget,List.map_cons,List.sum_cons,Rat.cast_add] using add_le_add hhead.1 htail.1
    · simpa only [kernelTarget,List.map_cons,List.sum_cons,Rat.cast_add] using add_le_add hhead.2 htail.2


end CatalanCore.Uniform.Decay.Machine.Direct
