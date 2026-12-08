module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Polynomial
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Packed
open Fast.Packing Polynomial Complex
 theorem polyMass_nonneg (p : Kernel.Poly) : 0≤p.mass := by unfold Kernel.Poly.mass; positivity
 theorem kernelProduct_nonneg (xs : List ℚ) (hx : ∀x∈xs,0≤x) : 0≤Kernel.product xs := by
  induction xs with
  | nil => simp [Kernel.product]
  | cons x xs ih => exact mul_nonneg (hx x (by simp)) (ih (fun z hz=>hx z (by simp [hz])))
 theorem product_actual_bound (ps : List Kernel.Poly) (zs : List ℂ) (u : ℂ) (hu : ‖u‖=1)
    (hv : ps.all Kernel.Poly.valid=true)
    (hz : List.Forall₂ (fun p z=>‖z-polyValue p u‖≤(p.radius:ℝ)) ps zs) :
    ‖zs.prod‖≤(Kernel.product (ps.map (fun p=>p.mass+p.radius)):ℝ) := by
  induction hz with
  | nil => simp [Kernel.product]
  | @cons p z ps zs hhead htail ih =>
    have hp : p.valid=true ∧ ps.all Kernel.Poly.valid=true := by simpa only [List.all_cons,Bool.and_eq_true] using hv
    have hm := polyValue_bound p hp.1 u hu
    have hr := (polyFacts_of_valid p hp.1).radius_nonneg
    have hmass := polyMass_nonneg p
    have hnorm : ‖z‖≤((p.mass+p.radius:ℚ):ℝ) := by
      have he : z=(z-polyValue p u)+polyValue p u := by ring
      rw [he]
      exact (norm_add_le _ _).trans (by rw [Rat.cast_add]; linarith)
    have hh := mul_le_mul hnorm (ih hp.2) (norm_nonneg _) (by exact_mod_cast add_nonneg hmass hr)
    simpa only [List.prod_cons,List.map_cons,Kernel.product,Rat.cast_mul,norm_mul] using hh
 theorem product_error (ps : List Kernel.Poly) (zs : List ℂ) (u : ℂ) (hu : ‖u‖=1)
    (hv : ps.all Kernel.Poly.valid=true)
    (hz : List.Forall₂ (fun p z=>‖z-polyValue p u‖≤(p.radius:ℝ)) ps zs) :
    ‖zs.prod-(ps.map (fun p=>polyValue p u)).prod‖≤(Kernel.radiusProduct ps:ℝ) := by
  induction hz with
  | nil => simp [Kernel.radiusProduct,Kernel.product]
  | @cons p z ps zs hhead htail ih =>
    have hp : p.valid=true ∧ ps.all Kernel.Poly.valid=true := by simpa only [List.all_cons,Bool.and_eq_true] using hv
    have hm := polyValue_bound p hp.1 u hu
    have hr := (polyFacts_of_valid p hp.1).radius_nonneg
    have hmass := polyMass_nonneg p
    have ht := product_actual_bound ps zs u hu hp.2 htail
    have he := ih hp.2
    have hid : z*zs.prod-polyValue p u*(ps.map (fun q=>polyValue q u)).prod=
        (z-polyValue p u)*zs.prod+polyValue p u*(zs.prod-(ps.map (fun q=>polyValue q u)).prod) := by ring
    simp only [List.prod_cons,List.map_cons]
    rw [hid]
    have h1 := mul_le_mul hhead ht (norm_nonneg zs.prod) (Rat.cast_nonneg.mpr hr)
    have h2 := (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left he (Rat.cast_nonneg.mpr hmass))
    have hn := (norm_add_le ((z-polyValue p u)*zs.prod) (polyValue p u*(zs.prod-(ps.map (fun q=>polyValue q u)).prod))).trans (add_le_add (by simpa only [norm_mul] using h1) (by simpa only [norm_mul] using h2))
    exact hn.trans (by simp only [Kernel.radiusProduct,Kernel.product,List.map_cons,Rat.cast_sub,Rat.cast_add,Rat.cast_mul]; ring_nf; exact le_rfl)
#print axioms product_actual_bound
#print axioms product_error
end CatalanCore.Uniform.Decay.Machine.Direct.Packed
