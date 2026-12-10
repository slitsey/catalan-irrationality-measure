module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Deficit.Sites
public import CatalanCore.Uniform.Decay.Machine.Lowner.Deficit.Slots
public import CatalanCore.Uniform.Decay.Machine.Lowner.Deficit.Riemann
public import CatalanCore.Uniform.Decay.Machine.Lowner.Deficit.Field
public import CatalanCore.Uniform.Decay.Machine.Lowner.Deficit.Probe

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner

open Set MeasureTheory Filter
open CatalanCore.Uniform.Decay.Class CatalanCore.Decay.WeakGas CatalanCore.Decay.Confluent

/-- Regular.deficit from continuity of the non-probe field on the support intervals and the prescribed upper
bound on the capacity integral. Each actual lattice step contributes its inverse density. -/
theorem regular_deficit_of_continuous (D : ClassDRationalDesign) (x₀ : ℝ) (C : Curve (ep D))
    (hpt : C.pt = resolve D x₀) (ρ : ℝ)
    (hcont : ∀ cs ∈ helperCosets D ++ probeCosets D, ∀ iv ∈ cs.support,
      ContinuousOn (siteField D C 0) (Icc (iv.1.val C.pt) (iv.2.val C.pt)))
    (hdd : capacityDeficit D C ρ ≤ C.dd 0) :
    ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ k,
      ∑ s ∈ slotSites ((ep D).sites C.pt n k) ((ep D).confSites C.pt n k),
        max (C.ℓ k - fieldPhi (X := fun _ => Site) ((ep D).gasA ρ) (ep D).chargeR
          (ep D).chargeR C.plane (ep D).image k s.1) 0 ≤ n * (C.dd k + δ) := by
  classical
  let L := ((ep D).species 0).cosets
  let f : ℝ → ℝ := fun t => max (C.ℓ 0 - siteField D C ρ t) 0
  let I : Fin L.length → ℝ := fun c =>
    ((L.get c).step : ℝ)⁻¹ * ((L.get c).support.map fun iv =>
      ∫ t in iv.1.val C.pt..iv.2.val C.pt, f t).sum
  have hgeo (c : Fin L.length) := coset_geometry D x₀ (L.get c) (List.get_mem _ _)
  have hjet : ∀ cs ∈ L, cs.jetOrd = 0 := fun cs hcs => (coset_geometry D x₀ cs hcs).1
  have hI : ∑ c, I c = capacityDeficit D C ρ := by
    rw [capacityDeficit,capacity_integral_eq,Fin.sum_univ_def,← List.ofFn_eq_map]
    change (List.ofFn (fun c : Fin L.length =>
      ((L.get c).step : ℝ)⁻¹ * ((L.get c).support.map fun iv =>
        ∫ t in iv.1.val C.pt..iv.2.val C.pt, f t).sum)).sum = _
    congr 1
    exact List.ofFn_getElem_eq_map L (fun cs => (cs.step : ℝ)⁻¹ *
      (cs.support.map fun iv => ∫ t in iv.1.val C.pt..iv.2.val C.pt, f t).sum)
  intro δ hδ
  let e : ℝ := δ / (L.length + 1)
  have he : 0 < e := by dsimp [e]; positivity
  have hcos (c : Fin L.length) :
      ∀ᶠ n : ℕ in atTop, ∑ q ∈ (L.get c).sites C.pt n, f q ≤ n * (I c + e) := by
    obtain ⟨hj,hd,a,b,hsupport,hab⟩ := hgeo c
    have hab' : a.val C.pt ≤ b.val C.pt := by simpa only [hpt] using hab
    have hc := hcont (L.get c) (List.get_mem _ _) (a,b) (by rw [hsupport]; simp)
    filter_upwards [coset_deficit_sum_upper D C ρ (C.ℓ 0) (L.get c) a b hsupport hd hab' hc he]      with n hn
    simpa only [I,hsupport,List.map_singleton,List.sum_singleton] using hn
  filter_upwards [Filter.eventually_all.mpr hcos] with n hn k
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  have hslot : ∑ s ∈ slotSites ((ep D).sites C.pt n 0) ((ep D).confSites C.pt n 0),
      max (C.ℓ 0 - fieldPhi (X := fun _ => Site) ((ep D).gasA ρ) (ep D).chargeR
        (ep D).chargeR C.plane (ep D).image 0 s.1) 0 =
      ∑ c : Fin L.length, ∑ q ∈ (L.get c).sites C.pt n, f q := by
    let F : Site → ℝ := fun s => max (C.ℓ 0 - fieldPhi (X := fun _ => Site) ((ep D).gasA ρ)
      (ep D).chargeR (ep D).chargeR C.plane (ep D).image 0 s) 0
    change (∑ s ∈ slotSites ((ep D).sites C.pt n 0) ((ep D).confSites C.pt n 0), F s.1) = _
    rw [plain_slot_sum C.pt n 0 hjet F]
    apply Finset.sum_congr rfl
    intro c hc
    apply Finset.sum_congr rfl
    intro q hq
    dsimp only [F,f]
    rw [field_at_coset]
  have herror : (L.length : ℝ) * e ≤ δ := by
    dsimp [e]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  rw [hslot]
  calc
    _ ≤ ∑ c : Fin L.length, (n : ℝ) * (I c + e) := Finset.sum_le_sum fun c _ => hn c
    _ = n * ((∑ c, I c) + (L.length : ℝ) * e) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib]
      simp
    _ ≤ n * (C.dd 0 + δ) :=
      mul_le_mul_of_nonneg_left (add_le_add (hI.trans_le hdd) herror) (Nat.cast_nonneg _)

#print axioms regular_deficit_of_continuous
end CatalanCore.Uniform.Decay.Machine.Lowner





