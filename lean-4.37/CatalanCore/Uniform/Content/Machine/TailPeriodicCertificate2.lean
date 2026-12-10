module

public import CatalanCore.Uniform.Content.Machine.TailPeriodicCertificate

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.UR
open GuardedDensity

namespace TailCompiler

/-! ## The periodic certificate -/

/-- A score whose value on the reciprocal coordinate `P*m + t` does not depend on the period
index `m`: only the phase `t` appears. Its sign rows beyond the constant one vanish. -/
def PerScore (P : ℚ) (x : Score) : Prop :=
  x.a.l = 0 ∧ x.a.q = 0 ∧ x.b.q = 0 ∧ x.b.l + P * x.a.c = 0

/-- An integer expression compiles on every span to a cover whose pieces are integer
constants with the common drift `d`. -/
def IntGood (P : ℚ) (env : List Poly) (I : IExpr) (d : ℤ) : Prop :=
  ∀ w : Span, w.lower < w.upper → ∃ xs, integerSeries P env w I = some xs ∧
    checkCover w.upper w.lower xs = true ∧
    ∀ p ∈ xs, ∃ z : ℤ, p.value = ⟨(z : ℚ), (d : ℚ), 0⟩

def GuardGood (P : ℚ) (env : List Poly) (g : Guard) : Prop :=
  ∀ w : Span, w.lower < w.upper → ∃ xs, guardSeries P env w g = some xs ∧
    checkCover w.upper w.lower xs = true

/-- The structural certificate: on every span the expression compiles to a cover of
periodic scores. -/
def PerGood (P : ℚ) (env : List Poly) (E : GExpr) : Prop :=
  ∀ w : Span, w.lower < w.upper → ∃ xs, scoreSeries P env w E = some xs ∧
    checkCover w.upper w.lower xs = true ∧ ∀ p ∈ xs, PerScore P p.value

theorem perScore_add {P : ℚ} {x y : Score} (hx : PerScore P x) (hy : PerScore P y) :
    PerScore P (x.add y) := by
  obtain ⟨a1, a2, a3, a4⟩ := hx
  obtain ⟨b1, b2, b3, b4⟩ := hy
  simp only [PerScore, Score.add, Poly.add]
  refine ⟨by rw [a1, b1]; ring, by rw [a2, b2]; ring, by rw [a3, b3]; ring, by linarith⟩

theorem perScore_scale {P : ℚ} (c : ℚ) {x : Score} (hx : PerScore P x) :
    PerScore P (x.scale c) := by
  obtain ⟨a1, a2, a3, a4⟩ := hx
  simp only [PerScore, Score.scale, Poly.scale]
  refine ⟨by rw [a1]; ring, by rw [a2]; ring, by rw [a3]; ring, by linear_combination c * a4⟩

theorem perScore_sub {P : ℚ} {x y : Score} (hx : PerScore P x) (hy : PerScore P y) :
    PerScore P (x.sub y) := perScore_add hx (perScore_scale _ hy)

theorem perScore_zero (P : ℚ) : PerScore P Score.zero := by
  simp [PerScore, Score.zero, Poly.zero]

theorem perScore_signs {P : ℚ} {x : Score} (hx : PerScore P x) :
    (x.signs P).linear.intercept = 0 ∧ (x.signs P).linear.slope = 0 ∧
    (x.signs P).quadratic.intercept = 0 ∧ (x.signs P).quadratic.slope = 0 ∧
    (x.signs P).cubic.intercept = 0 ∧ (x.signs P).cubic.slope = 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := hx
  simp only [Score.signs]
  refine ⟨a4, a1, ?_, a2, ?_, by simp⟩
  · rw [a3, a1]; ring
  · rw [a2]; ring

/-! ### Integer expressions -/

theorem IntGood.coefficient {P : ℚ} {env : List Poly} {a : ICoeff} {z d : ℤ}
    (h : indexPoly env a = some ⟨(z : ℚ), (d : ℚ), 0⟩) : IntGood P env (.coefficient a) d := by
  intro w hw
  refine ⟨onePiece w ⟨(z : ℚ), (d : ℚ), 0⟩, ?_, pcov_one w hw _, ?_⟩
  · simp [integerSeries, h]
  · intro p hp
    simp only [onePiece, List.mem_singleton] at hp
    subst hp
    exact ⟨z, rfl⟩

theorem IntGood.floor {P : ℚ} {env : List Poly} {a : Affine} {b c : ℚ} {d : ℤ}
    (h : floorData P env a = some (b, c, d)) : IntGood P env (.floor a) d := by
  intro w hw
  obtain ⟨hc, hq⟩ := pfloorSeries_cov w hw b c d
  refine ⟨floorSeries w b c d, ?_, hc, hq⟩
  simp [integerSeries, h]

theorem IntGood.add {P : ℚ} {env : List Poly} {a b : IExpr} {d e : ℤ}
    (ha : IntGood P env a d) (hb : IntGood P env b e) : IntGood P env (.add a b) (d + e) := by
  intro w hw
  obtain ⟨xs, hxs, hcx, hqx⟩ := ha w hw
  obtain ⟨ys, hys, hcy, hqy⟩ := hb w hw
  refine ⟨mapPieces (fun (x, y) => x.add y) (overlay xs ys), ?_, ?_, ?_⟩
  · simp [integerSeries, hxs, hys]
  · rw [pcov_map]; exact poverlay_cov xs ys w.lower w.lower w.upper hcx le_rfl hcy
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have key := poverlay_prop (fun v : Poly => ∃ z : ℤ, v = ⟨(z : ℚ), (d : ℚ), 0⟩)
      (fun v : Poly => ∃ z : ℤ, v = ⟨(z : ℚ), (e : ℚ), 0⟩)
      (fun v => ∃ z : ℤ, v.1.add v.2 = ⟨(z : ℚ), ((d + e : ℤ) : ℚ), 0⟩)
      (by
        rintro u v ⟨z1, rfl⟩ ⟨z2, rfl⟩
        exact ⟨z1 + z2, by simp [Poly.add]⟩) xs ys
      (fun x hx => hqx x hx) (fun y hy => hqy y hy) q hq
    exact key

theorem IntGood.neg {P : ℚ} {env : List Poly} {a : IExpr} {d : ℤ}
    (ha : IntGood P env a d) : IntGood P env (.neg a) (-d) := by
  intro w hw
  obtain ⟨xs, hxs, hcx, hqx⟩ := ha w hw
  refine ⟨mapPieces (Poly.scale (-1)) xs, ?_, ?_, ?_⟩
  · simp [integerSeries, hxs]
  · rw [pcov_map]; exact hcx
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨z, hz⟩ := hqx q hq
    exact ⟨-z, by simp [Poly.scale, hz]⟩

/-! ### Guards -/

theorem GuardGood.integer {P : ℚ} {env : List Poly} {a b : IExpr} {d : ℤ} {strict : Bool}
    (ha : IntGood P env a d) (hb : IntGood P env b d) :
    GuardGood P env (.integer a b strict) := by
  intro w hw
  obtain ⟨xs, hxs, hcx, hqx⟩ := ha w hw
  obtain ⟨ys, hys, hcy, hqy⟩ := hb w hw
  have hov := poverlay_cov xs ys w.lower w.lower w.upper hcx le_rfl hcy
  have hprop := poverlay_prop (fun v : Poly => ∃ z : ℤ, v = ⟨(z : ℚ), (d : ℚ), 0⟩)
    (fun v : Poly => ∃ z : ℤ, v = ⟨(z : ℚ), (d : ℚ), 0⟩)
    (fun v => (v.2.sub v.1).l = 0 ∧ (v.2.sub v.1).q = 0)
    (by
      rintro u v ⟨z1, rfl⟩ ⟨z2, rfl⟩
      simp [Poly.sub, Poly.add, Poly.scale]) xs ys
    (fun x hx => hqx x hx) (fun y hy => hqy y hy)
  obtain ⟨zs, hzs, hcz, -⟩ := prefine_cov (fun _ : Bool => True)
    (fun w (p : Poly × Poly) => (polySigns (p.2.sub p.1)).decisions w strict)
    (overlay xs ys) w.lower w.upper hov (by
      intro x hx
      have hxb := (pcov_bounds _ _ _ hov).2 x hx
      have hv := hprop x hx
      obtain ⟨ds, hds, hdc⟩ := psigns_cover (polySigns (x.value.2.sub x.value.1)) x.span hxb.2.2
        strict (by simp [polySigns, hv.1]) (by simp [polySigns, hv.2]) (by simp [polySigns])
      exact ⟨ds, hds, hdc, fun _ _ => trivial⟩)
  refine ⟨zs, ?_, hcz⟩
  simp only [guardSeries, hxs, hys]
  exact hzs

theorem GuardGood.affine {P : ℚ} {env : List Poly} {a : Affine} {z : Score} {strict : Bool}
    (hz : guardScore env a = some z) (hp : PerScore P z) :
    GuardGood P env (.affine a strict) := by
  intro w hw
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := perScore_signs hp
  obtain ⟨xs, hxs, hc⟩ := psigns_cover (z.signs P) w hw strict ⟨h1, h2⟩ ⟨h3, h4⟩ ⟨h5, h6⟩
  exact ⟨xs, by simp [guardSeries, hz, hxs], hc⟩

theorem GuardGood.and {P : ℚ} {env : List Poly} {a b : Guard}
    (ha : GuardGood P env a) (hb : GuardGood P env b) : GuardGood P env (.and a b) := by
  intro w hw
  obtain ⟨xs, hxs, hcx⟩ := ha w hw
  obtain ⟨ys, hys, hcy⟩ := hb w hw
  refine ⟨mapPieces (fun (x, y) => x && y) (overlay xs ys), ?_, ?_⟩
  · simp [guardSeries, hxs, hys]
  · rw [pcov_map]; exact poverlay_cov xs ys w.lower w.lower w.upper hcx le_rfl hcy

theorem GuardGood.or {P : ℚ} {env : List Poly} {a b : Guard}
    (ha : GuardGood P env a) (hb : GuardGood P env b) : GuardGood P env (.or a b) := by
  intro w hw
  obtain ⟨xs, hxs, hcx⟩ := ha w hw
  obtain ⟨ys, hys, hcy⟩ := hb w hw
  refine ⟨mapPieces (fun (x, y) => x || y) (overlay xs ys), ?_, ?_⟩
  · simp [guardSeries, hxs, hys]
  · rw [pcov_map]; exact poverlay_cov xs ys w.lower w.lower w.upper hcx le_rfl hcy

theorem GuardGood.not {P : ℚ} {env : List Poly} {a : Guard}
    (ha : GuardGood P env a) : GuardGood P env (.not a) := by
  intro w hw
  obtain ⟨xs, hxs, hcx⟩ := ha w hw
  exact ⟨mapPieces (!·) xs, by simp [guardSeries, hxs], by rw [pcov_map]; exact hcx⟩


/-! ### Scores -/

theorem readInt_intCast (z : ℤ) : readInt (z : ℚ) = some z := by
  simp [readInt]

theorem readShift_int (z d : ℤ) : Poly.readShift ⟨(z : ℚ), (d : ℚ), 0⟩ = some (z, d) := by
  simp [Poly.readShift, readInt_intCast]

theorem psumSeries_good {α : Type} (P : ℚ) (w : Span) (hw : w.lower < w.upper)
    (f : α → Option (Series Score))
    (hf : ∀ a, ∃ xs, f a = some xs ∧ checkCover w.upper w.lower xs = true ∧
      ∀ p ∈ xs, PerScore P p.value) :
    ∀ l : List α, ∃ xs, sumSeries w f l = some xs ∧ checkCover w.upper w.lower xs = true ∧
      ∀ p ∈ xs, PerScore P p.value
  | [] => by
    refine ⟨onePiece w Score.zero, by simp [sumSeries], pcov_one w hw _, ?_⟩
    intro p hp
    simp only [onePiece, List.mem_singleton] at hp
    subst hp
    exact perScore_zero P
  | a :: as => by
    obtain ⟨xs, hxs, hcx, hqx⟩ := hf a
    obtain ⟨ys, hys, hcy, hqy⟩ := psumSeries_good P w hw f hf as
    refine ⟨mapPieces (fun (x, y) => x.add y) (overlay xs ys), by simp [sumSeries, hxs, hys],
      ?_, ?_⟩
    · rw [pcov_map]; exact poverlay_cov xs ys w.lower w.lower w.upper hcx le_rfl hcy
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact poverlay_prop (PerScore P) (PerScore P) (fun v => PerScore P (v.1.add v.2))
        (fun u v hu hv => perScore_add hu hv) xs ys hqx hqy q hq

theorem PerGood.residue {P : ℚ} {env : List Poly} {a : ReciprocalAffine} {b c : ℚ} {d : ℤ}
    (h : floorData P env a.toAffine = some (b, c, d)) : PerGood P env (.residue a) := by
  intro w hw
  obtain ⟨hc, -⟩ := pfloorSeries_cov w hw b c d
  refine ⟨mapPieces (fun p => ⟨Poly.const c, ⟨b - p.c, -(P * c), 0⟩⟩) (floorSeries w b c d),
    ?_, ?_, ?_⟩
  · simp [scoreSeries, residueSeries, h]
  · rw [pcov_map]; exact hc
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    simp only [PerScore, Poly.const]
    refine ⟨by simp, by simp, by simp, ?_⟩
    ring

theorem PerGood.affine {P : ℚ} {env : List Poly} {a b o : Coeff} {pa pb : Poly}
    (ha : coeffPoly env a = some pa) (hb : coeffPoly env b = some pb)
    (h : PerScore P ⟨pa, pb⟩) : PerGood P env (.affine a b o) := by
  intro w hw
  refine ⟨onePiece w ⟨pa, pb⟩, by simp [scoreSeries, ha, hb], pcov_one w hw _, ?_⟩
  intro p hp
  simp only [onePiece, List.mem_singleton] at hp
  subst hp
  exact h

theorem PerGood.add {P : ℚ} {env : List Poly} {a b : GExpr}
    (ha : PerGood P env a) (hb : PerGood P env b) : PerGood P env (.add a b) := by
  intro w hw
  obtain ⟨xs, hxs, hcx, hqx⟩ := ha w hw
  obtain ⟨ys, hys, hcy, hqy⟩ := hb w hw
  refine ⟨mapPieces (fun (x, y) => x.add y) (overlay xs ys), by simp [scoreSeries, hxs, hys],
    ?_, ?_⟩
  · rw [pcov_map]; exact poverlay_cov xs ys w.lower w.lower w.upper hcx le_rfl hcy
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact poverlay_prop (PerScore P) (PerScore P) (fun v => PerScore P (v.1.add v.2))
      (fun u v hu hv => perScore_add hu hv) xs ys hqx hqy q hq

theorem PerGood.scale {P : ℚ} {env : List Poly} (c : ℚ) {a : GExpr}
    (ha : PerGood P env a) : PerGood P env (.scale c a) := by
  intro w hw
  obtain ⟨xs, hxs, hcx, hqx⟩ := ha w hw
  refine ⟨mapPieces (Score.scale c) xs, by simp [scoreSeries, hxs], ?_, ?_⟩
  · rw [pcov_map]; exact hcx
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact perScore_scale c (hqx q hq)

theorem PerGood.choose {P : ℚ} {env : List Poly} {g : Guard} {yes no : GExpr}
    (hg : GuardGood P env g) (hy : PerGood P env yes) (hn : PerGood P env no) :
    PerGood P env (.choose g yes no) := by
  intro w hw
  obtain ⟨xs, hxs, hcx⟩ := hg w hw
  obtain ⟨zs, hzs, hcz, hqz⟩ := prefine_cov (PerScore P)
    (fun w takeYes => if takeYes then scoreSeries P env w yes else scoreSeries P env w no)
    xs w.lower w.upper hcx (by
      intro x hx
      have hb := (pcov_bounds _ _ _ hcx).2 x hx
      cases hv : x.value
      · obtain ⟨ys, h1, h2, h3⟩ := hn x.span hb.2.2
        exact ⟨ys, by simp [h1], h2, h3⟩
      · obtain ⟨ys, h1, h2, h3⟩ := hy x.span hb.2.2
        exact ⟨ys, by simp [h1], h2, h3⟩)
  refine ⟨zs, ?_, hcz, hqz⟩
  simp only [scoreSeries, hxs]
  exact hzs

theorem pextreme_good {P : ℚ} (w : Span) (hw : w.lower < w.upper) (maximum : Bool)
    {x y : Score} (hx : PerScore P x) (hy : PerScore P y) :
    ∃ xs, chooseExtreme P w maximum x y = some xs ∧ checkCover w.upper w.lower xs = true ∧
      ∀ p ∈ xs, PerScore P p.value := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := perScore_signs (perScore_sub hx hy)
  obtain ⟨ds, hds, hdc⟩ := psigns_cover ((x.sub y).signs P) w hw false ⟨h1, h2⟩ ⟨h3, h4⟩
    ⟨h5, h6⟩
  refine ⟨mapPieces (fun first => if first == maximum then x else y) ds,
    by simp [chooseExtreme, hds], by rw [pcov_map]; exact hdc, ?_⟩
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  simp only
  split_ifs
  · exact hx
  · exact hy

theorem pextreme_series {P : ℚ} {env : List Poly} {a b : GExpr} (maximum : Bool)
    (ha : PerGood P env a) (hb : PerGood P env b) (w : Span) (hw : w.lower < w.upper) :
    ∃ zs, (do
      let xs ← scoreSeries P env w a
      let ys ← scoreSeries P env w b
      refinePieces (fun w (x, y) => chooseExtreme P w maximum x y) (overlay xs ys)) = some zs ∧
      checkCover w.upper w.lower zs = true ∧ ∀ p ∈ zs, PerScore P p.value := by
  obtain ⟨xs, hxs, hcx, hqx⟩ := ha w hw
  obtain ⟨ys, hys, hcy, hqy⟩ := hb w hw
  have hov := poverlay_cov xs ys w.lower w.lower w.upper hcx le_rfl hcy
  have hprop := poverlay_prop (PerScore P) (PerScore P) (fun v => PerScore P v.1 ∧ PerScore P v.2)
    (fun u v hu hv => ⟨hu, hv⟩) xs ys hqx hqy
  obtain ⟨zs, hzs, hcz, hqz⟩ := prefine_cov (PerScore P)
    (fun w (p : Score × Score) => chooseExtreme P w maximum p.1 p.2)
    (overlay xs ys) w.lower w.upper hov (by
      intro x hx
      have hb' := (pcov_bounds _ _ _ hov).2 x hx
      obtain ⟨hu, hv⟩ := hprop x hx
      obtain ⟨ds, hds, hdc, hdq⟩ := pextreme_good x.span hb'.2.2 maximum hu hv
      exact ⟨ds, hds, hdc, hdq⟩)
  refine ⟨zs, ?_, hcz, hqz⟩
  simp only [hxs, hys, Option.bind_eq_bind, Option.bind_some]
  exact hzs

theorem PerGood.min {P : ℚ} {env : List Poly} {a b : GExpr}
    (ha : PerGood P env a) (hb : PerGood P env b) : PerGood P env (.min a b) := by
  intro w hw
  obtain ⟨zs, hzs, hc, hq⟩ := pextreme_series false ha hb w hw
  exact ⟨zs, hzs, hc, hq⟩

theorem PerGood.max {P : ℚ} {env : List Poly} {a b : GExpr}
    (ha : PerGood P env a) (hb : PerGood P env b) : PerGood P env (.max a b) := by
  intro w hw
  obtain ⟨zs, hzs, hc, hq⟩ := pextreme_series true ha hb w hw
  exact ⟨zs, hzs, hc, hq⟩

theorem PerGood.labels {P : ℚ} {env : List Poly} {order : List ℤ} {body : GExpr}
    (hb : ∀ k : ℤ, PerGood P (Poly.const (k : ℚ) :: env) body) :
    PerGood P env (.labels order body) := by
  intro w hw
  obtain ⟨xs, hxs, hc, hq⟩ := psumSeries_good P w hw
    (fun k : ℤ => scoreSeries P (Poly.const (k : ℚ) :: env) w body)
    (fun k => hb k w hw) order
  exact ⟨xs, by simpa [scoreSeries] using hxs, hc, hq⟩

theorem PerGood.sum {P : ℚ} {env : List Poly} {lo hi : IExpr} {body : GExpr} {d : ℤ}
    (hlo : IntGood P env lo d) (hhi : IntGood P env hi d)
    (hb : ∀ k : ℤ, PerGood P (⟨(k : ℚ), (d : ℚ), 0⟩ :: env) body) :
    PerGood P env (.sum lo hi body) := by
  intro w hw
  obtain ⟨xs, hxs, hcx, hqx⟩ := hlo w hw
  obtain ⟨ys, hys, hcy, hqy⟩ := hhi w hw
  have hov := poverlay_cov xs ys w.lower w.lower w.upper hcx le_rfl hcy
  have hprop := poverlay_prop (fun v : Poly => ∃ z : ℤ, v = ⟨(z : ℚ), (d : ℚ), 0⟩)
    (fun v : Poly => ∃ z : ℤ, v = ⟨(z : ℚ), (d : ℚ), 0⟩)
    (fun v => (∃ z : ℤ, v.1 = ⟨(z : ℚ), (d : ℚ), 0⟩) ∧ ∃ z : ℤ, v.2 = ⟨(z : ℚ), (d : ℚ), 0⟩)
    (fun u v hu hv => ⟨hu, hv⟩) xs ys hqx hqy
  obtain ⟨zs, hzs, hcz, hqz⟩ := prefine_cov (PerScore P)
    (fun w (p : Poly × Poly) => do
      let (l, d') ← p.1.readShift
      let (r, e) ← p.2.readShift
      if d' ≠ e then none else
        sumSeries w (fun k : ℤ => scoreSeries P (⟨(k : ℚ), (d' : ℚ), 0⟩ :: env) w body)
          (GExpr.indices l r))
    (overlay xs ys) w.lower w.upper hov (by
      intro x hx
      have hb' := (pcov_bounds _ _ _ hov).2 x hx
      obtain ⟨⟨z1, h1⟩, ⟨z2, h2⟩⟩ := hprop x hx
      obtain ⟨ss, hss, hsc, hsq⟩ := psumSeries_good P x.span hb'.2.2
        (fun k : ℤ => scoreSeries P (⟨(k : ℚ), (d : ℚ), 0⟩ :: env) x.span body)
        (fun k => hb k x.span hb'.2.2) (GExpr.indices z1 z2)
      refine ⟨ss, ?_, hsc, hsq⟩
      rw [h1, h2]
      simp [readShift_int, hss])
  refine ⟨zs, ?_, hcz, hqz⟩
  simp only [scoreSeries, hxs, hys, Option.bind_eq_bind, Option.bind_some]
  exact hzs

/-! ### Terminal assembly -/

private theorem ptraverse_exists {α β : Type} (xs : List α) (f : α → Option β)
    (h : ∀ a ∈ xs, ∃ b, f a = some b) : ∃ ys, traverse f xs = some ys := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons a xs ih =>
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨ys, hys⟩ := ih (fun c hc => h c (List.mem_cons_of_mem a hc))
    exact ⟨b :: ys, by simp [traverse, hb, hys]⟩

end TailCompiler

/-- S3. A structural periodic certificate makes the shared emitter succeed. -/
theorem GExpr.tailEmit_ne_none_of_perGood (E : GExpr) (X : ℚ)
    (h : TailCompiler.PerGood (((Max.max 1 (TailCompiler.scorePeriod E) : ℕ) : ℚ)) [] E) :
    E.tailEmit X ≠ none := by
  have hP : (1 : ℚ) ≤ ((Max.max 1 (TailCompiler.scorePeriod E) : ℕ) : ℚ) := by
    exact_mod_cast Nat.le_max_left _ _
  unfold GExpr.tailEmit
  generalize ((Max.max 1 (TailCompiler.scorePeriod E) : ℕ) : ℚ) = P at h hP ⊢
  have hw : (Max.max P (1 / X)) < Max.max P (1 / X) + P := by linarith
  obtain ⟨xs, hxs, hcov, hper⟩ := h ⟨Max.max P (1 / X), Max.max P (1 / X) + P⟩ hw
  obtain ⟨ts, hts⟩ := TailCompiler.ptraverse_exists xs (TailCompiler.checkLeaf P) (by
    intro a ha
    obtain ⟨h1, h2, h3, h4⟩ := hper a ha
    have hc : a.value.a.q = 0 ∧ a.value.a.l / P + a.value.b.q / (P * P) = 0 := by
      refine ⟨h2, ?_⟩
      rw [h1, h3]; simp
    dsimp only [TailCompiler.checkLeaf]
    rw [if_pos hc]
    exact ⟨_, rfl⟩)
  dsimp only at hcov
  simp only [hxs, Option.bind_eq_bind, Option.bind_some, hcov, ite_true, hts, ne_eq,
    reduceCtorEq, not_false_eq_true]

#print axioms CatalanCore.Uniform.Content.Generic.UR.GExpr.tailEmit_ne_none_of_perGood
