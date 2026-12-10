module

public import CatalanCore.Uniform.Content.Generic.UR.Decomp

@[expose] public section

/-!
# Translation of the start: the core's global form at start `k₀` against start `0`

For a configuration `conf` and `k₀ : ℤ`, `Conf.shift conf k₀` is the configuration translated by `k₀`
(points `b − k₀`, orders and windows read at `a + k₀`).  Everything the core reads off a configuration is
translation covariant:

* `Conf.Ureg_shift`, `hrat_shift`, `jetWeight_shift`, `Conf.readJet_shift`: the local forms
  (`Ω` is read at `a + k₀`, `c` at `a + k₀`);
* `pointFormG_shift`, `polyGerms_shift`: the point form on germs, and `jetGerm` (`taylor` composition);
* `Conf.num_shift`, `Conf.den_shift`, `Conf.poly_shift`: `Poly(g R)` translates by `taylor k₀`;
* `InfKind.functional_shift`, `infForm_shift`: the polynomial part, every kind (decaying, twisted `z`,
  moments, `bernoulliTau`); the twisted kind picks up the factor `z ^ k₀` (`InfKind.shiftScale`);
* `fullForm_infForm_shift`: for every `Ω`, `c`, kind:
  `fullForm conf J Ω c (infForm kind J k₀ conf) g
     = fullForm (conf.shift k₀) J (Ω.shift k₀) (coefShift c k₀) (s • infForm (kind.shift k₀) J 0 (conf.shift k₀))
         (taylor k₀ g)`;
* `fullForm_twist_shift`: for the twist `Ω = twist c Λ` with `c (a + k₀) = z ^ k₀ c a` (`c k = z ^ k`):
  `fullForm conf J (twist c Λ) c (infForm (twisted z) J k₀ conf) g
     = z ^ k₀ * fullForm (conf.shift k₀) J (twist c Λ) c (infForm (twisted z) J 0 (conf.shift k₀)) (taylor k₀ g)`.
-/

open Polynomial

namespace CatalanCore.Uniform.Content.Generic.UR

noncomputable section

variable {K : Type*} [Field K]

/-- The configuration translated by `k₀`: points `b − k₀`, `ord' a = ord (a + k₀)`, `win' a = win (a + k₀)`. -/
def Conf.shift (conf : Conf) (k₀ : ℤ) : Conf where
  pts := conf.pts.map (Equiv.subRight k₀).toEmbedding
  ord a := conf.ord (a + k₀)
  win a := conf.win (a + k₀)

/-- The free constants translated by `k₀`. -/
def Omega.shift (Ω : ℤ → ℕ → K) (k₀ : ℤ) : ℤ → ℕ → K := fun a s => Ω (a + k₀) s

/-- The coefficient `c` translated by `k₀`. -/
def coefShift (c : ℤ → K) (k₀ : ℤ) : ℤ → K := fun a => c (a + k₀)

/-- The germs translated by `k₀`. -/
def Germs.shift (Γ : Germs K) (k₀ : ℤ) : Germs K := fun a => Γ (a + k₀)

lemma Conf.mem_shift_pts {conf : Conf} {k₀ a : ℤ} : a ∈ (conf.shift k₀).pts ↔ a + k₀ ∈ conf.pts := by
  constructor
  · intro h
    obtain ⟨b, hb, hba⟩ := Finset.mem_map.1 h
    have : b = a + k₀ := by
      have h2 : b - k₀ = a := hba
      omega
    rw [← this]; exact hb
  · intro h
    exact Finset.mem_map.2 ⟨a + k₀, h, by show a + k₀ - k₀ = a; omega⟩

lemma Conf.sum_shift_pts (conf : Conf) (k₀ : ℤ) {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ a ∈ (conf.shift k₀).pts, f a = ∑ b ∈ conf.pts, f (b - k₀) := by
  show ∑ a ∈ conf.pts.map (Equiv.subRight k₀).toEmbedding, f a = _
  rw [Finset.sum_map]
  rfl

lemma Conf.prod_shift_pts (conf : Conf) (k₀ : ℤ) {M : Type*} [CommMonoid M] (f : ℤ → M) :
    ∏ a ∈ (conf.shift k₀).pts, f a = ∏ b ∈ conf.pts, f (b - k₀) := by
  show ∏ a ∈ conf.pts.map (Equiv.subRight k₀).toEmbedding, f a = _
  rw [Finset.prod_map]
  rfl

lemma Conf.Ureg_shift (conf : Conf) (k₀ a : ℤ) :
    (conf.shift k₀).Ureg a = (conf.Ureg (K := K) (a + k₀)) := by
  unfold Conf.Ureg
  have herase : (conf.shift k₀).pts.erase a =
      (conf.pts.erase (a + k₀)).map (Equiv.subRight k₀).toEmbedding := by
    rw [Finset.map_erase]
    show (conf.pts.map (Equiv.subRight k₀).toEmbedding).erase a = _
    congr 1
    show a = a + k₀ - k₀
    omega
  rw [herase, Finset.prod_map]
  refine Finset.prod_congr rfl fun b _ => ?_
  show facPow (((a - (b - k₀) : ℤ)) : K) (conf.ord (b - k₀ + k₀)) = facPow (((a + k₀ - b : ℤ)) : K) (conf.ord b)
  rw [sub_add_cancel, show a - (b - k₀) = a + k₀ - b by ring]

lemma hrat_shift (c : ℤ → K) (k₀ a : ℤ) (N s : ℕ) :
    hrat (coefShift c k₀) a N s = hrat c (a + k₀) N s := by
  unfold hrat coefShift
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show a + (i : ℤ) + k₀ = a + k₀ + (i : ℤ) by ring]

lemma jetWeight_shift (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (k₀ a : ℤ) (N t : ℕ) :
    jetWeight J (Omega.shift Ω k₀) (coefShift c k₀) a N t = jetWeight J Ω c (a + k₀) N t := by
  unfold jetWeight
  rw [hrat_shift]
  rfl

lemma Conf.readJet_shift (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (k₀ a : ℤ) :
    (conf.shift k₀).readJet J (Omega.shift Ω k₀) (coefShift c k₀) a = conf.readJet J Ω c (a + k₀) := by
  have h1 : (conf.shift k₀).poleOrd a = conf.poleOrd (a + k₀) := rfl
  have h2 : (conf.shift k₀).win a = conf.win (a + k₀) := rfl
  unfold Conf.readJet
  rw [h1, h2, Conf.Ureg_shift]
  rw [show jetWeight J (Omega.shift Ω k₀) (coefShift c k₀) a (conf.win (a + k₀)) =
      jetWeight J Ω c (a + k₀) (conf.win (a + k₀)) from funext (jetWeight_shift J Ω c k₀ a _)]

lemma pointFormG_shift (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (k₀ : ℤ) (Γ : Germs K) :
    pointFormG (conf.shift k₀) J (Omega.shift Ω k₀) (coefShift c k₀) (Γ.shift k₀) =
      pointFormG conf J Ω c Γ := by
  unfold pointFormG
  rw [formG_apply, formG_apply, Conf.sum_shift_pts]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Conf.readJet_shift]
  simp only [Germs.shift, sub_add_cancel]

lemma polyGerms_shift (g : K[X]) (k₀ : ℤ) :
    (polyGerms g).shift k₀ = polyGerms (taylor (k₀ : K) g) := by
  funext a
  have h : taylor (((a + k₀ : ℤ)) : K) g = taylor (a : K) (taylor (k₀ : K) g) := by
    rw [taylor_taylor]; push_cast; rfl
  show jetGerm (((a + k₀ : ℤ)) : K) g = jetGerm (a : K) (taylor (k₀ : K) g)
  ext i
  simp only [jetGerm, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk]
  rw [h]

lemma ofGerms_pointFormG_shift (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (k₀ : ℤ) (g : K[X]) :
    PolyForm.ofGerms (pointFormG conf J Ω c) g =
      PolyForm.ofGerms (pointFormG (conf.shift k₀) J (Omega.shift Ω k₀) (coefShift c k₀))
        (taylor (k₀ : K) g) := by
  simp only [PolyForm.ofGerms, LinearMap.comp_apply]
  rw [← polyGerms_shift, pointFormG_shift]

/-- **Translation of the full form** (any polynomial part `inf` with `inf = inf' ∘ taylor k₀`). -/
theorem fullForm_shift (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (inf inf' : PolyForm K)
    (k₀ : ℤ) (h : ∀ g, inf g = inf' (taylor (k₀ : K) g)) (g : K[X]) :
    fullForm conf J Ω c inf g =
      fullForm (conf.shift k₀) J (Omega.shift Ω k₀) (coefShift c k₀) inf' (taylor (k₀ : K) g) := by
  simp only [fullForm, LinearMap.add_apply]
  rw [ofGerms_pointFormG_shift conf J Ω c k₀, h]

/-! ### The polynomial part -/

lemma taylor_prod {ι : Type*} (s : Finset ι) (f : ι → K[X]) (r : K) :
    taylor r (∏ i ∈ s, f i) = ∏ i ∈ s, taylor r (f i) := by
  exact map_prod (taylorAlgHom r) f s

lemma Conf.num_shift (conf : Conf) (k₀ : ℤ) :
    (conf.shift k₀).num = taylor (k₀ : K) (Conf.num (K := K) conf) := by
  unfold Conf.num
  rw [taylor_prod, Conf.prod_shift_pts]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [taylor_pow, map_sub, taylor_X, taylor_C]
  show (X - C (((b - k₀ : ℤ)) : K)) ^ (conf.ord (b - k₀ + k₀)).toNat = _
  rw [sub_add_cancel]
  congr 1
  push_cast
  rw [C_sub]
  ring

lemma Conf.den_shift (conf : Conf) (k₀ : ℤ) :
    (conf.shift k₀).den = taylor (k₀ : K) (Conf.den (K := K) conf) := by
  unfold Conf.den
  rw [taylor_prod, Conf.prod_shift_pts]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [taylor_pow, map_sub, taylor_X, taylor_C]
  show (X - C (((b - k₀ : ℤ)) : K)) ^ (-(conf.ord (b - k₀ + k₀))).toNat = _
  rw [sub_add_cancel]
  congr 1
  push_cast
  rw [C_sub]
  ring

lemma taylor_divByMonic {q : K[X]} (hq : q.Monic) (r : K) (f : K[X]) :
    taylor r (f /ₘ q) = taylor r f /ₘ taylor r q := by
  have hq' : (taylor r q).Monic := by
    unfold Monic; rw [leadingCoeff_taylor]; exact hq
  have h1 := modByMonic_add_div f q
  refine ((div_modByMonic_unique (taylor r (f /ₘ q)) (taylor r (f %ₘ q)) hq' ⟨?_, ?_⟩).1).symm
  · rw [← taylor_mul, ← map_add, h1]
  · rw [degree_taylor, degree_taylor]; exact degree_modByMonic_lt f hq

/-- `Poly(g R)` translates: `Poly'(g(· + k₀)) = Poly(g)(· + k₀)`. -/
lemma Conf.poly_shift (conf : Conf) (k₀ : ℤ) (g : K[X]) :
    (conf.shift k₀).poly (taylor (k₀ : K) g) = taylor (k₀ : K) (conf.poly g) := by
  rw [Conf.poly_apply, Conf.poly_apply, Conf.num_shift, Conf.den_shift, ← taylor_mul,
    taylor_divByMonic conf.den_monic]

/-! ### The kinds of `ℒ_∞` -/

lemma taylor_iter_derivative (r : K) (n : ℕ) (P : K[X]) :
    taylor r (derivative^[n] P) = derivative^[n] (taylor r P) := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, taylor_derivative]

/-- The scalar of the translation of a kind: `z ^ k₀` for the twisted kind, `1` otherwise. -/
def InfKind.shiftScale : InfKind K → ℤ → K
  | .decaying, _ => 1
  | .twisted z, k₀ => z ^ k₀
  | .moments _, _ => 1
  | .bernoulliTau _, _ => 1

/-- The kind translated by `k₀` (to be used with start `0`): a moment sequence is re-expanded about `−k₀`. -/
def InfKind.shift : InfKind K → ℤ → InfKind K
  | .decaying, _ => .decaying
  | .twisted z, _ => .twisted z
  | .moments μ, k₀ => .moments (fun d => (Lc μ ∘ₗ taylor (-(k₀ : K))) ((X : K[X]) ^ d))
  | .bernoulliTau B, k₀ => .bernoulliTau (fun d => (Lc B ∘ₗ taylor (-(k₀ : K))) ((X : K[X]) ^ d))

/-- **Translation of the polynomial-part functional, every kind**:
`functional kind J k₀ (P(· − k₀)) = scale · functional (kind.shift k₀) J 0 P`. -/
theorem InfKind.functional_shift (kind : InfKind K) (J : ℕ) (k₀ : ℤ) (P : K[X]) :
    kind.functional J k₀ (taylor (-(k₀ : K)) P) =
      kind.shiftScale k₀ * (kind.shift k₀).functional J 0 P := by
  cases kind with
  | decaying => simp [InfKind.functional, InfKind.shift, InfKind.shiftScale]
  | twisted z =>
    simp only [InfKind.functional, InfKind.shift, InfKind.shiftScale, LinearMap.smul_apply,
      LinearMap.comp_apply, smul_eq_mul]
    rw [derivative_pow_apply, derivative_pow_apply, ← taylor_iter_derivative, taylor_taylor,
      add_neg_cancel, taylor_zero]
    simp
  | moments μ =>
    simp only [InfKind.functional, InfKind.shift, InfKind.shiftScale, one_mul]
    have := Lc_eq_of_X_pow (Lc μ ∘ₗ taylor (-(k₀ : K)))
    exact (congrArg (fun F => F P) this).symm
  | bernoulliTau B =>
    simp only [InfKind.functional, InfKind.shift, InfKind.shiftScale, one_mul, LinearMap.comp_apply]
    rw [derivative_pow_apply, derivative_pow_apply, ← taylor_iter_derivative]
    have := Lc_eq_of_X_pow (Lc B ∘ₗ taylor (-(k₀ : K)))
    exact (congrArg (fun F => F (derivative^[J - 1] P)) this).symm

/-- **Translation of `ℒ_∞`, every kind**: `infForm kind J k₀ conf g
= scale · infForm (kind.shift k₀) J 0 (conf.shift k₀) (g(· + k₀))`. -/
theorem infForm_shift (kind : InfKind K) (J : ℕ) (k₀ : ℤ) (conf : Conf) (g : K[X]) :
    infForm kind J k₀ conf g =
      kind.shiftScale k₀ * infForm (kind.shift k₀) J 0 (conf.shift k₀) (taylor (k₀ : K) g) := by
  have h : conf.poly g = taylor (-(k₀ : K)) ((conf.shift k₀).poly (taylor (k₀ : K) g)) := by
    rw [Conf.poly_shift, taylor_taylor, neg_add_cancel, taylor_zero]
  unfold infForm
  simp only [LinearMap.comp_apply]
  rw [h, InfKind.functional_shift]

/-- **Translation of the global form (the general lemma).**  For every `Ω`, `c`, kind, jet order and `k₀`:
the form of `conf` with start `k₀` on `g` is the form of the translated configuration with start `0`
(translated `Ω`, `c`, scaled polynomial part) on `g(· + k₀)`. -/
theorem fullForm_infForm_shift (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (kind : InfKind K)
    (k₀ : ℤ) (g : K[X]) :
    fullForm conf J Ω c (infForm kind J k₀ conf) g =
      fullForm (conf.shift k₀) J (Omega.shift Ω k₀) (coefShift c k₀)
        (kind.shiftScale k₀ • infForm (kind.shift k₀) J 0 (conf.shift k₀)) (taylor (k₀ : K) g) := by
  refine fullForm_shift conf J Ω c _ _ k₀ (fun g => ?_) g
  rw [infForm_shift]
  rfl

/-! ### Homogeneity (the twist weight `z ^ a` becomes `z ^ k₀ · z ^ a`) -/

lemma hrat_smul (l : K) (c : ℤ → K) (a : ℤ) (N s : ℕ) :
    hrat (fun x => l * c x) a N s = l * hrat c a N s := by
  unfold hrat
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma jetWeight_smul (l : K) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (a : ℤ) (N t : ℕ) :
    jetWeight J (fun a s => l * Ω a s) (fun x => l * c x) a N t = l * jetWeight J Ω c a N t := by
  unfold jetWeight
  rw [hrat_smul]
  ring

lemma readJetU_smul (l : K) (m : ℕ) (wt : ℕ → K) (U : PowerSeries K) :
    readJetU m (fun t => l * wt t) U = l • readJetU m wt U := by
  refine LinearMap.ext fun Γ => ?_
  rw [readJetU_apply, LinearMap.smul_apply, readJetU_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

lemma pointFormG_smul (l : K) (conf : Conf) (J : ℕ) (Ω : ℤ → ℕ → K) (c : ℤ → K) (Γ : Germs K) :
    pointFormG conf J (fun a s => l * Ω a s) (fun x => l * c x) Γ = l * pointFormG conf J Ω c Γ := by
  unfold pointFormG
  rw [formG_apply, formG_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold Conf.readJet
  rw [show jetWeight J (fun a s => l * Ω a s) (fun x => l * c x) a (conf.win a) =
      fun t => l * jetWeight J Ω c a (conf.win a) t from
      funext (jetWeight_smul l J Ω c a _), readJetU_smul]
  rfl

/-- **The translation lemma for the twist** (`Ω = twist c Λ`, `c (a + k₀) = z ^ k₀ c a`, e.g. `c k = z ^ k`):
the form with start `k₀` is `z ^ k₀` times the form of the translated configuration with start `0`,
applied to `g(· + k₀)`, with the same `twist c Λ`, `c` and the twisted kind. -/
theorem fullForm_twist_shift (conf : Conf) (J : ℕ) (Λ : ℕ → K) (c : ℤ → K) (z : K) (k₀ : ℤ)
    (hc : ∀ a, c (a + k₀) = z ^ k₀ * c a) (g : K[X]) :
    fullForm conf J (Omega.twist c Λ) c (infForm (InfKind.twisted z) J k₀ conf) g =
      z ^ k₀ * fullForm (conf.shift k₀) J (Omega.twist c Λ) c
        (infForm (InfKind.twisted z) J 0 (conf.shift k₀)) (taylor (k₀ : K) g) := by
  rw [fullForm_infForm_shift]
  have hΩ : Omega.shift (Omega.twist c Λ) k₀ = fun a s => z ^ k₀ * Omega.twist c Λ a s := by
    funext a s
    simp only [Omega.shift, Omega.twist, hc, mul_assoc]
  have hcs : coefShift c k₀ = fun x => z ^ k₀ * c x := funext hc
  rw [hΩ, hcs]
  simp only [fullForm, PolyForm.ofGerms, LinearMap.comp_apply, LinearMap.add_apply, pointFormG_smul, LinearMap.smul_apply, smul_eq_mul,
    InfKind.shiftScale, InfKind.shift, mul_add]

end

end CatalanCore.Uniform.Content.Generic.UR
