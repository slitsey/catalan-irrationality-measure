module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.MappedIntegral
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.ExpressionWithin

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux

open CatalanCore.Uniform.Decay.CurveSign MeasureTheory Set

private theorem mappedCertificate_spec {n m : ℕ} (S : MappedSystem n m) (lo hi : Fin n → ℚ)
    (A B : Matrix (Fin n) (Fin n) ℚ) (p : MappedSettings n m) {C : KrawczykCert n}
    (h : mappedCertificate S lo hi A B p=some C) :
    ∃ vc vb db,
      gather m (fun j => (S.slots j).sample (centre lo hi) (centre lo hi) (p.centre j))=some vc ∧
      gather m (fun j => match p.values j with | none => some (S.slots j).coarse | some q => (S.slots j).sample lo hi q)=some vb ∧
      gather m (fun j => gather n (fun k => (S.slots j).sampleDirection lo hi k (p.derivatives j k)))=some db ∧
      C=boxCertificate lo hi A B
        (fun i => ((S.equations i).jet (fun k => RatInterval.point (centre lo hi k)) vc (fun _ _ => RatInterval.point 0)).value)
        (fun i j => ((S.equations i).jet (fun k => ⟨lo k,hi k⟩) vb db).column j) p.contraction := by
  unfold mappedCertificate at h
  cases hc : gather m (fun j => (S.slots j).sample (centre lo hi) (centre lo hi) (p.centre j)) with
  | none => simp only [hc,Option.bind_eq_bind,Option.bind_none,reduceCtorEq] at h
  | some vc =>
    rw [hc] at h
    simp only [Option.bind_eq_bind,Option.bind_some] at h
    cases hb : gather m (fun j => match p.values j with | none => some (S.slots j).coarse | some q => (S.slots j).sample lo hi q) with
    | none =>
      erw [hb] at h
      simp only [Option.bind_none,reduceCtorEq] at h
    | some vb =>
      erw [hb] at h
      simp only [Option.bind_eq_bind,Option.bind_some] at h
      cases hd : gather m (fun j => gather n (fun k => (S.slots j).sampleDirection lo hi k (p.derivatives j k))) with
      | none => simp only [hd,Option.bind_none,reduceCtorEq] at h
      | some db =>
        simp only [hd,Option.bind_some,Option.pure_def,Option.some.injEq] at h
        exact ⟨vc,vb,db,rfl,rfl,rfl,h.symm⟩

private theorem mapped_integral_differential {n m : ℕ} (S : MappedSystem n m)
    (Y : Fin m → (Fin n → ℝ) → ℝ → ℂ) (lo hi : Fin n → ℚ) (hvalid : S.Valid lo hi Y)
    {x : Fin n → ℝ} (hx : InBox lo hi x) (j : Fin m) :
    HasFDerivAt (fun u => S.integralValue Y u j) (fderiv ℝ (fun u => S.integralValue Y u j) x) x ∧
    ∀ k,fderiv ℝ (fun u => S.integralValue Y u j) x (Pi.single k 1)=((S.slots j).directional k).value (Y j) x := by
  obtain ⟨D,hD,hcols⟩ := (S.slots j).value_hasFDerivAt (Y j) x (hvalid x hx j)
  refine ⟨hD.differentiableAt.hasFDerivAt,fun k => ?_⟩
  simp only [MappedSystem.integralValue]
  rw [hD.fderiv]
  exact hcols k

/-- A successful composed coefficient certificate gives a unique exact zero. All
parameter derivatives are proved from the polynomial map and directional kernels. -/
theorem mappedSolveCheck_sound {n m : ℕ} (S : MappedSystem n m) (lo hi : Fin n → ℚ)
    (A : Matrix (Fin n) (Fin n) ℚ) (p : MappedSettings n m)
    (Y : Fin m → (Fin n → ℝ) → ℝ → ℂ) (hvalid : S.Valid lo hi Y)
    (hcheck : mappedSolveCheck S lo hi A p=true) :
    ∃! x : Fin n → ℝ,InBox lo hi x ∧ S.value Y x=0 := by
  cases hC : mappedCertificate S lo hi A (rationalInverse A) p with
  | none => simp [mappedSolveCheck,hC] at hcheck
  | some C =>
    have hchecked : krawczykCheck C=true := by simpa only [mappedSolveCheck,hC] using hcheck
    obtain ⟨vc,vb,db,hvc,hvb,hdb,rfl⟩ := mappedCertificate_spec S lo hi A (rationalInverse A) p hC
    let R := fun i => ((S.equations i).jet (fun k => RatInterval.point (centre lo hi k)) vc (fun _ _ => RatInterval.point 0)).value
    let J := fun i k => ((S.equations i).jet (fun k => ⟨lo k,hi k⟩) vb db).column k
    let c : Fin n → ℝ := fun i => (centre lo hi i : ℝ)
    let D := fun j x => fderiv ℝ (fun u => S.integralValue Y u j) x
    let F' := fun x => ContinuousLinearMap.pi (fun i => (S.equations i).linear x (S.integralValue Y x) (fun j => D j x))
    obtain ⟨_,_,_,hrows⟩ := krawczykCheck_spec hchecked
    have hcen : InBox lo hi c := by
      have hh : (boxCertificate lo hi A (rationalInverse A) R J p.contraction).realCentre∈
          (boxCertificate lo hi A (rationalInverse A) R J p.contraction).carrier := by
        intro i
        rw [sub_self,abs_zero]
        exact Rat.cast_nonneg.mpr (hrows i).1.le
      rw [boxCertificate_carrier] at hh
      exact hh
    have hvcval : ∀ j,(vc j).Contains (S.integralValue Y c j) := by
      intro j
      exact (S.slots j).sample_sound _ _ _ (gather_spec _ _ hvc j) (fun i => ⟨le_rfl,le_rfl⟩)
        (hvalid c hcen j).self_of_nhds.1 (hvalid c hcen j).self_of_nhds.2.1
    have hR : ∀ i,(R i).Contains (S.value Y c i) := by
      intro i
      exact ((S.equations i).jet_contains (fun k => RatInterval.contains_point (centre lo hi k)) hvcval
        (d := fun _ _ => 0) (fun _ _ => by simpa only [Rat.cast_zero] using RatInterval.contains_point 0)).1
    have hJ : ∀ x,InBox lo hi x → ∀ i k,(J i k).Contains (F' x (Pi.single k 1) i) := by
      intro x hx i k
      have hv : ∀ j,(vb j).Contains (S.integralValue Y x j) := by
        intro j
        have hj := gather_spec _ _ hvb j
        cases hpv : p.values j with
        | none =>
          simp only [hpv,Option.some.injEq] at hj
          rw [← hj]
          exact (S.slots j).coarse_contains (Y j) (hvalid x hx j).self_of_nhds.2.1
        | some q =>
          simp only [hpv] at hj
          exact (S.slots j).sample_sound lo hi q hj hx (hvalid x hx j).self_of_nhds.1
            (hvalid x hx j).self_of_nhds.2.1
      have hd : ∀ j l,(db j l).Contains (D j x (Pi.single l 1)) := by
        intro j l
        rw [(mapped_integral_differential S Y lo hi hvalid hx j).2 l]
        exact (S.slots j).sampleDirection_sound lo hi l (p.derivatives j l)
          (gather_spec _ _ (gather_spec _ _ hdb j) l) hx (Y j)
          (hvalid x hx j).self_of_nhds.1 ((hvalid x hx j).self_of_nhds.2.2 l)
      have hh := ((S.equations i).jet_contains (fun j => show (⟨lo j,hi j⟩ : RatInterval).Contains (x j) from hx j) hv hd).2 k
      simpa only [J,F',ContinuousLinearMap.pi_apply,Expr.linear_single] using hh
    have hF : ∀ x,InBox lo hi x → HasFDerivWithinAt (S.value Y) (F' x) {u | InBox lo hi u} x := by
      intro x hx
      apply hasFDerivWithinAt_pi.mpr
      intro i
      exact (S.equations i).hasFDerivWithinAt_value
        (fun j => (mapped_integral_differential S Y lo hi hvalid hx j).1.hasFDerivWithinAt)
    exact boxCheck_sound lo hi A (rationalInverse A) R J p.contraction (S.value Y) F' hchecked hF hR hJ

#print axioms mappedSolveCheck_sound

end CatalanCore.Uniform.Decay.Machine.SolveAux
