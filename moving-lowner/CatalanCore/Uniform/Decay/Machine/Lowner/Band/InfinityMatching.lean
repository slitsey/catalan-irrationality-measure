module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.InfinityPolynomial
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityDegree

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

theorem infinityMatching_of_N1 (d : Data) (h : d.Admissible)
    (hN : d.N.natDegree ≤ d.P.natDegree+1)
    (hD : (d.N^2-d.E).natDegree ≤ 2*d.P.natDegree-2) (hr : Even d.roots.length) :
    ∃ q : ℕ, InfinityMatching d (d.P.natDegree+1) q := by
  let n := d.P.natDegree+1
  let k := d.H.natDegree+1+d.roots.length/2
  let q := n-k
  have hP := Integrals.data_poles_monic d
  have hEm : d.E.Monic := ((hP.pow 2).mul (monic_X_sub_C 1)).mul (monic_X_sub_C d.e)
  have hEd : d.E.natDegree = 2*n := by
    rw [Data.E,natDegree_mul ((hP.pow 2).mul (monic_X_sub_C 1)).ne_zero (X_sub_C_ne_zero d.e),
      natDegree_mul (hP.pow 2).ne_zero (X_sub_C_ne_zero 1),natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C]
    dsimp only [n]
    omega
  have hDd : (discriminantPolynomial d).natDegree = 2*k := by
    have hh := Integrals.characteristic_natDegree d h
    obtain ⟨r,hr⟩ := hr
    change (d.N^2-d.E).natDegree = 2*k
    rw [hh]
    dsimp only [k]
    omega
  have hkpos : 0 < k := by dsimp only [k]; omega
  have hklt : k < n := by
    change (d.N^2-d.E).natDegree = 2*k at hDd
    dsimp only [n]
    omega
  have hq : 2 ≤ q := by
    change (d.N^2-d.E).natDegree = 2*k at hDd
    dsimp only [q,n]
    omega
  have hqle : q ≤ n := Nat.sub_le _ _
  have hnk : n-q = k := by dsimp only [q]; omega
  have hsmall : (d.N^2-d.E).natDegree < d.E.natDegree := by
    change (d.N^2-d.E).natDegree = 2*k at hDd
    rw [hEd]
    omega
  have hsq := natDegree_eq_of_natDegree_add_lt_right (d.N^2) (-d.E) (by
    simpa only [← sub_eq_add_neg,natDegree_neg] using hsmall)
  have hNd : d.N.natDegree = n := by
    rw [natDegree_pow,natDegree_neg,hEd] at hsq
    omega
  have hNne : d.N ≠ 0 := by intro hh; rw [hh] at hNd; simp only [natDegree_zero] at hNd; omega
  have hDne : discriminantPolynomial d ≠ 0 := by
    intro hh
    rw [hh,natDegree_zero] at hDd
    omega
  refine ⟨q, {
    q_two := hq
    q_le := hqle
    N_degree := hN
    E_degree := hEd.le
    D_degree := ?_
    N_top := ?_
    E_top := ?_
    D_top := ?_ }⟩
  · rw [hnk,hDd]
  · change d.N.coeff n ≠ 0
    rw [← hNd,Polynomial.coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hNne
  · rw [← hEd,hEm.coeff_natDegree]
    exact one_ne_zero
  · rw [hnk,← hDd,Polynomial.coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hDne

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
