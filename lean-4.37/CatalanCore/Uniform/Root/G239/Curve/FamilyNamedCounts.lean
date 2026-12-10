module
public import CatalanCore.Uniform.Root.G239.Curve.QuarticRootCount
public import CatalanCore.Uniform.Root.G239.Curve.FamilyGeometrySigns
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace CatalanCore.Uniform.Root.G239.Curve
open Polynomial AlgebraicData
noncomputable def familyNamedTau : Fin 11 → ℝ := ![(-6291461/1048577 : ℝ),(-2097157/1048577 : ℝ),(-786429/1048577 : ℝ),(-262141/1048577 : ℝ),(3147/1048577 : ℝ),(524291/1048577 : ℝ),(943723/1048577 : ℝ),(1048555/1048577 : ℝ),(1048587/1048577 : ℝ),(2621443/1048577 : ℝ),(6291459/1048577 : ℝ)]
def familyNamedCount : Fin 11 → ℕ := ![4,2,4,2,2,0,0,2,4,2,4]
theorem family_named_root_count (a : NodeParameter) (i : Fin 11) :
    ((familyData a).monicPolynomial (familyNamedTau i)).roots.toFinset.card=familyNamedCount i := by
  fin_cases i
  · let b := monicB CatalanCore.GNV.g239 (-6291461/1048577 : ℝ)
    let c := (familyData a).monicC (-6291461/1048577 : ℝ)
    let d := (familyData a).monicD (-6291461/1048577 : ℝ)
    let e := (familyData a).monicE (-6291461/1048577 : ℝ)
    have ha := familyGeometrySign012 a
    change 0<quarticSturmA b c at ha
    have hd := familyGeometrySign013 a
    change 0<quarticSturmD b c d e at hd
    have hq := familyGeometrySign014 a
    change 0<quarticDiscriminant 1 b c d e at hq
    have hh := quartic_real_root_count_signs b c d e (ne_of_gt ha) (ne_of_gt hd) (ne_of_gt hq)
    rw [sign_pos ha,sign_pos hd,sign_pos hq] at hh
    change (quarticP b c d e).roots.toFinset.card=4
    norm_num [List.signVariations,List.destutter_cons_cons,List.destutter_singleton,List.destutter_nil] at hh
    exact_mod_cast hh
  · let b := monicB CatalanCore.GNV.g239 (-2097157/1048577 : ℝ)
    let c := (familyData a).monicC (-2097157/1048577 : ℝ)
    let d := (familyData a).monicD (-2097157/1048577 : ℝ)
    let e := (familyData a).monicE (-2097157/1048577 : ℝ)
    have ha := familyGeometrySign015 a
    change 0<quarticSturmA b c at ha
    have hd := familyGeometrySign016 a
    change quarticSturmD b c d e<0 at hd
    have hq := familyGeometrySign017 a
    change quarticDiscriminant 1 b c d e<0 at hq
    have hh := quartic_real_root_count_signs b c d e (ne_of_gt ha) (ne_of_lt hd) (ne_of_lt hq)
    rw [sign_pos ha,sign_neg hd,sign_neg hq] at hh
    change (quarticP b c d e).roots.toFinset.card=2
    norm_num [List.signVariations,List.destutter_cons_cons,List.destutter_singleton,List.destutter_nil] at hh
    exact_mod_cast hh
  · let b := monicB CatalanCore.GNV.g239 (-786429/1048577 : ℝ)
    let c := (familyData a).monicC (-786429/1048577 : ℝ)
    let d := (familyData a).monicD (-786429/1048577 : ℝ)
    let e := (familyData a).monicE (-786429/1048577 : ℝ)
    have ha := familyGeometrySign018 a
    change 0<quarticSturmA b c at ha
    have hd := familyGeometrySign019 a
    change 0<quarticSturmD b c d e at hd
    have hq := familyGeometrySign020 a
    change 0<quarticDiscriminant 1 b c d e at hq
    have hh := quartic_real_root_count_signs b c d e (ne_of_gt ha) (ne_of_gt hd) (ne_of_gt hq)
    rw [sign_pos ha,sign_pos hd,sign_pos hq] at hh
    change (quarticP b c d e).roots.toFinset.card=4
    norm_num [List.signVariations,List.destutter_cons_cons,List.destutter_singleton,List.destutter_nil] at hh
    exact_mod_cast hh
  · let b := monicB CatalanCore.GNV.g239 (-262141/1048577 : ℝ)
    let c := (familyData a).monicC (-262141/1048577 : ℝ)
    let d := (familyData a).monicD (-262141/1048577 : ℝ)
    let e := (familyData a).monicE (-262141/1048577 : ℝ)
    have ha := familyGeometrySign021 a
    change 0<quarticSturmA b c at ha
    have hd := familyGeometrySign022 a
    change 0<quarticSturmD b c d e at hd
    have hq := familyGeometrySign023 a
    change quarticDiscriminant 1 b c d e<0 at hq
    have hh := quartic_real_root_count_signs b c d e (ne_of_gt ha) (ne_of_gt hd) (ne_of_lt hq)
    rw [sign_pos ha,sign_pos hd,sign_neg hq] at hh
    change (quarticP b c d e).roots.toFinset.card=2
    norm_num [List.signVariations,List.destutter_cons_cons,List.destutter_singleton,List.destutter_nil] at hh
    exact_mod_cast hh
  · let b := monicB CatalanCore.GNV.g239 (3147/1048577 : ℝ)
    let c := (familyData a).monicC (3147/1048577 : ℝ)
    let d := (familyData a).monicD (3147/1048577 : ℝ)
    let e := (familyData a).monicE (3147/1048577 : ℝ)
    have ha := familyGeometrySign024 a
    change 0<quarticSturmA b c at ha
    have hd := familyGeometrySign025 a
    change 0<quarticSturmD b c d e at hd
    have hq := familyGeometrySign026 a
    change quarticDiscriminant 1 b c d e<0 at hq
    have hh := quartic_real_root_count_signs b c d e (ne_of_gt ha) (ne_of_gt hd) (ne_of_lt hq)
    rw [sign_pos ha,sign_pos hd,sign_neg hq] at hh
    change (quarticP b c d e).roots.toFinset.card=2
    norm_num [List.signVariations,List.destutter_cons_cons,List.destutter_singleton,List.destutter_nil] at hh
    exact_mod_cast hh
  · let b := monicB CatalanCore.GNV.g239 (524291/1048577 : ℝ)
    let c := (familyData a).monicC (524291/1048577 : ℝ)
    let d := (familyData a).monicD (524291/1048577 : ℝ)
    let e := (familyData a).monicE (524291/1048577 : ℝ)
    have ha := familyGeometrySign027 a
    change 0<quarticSturmA b c at ha
    have hd := familyGeometrySign028 a
    change quarticSturmD b c d e<0 at hd
    have hq := familyGeometrySign029 a
    change 0<quarticDiscriminant 1 b c d e at hq
    have hh := quartic_real_root_count_signs b c d e (ne_of_gt ha) (ne_of_lt hd) (ne_of_gt hq)
    rw [sign_pos ha,sign_neg hd,sign_pos hq] at hh
    change (quarticP b c d e).roots.toFinset.card=0
    norm_num [List.signVariations,List.destutter_cons_cons,List.destutter_singleton,List.destutter_nil] at hh
    simp [hh]
  · let b := monicB CatalanCore.GNV.g239 (943723/1048577 : ℝ)
    let c := (familyData a).monicC (943723/1048577 : ℝ)
    let d := (familyData a).monicD (943723/1048577 : ℝ)
    let e := (familyData a).monicE (943723/1048577 : ℝ)
    have ha := familyGeometrySign030 a
    change 0<quarticSturmA b c at ha
    have hd := familyGeometrySign031 a
    change quarticSturmD b c d e<0 at hd
    have hq := familyGeometrySign032 a
    change 0<quarticDiscriminant 1 b c d e at hq
    have hh := quartic_real_root_count_signs b c d e (ne_of_gt ha) (ne_of_lt hd) (ne_of_gt hq)
    rw [sign_pos ha,sign_neg hd,sign_pos hq] at hh
    change (quarticP b c d e).roots.toFinset.card=0
    norm_num [List.signVariations,List.destutter_cons_cons,List.destutter_singleton,List.destutter_nil] at hh
    simp [hh]
  · let b := monicB CatalanCore.GNV.g239 (1048555/1048577 : ℝ)
    let c := (familyData a).monicC (1048555/1048577 : ℝ)
    let d := (familyData a).monicD (1048555/1048577 : ℝ)
    let e := (familyData a).monicE (1048555/1048577 : ℝ)
    have ha := familyGeometrySign033 a
    change 0<quarticSturmA b c at ha
    have hd := familyGeometrySign034 a
    change 0<quarticSturmD b c d e at hd
    have hq := familyGeometrySign035 a
    change quarticDiscriminant 1 b c d e<0 at hq
    have hh := quartic_real_root_count_signs b c d e (ne_of_gt ha) (ne_of_gt hd) (ne_of_lt hq)
    rw [sign_pos ha,sign_pos hd,sign_neg hq] at hh
    change (quarticP b c d e).roots.toFinset.card=2
    norm_num [List.signVariations,List.destutter_cons_cons,List.destutter_singleton,List.destutter_nil] at hh
    exact_mod_cast hh
  · let b := monicB CatalanCore.GNV.g239 (1048587/1048577 : ℝ)
    let c := (familyData a).monicC (1048587/1048577 : ℝ)
    let d := (familyData a).monicD (1048587/1048577 : ℝ)
    let e := (familyData a).monicE (1048587/1048577 : ℝ)
    have ha := familyGeometrySign036 a
    change 0<quarticSturmA b c at ha
    have hd := familyGeometrySign037 a
    change 0<quarticSturmD b c d e at hd
    have hq := familyGeometrySign038 a
    change 0<quarticDiscriminant 1 b c d e at hq
    have hh := quartic_real_root_count_signs b c d e (ne_of_gt ha) (ne_of_gt hd) (ne_of_gt hq)
    rw [sign_pos ha,sign_pos hd,sign_pos hq] at hh
    change (quarticP b c d e).roots.toFinset.card=4
    norm_num [List.signVariations,List.destutter_cons_cons,List.destutter_singleton,List.destutter_nil] at hh
    exact_mod_cast hh
  · let b := monicB CatalanCore.GNV.g239 (2621443/1048577 : ℝ)
    let c := (familyData a).monicC (2621443/1048577 : ℝ)
    let d := (familyData a).monicD (2621443/1048577 : ℝ)
    let e := (familyData a).monicE (2621443/1048577 : ℝ)
    have ha := familyGeometrySign039 a
    change 0<quarticSturmA b c at ha
    have hd := familyGeometrySign040 a
    change quarticSturmD b c d e<0 at hd
    have hq := familyGeometrySign041 a
    change quarticDiscriminant 1 b c d e<0 at hq
    have hh := quartic_real_root_count_signs b c d e (ne_of_gt ha) (ne_of_lt hd) (ne_of_lt hq)
    rw [sign_pos ha,sign_neg hd,sign_neg hq] at hh
    change (quarticP b c d e).roots.toFinset.card=2
    norm_num [List.signVariations,List.destutter_cons_cons,List.destutter_singleton,List.destutter_nil] at hh
    exact_mod_cast hh
  · let b := monicB CatalanCore.GNV.g239 (6291459/1048577 : ℝ)
    let c := (familyData a).monicC (6291459/1048577 : ℝ)
    let d := (familyData a).monicD (6291459/1048577 : ℝ)
    let e := (familyData a).monicE (6291459/1048577 : ℝ)
    have ha := familyGeometrySign042 a
    change 0<quarticSturmA b c at ha
    have hd := familyGeometrySign043 a
    change 0<quarticSturmD b c d e at hd
    have hq := familyGeometrySign044 a
    change 0<quarticDiscriminant 1 b c d e at hq
    have hh := quartic_real_root_count_signs b c d e (ne_of_gt ha) (ne_of_gt hd) (ne_of_gt hq)
    rw [sign_pos ha,sign_pos hd,sign_pos hq] at hh
    change (quarticP b c d e).roots.toFinset.card=4
    norm_num [List.signVariations,List.destutter_cons_cons,List.destutter_singleton,List.destutter_nil] at hh
    exact_mod_cast hh

#print axioms family_named_root_count
end CatalanCore.Uniform.Root.G239.Curve
