module
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotProxyMass
import all CatalanCore.Uniform.Content.Generic.UR.ArmHigherPivotProxyMass

public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeTemplate
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeTemplate

@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR

private theorem closedProxy_missing_gain (hasHalf : Bool) (mass delta pure : ℚ)
    (solo : ℕ → Bool → ℚ) (presence exceptional exceptionalSmall : ℕ → ℚ)
    (j : ℕ) (hU0 : solo j false=0) (hU1 : solo j true=0)
    (hF : exceptional j=0) (hFp : exceptionalSmall j=0)
    (hp : presence j≤mass) (hb : 0≤delta+pure) :
    ∀ g∈[armHigherProxyModeGain hasHalf mass delta pure solo presence exceptional exceptionalSmall (.halfLow j),
      armHigherProxyModeGain hasHalf mass delta pure solo presence exceptional exceptionalSmall (.zeroLow j false),
      armHigherProxyModeGain hasHalf mass delta pure solo presence exceptional exceptionalSmall (.zeroLow j true)],
      g≤delta+pure := by
  intro g hg
  simp [armHigherProxyModeGain,hU0,hU1,hF,hFp] at hg
  rcases hg with rfl | rfl
  · exact hb
  · linarith

private theorem closedProxy_fold_three (s a b c : ℚ) :
    [a,b,c].foldl max s=max s (max a (max b c)) := by
  simp only [List.foldl_cons,List.foldl_nil,max_assoc]

private theorem closedProxy_zero_pair (hasHalf : Bool) (mass presence U0 U1 F : ℚ) :
    max (presence+U0+U1-mass+F-(if hasHalf then U1 else 0))
      (presence+U0+U1-mass+F-(if hasHalf then U0 else 0)) =
    max (2*(U0+U1)+(presence-(U0+U1))-mass+F-(if hasHalf then 1 else 0)*U0)
      (2*(U0+U1)+(presence-(U0+U1))-mass+F-(if hasHalf then 1 else 0)*U1) := by
  cases hasHalf <;> simp only [Bool.false_eq_true,ite_false,ite_true,one_mul,zero_mul,sub_zero]
  all_goals rw [max_comm]; congr 1 <;> ring

private theorem closedProxy_split_width (lo hi R : ℚ) :
    max 0 (min hi R-lo)+max 0 (hi-max lo R)=max 0 (hi-lo) := by
  rcases le_total lo hi with h | h
  · by_cases hr : R≤lo
    · rw [min_eq_right (hr.trans h),max_eq_left hr,
        max_eq_left (sub_nonpos.mpr hr),max_eq_right (sub_nonneg.mpr h)]
      ring
    · have hlo : lo≤R := (le_of_not_ge hr)
      by_cases hh : hi≤R
      · rw [min_eq_left hh,max_eq_right hlo,
          max_eq_left (sub_nonpos.mpr hh),max_eq_right (sub_nonneg.mpr h)]
        ring
      · have hhi : R≤hi := le_of_not_ge hh
        rw [min_eq_right hhi,max_eq_right hlo,max_eq_right (sub_nonneg.mpr hlo),
          max_eq_right (sub_nonneg.mpr hhi),max_eq_right (sub_nonneg.mpr h)]
        ring
  · have h0 : min hi R≤lo := (min_le_left hi R).trans h
    have h1 : hi≤max lo R := h.trans (le_max_left lo R)
    rw [max_eq_left (sub_nonpos.mpr h0),max_eq_left (sub_nonpos.mpr h1),
      max_eq_left (sub_nonpos.mpr h)]
    ring

private theorem closedProxy_pure_clip (g c d x : ℚ) (hcd : c≤d) :
    max 0 (min x (min c d)-max 0 (max g (max (c-x) (d-x)))) =
      max 0 (min x c-max 0 (max g (d-x))) := by
  rw [min_eq_left hcd,max_eq_right (sub_le_sub_right hcd x)]

private theorem closedProxy_debit (H s gain : ℚ) :
    min 0 (gain+(-(H+1)*(1+s)))=min 0 (gain-(H+1)*(1+s)) := by
  congr 1
  ring


open HOL

private def closedProxyKeys (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) : List ℕ :=
  let rows := (armHigherPivotTypes D M u x Q).1
  (rows.filter (fun T => (rows.filter (fun S => S.cell==T.cell)).length==1)).map
    ArmHigherResidualType.period ++ (if costDegree Q then [1] else [])

private theorem closedProxy_absent (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (j : ℕ)
    (hx : 0<x) (mass delta pure : ℚ) (solo : ℕ → Bool → ℚ)
    (presence exceptional exceptionalSmall : ℕ → ℚ)
    (hW : ArmHigherProxyCostWidths D M u x Q mass delta pure solo presence exceptional exceptionalSmall)
    (hj : j∉closedProxyKeys D M u x Q)
    (hF : exceptional j=0) (hFp : exceptionalSmall j=0) (hb : 0≤delta+pure) :
    ∀ g∈[armHigherProxyModeGain (D.shifts.contains (1/2)) mass delta pure solo presence exceptional exceptionalSmall (.halfLow j),
      armHigherProxyModeGain (D.shifts.contains (1/2)) mass delta pure solo presence exceptional exceptionalSmall (.zeroLow j false),
      armHigherProxyModeGain (D.shifts.contains (1/2)) mass delta pure solo presence exceptional exceptionalSmall (.zeroLow j true)],
      g≤delta+pure := by
  have hs : ∀ I∈armHigherResidueCells D M u x,
      let ts := (armHigherPivotTypes D M u x Q).1.filter (fun T => T.cell==I)
      ¬(ts.length=1 ∧ 0<(ts.filter (fun T => T.period==j)).length) := by
    intro I hI
    dsimp only
    intro h
    apply hj
    apply List.mem_append_left
    exact (proxyMass_solo_key_iff D M u x Q j).mpr ⟨I,hI,h⟩
  have hU (b : Bool) : solo j b=0 := by
    rw [←hW.solo_eq j b]
    unfold costWidth
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨I,hI,rfl⟩ := List.mem_map.mp ha
    have hh := hs I hI
    dsimp only at hh
    simp only [costRows,proxyMass_cost_target_total] 
    have hi : ¬(((armHigherPivotTypes D M u x Q).1.filter (fun T => T.cell==I)).length=1 ∧
      0<((((armHigherPivotTypes D M u x Q).1.filter (fun T => T.cell==I)).filter (fun T => T.period==j)).length) ∧
      costSector D M x I=b) := fun h => hh ⟨h.1,h.2.1⟩
    simp only [hi,ite_false,mul_zero]
  have hp : presence j≤mass := by
    rw [←hW.presence_eq j,←hW.mass_eq]
    simpa only [costWidth,costRows,proxyMass_cost_target_total] using
      proxyMass_absent_solo_presence_le D M u x Q j hx hs
  exact closedProxy_missing_gain _ _ _ _ _ _ _ _ j (hU false) (hU true) hF hFp hp hb

private theorem closedProxy_forward (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hQ : Q∈armHigherPivots D M u x) :
    ∀ j∈closedProxyKeys D M u x Q,
      j∈(if Q.kind==.degreeOne then [1,2] else
        [Q.principalPeriods-1,Q.principalPeriods+Q.alternatingPeriods-1,
          Q.principalPeriods+Q.alternatingPeriods]) := by
  intro j hj
  rcases List.mem_append.mp hj with hj | hj
  · have h := proxyMass_solo_key_tags D M u x Q j hQ hj
    rcases h with ⟨hk,hj⟩ | ⟨hk,hj⟩
    · simpa [hk] using hj
    · simpa [hk] using hj
  · by_cases hd : costDegree Q=true
    · have hk : Q.kind=.degreeOne := by
        have hh : Q.kind=.degreeOne ∧ Q.probeDegree=1 := by
          simpa only [costDegree,Bool.and_eq_true,beq_iff_eq] using hd
        exact hh.1
      simp only [hd,ite_true,List.mem_singleton] at hj
      simp [hk,hj]
    · simp [hd] at hj

private theorem closedProxy_key_fold (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hQ : Q∈armHigherPivots D M u x)
    (mass delta pure : ℚ) (solo : ℕ → Bool → ℚ) (presence exceptional exceptionalSmall : ℕ → ℚ)
    (hW : ArmHigherProxyCostWidths D M u x Q mass delta pure solo presence exceptional exceptionalSmall)
    (hExc : ∀ j, j∉closedProxyKeys D M u x Q → exceptional j=0 ∧ exceptionalSmall j=0)
    (hb : 0≤delta+pure) :
    let G := armHigherProxyModeGain (D.shifts.contains (1/2)) mass delta pure
      solo presence exceptional exceptionalSmall
    ((armHigherPivotProxyModes D M u x Q).map G).foldl max 0 =
      ((if Q.kind==.degreeOne then [1,2] else
        [Q.principalPeriods-1,Q.principalPeriods+Q.alternatingPeriods-1,
          Q.principalPeriods+Q.alternatingPeriods]).flatMap
        (fun j => [G (.halfLow j),G (.zeroLow j false),G (.zeroLow j true)])).foldl max (delta+pure) := by
  dsimp only
  have hx := (proxyMass_present_setup D M u x Q hQ).2.2.1
  have h := proxyMass_key_gain_fold (closedProxyKeys D M u x Q)
    (if Q.kind==.degreeOne then [1,2] else
      [Q.principalPeriods-1,Q.principalPeriods+Q.alternatingPeriods-1,
        Q.principalPeriods+Q.alternatingPeriods])
    (fun j => [armHigherProxyModeGain (D.shifts.contains (1/2)) mass delta pure solo presence exceptional exceptionalSmall (.halfLow j),
      armHigherProxyModeGain (D.shifts.contains (1/2)) mass delta pure solo presence exceptional exceptionalSmall (.zeroLow j false),
      armHigherProxyModeGain (D.shifts.contains (1/2)) mass delta pure solo presence exceptional exceptionalSmall (.zeroLow j true)])
    (delta+pure) (closedProxy_forward D M u x Q hQ) ?_
  · simp only [armHigherPivotProxyModes,List.map_cons,List.foldl_cons,
      armHigherProxyModeGain,max_eq_right hb,List.map_flatMap,List.map_cons,List.map_nil,
      closedProxyKeys,costDegree,proxyDegreeOne] at h ⊢
    convert h using 1 <;> with_unfolding_all rfl
  · intro j hj
    by_cases ha : j∈closedProxyKeys D M u x Q
    · exact Or.inl ha
    · exact Or.inr (closedProxy_absent D M u x Q j hx mass delta pure solo presence
        exceptional exceptionalSmall hW ha (hExc j ha).1 (hExc j ha).2 hb)



private structure ClosedProxyData where
  mass : ℚ
  delta : ℚ
  pure : ℚ
  solo : ℕ → Bool → ℚ
  presence : ℕ → ℚ
  exceptional : ℕ → ℚ
  exceptionalSmall : ℕ → ℚ

private def closedProxyData (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (x : ℚ) (Q : ArmHigherPivotShape) : ClosedProxyData :=
    let g := armModeRankMove M 1
    let c := g+1
    let d := c+2*armModeRankSuffix M
    let K := Q.principalPeriods
    let T := K+Q.alternatingPeriods
    let degree := costDegree Q
    let mass := if degree then g+(abs (2*x-c)+abs (d-2*x))/2
      else g+((K:ℚ)*x-c+abs (d-(T:ℚ)*x))/2
    let delta := abs (armModeRankSuffix M-x*(⌊armModeRankSuffix M/x+1/2⌋:ℚ))
    let pure := if degree then max 0 (min x c-max 0 (max g (d-x))) else 0
    let R := if D.shifts.contains (1/2) then
      armHigherResidue x (x/2+g-armModeRankMove M (1/2)) else x
    let W (sector : Bool) (k l : ℕ) :=
      let lo := max g (max (c-(k:ℚ)*x) (d-(l:ℚ)*x))
      let hi := min (c-((k:ℚ)-1)*x) (d-((l:ℚ)-1)*x)
      max 0 (min x (if sector then hi else min hi R)-
        max 0 (if sector then max lo R else lo))
    let solo (j : ℕ) (sector : Bool) := if degree then
      (if j=1 then W sector 1 2 else 0)+(if j=2 then W sector 2 3 else 0)
      else (if j+1=K then W sector (K-1) T else 0)+
        (if j+1=T then W sector K (T-1) else 0)+(if j=T then W sector K (T+1) else 0)
    let overlap (j : ℕ) (a b : ℚ) := max 0 (min x (b-(j:ℚ)*x)-max 0 (a-(j:ℚ)*x))
    let presence (j : ℕ) := if j<K then x-overlap j g c
      else if j<T then x-overlap j g d else overlap j g d
    let exceptional (j : ℕ) := if degree && (j==1) then max 0 (x-max 0 (d-x)) else 0
    let exceptionalSmall (j : ℕ) := if degree && (j==1) then
      max 0 (min x d-max 0 (max g (d-x))) else 0
    ⟨mass,delta,pure,solo,presence,exceptional,exceptionalSmall⟩

private theorem closedProxy_data_widths (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hQ : Q∈armHigherPivots D M u x) :
    let a := closedProxyData D M x Q
    ArmHigherProxyCostWidths D M u x Q a.mass a.delta a.pure a.solo a.presence
      a.exceptional a.exceptionalSmall := by
  exact proxyMass_closed_widths D M u x Q hQ

private def closedProxyG (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (x : ℚ) (Q : ArmHigherPivotShape) : ArmHigherPivotProxyMode → ℚ :=
  let a := closedProxyData D M x Q
  armHigherProxyModeGain (D.shifts.contains (1/2)) a.mass a.delta a.pure a.solo a.presence
    a.exceptional a.exceptionalSmall

private theorem closedProxy_data_exc (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (j : ℕ)
    (hj : j∉closedProxyKeys D M u x Q) :
    (closedProxyData D M x Q).exceptional j=0 ∧
      (closedProxyData D M x Q).exceptionalSmall j=0 := by
  have hn : ¬(costDegree Q=true ∧ j=1) := by
    rintro ⟨hd,rfl⟩
    apply hj
    apply List.mem_append_right
    simp only [hd,ite_true,List.mem_singleton]
  simp only [closedProxyData,Bool.and_eq_true,beq_iff_eq]
  simp only [if_neg hn,and_self]

private theorem closedProxy_data_nonneg (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (x : ℚ) (Q : ArmHigherPivotShape) :
    0≤(closedProxyData D M x Q).delta+(closedProxyData D M x Q).pure := by
  dsimp only [closedProxyData]
  split_ifs <;> positivity

private theorem closedProxy_data_fold (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hQ : Q∈armHigherPivots D M u x) :
    ((armHigherPivotProxyModes D M u x Q).map (closedProxyG D M x Q)).foldl max 0 =
      ((if Q.kind==.degreeOne then [1,2] else
        [Q.principalPeriods-1,Q.principalPeriods+Q.alternatingPeriods-1,
          Q.principalPeriods+Q.alternatingPeriods]).flatMap
        (fun j => [closedProxyG D M x Q (.halfLow j),
          closedProxyG D M x Q (.zeroLow j false),closedProxyG D M x Q (.zeroLow j true)])).foldl max
        ((closedProxyData D M x Q).delta+(closedProxyData D M x Q).pure) := by
  exact closedProxy_key_fold D M u x Q hQ _ _ _ _ _ _ _
    (closedProxy_data_widths D M u x Q hQ)
    (closedProxy_data_exc D M u x Q) (closedProxy_data_nonneg D M x Q)

private def closedProxyW (g c d x R : ℚ) (b : Bool) (k l : ℕ) : ℚ :=
  let lo := max g (max (c-(k:ℚ)*x) (d-(l:ℚ)*x))
  let hi := min (c-((k:ℚ)-1)*x) (d-((l:ℚ)-1)*x)
  max 0 (min x (if b then hi else min hi R)-max 0 (if b then max lo R else lo))

private theorem closedProxy_prefix_values (W : Bool → ℕ → ℕ → ℚ)
    (K T : ℕ) (hK : 1≤K) (hKT : K≤T)
    (hEmpty : ∀ b,W b K (K-1)=0) (b : Bool) :
    let f (j : ℕ) := (if j+1=K then W b (K-1) T else 0)+
      (if j+1=T then W b K (T-1) else 0)+(if j=T then W b K (T+1) else 0)
    f (K-1)=W b (K-1) T ∧
    f (T-1)=(if K=T then W b (K-1) T else W b K (T-1)) ∧
    f T=W b K (T+1) := by
  dsimp only
  have eK : K-1+1=K := by omega
  have eT : T-1+1=T := by omega
  by_cases he : K=T
  · subst T
    simp [eK,hEmpty,show K-1≠K by omega]
  · have hlt : K<T := by omega
    simp [eK,eT,he,Ne.symm he,show K-1≠T by omega,
      show T-1≠T by omega,show T+1≠K by omega,show T+1≠T by omega]

private theorem closedProxy_W_sector (g c d x seam : ℚ) (hh : Bool) (b : Bool) (k l : ℕ) :
    let tag := closedQStrip g c d x (k:ℤ) (l:ℤ)
    closedProxyW g c d x (if hh then seam else x) b k l =
      if b then (if hh then closedQWidth (max tag.1 seam) tag.2 else 0)
      else (if hh then closedQWidth tag.1 (min tag.2 seam) else closedQWidth tag.1 tag.2) := by
  dsimp only [closedProxyW,closedQStrip,closedQWidth]
  simp only [Int.cast_natCast,Int.cast_sub,Int.cast_one]
  cases hh <;> cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · exact proxyMass_noHalf_sector_full _ _ _
  · exact proxyMass_noHalf_sector_zero _ _ _
  · exact proxyMass_sector_clip_left _ _ _ _
  · exact proxyMass_sector_clip_right _ _ _ _

private theorem closedProxy_three_tag (hh : Bool) (m p U0 U1 F Fp : ℚ) :
    max (U0+U1+Fp)
      (max (p+U0+U1-m+F-(if hh then U1 else 0))
        (p+U0+U1-m+F-(if hh then U0 else 0))) =
    max ((U0+U1)+Fp)
      (max (2*(U0+U1)+(p-(U0+U1))-m+F-(if hh then 1 else 0)*U0)
        (2*(U0+U1)+(p-(U0+U1))-m+F-(if hh then 1 else 0)*U1)) := by
  rw [closedProxy_zero_pair]

private theorem closedProxy_fold_tags (keys : List ℕ) (G : ArmHigherPivotProxyMode → ℚ) (s : ℚ) :
    (keys.flatMap (fun j => [G (.halfLow j),G (.zeroLow j false),G (.zeroLow j true)])).foldl max s =
    keys.foldl (fun a j => max a (max (G (.halfLow j))
      (max (G (.zeroLow j false)) (G (.zeroLow j true))))) s := by
  induction keys generalizing s with
  | nil => rfl
  | cons j keys ih =>
    simp only [List.flatMap_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [ih]
    congr 1
    simp only [max_assoc]


private def closedProxyTag (Q : ArmHigherPivotShape) (slot : ℕ) : ℕ × (ℕ × ℕ) :=
  if Q.kind==.degreeOne then
    if slot=0 then (1,1,2) else (2,2,3)
  else
    let K := Q.principalPeriods
    let T := K+Q.alternatingPeriods
    let j := if slot=0 then K-1 else if slot=1 then T-1 else T
    (j,if j<K then (K-1,T) else if j<T then (K,T-1) else (K,T+1))

private theorem closedProxy_kind (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hQ : Q∈armHigherPivots D M u x) :
    costDegree Q=(Q.kind==.degreeOne) := by
  have h := proxyMass_present_cases D M u x Q hQ
  dsimp only at h
  rcases h with rfl | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rfl

private theorem closedProxy_Kpos (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hQ : Q∈armHigherPivots D M u x) :
    1≤Q.principalPeriods := by
  have h := proxyMass_present_cases D M u x Q hQ
  dsimp only at h
  rcases h with rfl | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> dsimp only <;> omega

private theorem closedProxy_tag_int (g c d x : ℚ) (Q : ArmHigherPivotShape)
    (hK : 1≤Q.principalPeriods) (slot : ℕ) :
    closedQSolo g c d x Q.kind Q.principalPeriods
      (Q.principalPeriods+Q.alternatingPeriods) slot =
    let tag := closedProxyTag Q slot
    ((tag.1:ℤ),closedQStrip g c d x tag.2.1 tag.2.2) := by
  let K := Q.principalPeriods
  let T := K+Q.alternatingPeriods
  have hKT : K≤T := by dsimp [T]; omega
  have hT : 1≤T := by omega
  by_cases hk : Q.kind=.degreeOne
  · by_cases h0 : slot=0 <;> simp [closedQSolo,closedProxyTag,hk,h0]
  · by_cases h0 : slot=0
    · simp [closedQSolo,closedProxyTag,hk,h0,
        show K-1<K by omega,show (K:ℤ)-1<(K:ℤ) by omega,
        Nat.cast_sub hK, K,T]
    · by_cases h1 : slot=1
      · by_cases he : K=T
        · have hL : Q.alternatingPeriods=0 := by dsimp [K,T] at he; omega
          simp [closedQSolo,closedProxyTag,hk,h0,h1,
            show T-1<K by omega,show (T:ℤ)-1<(K:ℤ) by omega,
            Nat.cast_sub hK,Nat.cast_sub hT,K,T,hL,show 0<Q.principalPeriods by omega] 
        · have hL : Q.alternatingPeriods≠0 := by dsimp [K,T] at he; omega
          simp [closedQSolo,closedProxyTag,hk,h0,h1,hL,
            show ¬T-1<K by omega,show T-1<T by omega,
            show ¬(T:ℤ)-1<(K:ℤ) by omega,show (T:ℤ)-1<(T:ℤ) by omega,
            Nat.cast_sub hK,Nat.cast_sub hT,K,T]
      · simp [closedQSolo,closedProxyTag,hk,h0,h1,
          show ¬T<K by omega,show ¬(T:ℤ)<(K:ℤ) by omega,K,T]

private theorem closedProxy_solo_select (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hQ : Q∈armHigherPivots D M u x)
    (slot : ℕ) (b : Bool) :
    let tag := closedProxyTag Q slot
    let g := armModeRankMove M 1
    let c := g+1
    let d := c+2*armModeRankSuffix M
    let R := if D.shifts.contains (1/2) then
      armHigherResidue x (x/2+g-armModeRankMove M (1/2)) else x
    (closedProxyData D M x Q).solo tag.1 b=closedProxyW g c d x R b tag.2.1 tag.2.2 := by
  have hd := closedProxy_kind D M u x Q hQ
  have hK := closedProxy_Kpos D M u x Q hQ
  obtain ⟨_,hM,_,_⟩ := proxyMass_present_setup D M u x Q hQ
  have hcd : armModeRankMove M 1+1≤armModeRankMove M 1+1+2*armModeRankSuffix M := by
    have hs := armModeRankSuffix_pos M hM
    linarith
  let K := Q.principalPeriods
  let T := K+Q.alternatingPeriods
  let g := armModeRankMove M 1
  let c := g+1
  let d := c+2*armModeRankSuffix M
  let R := if D.shifts.contains (1/2) then
    armHigherResidue x (x/2+g-armModeRankMove M (1/2)) else x
  let W := closedProxyW g c d x R
  have he (b : Bool) : W b K (K-1)=0 :=
    proxyMass_collision_strip_empty g c d x R K b hK hcd
  have hv := closedProxy_prefix_values W K T hK (by dsimp [T]; omega) he b
  change (if costDegree Q then
    (if (closedProxyTag Q slot).1=1 then W b 1 2 else 0)+
      (if (closedProxyTag Q slot).1=2 then W b 2 3 else 0)
    else (if (closedProxyTag Q slot).1+1=K then W b (K-1) T else 0)+
      (if (closedProxyTag Q slot).1+1=T then W b K (T-1) else 0)+
      (if (closedProxyTag Q slot).1=T then W b K (T+1) else 0)) =
    W b (closedProxyTag Q slot).2.1 (closedProxyTag Q slot).2.2
  rw [hd]
  by_cases hk : Q.kind=.degreeOne
  · by_cases h0 : slot=0 <;>
      simp only [closedProxyTag,beq_iff_eq.mpr hk,ite_true,
        h0,ite_false,Prod.fst,Prod.snd,add_zero,zero_add] <;> norm_num
  · have hfalse : (Q.kind==.degreeOne)=false := beq_eq_false_iff_ne.mpr hk
    rw [hfalse]
    simp only [Bool.false_eq_true,ite_false]
    by_cases h0 : slot=0
    · have ht : closedProxyTag Q slot=(K-1,K-1,T) := by
        simp only [closedProxyTag,hfalse,Bool.false_eq_true,ite_false,h0,ite_true,
          show K-1<K by omega]
        change (K-1,if K-1<K then (K-1,T) else if K-1<T then (K,T-1) else (K,T+1))=(K-1,K-1,T)
        rw [if_pos (show K-1<K by omega)]
      rw [ht]
      exact hv.1
    · by_cases h1 : slot=1
      · by_cases heq : K=T
        · have ht : closedProxyTag Q slot=(T-1,K-1,T) := by
            simp only [closedProxyTag,hfalse,Bool.false_eq_true,ite_false,if_neg h0,if_pos h1,
              show T-1<K by omega,ite_true]
            change (T-1,if T-1<K then (K-1,T) else if T-1<T then (K,T-1) else (K,T+1))=(T-1,K-1,T)
            rw [if_pos (show T-1<K by omega)]
          rw [ht]
          simpa only [if_pos heq] using hv.2.1
        · have ht : closedProxyTag Q slot=(T-1,K,T-1) := by
            simp only [closedProxyTag,hfalse,Bool.false_eq_true,ite_false,if_neg h0,if_pos h1,
              show ¬T-1<K by omega,show T-1<T by omega,ite_true]
            change (T-1,if T-1<K then (K-1,T) else if T-1<T then (K,T-1) else (K,T+1))=(T-1,K,T-1)
            rw [if_neg (show ¬T-1<K by omega),if_pos (show T-1<T by omega)]
          rw [ht]
          simpa only [if_neg heq] using hv.2.1
      · have ht : closedProxyTag Q slot=(T,K,T+1) := by
          simp only [closedProxyTag,hfalse,Bool.false_eq_true,ite_false,if_neg h0,if_neg h1,
            show ¬T<K by dsimp [T]; omega,lt_self_iff_false]
          change (T,if T<K then (K-1,T) else (K,T+1))=(T,K,T+1)
          rw [if_neg (show ¬T<K by dsimp [T]; omega)]
        rw [ht]
        exact hv.2.2


private def closedProxyTagGain (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (x : ℚ) (Q : ArmHigherPivotShape) (j : ℕ) : ℚ :=
  max (closedProxyG D M x Q (.halfLow j))
    (max (closedProxyG D M x Q (.zeroLow j false))
      (closedProxyG D M x Q (.zeroLow j true)))

private theorem closedProxy_presence (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (x : ℚ) (Q : ArmHigherPivotShape) (j : ℕ) :
    (closedProxyData D M x Q).presence j =
      closedQPresence (armModeRankMove M 1) (armModeRankMove M 1+1)
        (armModeRankMove M 1+1+2*armModeRankSuffix M) x Q.principalPeriods
        (Q.principalPeriods+Q.alternatingPeriods) j := by
  simp only [closedProxyData,closedQPresence,closedQWidth,Int.cast_natCast,
    Int.cast_add,Int.cast_one]
  simp_rw [proxyMass_clip_translate]
  simp only [Nat.cast_add,Nat.cast_one]
  norm_cast

private theorem closedProxy_tag_gain (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hQ : Q∈armHigherPivots D M u x)
    (slot : ℕ) :
    let g := armModeRankMove M 1
    let gh := armModeRankMove M (1/2)
    let s := armModeRankSuffix M
    let d := g+1+2*s
    let degree := Q.kind==.degreeOne
    let F := if degree then max 0 (x-max 0 (d-x)) else 0
    let Fp := if degree then max 0 (min x d-max 0 (max g (d-x))) else 0
    let seam := x*(1/2+(g-gh)/x-(⌊1/2+(g-gh)/x⌋:ℚ))
    closedQTagGain g gh s x (closedProxyData D M x Q).mass F Fp seam
      (D.shifts.contains (1/2)) Q.kind Q.principalPeriods
      (Q.principalPeriods+Q.alternatingPeriods) slot =
      closedProxyTagGain D M x Q (closedProxyTag Q slot).1 := by
  dsimp only
  let g := armModeRankMove M 1
  let gh := armModeRankMove M (1/2)
  let s := armModeRankSuffix M
  let c := g+1
  let d := c+2*s
  let seam := x*(1/2+(g-gh)/x-(⌊1/2+(g-gh)/x⌋:ℚ))
  let hh := D.shifts.contains (1/2)
  let tag := closedProxyTag Q slot
  let strip := closedQStrip g c d x tag.2.1 tag.2.2
  have hx := (proxyMass_present_setup D M u x Q hQ).2.2.1
  have hseam := proxyMass_seam_body x g gh hx
  have hs (b : Bool) := closedProxy_solo_select D M u x Q hQ slot b
  have hw (b : Bool) := closedProxy_W_sector g c d x seam hh b tag.2.1 tag.2.2
  have hsolo (b : Bool) :
      (closedProxyData D M x Q).solo tag.1 b =
        if b then (if hh then closedQWidth (max strip.1 seam) strip.2 else 0)
        else (if hh then closedQWidth strip.1 (min strip.2 seam) else closedQWidth strip.1 strip.2) := by
    rw [hs]
    rw [hseam]
    exact hw b
  have hsplit :
      (closedProxyData D M x Q).solo tag.1 false+
        (closedProxyData D M x Q).solo tag.1 true=closedQWidth strip.1 strip.2 := by
    rw [hsolo false,hsolo true]
    cases hh <;> simp only [Bool.false_eq_true,ite_false,ite_true,add_zero]
    exact closedProxy_split_width _ _ _
  have hp := closedProxy_presence D M x Q tag.1
  have hd := closedProxy_kind D M u x Q hQ
  have hf : (closedProxyData D M x Q).exceptional tag.1 =
      if Q.kind==.degreeOne && ((tag.1:ℤ)==1) then
        (if Q.kind==.degreeOne then max 0 (x-max 0 (d-x)) else 0) else 0 := by
    by_cases hk : Q.kind=.degreeOne <;> simp [closedProxyData,hd,hk,tag,d,c,g,s]
  have hfp : (closedProxyData D M x Q).exceptionalSmall tag.1 =
      if Q.kind==.degreeOne && ((tag.1:ℤ)==1) then
        (if Q.kind==.degreeOne then max 0 (min x d-max 0 (max g (d-x))) else 0) else 0 := by
    by_cases hk : Q.kind=.degreeOne <;> simp [closedProxyData,hd,hk,tag,d,c,g,s]
  have hi := closedProxy_tag_int g c d x Q (closedProxy_Kpos D M u x Q hQ) slot
  have hc : 1+g=c := by dsimp [c]; ring
  unfold closedQTagGain
  rw [hc,hi]
  dsimp only
  unfold closedProxyTagGain closedProxyG
  simp only [armHigherProxyModeGain,Bool.not_false,Bool.not_true]
  rw [hf,hfp]
  have hz := closedProxy_three_tag hh (closedProxyData D M x Q).mass
    ((closedProxyData D M x Q).presence tag.1)
    ((closedProxyData D M x Q).solo tag.1 false)
    ((closedProxyData D M x Q).solo tag.1 true)
    ((closedProxyData D M x Q).exceptional tag.1)
    ((closedProxyData D M x Q).exceptionalSmall tag.1)
  rw [hf,hfp] at hz
  symm
  refine hz.trans ?_
  rw [hsplit,hp]
  simp only [hsolo,Bool.false_eq_true,ite_false,ite_true]
  rfl


private theorem closedProxy_template_value (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (Q : ArmHigherPivotShape) (hQ : Q∈armHigherPivots D M u x) :
    translatedClosedPivotValue D M u x Q =
      min 0 (((armHigherPivotProxyModes D M u x Q).map (closedProxyG D M x Q)).foldl max 0-
        ((armHigherOrder D:ℚ)+1)*(1+armModeRankSuffix M)) := by
  let g := armModeRankMove M 1
  let s := armModeRankSuffix M
  let gh := armModeRankMove M (1/2)
  let c := g+1
  let d := c+2*s
  have hd := closedProxy_kind D M u x Q hQ
  obtain ⟨_,hM,_,_⟩ := proxyMass_present_setup D M u x Q hQ
  have hcd : c≤d := by
    have hs := armModeRankSuffix_pos M hM
    dsimp [c,d]
    linarith
  have hp := closedProxy_pure_clip g c d x hcd
  have hc : 1+g=c := by dsimp [c]; ring
  have hmass : (closedProxyData D M x Q).mass =
      if Q.kind==.degreeOne then g+(abs (2*x-c)+abs (d-2*x))/2
      else g+((Q.principalPeriods:ℚ)*x-c+abs (d-((Q.principalPeriods:ℚ)+Q.alternatingPeriods)*x))/2 := by
    simp only [closedProxyData,hd,Nat.cast_add]
    rfl
  have hseed : (closedProxyData D M x Q).delta+(closedProxyData D M x Q).pure =
      abs (s-x*(⌊s/x+1/2⌋:ℚ))+
        (if Q.kind==.degreeOne then
          closedQWidth (max 0 (max g (max (c-x) (d-x)))) (min x (min c d)) else 0) := by
    simp only [closedProxyData,hd,closedQWidth]
    rw [hp]
  have hkeys :
      (if Q.kind==.degreeOne then [1,2] else
        [Q.principalPeriods-1,Q.principalPeriods+Q.alternatingPeriods-1,
          Q.principalPeriods+Q.alternatingPeriods]) =
      (if Q.kind==.degreeOne then [0,1] else [0,1,2]).map
        (fun slot => (closedProxyTag Q slot).1) := by
    by_cases hk : Q.kind=.degreeOne <;> simp [closedProxyTag,hk]
  rw [closedProxy_data_fold D M u x Q hQ,closedProxy_fold_tags,hkeys,List.foldl_map,hseed]
  unfold translatedClosedPivotValue
  dsimp only
  simp only [show 1+armModeRankMove M 1=armModeRankMove M 1+1 from add_comm _ _,
    closedQWidth,Int.cast_natCast,Int.cast_add] 
  rw [←hmass]
  simp_rw [closedProxy_tag_gain D M u x Q hQ]
  unfold closedDebit closedProxyTagGain
  congr 2
  ring

theorem armHigherPivotProxy_closed_identity :
    TranslatedClosedPivotIdentity armHigherPivotProxy := by
  intro D hD M hM u hu x hx Q hQ hA
  have h := proxyMass_closed_family_identity D M u x Q hQ
  change (armHigherPivotProxy D M u x Q).foldl
    (fun a v => max a (-armHigherPivotCharge D M u x Q v.1 v.2))
      (-((armHigherOrder D:ℚ)+1)*(1+armModeRankSuffix M)) =
    translatedClosedPivotValue D M u x Q
  calc
    _ = (armHigherPivotProxy D M u x Q).foldl
        (fun a v => max a (-armHigherPivotCharge D M u x Q v.1 v.2))
          (-(((armHigherOrder D:ℚ)+1)*(1+armModeRankSuffix M))) := by
      congr 1
      ring
    _ = min 0 (((armHigherPivotProxyModes D M u x Q).map
        (closedProxyG D M x Q)).foldl max 0-
          ((armHigherOrder D:ℚ)+1)*(1+armModeRankSuffix M)) := h
    _ = _ := (closedProxy_template_value D M u x Q hQ).symm

#print axioms armHigherPivotProxy_closed_identity


end CatalanCore.Uniform.Content.Generic.UR




