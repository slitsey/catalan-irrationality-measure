module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value.Helpers
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value
open Set
open Energy Row2.Numbers

theorem coordinate_boxes (v : Values) (hb : Box v) :
    (((-24049915859:ℝ)/62500000000) ≤ v.xi ∧ v.xi ≤ ((-384798653743:ℝ)/1000000000000)) ∧ (((202115583397:ℝ)/500000000000) ≤ v.eta ∧ v.eta ≤ ((80846233359:ℝ)/200000000000)) ∧ (((199545906391:ℝ)/250000000000) ≤ v.s ∧ v.s ≤ ((159636725113:ℝ)/200000000000)) := by
  rcases hb with ⟨hs,_,_,hx,hy⟩
  norm_num [sLo,sHi,xiLo,xiHi,etaLo,etaHi] at hs hx hy
  constructor
  · constructor <;> linarith [hx.1,hx.2]
  constructor
  · constructor <;> linarith [hy.1,hy.2]
  constructor <;> linarith [hs.1,hs.2]

theorem w_boxes (v : Values) (hb : Box v) :
    (((34340429559:ℝ)/25000000000) ≤ Primitive.w v.xi v.eta ((-59:ℝ)/232) ∧ Primitive.w v.xi v.eta ((-59:ℝ)/232) ≤ ((68680859121:ℝ)/50000000000)) ∧
    (((9330266933:ℝ)/4000000000) ≤ Primitive.w v.xi v.eta (0:ℝ) ∧ Primitive.w v.xi v.eta (0:ℝ) ≤ ((233256673331:ℝ)/100000000000)) ∧
    (((699448819239:ℝ)/100000000000) ≤ Primitive.w v.xi v.eta (1:ℝ) ∧ Primitive.w v.xi v.eta (1:ℝ) ≤ ((349724409623:ℝ)/50000000000)) ∧
    (((399283903237:ℝ)/50000000000) ≤ Primitive.w v.xi v.eta ((307:ℝ)/255) ∧ Primitive.w v.xi v.eta ((307:ℝ)/255) ≤ ((399283903241:ℝ)/50000000000)) ∧
    (((37619597941:ℝ)/6250000000) ≤ Primitive.w v.xi v.eta v.s ∧ Primitive.w v.xi v.eta v.s ≤ ((601913567063:ℝ)/100000000000)) := by
  obtain ⟨hx,hy,hs⟩ := coordinate_boxes v hb
  have h0 := coordinate_w_box v.xi v.eta ((-59:ℝ)/232) ((-24049915859:ℝ)/62500000000) ((-384798653743:ℝ)/1000000000000) ((202115583397:ℝ)/500000000000) ((80846233359:ℝ)/200000000000) ((42477056744933:ℝ)/100000000000000) ((42477056745063:ℝ)/100000000000000) ((34340429559:ℝ)/25000000000) ((68680859121:ℝ)/50000000000) hx hy
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := coordinate_w_box v.xi v.eta (0:ℝ) ((-24049915859:ℝ)/62500000000) ((-384798653743:ℝ)/1000000000000) ((202115583397:ℝ)/500000000000) ((80846233359:ℝ)/200000000000) ((55809751847687:ℝ)/100000000000000) ((55809751847833:ℝ)/100000000000000) ((9330266933:ℝ)/4000000000) ((233256673331:ℝ)/100000000000) hx hy
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := coordinate_w_box v.xi v.eta (1:ℝ) ((-24049915859:ℝ)/62500000000) ((-384798653743:ℝ)/1000000000000) ((202115583397:ℝ)/500000000000) ((80846233359:ℝ)/200000000000) ((36064786735263:ℝ)/25000000000000) ((144259146941181:ℝ)/100000000000000) ((699448819239:ℝ)/100000000000) ((349724409623:ℝ)/50000000000) hx hy
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := coordinate_w_box v.xi v.eta ((307:ℝ)/255) ((-24049915859:ℝ)/62500000000) ((-384798653743:ℝ)/1000000000000) ((202115583397:ℝ)/500000000000) ((80846233359:ℝ)/200000000000) ((16393397394001:ℝ)/10000000000000) ((20491746742517:ℝ)/12500000000000) ((399283903237:ℝ)/50000000000) ((399283903241:ℝ)/50000000000) hx hy
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hxs : ((-1182982279309:ℝ)/1000000000000) ≤ v.xi-v.s ∧ v.xi-v.s ≤ ((-1182982279307:ℝ)/1000000000000) := by constructor <;> linarith [hx.1,hx.2,hs.1,hs.2]
  have h4raw := coordinate_w_box (v.xi-v.s) v.eta (0:ℝ) ((-1182982279309:ℝ)/1000000000000) ((-1182982279307:ℝ)/1000000000000) ((202115583397:ℝ)/500000000000) ((80846233359:ℝ)/200000000000) ((31253498897743:ℝ)/25000000000000) ((125013995591199:ℝ)/100000000000000) ((37619597941:ℝ)/6250000000) ((601913567063:ℝ)/100000000000) hxs hy
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : ((37619597941:ℝ)/6250000000) ≤ Primitive.w v.xi v.eta v.s ∧ Primitive.w v.xi v.eta v.s ≤ ((601913567063:ℝ)/100000000000) := by
    simpa only [Primitive.w,Primitive.R,show (0:ℝ)-(v.xi-v.s)=v.s-v.xi by ring] using h4raw
  exact ⟨h0,h1,h2,h3,h4⟩

end CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value
