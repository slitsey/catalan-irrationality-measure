module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.JunctionBounds
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value
open Set
open CatalanCore.Uniform.Decay.Machine.Lowner.Energy

/-- General positive logarithmic argument bound; it works on either side of a charge. -/
theorem argument_box {a b al au bl bu dl du lo hi : ℝ}
    (ha : al ≤ a ∧ a ≤ au) (hb : bl ≤ b ∧ b ≤ bu)
    (hal : 0 < al) (hbl : 0 < bl) (hdl : 0 ≤ dl)
    (hd : dl ≤ |a-b| ∧ |a-b| ≤ du)
    (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
    (hlo : lo*(au*bu+1) ≤ dl*bl) (hhi : du*bu ≤ hi*(al*bl+1)) :
    lo ≤ |(a-b)/(a+1/b)| ∧ |(a-b)/(a+1/b)| ≤ hi := by
  have ha0 : 0 < a := hal.trans_le ha.1
  have hb0 : 0 < b := hbl.trans_le hb.1
  have he : |(a-b)/(a+1/b)| = |a-b| *b/(a*b+1) := by
    rw [abs_div,abs_of_pos (show 0 < a+1/b by positivity)]
    field_simp
  rw [he]
  have hn := mul_box hdl hbl.le hd hb
  have hden := mul_box hal.le hbl.le ha hb
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < a*b+1)).mpr
    nlinarith [hn.1,hden.2,mul_nonneg hlo0 (sub_nonneg.mpr hden.2)]
  · apply (div_le_iff₀ (by positivity : 0 < a*b+1)).mpr
    nlinarith [hn.2,hden.1,mul_nonneg hhi0 (sub_nonneg.mpr hden.1)]

theorem R_of_w_box {ξ η t xl xu el eu wl wu : ℝ}
    (hx : xl ≤ ξ ∧ ξ ≤ xu) (hy : el ≤ η ∧ η ≤ eu)
    (hη : 0 < el) (hw : wl ≤ Primitive.w ξ η t ∧ Primitive.w ξ η t ≤ wu)
    (hwl : 0 ≤ wl) :
    el*wl-t+xl ≤ Primitive.R ξ η t ∧ Primitive.R ξ η t ≤ eu*wu-t+xu := by
  have hy0 : η ≠ 0 := ne_of_gt (hη.trans_le hy.1)
  have he : η*Primitive.w ξ η t = t-ξ+Primitive.R ξ η t := by
    unfold Primitive.w
    field_simp
  have hm := mul_box hη.le hwl hy hw
  constructor <;> linarith [hm.1,hm.2]

end CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value
