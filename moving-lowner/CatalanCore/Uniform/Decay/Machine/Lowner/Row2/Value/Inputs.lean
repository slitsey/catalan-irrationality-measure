module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value.Algebraic
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value.Logs2
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value.Interval
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value
open Set
open Row2.Numbers

noncomputable def inputs (v : Values) : Fin 26 → ℝ :=
  ![v.xi,
    Primitive.R v.xi v.eta ((-59:ℝ)/232),
    Primitive.R v.xi v.eta (0:ℝ),
    Primitive.R v.xi v.eta (1:ℝ),
    Primitive.R v.xi v.eta ((307:ℝ)/255),
    Real.log (Primitive.w v.xi v.eta ((-59:ℝ)/232)),
    Real.log (Primitive.w v.xi v.eta (0:ℝ)),
    Real.log (Primitive.w v.xi v.eta (1:ℝ)),
    Real.log (Primitive.w v.xi v.eta ((307:ℝ)/255)),
    Primitive.ell v.xi v.eta (0:ℝ) ((-59:ℝ)/232),
    Primitive.ell v.xi v.eta (1:ℝ) ((-59:ℝ)/232),
    Primitive.ell v.xi v.eta ((307:ℝ)/255) ((-59:ℝ)/232),
    Primitive.ell v.xi v.eta ((-59:ℝ)/232) (0:ℝ),
    Primitive.ell v.xi v.eta (1:ℝ) (0:ℝ),
    Primitive.ell v.xi v.eta ((307:ℝ)/255) (0:ℝ),
    Primitive.ell v.xi v.eta ((-59:ℝ)/232) (1:ℝ),
    Primitive.ell v.xi v.eta (0:ℝ) (1:ℝ),
    Primitive.ell v.xi v.eta ((307:ℝ)/255) (1:ℝ),
    Primitive.ell v.xi v.eta ((-59:ℝ)/232) ((307:ℝ)/255),
    Primitive.ell v.xi v.eta (0:ℝ) ((307:ℝ)/255),
    Primitive.ell v.xi v.eta (1:ℝ) ((307:ℝ)/255),
    v.s,
    Primitive.ell v.xi v.eta ((-59:ℝ)/232) v.s,
    Primitive.ell v.xi v.eta (0:ℝ) v.s,
    Primitive.ell v.xi v.eta (1:ℝ) v.s,
    Primitive.ell v.xi v.eta ((307:ℝ)/255) v.s]

def boxes : Fin 26 → Ball :=
  ![⟨((-769597307487:ℚ)/2000000000000),((1:ℚ)/2000000000000)⟩,
    ⟨((1231834645606651332631723:ℚ)/2900000000000000000000000),((1331374359503:ℚ)/100000000000000000000000)⟩,
    ⟨((22323900739052386962839:ℚ)/40000000000000000000000),((551728734819:ℚ)/40000000000000000000000)⟩,
    ⟨((4508098341908784332599:ℚ)/3125000000000000000000),((907266746701:ℚ)/50000000000000000000000)⟩,
    ⟨((8360632670941597195333423:ℚ)/5100000000000000000000000),((2066208570417:ℚ)/100000000000000000000000)⟩,
    ⟨((63489507:ℚ)/200000000),((7:ℚ)/200000000)⟩,
    ⟨((169393853:ℚ)/200000000),((7:ℚ)/200000000)⟩,
    ⟨((389024487:ℚ)/200000000),((7:ℚ)/200000000)⟩,
    ⟨((415529939:ℚ)/200000000),((7:ℚ)/200000000)⟩,
    ⟨((-126199357:ℚ)/200000000),((7:ℚ)/200000000)⟩,
    ⟨((262004857:ℚ)/200000000),((7:ℚ)/200000000)⟩,
    ⟨((296840601:ℚ)/200000000),((7:ℚ)/200000000)⟩,
    ⟨((-232103701:ℚ)/200000000),((7:ℚ)/200000000)⟩,
    ⟨((25318823:ℚ)/40000000),((7:ℚ)/200000000)⟩,
    ⟨((1332709:ℚ)/1600000),((7:ℚ)/200000000)⟩,
    ⟨((-63530123:ℚ)/200000000),((7:ℚ)/200000000)⟩,
    ⟨((-93036521:ℚ)/200000000),((7:ℚ)/200000000)⟩,
    ⟨((-394343299:ℚ)/200000000),((7:ℚ)/200000000)⟩,
    ⟨((-55199831:ℚ)/200000000),((7:ℚ)/200000000)⟩,
    ⟨((-79547461:ℚ)/200000000),((7:ℚ)/200000000)⟩,
    ⟨((-420848751:ℚ)/200000000),((7:ℚ)/200000000)⟩,
    ⟨((1596367251129:ℚ)/2000000000000),((1:ℚ)/2000000000000)⟩,
    ⟨((-74643161:ℚ)/200000000),((7:ℚ)/200000000)⟩,
    ⟨((-22362009:ℚ)/40000000),((7:ℚ)/200000000)⟩,
    ⟨((-368674963:ℚ)/200000000),((7:ℚ)/200000000)⟩,
    ⟨((-227851539:ℚ)/200000000),((7:ℚ)/200000000)⟩]

theorem input_range_0 (v : Values) (hb : Box v) : ((-24049915859:ℝ)/62500000000) ≤ v.xi ∧ v.xi ≤ ((-384798653743:ℝ)/1000000000000) := by
  exact (coordinate_boxes v hb).1

theorem input_range_1 (v : Values) (hb : Box v) : ((153979330696005184525767:ℝ)/362500000000000000000000) ≤ Primitive.R v.xi v.eta ((-59:ℝ)/232) ∧ Primitive.R v.xi v.eta ((-59:ℝ)/232) ≤ ((123183464564526118905731:ℝ)/290000000000000000000000) := by
  obtain ⟨hw0,hw1,hw2,hw3,hw4⟩ := w_boxes v hb
  obtain ⟨hx,hy,_⟩ := coordinate_boxes v hb
  have h := R_of_w_box (t := ((-59:ℝ)/232)) hx hy (by norm_num) hw0 (by norm_num)
  constructor <;> linarith [h.1,h.2]

theorem input_range_2 (v : Values) (hb : Box v) : ((1116195036925032911401:ℝ)/2000000000000000000000) ≤ Primitive.R v.xi v.eta (0:ℝ) ∧ Primitive.R v.xi v.eta (0:ℝ) ≤ ((11161950369802057848829:ℝ)/20000000000000000000000) := by
  obtain ⟨hw0,hw1,hw2,hw3,hw4⟩ := w_boxes v hb
  obtain ⟨hx,hy,_⟩ := coordinate_boxes v hb
  have h := R_of_w_box (t := (0:ℝ)) hx hy (by norm_num) hw1 (by norm_num)
  constructor <;> linarith [h.1,h.2]

theorem input_range_3 (v : Values) (hb : Box v) : ((72129573469633282574883:ℝ)/50000000000000000000000) ≤ Primitive.R v.xi v.eta (1:ℝ) ∧ Primitive.R v.xi v.eta (1:ℝ) ≤ ((14425914694289563213657:ℝ)/10000000000000000000000) := by
  obtain ⟨hw0,hw1,hw2,hw3,hw4⟩ := w_boxes v hb
  obtain ⟨hx,hy,_⟩ := coordinate_boxes v hb
  have h := R_of_w_box (t := (1:ℝ)) hx hy (by norm_num) hw2 (by norm_num)
  constructor <;> linarith [h.1,h.2]

theorem input_range_4 (v : Values) (hb : Box v) : ((2090158167709055139560539:ℝ)/1275000000000000000000000) ≤ Primitive.R v.xi v.eta ((307:ℝ)/255) ∧ Primitive.R v.xi v.eta ((307:ℝ)/255) ≤ ((836063267104697383242469:ℝ)/510000000000000000000000) := by
  obtain ⟨hw0,hw1,hw2,hw3,hw4⟩ := w_boxes v hb
  obtain ⟨hx,hy,_⟩ := coordinate_boxes v hb
  have h := R_of_w_box (t := ((307:ℝ)/255)) hx hy (by norm_num) hw3 (by norm_num)
  constructor <;> linarith [h.1,h.2]

theorem input_range_5 (v : Values) (hb : Box v) : ((126979:ℝ)/400000) ≤ Real.log (Primitive.w v.xi v.eta ((-59:ℝ)/232)) ∧ Real.log (Primitive.w v.xi v.eta ((-59:ℝ)/232)) ≤ ((31744757:ℝ)/100000000) := by
  obtain ⟨hw0,hw1,hw2,hw3,hw4⟩ := w_boxes v hb
  exact ⟨log_c0.1.trans (Real.log_le_log (by norm_num) hw0.1),
    (Real.log_le_log (lt_of_lt_of_le (by norm_num) hw0.1) hw0.2).trans log_c1.2⟩

theorem input_range_6 (v : Values) (hb : Box v) : ((84696923:ℝ)/100000000) ≤ Real.log (Primitive.w v.xi v.eta (0:ℝ)) ∧ Real.log (Primitive.w v.xi v.eta (0:ℝ)) ≤ ((8469693:ℝ)/10000000) := by
  obtain ⟨hw0,hw1,hw2,hw3,hw4⟩ := w_boxes v hb
  exact ⟨log_c2.1.trans (Real.log_le_log (by norm_num) hw1.1),
    (Real.log_le_log (lt_of_lt_of_le (by norm_num) hw1.1) hw1.2).trans log_c3.2⟩

theorem input_range_7 (v : Values) (hb : Box v) : ((2431403:ℝ)/1250000) ≤ Real.log (Primitive.w v.xi v.eta (1:ℝ)) ∧ Real.log (Primitive.w v.xi v.eta (1:ℝ)) ≤ ((194512247:ℝ)/100000000) := by
  obtain ⟨hw0,hw1,hw2,hw3,hw4⟩ := w_boxes v hb
  exact ⟨log_c4.1.trans (Real.log_le_log (by norm_num) hw2.1),
    (Real.log_le_log (lt_of_lt_of_le (by norm_num) hw2.1) hw2.2).trans log_c5.2⟩

theorem input_range_8 (v : Values) (hb : Box v) : ((103882483:ℝ)/50000000) ≤ Real.log (Primitive.w v.xi v.eta ((307:ℝ)/255)) ∧ Real.log (Primitive.w v.xi v.eta ((307:ℝ)/255)) ≤ ((207764973:ℝ)/100000000) := by
  obtain ⟨hw0,hw1,hw2,hw3,hw4⟩ := w_boxes v hb
  exact ⟨log_c6.1.trans (Real.log_le_log (by norm_num) hw3.1),
    (Real.log_le_log (lt_of_lt_of_le (by norm_num) hw3.1) hw3.2).trans log_c7.2⟩

theorem input_range_9 (v : Values) (hb : Box v) : ((-31549841:ℝ)/50000000) ≤ Primitive.ell v.xi v.eta (0:ℝ) ((-59:ℝ)/232) ∧ Primitive.ell v.xi v.eta (0:ℝ) ((-59:ℝ)/232) ≤ ((-2523987:ℝ)/4000000) := by
  obtain ⟨hw0,hw1,hw2,hw3,hw4⟩ := w_boxes v hb
  have hd : ((95894955083:ℝ)/100000000000) ≤ |Primitive.w v.xi v.eta ((-59:ℝ)/232)-Primitive.w v.xi v.eta (0:ℝ)| ∧ |Primitive.w v.xi v.eta ((-59:ℝ)/232)-Primitive.w v.xi v.eta (0:ℝ)| ≤ ((19178991019:ℝ)/20000000000) := by
    rw [abs_of_nonpos (by linarith [hw0.1,hw0.2,hw1.1,hw1.2])]
    constructor <;> linarith [hw0.1,hw0.2,hw1.1,hw1.2]
  have ha := argument_box hw0 hw1 (by norm_num) (by norm_num) (by norm_num) hd (lo := ((53206118601:ℝ)/100000000000)) (hi := ((53206118613:ℝ)/100000000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Primitive.ell
  exact ⟨log_c8.1.trans (Real.log_le_log (by norm_num) ha.1),
    (Real.log_le_log (lt_of_lt_of_le (by norm_num) ha.1) ha.2).trans log_c9.2⟩

theorem input_range_10 (v : Values) (hb : Box v) : ((5240097:ℝ)/4000000) ≤ Primitive.ell v.xi v.eta (1:ℝ) ((-59:ℝ)/232) ∧ Primitive.ell v.xi v.eta (1:ℝ) ((-59:ℝ)/232) ≤ ((2046913:ℝ)/1562500) := by
  obtain ⟨hw0,hw1,hw2,hw3,hw4⟩ := w_boxes v hb
  have hd : ((562087100997:ℝ)/100000000000) ≤ |Primitive.w v.xi v.eta ((-59:ℝ)/232)-Primitive.w v.xi v.eta (1:ℝ)| ∧ |Primitive.w v.xi v.eta ((-59:ℝ)/232)-Primitive.w v.xi v.eta (1:ℝ)| ≤ ((56208710101:ℝ)/10000000000) := by
    rw [abs_of_nonpos (by linarith [hw0.1,hw0.2,hw2.1,hw2.2])]
    constructor <;> linarith [hw0.1,hw0.2,hw2.1,hw2.2]
  have ha := argument_box hw0 hw2 (by norm_num) (by norm_num) (by norm_num) hd (lo := ((37062637233:ℝ)/10000000000)) (hi := ((370626372361:ℝ)/100000000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Primitive.ell
  exact ⟨log_c10.1.trans (Real.log_le_log (by norm_num) ha.1),
    (Real.log_le_log (lt_of_lt_of_le (by norm_num) ha.1) ha.2).trans log_c11.2⟩

theorem input_range_11 (v : Values) (hb : Box v) : ((148420297:ℝ)/100000000) ≤ Primitive.ell v.xi v.eta ((307:ℝ)/255) ((-59:ℝ)/232) ∧ Primitive.ell v.xi v.eta ((307:ℝ)/255) ((-59:ℝ)/232) ≤ ((9276269:ℝ)/6250000) := by
  obtain ⟨hw0,hw1,hw2,hw3,hw4⟩ := w_boxes v hb
  have hd : ((82650761029:ℝ)/12500000000) ≤ |Primitive.w v.xi v.eta ((-59:ℝ)/232)-Primitive.w v.xi v.eta ((307:ℝ)/255)| ∧ |Primitive.w v.xi v.eta ((-59:ℝ)/232)-Primitive.w v.xi v.eta ((307:ℝ)/255)| ≤ ((330603044123:ℝ)/50000000000) := by
    rw [abs_of_nonpos (by linarith [hw0.1,hw0.2,hw3.1,hw3.2])]
    constructor <;> linarith [hw0.1,hw0.2,hw3.1,hw3.2]
  have ha := argument_box hw0 hw3 (by norm_num) (by norm_num) (by norm_num) hd (lo := ((55143101207:ℝ)/12500000000)) (hi := ((110286202423:ℝ)/25000000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Primitive.ell
  exact ⟨log_c12.1.trans (Real.log_le_log (by norm_num) ha.1),
    (Real.log_le_log (lt_of_lt_of_le (by norm_num) ha.1) ha.2).trans log_c13.2⟩

theorem input_range_12 (v : Values) (hb : Box v) : ((-58025927:ℝ)/50000000) ≤ Primitive.ell v.xi v.eta ((-59:ℝ)/232) (0:ℝ) ∧ Primitive.ell v.xi v.eta ((-59:ℝ)/232) (0:ℝ) ≤ ((-116051847:ℝ)/100000000) := by
  obtain ⟨hw0,hw1,hw2,hw3,hw4⟩ := w_boxes v hb
  have hd : ((95894955083:ℝ)/100000000000) ≤ |Primitive.w v.xi v.eta (0:ℝ)-Primitive.w v.xi v.eta ((-59:ℝ)/232)| ∧ |Primitive.w v.xi v.eta (0:ℝ)-Primitive.w v.xi v.eta ((-59:ℝ)/232)| ≤ ((19178991019:ℝ)/20000000000) := by
    rw [abs_of_nonneg (by linarith [hw1.1,hw1.2,hw0.1,hw0.2])]
    constructor <;> linarith [hw1.1,hw1.2,hw0.1,hw0.2]
  have ha := argument_box hw1 hw0 (by norm_num) (by norm_num) (by norm_num) hd (lo := ((31332367763:ℝ)/100000000000)) (hi := ((31332367771:ℝ)/100000000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Primitive.ell
  exact ⟨log_c14.1.trans (Real.log_le_log (by norm_num) ha.1),
    (Real.log_le_log (lt_of_lt_of_le (by norm_num) ha.1) ha.2).trans log_c15.2⟩

theorem input_range_13 (v : Values) (hb : Box v) : ((31648527:ℝ)/50000000) ≤ Primitive.ell v.xi v.eta (1:ℝ) (0:ℝ) ∧ Primitive.ell v.xi v.eta (1:ℝ) (0:ℝ) ≤ ((63297061:ℝ)/100000000) := by
  obtain ⟨hw0,hw1,hw2,hw3,hw4⟩ := w_boxes v hb
  have hd : ((116548036477:ℝ)/25000000000) ≤ |Primitive.w v.xi v.eta (0:ℝ)-Primitive.w v.xi v.eta (1:ℝ)| ∧ |Primitive.w v.xi v.eta (0:ℝ)-Primitive.w v.xi v.eta (1:ℝ)| ≤ ((466192145921:ℝ)/100000000000) := by
    rw [abs_of_nonpos (by linarith [hw1.1,hw1.2,hw2.1,hw2.2])]
    constructor <;> linarith [hw1.1,hw1.2,hw2.1,hw2.2]
  have ha := argument_box hw1 hw2 (by norm_num) (by norm_num) (by norm_num) hd (lo := ((47079911283:ℝ)/25000000000)) (hi := ((94159822573:ℝ)/50000000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Primitive.ell
  exact ⟨log_c16.1.trans (Real.log_le_log (by norm_num) ha.1),
    (Real.log_le_log (lt_of_lt_of_le (by norm_num) ha.1) ha.2).trans log_c17.2⟩

theorem input_range_14 (v : Values) (hb : Box v) : ((83294309:ℝ)/100000000) ≤ Primitive.ell v.xi v.eta ((307:ℝ)/255) (0:ℝ) ∧ Primitive.ell v.xi v.eta ((307:ℝ)/255) (0:ℝ) ≤ ((20823579:ℝ)/25000000) := by
  obtain ⟨hw0,hw1,hw2,hw3,hw4⟩ := w_boxes v hb
  have hd : ((565311133143:ℝ)/100000000000) ≤ |Primitive.w v.xi v.eta (0:ℝ)-Primitive.w v.xi v.eta ((307:ℝ)/255)| ∧ |Primitive.w v.xi v.eta (0:ℝ)-Primitive.w v.xi v.eta ((307:ℝ)/255)| ≤ ((565311133157:ℝ)/100000000000) := by
    rw [abs_of_nonpos (by linarith [hw1.1,hw1.2,hw3.1,hw3.2])]
    constructor <;> linarith [hw1.1,hw1.2,hw3.1,hw3.2]
  have ha := argument_box hw1 hw3 (by norm_num) (by norm_num) (by norm_num) hd (lo := ((115003910567:ℝ)/50000000000)) (hi := ((230007821151:ℝ)/100000000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Primitive.ell
  exact ⟨log_c18.1.trans (Real.log_le_log (by norm_num) ha.1),
    (Real.log_le_log (lt_of_lt_of_le (by norm_num) ha.1) ha.2).trans log_c19.2⟩

theorem input_range_15 (v : Values) (hb : Box v) : ((-6353013:ℝ)/20000000) ≤ Primitive.ell v.xi v.eta ((-59:ℝ)/232) (1:ℝ) ∧ Primitive.ell v.xi v.eta ((-59:ℝ)/232) (1:ℝ) ≤ ((-15882529:ℝ)/50000000) := by
  obtain ⟨hw0,hw1,hw2,hw3,hw4⟩ := w_boxes v hb
  have hd : ((562087100997:ℝ)/100000000000) ≤ |Primitive.w v.xi v.eta (1:ℝ)-Primitive.w v.xi v.eta ((-59:ℝ)/232)| ∧ |Primitive.w v.xi v.eta (1:ℝ)-Primitive.w v.xi v.eta ((-59:ℝ)/232)| ≤ ((56208710101:ℝ)/10000000000) := by
    rw [abs_of_nonneg (by linarith [hw2.1,hw2.2,hw0.1,hw0.2])]
    constructor <;> linarith [hw2.1,hw2.2,hw0.1,hw0.2]
  have ha := argument_box hw2 hw0 (by norm_num) (by norm_num) (by norm_num) hd (lo := ((72785704867:ℝ)/100000000000)) (hi := ((18196426219:ℝ)/25000000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Primitive.ell
  exact ⟨log_c20.1.trans (Real.log_le_log (by norm_num) ha.1),
    (Real.log_le_log (lt_of_lt_of_le (by norm_num) ha.1) ha.2).trans log_c21.2⟩

theorem input_range_16 (v : Values) (hb : Box v) : ((-5814783:ℝ)/12500000) ≤ Primitive.ell v.xi v.eta (0:ℝ) (1:ℝ) ∧ Primitive.ell v.xi v.eta (0:ℝ) (1:ℝ) ≤ ((-46518257:ℝ)/100000000) := by
  obtain ⟨hw0,hw1,hw2,hw3,hw4⟩ := w_boxes v hb
  have hd : ((116548036477:ℝ)/25000000000) ≤ |Primitive.w v.xi v.eta (1:ℝ)-Primitive.w v.xi v.eta (0:ℝ)| ∧ |Primitive.w v.xi v.eta (1:ℝ)-Primitive.w v.xi v.eta (0:ℝ)| ≤ ((466192145921:ℝ)/100000000000) := by
    rw [abs_of_nonneg (by linarith [hw2.1,hw2.2,hw1.1,hw1.2])]
    constructor <;> linarith [hw2.1,hw2.2,hw1.1,hw1.2]
  have ha := argument_box hw2 hw1 (by norm_num) (by norm_num) (by norm_num) hd (lo := ((31401020873:ℝ)/50000000000)) (hi := ((7850255219:ℝ)/12500000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Primitive.ell
  exact ⟨log_c22.1.trans (Real.log_le_log (by norm_num) ha.1),
    (Real.log_le_log (lt_of_lt_of_le (by norm_num) ha.1) ha.2).trans log_c23.2⟩

theorem input_range_17 (v : Values) (hb : Box v) : ((-197171653:ℝ)/100000000) ≤ Primitive.ell v.xi v.eta ((307:ℝ)/255) (1:ℝ) ∧ Primitive.ell v.xi v.eta ((307:ℝ)/255) (1:ℝ) ≤ ((-98585823:ℝ)/50000000) := by
  obtain ⟨hw0,hw1,hw2,hw3,hw4⟩ := w_boxes v hb
  have hd : ((24779746807:ℝ)/25000000000) ≤ |Primitive.w v.xi v.eta (1:ℝ)-Primitive.w v.xi v.eta ((307:ℝ)/255)| ∧ |Primitive.w v.xi v.eta (1:ℝ)-Primitive.w v.xi v.eta ((307:ℝ)/255)| ≤ ((99118987243:ℝ)/100000000000) := by
    rw [abs_of_nonpos (by linarith [hw2.1,hw2.2,hw3.1,hw3.2])]
    constructor <;> linarith [hw2.1,hw2.2,hw3.1,hw3.2]
  have ha := argument_box hw2 hw3 (by norm_num) (by norm_num) (by norm_num) hd (lo := ((13921768467:ℝ)/100000000000)) (hi := ((13921768471:ℝ)/100000000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Primitive.ell
  exact ⟨log_c24.1.trans (Real.log_le_log (by norm_num) ha.1),
    (Real.log_le_log (lt_of_lt_of_le (by norm_num) ha.1) ha.2).trans log_c25.2⟩

theorem input_range_18 (v : Values) (hb : Box v) : ((-27599919:ℝ)/100000000) ≤ Primitive.ell v.xi v.eta ((-59:ℝ)/232) ((307:ℝ)/255) ∧ Primitive.ell v.xi v.eta ((-59:ℝ)/232) ((307:ℝ)/255) ≤ ((-3449989:ℝ)/12500000) := by
  obtain ⟨hw0,hw1,hw2,hw3,hw4⟩ := w_boxes v hb
  have hd : ((82650761029:ℝ)/12500000000) ≤ |Primitive.w v.xi v.eta ((307:ℝ)/255)-Primitive.w v.xi v.eta ((-59:ℝ)/232)| ∧ |Primitive.w v.xi v.eta ((307:ℝ)/255)-Primitive.w v.xi v.eta ((-59:ℝ)/232)| ≤ ((330603044123:ℝ)/50000000000) := by
    rw [abs_of_nonneg (by linarith [hw3.1,hw3.2,hw0.1,hw0.2])]
    constructor <;> linarith [hw3.1,hw3.2,hw0.1,hw0.2]
  have ha := argument_box hw3 hw0 (by norm_num) (by norm_num) (by norm_num) hd (lo := ((18970339323:ℝ)/25000000000)) (hi := ((37940678651:ℝ)/50000000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Primitive.ell
  exact ⟨log_c26.1.trans (Real.log_le_log (by norm_num) ha.1),
    (Real.log_le_log (lt_of_lt_of_le (by norm_num) ha.1) ha.2).trans log_c27.2⟩

theorem input_range_19 (v : Values) (hb : Box v) : ((-19886867:ℝ)/50000000) ≤ Primitive.ell v.xi v.eta (0:ℝ) ((307:ℝ)/255) ∧ Primitive.ell v.xi v.eta (0:ℝ) ((307:ℝ)/255) ≤ ((-39773727:ℝ)/100000000) := by
  obtain ⟨hw0,hw1,hw2,hw3,hw4⟩ := w_boxes v hb
  have hd : ((565311133143:ℝ)/100000000000) ≤ |Primitive.w v.xi v.eta ((307:ℝ)/255)-Primitive.w v.xi v.eta (0:ℝ)| ∧ |Primitive.w v.xi v.eta ((307:ℝ)/255)-Primitive.w v.xi v.eta (0:ℝ)| ≤ ((565311133157:ℝ)/100000000000) := by
    rw [abs_of_nonneg (by linarith [hw3.1,hw3.2,hw1.1,hw1.2])]
    constructor <;> linarith [hw3.1,hw3.2,hw1.1,hw1.2]
  have ha := argument_box hw3 hw1 (by norm_num) (by norm_num) (by norm_num) hd (lo := ((33591924669:ℝ)/50000000000)) (hi := ((524873823:ℝ)/781250000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Primitive.ell
  exact ⟨log_c28.1.trans (Real.log_le_log (by norm_num) ha.1),
    (Real.log_le_log (lt_of_lt_of_le (by norm_num) ha.1) ha.2).trans log_c29.2⟩

theorem input_range_20 (v : Values) (hb : Box v) : ((-210424379:ℝ)/100000000) ≤ Primitive.ell v.xi v.eta (1:ℝ) ((307:ℝ)/255) ∧ Primitive.ell v.xi v.eta (1:ℝ) ((307:ℝ)/255) ≤ ((-52606093:ℝ)/25000000) := by
  obtain ⟨hw0,hw1,hw2,hw3,hw4⟩ := w_boxes v hb
  have hd : ((24779746807:ℝ)/25000000000) ≤ |Primitive.w v.xi v.eta ((307:ℝ)/255)-Primitive.w v.xi v.eta (1:ℝ)| ∧ |Primitive.w v.xi v.eta ((307:ℝ)/255)-Primitive.w v.xi v.eta (1:ℝ)| ≤ ((99118987243:ℝ)/100000000000) := by
    rw [abs_of_nonneg (by linarith [hw3.1,hw3.2,hw2.1,hw2.2])]
    constructor <;> linarith [hw3.1,hw3.2,hw2.1,hw2.2]
  have ha := argument_box hw3 hw2 (by norm_num) (by norm_num) (by norm_num) hd (lo := ((12193785471:ℝ)/100000000000)) (hi := ((6096892737:ℝ)/50000000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Primitive.ell
  exact ⟨log_c30.1.trans (Real.log_le_log (by norm_num) ha.1),
    (Real.log_le_log (lt_of_lt_of_le (by norm_num) ha.1) ha.2).trans log_c31.2⟩

theorem input_range_21 (v : Values) (hb : Box v) : ((199545906391:ℝ)/250000000000) ≤ v.s ∧ v.s ≤ ((159636725113:ℝ)/200000000000) := by
  exact (coordinate_boxes v hb).2.2

theorem input_range_22 (v : Values) (hb : Box v) : ((-2332599:ℝ)/6250000) ≤ Primitive.ell v.xi v.eta ((-59:ℝ)/232) v.s ∧ Primitive.ell v.xi v.eta ((-59:ℝ)/232) v.s ≤ ((-37321577:ℝ)/100000000) := by
  obtain ⟨hw0,hw1,hw2,hw3,hw4⟩ := w_boxes v hb
  have hd : ((232275924407:ℝ)/50000000000) ≤ |Primitive.w v.xi v.eta v.s-Primitive.w v.xi v.eta ((-59:ℝ)/232)| ∧ |Primitive.w v.xi v.eta v.s-Primitive.w v.xi v.eta ((-59:ℝ)/232)| ≤ ((464551848827:ℝ)/100000000000) := by
    rw [abs_of_nonneg (by linarith [hw4.1,hw4.2,hw0.1,hw0.2])]
    constructor <;> linarith [hw4.1,hw4.2,hw0.1,hw0.2]
  have ha := argument_box hw4 hw0 (by norm_num) (by norm_num) (by norm_num) hd (lo := ((13770332659:ℝ)/20000000000)) (hi := ((8606457913:ℝ)/12500000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Primitive.ell
  exact ⟨log_c32.1.trans (Real.log_le_log (by norm_num) ha.1),
    (Real.log_le_log (lt_of_lt_of_le (by norm_num) ha.1) ha.2).trans log_c33.2⟩

theorem input_range_23 (v : Values) (hb : Box v) : ((-27952513:ℝ)/50000000) ≤ Primitive.ell v.xi v.eta (0:ℝ) v.s ∧ Primitive.ell v.xi v.eta (0:ℝ) v.s ≤ ((-55905019:ℝ)/100000000) := by
  obtain ⟨hw0,hw1,hw2,hw3,hw4⟩ := w_boxes v hb
  have hd : ((14746275749:ℝ)/4000000000) ≤ |Primitive.w v.xi v.eta v.s-Primitive.w v.xi v.eta (0:ℝ)| ∧ |Primitive.w v.xi v.eta v.s-Primitive.w v.xi v.eta (0:ℝ)| ≤ ((184328446869:ℝ)/50000000000) := by
    rw [abs_of_nonneg (by linarith [hw4.1,hw4.2,hw1.1,hw1.2])]
    constructor <;> linarith [hw4.1,hw4.2,hw1.1,hw1.2]
  have ha := argument_box hw4 hw1 (by norm_num) (by norm_num) (by norm_num) hd (lo := ((57175184123:ℝ)/100000000000)) (hi := ((57175184129:ℝ)/100000000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Primitive.ell
  exact ⟨log_c34.1.trans (Real.log_le_log (by norm_num) ha.1),
    (Real.log_le_log (lt_of_lt_of_le (by norm_num) ha.1) ha.2).trans log_c35.2⟩

theorem input_range_24 (v : Values) (hb : Box v) : ((-36867497:ℝ)/20000000) ≤ Primitive.ell v.xi v.eta (1:ℝ) v.s ∧ Primitive.ell v.xi v.eta (1:ℝ) v.s ≤ ((-92168739:ℝ)/50000000) := by
  obtain ⟨hw0,hw1,hw2,hw3,hw4⟩ := w_boxes v hb
  have hd : ((6095953261:ℝ)/6250000000) ≤ |Primitive.w v.xi v.eta v.s-Primitive.w v.xi v.eta (1:ℝ)| ∧ |Primitive.w v.xi v.eta v.s-Primitive.w v.xi v.eta (1:ℝ)| ≤ ((9753525219:ℝ)/10000000000) := by
    rw [abs_of_nonpos (by linarith [hw4.1,hw4.2,hw2.1,hw2.2])]
    constructor <;> linarith [hw4.1,hw4.2,hw2.1,hw2.2]
  have ha := argument_box hw4 hw2 (by norm_num) (by norm_num) (by norm_num) hd (lo := ((15828234999:ℝ)/100000000000)) (hi := ((15828235003:ℝ)/100000000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Primitive.ell
  exact ⟨log_c36.1.trans (Real.log_le_log (by norm_num) ha.1),
    (Real.log_le_log (lt_of_lt_of_le (by norm_num) ha.1) ha.2).trans log_c37.2⟩

theorem input_range_25 (v : Values) (hb : Box v) : ((-113925773:ℝ)/100000000) ≤ Primitive.ell v.xi v.eta ((307:ℝ)/255) v.s ∧ Primitive.ell v.xi v.eta ((307:ℝ)/255) v.s ≤ ((-56962883:ℝ)/50000000) := by
  obtain ⟨hw0,hw1,hw2,hw3,hw4⟩ := w_boxes v hb
  have hd : ((196654239411:ℝ)/100000000000) ≤ |Primitive.w v.xi v.eta v.s-Primitive.w v.xi v.eta ((307:ℝ)/255)| ∧ |Primitive.w v.xi v.eta v.s-Primitive.w v.xi v.eta ((307:ℝ)/255)| ≤ ((98327119713:ℝ)/50000000000) := by
    rw [abs_of_nonpos (by linarith [hw4.1,hw4.2,hw3.1,hw3.2])]
    constructor <;> linarith [hw4.1,hw4.2,hw3.1,hw3.2]
  have ha := argument_box hw4 hw3 (by norm_num) (by norm_num) (by norm_num) hd (lo := ((4000706423:ℝ)/12500000000)) (hi := ((8001412847:ℝ)/25000000000)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Primitive.ell
  exact ⟨log_c38.1.trans (Real.log_le_log (by norm_num) ha.1),
    (Real.log_le_log (lt_of_lt_of_le (by norm_num) ha.1) ha.2).trans log_c39.2⟩

theorem input_sound (v : Values) (hb : Box v) : ∀ i, (boxes i).Holds (inputs v i) := by
  intro i
  fin_cases i
  · simp only [boxes,inputs,Matrix.cons_val_zero,Matrix.cons_val_succ,Ball.Holds]
    push_cast
    rw [abs_le]
    have h := input_range_0 v hb
    norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_neg]
    constructor <;> linarith only [h.1,h.2]
  · simp only [boxes,inputs,Matrix.cons_val_zero,Matrix.cons_val_succ,Ball.Holds]
    push_cast
    rw [abs_le]
    have h := input_range_1 v hb
    norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_neg]
    constructor <;> linarith only [h.1,h.2]
  · simp only [boxes,inputs,Matrix.cons_val_zero,Matrix.cons_val_succ,Ball.Holds]
    push_cast
    rw [abs_le]
    have h := input_range_2 v hb
    norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_neg]
    constructor <;> linarith only [h.1,h.2]
  · simp only [boxes,inputs,Matrix.cons_val_zero,Matrix.cons_val_succ,Ball.Holds]
    push_cast
    rw [abs_le]
    have h := input_range_3 v hb
    norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_neg]
    constructor <;> linarith only [h.1,h.2]
  · simp only [boxes,inputs,Matrix.cons_val_zero,Matrix.cons_val_succ,Ball.Holds]
    push_cast
    rw [abs_le]
    have h := input_range_4 v hb
    norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_neg]
    constructor <;> linarith only [h.1,h.2]
  · simp only [boxes,inputs,Matrix.cons_val_zero,Matrix.cons_val_succ,Ball.Holds]
    push_cast
    rw [abs_le]
    have h := input_range_5 v hb
    norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_neg]
    constructor <;> linarith only [h.1,h.2]
  · simp only [boxes,inputs,Matrix.cons_val_zero,Matrix.cons_val_succ,Ball.Holds]
    push_cast
    rw [abs_le]
    have h := input_range_6 v hb
    norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_neg]
    constructor <;> linarith only [h.1,h.2]
  · simp only [boxes,inputs,Matrix.cons_val_zero,Matrix.cons_val_succ,Ball.Holds]
    push_cast
    rw [abs_le]
    have h := input_range_7 v hb
    norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_neg]
    constructor <;> linarith only [h.1,h.2]
  · simp only [boxes,inputs,Matrix.cons_val_zero,Matrix.cons_val_succ,Ball.Holds]
    push_cast
    rw [abs_le]
    have h := input_range_8 v hb
    norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_neg]
    constructor <;> linarith only [h.1,h.2]
  · simp only [boxes,inputs,Matrix.cons_val_zero,Matrix.cons_val_succ,Ball.Holds]
    push_cast
    rw [abs_le]
    have h := input_range_9 v hb
    norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_neg]
    constructor <;> linarith only [h.1,h.2]
  · simp only [boxes,inputs,Matrix.cons_val_zero,Matrix.cons_val_succ,Ball.Holds]
    push_cast
    rw [abs_le]
    have h := input_range_10 v hb
    norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_neg]
    constructor <;> linarith only [h.1,h.2]
  · simp only [boxes,inputs,Matrix.cons_val_zero,Matrix.cons_val_succ,Ball.Holds]
    push_cast
    rw [abs_le]
    have h := input_range_11 v hb
    norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_neg]
    constructor <;> linarith only [h.1,h.2]
  · simp only [boxes,inputs,Matrix.cons_val_zero,Matrix.cons_val_succ,Ball.Holds]
    push_cast
    rw [abs_le]
    have h := input_range_12 v hb
    norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_neg]
    constructor <;> linarith only [h.1,h.2]
  · simp only [boxes,inputs,Matrix.cons_val_zero,Matrix.cons_val_succ,Ball.Holds]
    push_cast
    rw [abs_le]
    have h := input_range_13 v hb
    norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_neg]
    constructor <;> linarith only [h.1,h.2]
  · simp only [boxes,inputs,Matrix.cons_val_zero,Matrix.cons_val_succ,Ball.Holds]
    push_cast
    rw [abs_le]
    have h := input_range_14 v hb
    norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_neg]
    constructor <;> linarith only [h.1,h.2]
  · simp only [boxes,inputs,Matrix.cons_val_zero,Matrix.cons_val_succ,Ball.Holds]
    push_cast
    rw [abs_le]
    have h := input_range_15 v hb
    norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_neg]
    constructor <;> linarith only [h.1,h.2]
  · simp only [boxes,inputs,Matrix.cons_val_zero,Matrix.cons_val_succ,Ball.Holds]
    push_cast
    rw [abs_le]
    have h := input_range_16 v hb
    norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_neg]
    constructor <;> linarith only [h.1,h.2]
  · simp only [boxes,inputs,Matrix.cons_val_zero,Matrix.cons_val_succ,Ball.Holds]
    push_cast
    rw [abs_le]
    have h := input_range_17 v hb
    norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_neg]
    constructor <;> linarith only [h.1,h.2]
  · simp only [boxes,inputs,Matrix.cons_val_zero,Matrix.cons_val_succ,Ball.Holds]
    push_cast
    rw [abs_le]
    have h := input_range_18 v hb
    norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_neg]
    constructor <;> linarith only [h.1,h.2]
  · simp only [boxes,inputs,Matrix.cons_val_zero,Matrix.cons_val_succ,Ball.Holds]
    push_cast
    rw [abs_le]
    have h := input_range_19 v hb
    norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_neg]
    constructor <;> linarith only [h.1,h.2]
  · simp only [boxes,inputs,Matrix.cons_val_zero,Matrix.cons_val_succ,Ball.Holds]
    push_cast
    rw [abs_le]
    have h := input_range_20 v hb
    norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_neg]
    constructor <;> linarith only [h.1,h.2]
  · simp only [boxes,inputs,Matrix.cons_val_zero,Matrix.cons_val_succ,Ball.Holds]
    push_cast
    rw [abs_le]
    have h := input_range_21 v hb
    norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_neg]
    constructor <;> linarith only [h.1,h.2]
  · simp only [boxes,inputs,Matrix.cons_val_zero,Matrix.cons_val_succ,Ball.Holds]
    push_cast
    rw [abs_le]
    have h := input_range_22 v hb
    norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_neg]
    constructor <;> linarith only [h.1,h.2]
  · simp only [boxes,inputs,Matrix.cons_val_zero,Matrix.cons_val_succ,Ball.Holds]
    push_cast
    rw [abs_le]
    have h := input_range_23 v hb
    norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_neg]
    constructor <;> linarith only [h.1,h.2]
  · simp only [boxes,inputs,Matrix.cons_val_zero,Matrix.cons_val_succ,Ball.Holds]
    push_cast
    rw [abs_le]
    have h := input_range_24 v hb
    norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_neg]
    constructor <;> linarith only [h.1,h.2]
  · simp only [boxes,inputs,Matrix.cons_val_zero,Matrix.cons_val_succ,Ball.Holds]
    push_cast
    rw [abs_le]
    have h := input_range_25 v hb
    norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_neg]
    constructor <;> linarith only [h.1,h.2]

end CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value
