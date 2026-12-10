module

public import CatalanCore.Uniform.Content.Generic.HOL.GammaDesign

@[expose] public section

/-! Evaluation bridges for the compiled C8 reader. The proofs still use
the shared definitions of the Gamma dictionary and node family. -/
namespace CatalanCore.Uniform.Content.Generic.UR

open HOL Finset

def irIntSize : ℤ → ℕ
  | .ofNat n | .negSucc n => 1 + n

private theorem ir_int_size_eq (x : ℤ) : irIntSize x = sizeOf x := by
  cases x <;> rfl

def irRatSize (x : ℚ) : ℕ := 1 + irIntSize x.num + x.den

private theorem ir_rat_size_eq (x : ℚ) : irRatSize x = sizeOf x := by
  rw [irRatSize, ir_int_size_eq]
  cases x
  rfl

def irByteListSize (bytes : List UInt8) : ℕ :=
  bytes.foldr (fun byte size => 4 + byte.toNat + size) 1

private theorem ir_byte_list_size_eq (bytes : List UInt8) : irByteListSize bytes = sizeOf bytes := by
  induction bytes with
  | nil => rfl
  | cons byte tail ih =>
    change 4 + byte.toNat + irByteListSize tail = sizeOf (byte :: tail)
    rw [ih]
    cases byte
    rename_i bits
    cases bits
    rename_i bits
    cases bits
    simp [UInt8.toNat, BitVec.toNat]
    omega

def irStringSize (s : String) : ℕ :=
  3 + irByteListSize s.toByteArray.data.toList

private theorem ir_string_size_eq (s : String) : irStringSize s = sizeOf s := by
  cases s
  rename_i bytes h
  cases bytes
  rename_i data
  cases data
  simp [irStringSize, ir_byte_list_size_eq]
  omega

mutual
  def irParamSize : Param → ℕ
    | .int x => 1 + irIntSize x
    | .rat x => 1 + irRatSize x
    | .str x => 1 + irStringSize x
    | .bool _ => 2
    | .none => 1
    | .list xs => 1 + irParamListSize xs
    | .dict xs => 1 + irParamDictSize xs
  termination_by p => sizeOf p

  def irParamListSize : List Param → ℕ
    | [] => 1
    | x :: xs => 1 + irParamSize x + irParamListSize xs
  termination_by xs => sizeOf xs

  def irParamDictSize : List (String × Param) → ℕ
    | [] => 1
    | (key, value) :: xs => 1 + (1 + irStringSize key + irParamSize value) + irParamDictSize xs
  termination_by xs => sizeOf xs
end

mutual
  private theorem ir_param_size_eq (p : Param) : irParamSize p = sizeOf p := by
    cases p with
    | int x => simp [irParamSize, ir_int_size_eq]
    | rat x => simp [irParamSize, ir_rat_size_eq]
    | str x => simp [irParamSize, ir_string_size_eq]
    | bool x => cases x <;> simp [irParamSize]
    | none => simp [irParamSize]
    | list xs => simp [irParamSize, ir_param_list_size_eq xs]
    | dict xs => simp [irParamSize, ir_param_dict_size_eq xs]
  termination_by sizeOf p

  private theorem ir_param_list_size_eq (xs : List Param) : irParamListSize xs = sizeOf xs := by
    cases xs with
    | nil => simp [irParamListSize]
    | cons x xs => simp [irParamListSize, ir_param_size_eq x, ir_param_list_size_eq xs]
  termination_by sizeOf xs

  private theorem ir_param_dict_size_eq (xs : List (String × Param)) :
      irParamDictSize xs = sizeOf xs := by
    cases xs with
    | nil => simp [irParamDictSize]
    | cons v xs =>
      obtain ⟨key, value⟩ := v
      simp [irParamDictSize, ir_string_size_eq, ir_param_size_eq value, ir_param_dict_size_eq xs]
  termination_by sizeOf xs
end

theorem ir_gamma_eval_source_size (params : String → ℚ × ℚ) (p : Param) :
    gammaEvalExpr params (irParamSize p) p = gammaEvalExpr params (sizeOf p) p := by
  rw [ir_param_size_eq]

def irGammaStartLine (D : GammaDesign) (S : GammaSummand) : Option (ℚ × ℚ) := do
  let start ← S.start
  gammaEvalExpr D.paramLine (irParamSize start.toParam) start.toParam

def irGammaDataAt (D : GammaDesign) (n : ℕ) (S : GammaSummand) : Option GammaData := do
  let x ← irGammaStartLine D S
  return
    { gammas := (S.num.map fun a => ⟨a, 1, .num⟩) ++ (S.den.map fun a => ⟨a, 1, .den⟩)
      order := S.order
      start := { const := x.1 * n + x.2 }
      nForm := D.nForm
      nInv := D.nInv
      admissible := D.admissible }

def irGammaFiniteStart (D : GammaDesign) (n : ℕ) (S : GammaSummand) : Option ℚ := do
  let s ← S.start
  let x ← gammaEvalExpr (fun key => (0, D.paramAt n key)) (irParamSize s.toParam) s.toParam
  return x.2

theorem ir_gamma_finite_start_eq_source (D : GammaDesign) (n : ℕ) (S : GammaSummand) :
    irGammaFiniteStart D n S = (do
      let start ← S.start
      let x ← gammaEvalExpr (fun key => (0, D.paramAt n key)) (sizeOf start.toParam) start.toParam
      return x.2) := by
  unfold irGammaFiniteStart
  cases hs : S.start with
  | none => rfl
  | some s => simp only [ir_gamma_eval_source_size]

def irGammaFiniteDataAt (D : GammaDesign) (n : ℕ) (S : GammaSummand) : Option GammaData := do
  let start ← irGammaFiniteStart D n S
  return {
    gammas := (S.num.map fun a => ⟨a, 1, .num⟩) ++ (S.den.map fun a => ⟨a, 1, .den⟩)
    order := S.order
    start := { const := start }
    nForm := D.nForm
    nInv := D.nInv
    admissible := D.admissible
  }

@[csimp] theorem ir_gamma_data_at_csimp : GammaDesign.gammaDataAt? = irGammaFiniteDataAt := by
  funext D n S
  unfold GammaDesign.gammaDataAt? GammaDesign.gammaStartAt? irGammaFiniteDataAt
  rw [ir_gamma_finite_start_eq_source]

theorem ir_gamma_data_at_of_start_line (D : GammaDesign) (n : ℕ) (S : GammaSummand) (x : ℚ × ℚ)
    (hx : irGammaStartLine D S = some x) :
    irGammaDataAt D n S = some
      { gammas := (S.num.map fun a => ⟨a, 1, .num⟩) ++ (S.den.map fun a => ⟨a, 1, .den⟩)
        order := S.order
        start := { const := x.1 * n + x.2 }
        nForm := D.nForm
        nInv := D.nInv
        admissible := D.admissible } := by
  simp [irGammaDataAt, hx]

def irFamilyPoints (n : ℕ) (segments : List Segment) : Finset ℤ :=
  segments.foldr (fun s points =>
    Finset.Ioc ⌊(n : ℚ) * s.lo⌋ ⌊(n : ℚ) * s.hi⌋ ∪ points) ∅

theorem ir_mem_family_points (n : ℕ) (segments : List Segment) (j : ℤ) :
    j ∈ irFamilyPoints n segments ↔
      ∃ s ∈ segments, j ∈ Finset.Ioc ⌊(n : ℚ) * s.lo⌋ ⌊(n : ℚ) * s.hi⌋ := by
  induction segments with
  | nil => simp [irFamilyPoints]
  | cons s tail ih =>
    change j ∈ Finset.Ioc ⌊(n : ℚ) * s.lo⌋ ⌊(n : ℚ) * s.hi⌋ ∪ irFamilyPoints n tail ↔ _
    rw [Finset.mem_union, ih]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

def irConfAt (F : NodeFamily) (n : ℕ) : Conf :=
  (⟨irFamilyPoints n F.segments, fun j => F.profile ((j : ℚ) / n),
    fun j => (F.k0 n - 1 + j).toNat⟩ : Conf).neg

@[csimp] theorem ir_conf_at_csimp : Conf.ofFamily = irConfAt := by
  classical
  funext F n
  have hp : (Conf.ofFamilyPos F n).pts = irFamilyPoints n F.segments := by
    ext j
    simp [Conf.ofFamilyPos, ir_mem_family_points]
  unfold Conf.ofFamily irConfAt
  congr 1
  cases F
  simp only [Conf.ofFamilyPos] at hp ⊢
  rw [hp]

end CatalanCore.Uniform.Content.Generic.UR
