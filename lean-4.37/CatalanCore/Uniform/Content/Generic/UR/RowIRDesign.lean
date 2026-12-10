module

public import CatalanCore.Uniform.Content.Generic.HOL.GammaDesign
public import CatalanCore.Uniform.Content.Generic.UR.RowIR
public import CatalanCore.Uniform.Content.Generic.UR.RowIRLead

@[expose] public section

/-! The exact term certificate read from a compiled C8 point form. -/

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL

noncomputable section

/-- Read the exact rung and the corresponding coefficient for one entry
of the formal IR1 coefficient vector. -/
def rowIrPointTerm? {K : Type*} [Field K] (P : PointForm) (n p : ℕ)
    (k : Option ℕ) : Option (WithTop ℤ × K) :=
  let term : Option (GammaDesign × GammaData) := do
    let D ← GammaDesign.ofPointForm? P
    let S ← D.summand
    if S.termRoute then
      let G ← D.gammaDataAt? n S
      return (D, G)
    else none
  match term with
  | none => none
  | some (D, G) => some (rowIrRead G n p (D.paramAt n), rowIrCoeff G n (D.paramAt n) k)

/-- The exact per-prime IR term row applied to the compiled factorial
summand. The scalar bulk range uses the actual finite configuration. -/
theorem ir_compiled_term_bound {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}
    (D : GammaDesign) (n p : ℕ) (hp : p.Prime) (hpv : PAdicVal v p)
    {S : GammaSummand} (hS : D.summand = some S) (ht : S.termRoute)
    {G : GammaData} (hG : D.gammaDataAt? n S = some G)
    (hbulk : ConfRange (Conf.ofFamily (G.split n (D.paramAt n)).family n) p)
    (k : Option ℕ) :
    ∃ (rung : WithTop ℤ) (value : K),
      rowIrPointTerm? D.compile n p k = some (rung, value) ∧ rung ≤ v value := by
  refine ⟨rowIrRead G n p (D.paramAt n), rowIrCoeff G n (D.paramAt n) k, ?_, ?_⟩
  · simp [rowIrPointTerm?, GammaDesign.ofPointForm?_compile, hS, ht, hG]
  · exact rowIrRead_sound G n p (D.paramAt n) hp hpv hbulk k

end

end CatalanCore.Uniform.Content.Generic.UR
