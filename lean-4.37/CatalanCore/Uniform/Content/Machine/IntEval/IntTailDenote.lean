module

public import CatalanCore.Uniform.Content.Machine.TailEmit

/-! # Tail series denotation, D1: tilings, point evaluation, extensionality

Plain (rational) series.  `Cov lo hi xs`: the pieces of `xs` tile `(lo, hi)` consecutively.
`sat xs t` is the value of the piece whose open span contains `t` (none at seams).
`Cov.ext`: two tilings of one window with the same point evaluation are equal lists.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.TailCompiler

variable {α β : Type}

def Cov : ℚ → ℚ → Series α → Prop
  | lo, hi, [] => lo = hi
  | lo, hi, p :: ps => p.span.lower = lo ∧ lo < p.span.upper ∧ Cov p.span.upper hi ps

def sat (xs : Series α) (t : ℚ) : Option α :=
  (xs.find? fun p => decide (p.span.lower < t ∧ t < p.span.upper)).map (·.value)

theorem sat_nil (t : ℚ) : sat ([] : Series α) t = none := rfl

theorem sat_cons (p : Piece α) (ps : Series α) (t : ℚ) :
    sat (p :: ps) t = if p.span.lower < t ∧ t < p.span.upper then some p.value else sat ps t := by
  unfold sat
  by_cases h : p.span.lower < t ∧ t < p.span.upper
  · simp [List.find?_cons, h]
  · simp [List.find?_cons, h]

theorem Cov.le {lo hi : ℚ} : ∀ {xs : Series α}, Cov lo hi xs → lo ≤ hi
  | [], h => le_of_eq h
  | p :: ps, h => by
    obtain ⟨h1, h2, h3⟩ := h
    exact le_trans h2.le (Cov.le h3)

theorem Cov.lt {lo hi : ℚ} {p : Piece α} {ps : Series α} (h : Cov lo hi (p :: ps)) : lo < hi := by
  obtain ⟨h1, h2, h3⟩ := h
  exact lt_of_lt_of_le h2 (Cov.le h3)

theorem Cov.nil_iff {lo hi : ℚ} {xs : Series α} (h : Cov lo hi xs) (hlt : lo < hi) : xs ≠ [] := by
  rintro rfl
  exact absurd h (by simp [Cov]; exact hlt.ne)

theorem Cov.sat_le {lo hi : ℚ} : ∀ {xs : Series α}, Cov lo hi xs → ∀ t, t ≤ lo → sat xs t = none
  | [], _, t, _ => rfl
  | p :: ps, h, t, ht => by
    obtain ⟨h1, h2, h3⟩ := h
    rw [sat_cons, if_neg (by intro hh; rw [h1] at hh; linarith [hh.1])]
    exact Cov.sat_le h3 t (by linarith)

theorem Cov.sat_ge {lo hi : ℚ} : ∀ {xs : Series α}, Cov lo hi xs → ∀ t, hi ≤ t → sat xs t = none
  | [], _, t, _ => rfl
  | p :: ps, h, t, ht => by
    obtain ⟨h1, h2, h3⟩ := h
    have := h3.le
    rw [sat_cons, if_neg (by intro hh; linarith [hh.2]), Cov.sat_ge h3 t ht]

theorem Cov.ext {lo hi : ℚ} : ∀ {xs ys : Series α}, Cov lo hi xs → Cov lo hi ys →
    (∀ t, lo < t → t < hi → sat xs t = sat ys t) → xs = ys
  | [], [], _, _, _ => rfl
  | [], q :: qs, hx, hy, _ => by
    have := hy.lt; simp [Cov] at hx; linarith
  | p :: ps, [], hx, hy, _ => by
    have := hx.lt; simp [Cov] at hy; linarith
  | p :: ps, q :: qs, hx, hy, h => by
    obtain ⟨hp1, hp2, hp3⟩ := hx
    obtain ⟨hq1, hq2, hq4⟩ := hy
    have hple := hp3.le
    have hqle := hq4.le
    rcases lt_trichotomy p.span.upper q.span.upper with hlt | heq | hgt
    · exfalso
      have := h p.span.upper (by linarith) (by linarith)
      rw [sat_cons, if_neg (by intro hh; linarith [hh.2]), Cov.sat_le hp3 _ le_rfl,
        sat_cons, if_pos ⟨by linarith, hlt⟩] at this
      simp at this
    · have hspan : p.span = q.span := by
        rcases p with ⟨⟨a, b⟩, v⟩
        rcases q with ⟨⟨c, d⟩, v'⟩
        simp only at hp1 hq1 heq
        simp [hp1, hq1, heq]
      have hmid := h ((lo + p.span.upper) / 2) (by linarith) (by linarith)
      rw [sat_cons, sat_cons, if_pos ⟨by linarith, by linarith⟩,
        if_pos ⟨by rw [← hspan]; linarith, by rw [← hspan]; linarith⟩] at hmid
      have hv : p.value = q.value := Option.some.inj hmid
      have hq4' : Cov p.span.upper hi qs := by rw [heq]; exact hq4
      have htl := Cov.ext hp3 hq4' (fun t ht1 ht2 => by
        have := h t (by linarith) ht2
        rw [sat_cons, sat_cons, if_neg (by intro hh; linarith [hh.2]),
          if_neg (by intro hh; rw [← heq] at hh; linarith [hh.2])] at this
        exact this)
      rcases p with ⟨sp, v⟩
      rcases q with ⟨sq, v'⟩
      simp only at hspan hv htl
      rw [hspan, hv, htl]
    · exfalso
      have := h q.span.upper (by linarith) (by linarith)
      rw [sat_cons, if_pos ⟨by linarith, hgt⟩, sat_cons, if_neg (by intro hh; linarith [hh.2]),
        Cov.sat_le hq4 _ le_rfl] at this
      simp at this

end CatalanCore.Uniform.Content.Generic.UR.TailCompiler
