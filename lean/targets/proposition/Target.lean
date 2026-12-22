import Mathlib

open scoped BigOperators

noncomputable def outcomeGuess {Ω : Type} [Fintype Ω] [Nonempty Ω] (p : Ω → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty p

noncomputable def outcomeMinEntropy {Ω : Type} [Fintype Ω] [Nonempty Ω] (p : Ω → ℝ) : ℝ :=
  -Real.log (outcomeGuess p) / Real.log 2

def wishpool_target_prop : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (p : Ω → ℝ),
    (∀ a, 0 ≤ p a) → (∑ a, p a) = 1 →
    (0 ≤ outcomeMinEntropy p ∧ outcomeMinEntropy p ≤ Real.log (Fintype.card Ω) / Real.log 2) ∧
    (outcomeMinEntropy p = 0 ↔ ∃ a, p a = 1) ∧
    (outcomeMinEntropy p = Real.log (Fintype.card Ω) / Real.log 2 ↔
      ∀ a, p a = 1 / (Fintype.card Ω : ℝ))
