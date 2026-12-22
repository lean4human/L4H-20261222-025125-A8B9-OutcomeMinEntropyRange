import Target

open scoped BigOperators

-- Range and equality cases of the min-entropy. With M the largest probability, the mass
-- condition gives 1/n <= M <= 1, hence 0 <= -log2 M <= log2 n. Entropy zero forces M = 1;
-- the upper value forces M = 1/n, and a single outcome below 1/n would make the total mass
-- smaller than one.

theorem wishpool_solution : wishpool_target_prop := by
  intro Ω _ _ p hp hs
  set M := outcomeGuess p with hM
  set n : ℝ := (Fintype.card Ω : ℝ) with hn
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : ∀ a, p a ≤ M := fun a => Finset.le_sup' p (Finset.mem_univ a)
  obtain ⟨a0, -, ha0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty p
  have hMa : M = p a0 := ha0
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have hM1 : M ≤ 1 := by
    rw [hMa, ← hs]
    exact Finset.single_le_sum (fun a _ => hp a) (Finset.mem_univ a0)
  have hsum : (1:ℝ) ≤ n * M := by
    rw [← hs]
    calc (∑ a, p a) ≤ ∑ _a : Ω, M := Finset.sum_le_sum (fun a _ => hle a)
      _ = n * M := by simp [hn]
  have hMpos : 0 < M := by
    by_contra h; have h' : M ≤ 0 := le_of_not_gt h; nlinarith
  have hMn : 1 / n ≤ M := by rw [div_le_iff₀ hn0]; linarith
  have hent : outcomeMinEntropy p = -Real.log M / Real.log 2 := rfl
  have hlogn : Real.log n / Real.log 2 = -Real.log (1/n) / Real.log 2 := by
    rw [one_div, Real.log_inv]; ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hent]
    apply div_nonneg _ hl2.le
    have := Real.log_nonpos hMpos.le hM1
    linarith
  · rw [hent, hlogn, div_le_div_iff_of_pos_right hl2]
    have := Real.log_le_log (by positivity) hMn
    linarith
  · rw [hent]
    constructor
    · intro h
      have hlog : Real.log M = 0 := by
        rw [div_eq_zero_iff] at h
        rcases h with h | h
        · linarith
        · linarith
      have : M = 1 := by
        rcases Real.log_eq_zero.mp hlog with h | h | h
        · linarith
        · exact h
        · linarith
      exact ⟨a0, by rw [← hMa, this]⟩
    · rintro ⟨a, ha⟩
      have : M = 1 := le_antisymm hM1 (ha ▸ hle a)
      rw [this]; simp
  · rw [hent, hlogn]
    constructor
    · intro h
      have h' : Real.log M = Real.log (1/n) := by
        have h1 := (div_left_inj' hl2.ne').mp h
        linarith
      have hMeq : M = 1/n :=
        Real.log_injOn_pos (Set.mem_Ioi.mpr hMpos) (Set.mem_Ioi.mpr (by positivity)) h'
      intro a
      by_contra hne
      have hlt : p a < 1/n := lt_of_le_of_ne (hMeq ▸ hle a) hne
      have : (∑ b, p b) < ∑ _b : Ω, (1/n) :=
        Finset.sum_lt_sum (fun b _ => hMeq ▸ hle b) ⟨a, Finset.mem_univ a, hlt⟩
      simp [hn] at this
      rw [hs] at this
      field_simp at this
      linarith
    · intro h
      have : M = 1/n := by
        rw [hMa, h a0]
      rw [this]
