module

public import Erdos61BNSS

/-!
# Proof of the statement in `Challenge.lean`

Theorem 5.2 of Bucić–Nguyen–Scott–Seymour, specialised to `ℓ(x) = log(1/x)`
(`exists_sparse_of_freeOn_loglog`), gives `C, ε₀ > 0` such that for `0 < ε < ε₀` every graph on
`n` vertices with no induced `H` has a set of size at least
`exp(-C log²(1/ε) / log log(1/ε)) · n` that is `ε`-sparse in `G` or in its complement. With
`ε = exp(-D √(log n · log log n))`, `D = 1/(4(C + 1))`, the Turán-type bound
`exists_indep_min_of_sparse` gives an independent set of that size in `G` or `Gᶜ` of size at least
`min(√n/4, 1/(8ε)) ≥ exp((D/2) √(log n · log log n))` (`final_bound`).
-/

public section

open SimpleGraph Finset Real Filter
open scoped Classical

namespace Erdos61BNSS

/-- (5.3, analytic part) -/
theorem final_bound (C ε₀ : ℝ) (hC : 0 < C) (hε₀ : 0 < ε₀) : ∃ c > (0 : ℝ),
    ∀ᶠ n : ℕ in atTop, ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ ∧
      exp (c * sqrt (Real.log n * Real.log (Real.log n))) ≤
        min (exp (-(C * Real.log (1 / ε) ^ 2 / Real.log (Real.log (1 / ε)))) * n / 4)
          (1 / (8 * ε)) := by
  set D : ℝ := 1 / (4 * (C + 1)) with hD
  have hD0 : 0 < D := by positivity
  have hD4 : D ≤ 1 / 4 := by
    rw [hD, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hCD : C * D ^ 2 ≤ 1 / 16 := by
    rw [hD, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hlog2 := Real.log_two_lt_d9
  have h42 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h82 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  set M : ℝ := max (max 8 (-4 * Real.log D)) (max (14 / D) ((|Real.log ε₀| + 1) / D)) with hM
  refine ⟨D / 2, by positivity, ?_⟩
  have hev := (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop M
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  simp only [Function.comp] at hn
  set l := Real.log n with hl
  set lam := Real.log l with hlam
  have hM8 : 8 ≤ lam := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hMD : -4 * Real.log D ≤ lam := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hM14 : 14 / D ≤ lam := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hMe : (|Real.log ε₀| + 1) / D ≤ lam := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hl0 : 0 < l := by
    rcases (Real.log_nonneg hnR).lt_or_eq with h | h
    · exact h
    · have h0 : l = 0 := by rw [hl]; exact h.symm
      rw [hlam, h0, Real.log_zero] at hM8; linarith
  have hlaml : lam ≤ l - 1 := Real.log_le_sub_one_of_pos hl0
  set s := sqrt (l * lam) with hs
  have hs2 : s ^ 2 = l * lam := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsl : s ≤ l := by nlinarith
  have hslam : lam ≤ s := by nlinarith
  set u := D * s with hu
  have hDs14 : 14 ≤ u := by
    rw [div_le_iff₀ hD0] at hM14; nlinarith
  have hDse : |Real.log ε₀| + 1 ≤ u := by
    rw [div_le_iff₀ hD0] at hMe; nlinarith
  refine ⟨exp (-u), exp_pos _, ?_, ?_⟩
  · have : -u < Real.log ε₀ := by
      have := neg_abs_le (Real.log ε₀); linarith
    calc exp (-u) < exp (Real.log ε₀) := exp_lt_exp.mpr this
      _ = ε₀ := exp_log hε₀
  have hlogu : Real.log (1 / exp (-u)) = u := by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  rw [hlogu]
  -- `log u ≥ lam / 4`
  have hu0 : 0 < u := by linarith
  have hspos : 0 < s := by nlinarith
  have hlogs : Real.log s = (l.log + Real.log lam) / 2 := by
    rw [hs, Real.log_sqrt (by positivity), Real.log_mul hl0.ne' (by linarith)]
  have hloglam : 0 ≤ Real.log lam := Real.log_nonneg (by linarith)
  have hlogu4 : lam / 4 ≤ Real.log u := by
    rw [hu, Real.log_mul hD0.ne' hspos.ne', hlogs, ← hlam]; linarith
  have hlogu0 : 0 < Real.log u := by linarith
  have hX : C * u ^ 2 / Real.log u ≤ l / 4 := by
    rw [div_le_iff₀ hlogu0, hu, mul_pow, hs2]
    have : C * (D ^ 2 * (l * lam)) = (C * D ^ 2) * (l * lam) := by ring
    rw [this]
    have hll : 0 ≤ l * lam := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hlogu4 hl0.le]
  have hcs : D / 2 * s ≤ l / 8 := by nlinarith
  have hn0 : (0 : ℝ) < n := by linarith
  apply le_min
  · rw [le_div_iff₀ (by norm_num)]
    calc exp (D / 2 * s) * 4 = exp (D / 2 * s + Real.log 4) := by
          rw [Real.exp_add, exp_log (by norm_num)]
      _ ≤ exp (-(C * u ^ 2 / Real.log u) + l) := by
          rw [exp_le_exp]; linarith
      _ = exp (-(C * u ^ 2 / Real.log u)) * n := by
          rw [Real.exp_add, hl, exp_log hn0]
  · rw [le_div_iff₀ (by positivity)]
    calc exp (D / 2 * s) * (8 * exp (-u)) = exp (D / 2 * s + Real.log 8 + -u) := by
          rw [Real.exp_add, Real.exp_add, exp_log (by norm_num)]; ring
      _ ≤ exp 0 := by
          have : D / 2 * s = u / 2 := by rw [hu]; ring
          rw [exp_le_exp, this]; linarith
      _ = 1 := Real.exp_zero

theorem bnss23 :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α),
      ∃ c > (0 : ℝ), IsErdosHajnalLowerBound H
        (fun n : ℕ => exp (c * sqrt (Real.log n * Real.log (Real.log n)))) := by
  intro α _ _ H
  obtain ⟨C, ε₀, hC, hε₀, h52⟩ := exists_sparse_of_freeOn_loglog H
  obtain ⟨c, hc, hev⟩ := final_bound C ε₀ hC hε₀
  refine ⟨c, hc, ?_⟩
  filter_upwards [hev] with n ⟨ε, hε0, hε, hb⟩ G hG
  have hF : FreeOn H G univ := fun ⟨g, _, hg⟩ => hG ⟨g, hg⟩
  obtain ⟨T, hTc, hT⟩ := h52 G ε hε0 hε hF
  rw [Fintype.card_fin] at hTc
  have key : min (exp (-(C * Real.log (1 / ε) ^ 2 / Real.log (Real.log (1 / ε)))) * n / 4)
      (1 / (8 * ε)) ≤ min ((T.card : ℝ) / 4) (1 / (8 * ε)) :=
    min_le_min (by linarith) le_rfl
  rcases hT with hT | hT
  · left
    obtain ⟨I, -, hI, hIc⟩ := exists_indep_min_of_sparse hε0 hT
    exact hb.trans (key.trans (hIc.trans (by exact_mod_cast hI.card_le_indepNum)))
  · right
    obtain ⟨I, -, hI, hIc⟩ := exists_indep_min_of_sparse hε0 hT
    rw [← indepNum_compl]
    exact hb.trans (key.trans (hIc.trans (by exact_mod_cast hI.card_le_indepNum)))

end Erdos61BNSS
