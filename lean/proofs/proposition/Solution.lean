-- trureturing-ref: 0f32282effa807a75103fd2a4049cebab2bf2f71
import Target
import D5.S3.ArithSums.HannaA301310Divisibility

open Polynomial Finset
open scoped BigOperators fwdDiff
open D5.S3.ArithSums.HannaA301310Divisibility (eval_diff_iter_apply coeff_cast)

/-- Newton expansion with the degree bound, using the public upstream
    forward-difference bridge. -/
private theorem hannaNewton (P : ℚ[X]) {d : ℕ} (hd : P.natDegree ≤ d) (k : ℕ) :
    P.eval (k : ℚ) =
      ∑ j ∈ range (d + 1), (k.choose j : ℚ) *
        ((fun P : ℚ[X] => fwdDiff (1 : ℚ[X]) (fun Q : ℚ[X] => P.comp Q) X)^[j] P).eval 0 := by
  have hn := shift_eq_sum_fwdDiff_iter (1 : ℚ) P.eval k 0
  simp only [nsmul_eq_mul, mul_one, zero_add, ← eval_diff_iter_apply] at hn
  rw [hn]
  by_cases hk : k ≤ d
  · apply sum_subset (range_mono (Nat.add_le_add_right hk 1))
    intro j hjd hjk
    have hkj : k < j := by simp only [mem_range] at hjd hjk; omega
    rw [Nat.choose_eq_zero_of_lt hkj, Nat.cast_zero, zero_mul]
  · symm
    apply sum_subset (range_mono (by omega : d + 1 ≤ k + 1))
    intro j hjk hjd
    have hdj : P.natDegree < j := by simp only [mem_range] at hjk hjd; omega
    have hz := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdj) 0
    rw [eval_diff_iter_apply]
    rw [show (fwdDiff (1 : ℚ))^[j] P.eval 0 = 0 from hz, mul_zero]

private theorem hannaHasSumChoose (j : ℕ) {r : ℝ} (hr : ‖r‖ < 1) :
    HasSum (fun k : ℕ => (k.choose j : ℝ) * r ^ k) (r ^ j / (1 - r) ^ (j + 1)) := by
  have hf : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  convert (hasSum_descFactorial_mul_geometric_of_norm_lt_one j hr).div_const
    (j.factorial : ℝ) using 1
  · ext k
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    field_simp
  · field_simp

/-- Geometric average of the Newton expansion, adapted from the private
    upstream series_value proof, specialized to geometric parameter 2. -/
private theorem hannaSeriesValue (P : ℚ[X]) (f : ℕ → ℤ)
    (hf : ∀ k : ℕ, P.eval (k : ℚ) = (f k : ℚ)) {d : ℕ} (hd : P.natDegree ≤ d) :
    HasSum (fun k : ℕ => (2 : ℝ) ^ k * (f k : ℝ) / (3 : ℝ) ^ (k + 1))
      ((∑ j ∈ range (d + 1), ((fwdDiff (1 : ℕ))^[j] f 0) * (2 : ℤ) ^ j : ℤ) : ℝ) := by
  let r : ℝ := 2 / 3
  have hr : ‖r‖ < 1 := by norm_num [r, Real.norm_eq_abs]
  have hn (k : ℕ) : (f k : ℝ) =
      ∑ j ∈ range (d + 1), ((((fwdDiff (1 : ℕ))^[j] f 0) : ℤ) : ℝ) *
        (k.choose j : ℝ) := by
    have h := hannaNewton P hd k
    rw [hf] at h
    simp_rw [← coeff_cast P f hf] at h
    have h' : (f k : ℚ) =
        ∑ j ∈ range (d + 1), ((((fwdDiff (1 : ℕ))^[j] f 0) : ℤ) : ℚ) *
          (k.choose j : ℚ) := by
      simpa only [mul_comm] using h
    exact_mod_cast h'
  have hs := hasSum_sum (s := range (d + 1)) (fun j _ =>
    ((hannaHasSumChoose j hr).mul_left
      ((((fwdDiff (1 : ℕ))^[j] f 0) : ℤ) : ℝ)).div_const 3)
  convert hs using 1
  · ext k
    rw [hn]
    simp only [mul_sum, sum_div]
    apply sum_congr rfl
    intro j hj
    dsimp [r]
    rw [div_pow, pow_succ]
    field_simp
  · simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    apply sum_congr rfl
    intro j hj
    dsimp [r]
    rw [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num, div_pow, div_pow, one_pow, pow_succ]
    field_simp

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  let P : ℚ[X] := (preHilbertPoly ℚ n 1).comp (X ^ 2)
  let f : ℕ → ℤ := fun k => Nat.choose (k ^ 2 + n - 1) n
  have hf (k : ℕ) : P.eval (k : ℚ) = (f k : ℚ) := by
    dsimp [P, f]
    rw [eval_comp, eval_pow, eval_X, ← Nat.cast_pow]
    by_cases hn : n = 0
    · subst n
      simp [preHilbertPoly]
    · simpa only [Int.cast_natCast] using preHilbertPoly_eq_choose_add_sub ℚ n (k := 1) (n := k ^ 2) (by omega)
  have hd : P.natDegree ≤ 2 * n := by
    dsimp [P]
    rw [natDegree_comp, natDegree_preHilbertPoly, natDegree_pow, natDegree_X]
    omega
  have h := hannaSeriesValue P f hf hd
  convert h using 1
  · ext k
    simp [HannaA301311.summand, f]
  · congr 1
    unfold HannaA301311.finiteExpression
    apply sum_congr rfl
    intro j hj
    rw [fwdDiff_iter_eq_sum_shift]
    simp only [zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul, f]
    rw [mul_comm ((2 : ℤ) ^ j)]
    congr 1
