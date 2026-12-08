import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic

open scoped BigOperators

/-- The k-th summand of the coefficient formula in OEIS A301311, revision 14. -/
noncomputable def HannaA301311.summand (n k : ℕ) : ℝ :=
  (2 : ℝ) ^ k * (Nat.choose (k ^ 2 + n - 1) n : ℝ) / (3 : ℝ) ^ (k + 1)

/-- A finite expression in integer arithmetic using Newton forward differences. -/
def HannaA301311.finiteExpression (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (2 * n + 1),
    (2 : ℤ) ^ j * ∑ i ∈ Finset.range (j + 1),
      (-1 : ℤ) ^ (j - i) * (j.choose i : ℤ) * (Nat.choose (i ^ 2 + n - 1) n : ℤ)

/-- A positive answer to the first COMMENTS question of OEIS A301311,
    including convergence of the defining series for every index. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, HasSum (HannaA301311.summand n) (HannaA301311.finiteExpression n : ℝ)
