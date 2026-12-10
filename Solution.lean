module

public import SweepingPolynomial

@[expose] public section

namespace SweepingProblem

theorem exists_polynomial_sweeping_sets :
    ∃ C d : ℝ, 0 < C ∧ 0 ≤ d ∧
      ∀ N : ℕ, 0 < N → ∃ n : ℕ, N ≤ n ∧
        ∃ p : Fin n → Point, Function.Injective p ∧ GeneralPosition p ∧
          (sweepingCount p : ℝ) ≤ C * Real.rpow (n : ℝ) d := by
  exact aux_exists_polynomial_sweeping_sets

end SweepingProblem
