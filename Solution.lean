/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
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
