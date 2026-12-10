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

public import SweepingPolynomial.Defs
public import SweepingPolynomial.N_G5
public import SweepingPolynomial.N_H1
public import SweepingPolynomial.N_H5
public import SweepingPolynomial.N_U5
public import SweepingPolynomial.N_M5

@[expose] public section

namespace SweepingProblem

variable {n : ℕ} {p : Fin n → Point} {i j k a b q : Fin n}
  {A D S T : Finset (Fin n)} {E : Step n} {l l₁ l₂ : List (Fin n)}
  {r : ℕ} {t : ℝ} {up : Bool}

theorem pts_sweepingCount_bound (hn : 2 ≤ n) : sweepingCount (pts n) ≤ 2 * n ^ 5 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have hab : a ≤ b := by simp [a, b, Fin.le_def]
  have hsym : a.val + b.val + 1 = n := by simp [a, b]; omega
  have hset : Finset.Icc a b = Finset.univ := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_univ, iff_true]
    constructor <;> simp [a, b, Fin.le_def] <;> omega
  have hA : Acount (Finset.univ : Finset (Fin n)) ≤ n ^ 2 := by
    have h := upper_count_le_square hab hsym
    simpa [hset] using h
  rw [sweepingCount_eq_paths (pts_injective n).1]
  calc
    _ ≤ 2 * n * (Acount (Finset.univ : Finset (Fin n))) ^ 2 := mixed_count_le hn
    _ ≤ 2 * n * (n ^ 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA 2)
    _ = 2 * n ^ 5 := by ring

theorem aux_exists_polynomial_sweeping_sets :
    ∃ C d : ℝ, 0 < C ∧ 0 ≤ d ∧
      ∀ N : ℕ, 0 < N → ∃ n : ℕ, N ≤ n ∧
        ∃ p : Fin n → Point, Function.Injective p ∧ GeneralPosition p ∧
          (sweepingCount p : ℝ) ≤ C * Real.rpow (n : ℝ) d := by
  refine ⟨2, 5, by norm_num, by norm_num, ?_⟩
  intro N hN
  let n := max 2 N
  have hn : 2 ≤ n := le_max_left _ _
  refine ⟨n, le_max_right _ _, pts n, (pts_injective n).2, pts_generalPosition hn, ?_⟩
  have h := pts_sweepingCount_bound hn
  have hreal : (sweepingCount (pts n) : ℝ) ≤ 2 * (n : ℝ) ^ 5 := by
    exact_mod_cast h
  rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_eq_pow, Real.rpow_natCast]
  exact hreal

end SweepingProblem
