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
public import SweepingPolynomial.N_H1

@[expose] public section

namespace SweepingProblem

variable {n : ℕ} {p : Fin n → Point} {i j k a b q : Fin n}
  {A D S T : Finset (Fin n)} {E : Step n} {l l₁ l₂ : List (Fin n)}
  {r : ℕ} {t : ℝ} {up : Bool}

theorem height_bound (hr : r ≤ rank i) : |height i| ≤ mass n r := by
  have hn : 1 ≤ (4 * (n : ℤ)) := by
    have : 0 < n := Nat.pos_of_ne_zero (by intro h; subst n; exact Fin.elim0 i)
    exact_mod_cast (show 1 ≤ 4 * n by omega)
  have hm : 0 ≤ mass n (rank i) := by
    unfold mass
    exact pow_nonneg (by omega) _
  have hpow : mass n (rank i) ≤ mass n r := by
    unfold mass
    exact pow_le_pow_right₀ hn (by omega)
  unfold height
  split_ifs <;> simp only [abs_neg, abs_of_nonneg hm] <;> exact hpow

theorem mass_succ (hr : r + 1 < n) :
    0 < mass n (r + 1) ∧ mass n r = (4 * (n : ℤ)) * mass n (r + 1) := by
  have hn : 0 < (4 * (n : ℤ)) := by
    have : 0 < n := by omega
    exact_mod_cast (show 0 < 4 * n by omega)
  constructor
  · exact pow_pos hn _
  · unfold mass
    have he : n - 1 - r = (n - 1 - (r + 1)) + 1 := by omega
    rw [he, pow_succ, mul_comm]

end SweepingProblem
