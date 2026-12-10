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

@[expose] public section

namespace SweepingProblem

variable {n : ℕ} {p : Fin n → Point} {i j k a b q : Fin n}
  {A D S T : Finset (Fin n)} {E : Step n} {l l₁ l₂ : List (Fin n)}
  {r : ℕ} {t : ℝ} {up : Bool}

theorem score_sign (hx : StrictMono (fun i : Fin n => p i 0)) (hij : i < j) (t : ℝ) :
    (score p t i < score p t j ↔ t < slope p i j) ∧
    (score p t j < score p t i ↔ slope p i j < t) := by
  have hd : 0 < p j 0 - p i 0 := sub_pos.mpr (hx hij)
  unfold score slope
  rw [lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor <;> constructor <;> intro h <;> nlinarith

theorem extreme_scores (hx : StrictMono (fun i : Fin n => p i 0)) :
    ∃ tlo thi : ℝ, StrictMono (score p tlo) ∧ StrictAnti (score p thi) := by
  classical
  let B : ℝ := ∑ ij : Fin n × Fin n, |slope p ij.1 ij.2|
  have hB (i j : Fin n) : |slope p i j| ≤ B := by
    exact Finset.single_le_sum (fun x _ => abs_nonneg (slope p x.1 x.2)) (Finset.mem_univ (i, j))
  refine ⟨-B - 1, B + 1, ?_, ?_⟩
  · intro i j hij
    apply (score_sign hx hij _).1.mpr
    have h := neg_abs_le (slope p i j)
    have h' := hB i j
    linarith
  · intro i j hij
    apply (score_sign hx hij _).2.mpr
    have h := le_abs_self (slope p i j)
    have h' := hB i j
    linarith

end SweepingProblem
