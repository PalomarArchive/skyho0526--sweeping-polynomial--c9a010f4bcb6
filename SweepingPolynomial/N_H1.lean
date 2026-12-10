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

theorem rank_spec : Function.Injective (@rank n) ∧
    (∀ i : Fin n, rank i < n) ∧
    (∀ i j : Fin n, rank i < rank j →
      ((rank i % 2 = 0 → i < j) ∧ (rank i % 2 ≠ 0 → j < i))) := by
  constructor
  · intro i j h
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    simp only [rank] at h
    split_ifs at h <;> omega
  constructor
  · intro i
    have hi := i.isLt
    simp only [rank]
    split_ifs <;> omega
  · intro i j h
    have hi := i.isLt
    have hj := j.isLt
    simp only [rank] at h ⊢
    split_ifs at h ⊢ <;> simp only [Fin.lt_def] <;> omega

theorem rank_endpoints (hab : a < b) (hsym : a.val + b.val + 1 = n) :
    rank a = 2 * a.val ∧ rank b = 2 * a.val + 1 ∧
    (∀ i ∈ Finset.Ioo a b, rank b < rank i) := by
  have hab' : a.val < b.val := hab
  have ha : 2 * a.val < n := by omega
  have hb : ¬ 2 * b.val < n := by omega
  have hba : n - 1 - b.val = a.val := by omega
  have hra : rank a = 2 * a.val := by simp [rank, ha]
  have hrb : rank b = 2 * a.val + 1 := by simp [rank, hb, hba]
  refine ⟨hra, hrb, ?_⟩
  intro i hi
  have hi' := Finset.mem_Ioo.mp hi
  have hia : a.val < i.val := hi'.1
  have hib : i.val < b.val := hi'.2
  rw [hrb]
  simp only [rank]
  split_ifs <;> omega

theorem pts_injective (n : ℕ) :
    StrictMono (fun i : Fin n => pts n i 0) ∧ Function.Injective (pts n) := by
  have h : StrictMono (fun i : Fin n => pts n i 0) := by
    intro i j hij
    simpa [pts] using (show (i.val : ℝ) < (j.val : ℝ) by exact_mod_cast hij)
  refine ⟨h, ?_⟩
  intro i j hij
  exact h.injective (congrFun hij 0)

end SweepingProblem
