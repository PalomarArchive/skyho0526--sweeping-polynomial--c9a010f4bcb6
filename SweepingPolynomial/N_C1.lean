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

theorem steps_append :
    Steps E A (l₁ ++ l₂) ↔ Steps E A l₁ ∧ Steps E (A ∪ l₁.toFinset) l₂ := by
  induction l₁ generalizing A with
  | nil => simp [Steps]
  | cons x xs ih =>
    simp only [List.cons_append, Steps, ih, List.toFinset_cons]
    rw [show A ∪ insert x xs.toFinset = insert x A ∪ xs.toFinset by ext y; simp]
    tauto

theorem steps_iff_prefix :
    Steps E A l ↔ ∀ k : Fin l.length, E (A ∪ pref l k.val) (l.get k) := by
  induction l generalizing A with
  | nil => simp [Steps]
  | cons x xs ih =>
    rw [Steps, ih]
    constructor
    · rintro ⟨hx, hs⟩ k
      refine Fin.cases ?_ (fun j => ?_) k
      · simpa [pref] using hx
      · simpa [pref, Finset.insert_union] using hs j
    · intro h
      constructor
      · simpa [pref] using h 0
      · intro j
        simpa [pref, Finset.insert_union] using h j.succ

end SweepingProblem
