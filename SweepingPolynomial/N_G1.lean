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

theorem finiteHullStrongSep {X Y : Set Point} (hX : X.Finite) (hY : Y.Finite)
    (h : Disjoint (convexHull ℝ X) (convexHull ℝ Y)) :
    ∃ (f : Point →L[ℝ] ℝ) (u v : ℝ),
      (∀ x ∈ convexHull ℝ X, f x < u) ∧ u < v ∧
      (∀ y ∈ convexHull ℝ Y, v < f y) := by
  exact geometric_hahn_banach_compact_closed (convex_convexHull ℝ X)
    (hX.isCompact_convexHull ℝ) (convex_convexHull ℝ Y)
    (hY.isClosed_convexHull ℝ) h

theorem linear_coords (f : Point →L[ℝ] ℝ) :
    ∃ u v : ℝ, ∀ z : Point, f z = linVal u v z := by
  refine ⟨f (Pi.single 0 1), f (Pi.single 1 1), ?_⟩
  intro z
  have hz : z = z 0 • Pi.single 0 1 + z 1 • Pi.single 1 1 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hz]
  simp [linVal, mul_comm]

end SweepingProblem
