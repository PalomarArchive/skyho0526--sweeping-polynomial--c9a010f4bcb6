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

public import Mathlib

@[expose] public section

/-!
# Polynomially many sweeping sequences

Kynčl and Soukup, "Sweeping and shelling sequences of point sets" (arXiv:2612.07909), leave open whether
there are arbitrarily large planar point sets in general position with at most polynomially many
sweeping sequences. A sweeping sequence is an ordering of the points in which every prefix and
the remaining suffix have disjoint convex hulls.
-/

namespace SweepingProblem

abbrev Point := Fin 2 → ℝ

/-- A finite indexed point set has no three distinct collinear points. -/
def GeneralPosition {n : ℕ} (p : Fin n → Point) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    ¬ Collinear ℝ ({p i, p j, p k} : Set Point)

/-- The two portions of the ordering have disjoint convex hulls at every cut. -/
def Sweeping {n : ℕ} (p : Fin n → Point) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : ℕ, 0 < i → i < n →
    Disjoint (convexHull ℝ {x | ∃ j : Fin n, j.val < i ∧ p (σ j) = x})
      (convexHull ℝ {x | ∃ j : Fin n, i ≤ j.val ∧ p (σ j) = x})

/-- Permutations are counted individually. -/
noncomputable def sweepingCount {n : ℕ} (p : Fin n → Point) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin n) // Sweeping p σ}

theorem exists_polynomial_sweeping_sets :
    ∃ C d : ℝ, 0 < C ∧ 0 ≤ d ∧
      ∀ N : ℕ, 0 < N → ∃ n : ℕ, N ≤ n ∧
        ∃ p : Fin n → Point, Function.Injective p ∧ GeneralPosition p ∧
          (sweepingCount p : ℝ) ≤ C * Real.rpow (n : ℝ) d := by
  sorry

end SweepingProblem
