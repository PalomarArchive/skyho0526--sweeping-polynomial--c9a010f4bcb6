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
public import SweepingPolynomial.N_G1

@[expose] public section

namespace SweepingProblem

variable {n : ℕ} {p : Fin n → Point} {i j k a b q : Fin n}
  {A D S T : Finset (Fin n)} {E : Step n} {l l₁ l₂ : List (Fin n)}
  {r : ℕ} {t : ℝ} {up : Bool}

theorem hullDisjoint_iff_cutSep :
    Disjoint (convexHull ℝ (p '' (A : Set (Fin n))))
      (convexHull ℝ (p '' ((S \ A : Finset (Fin n)) : Set (Fin n)))) ↔ cutSep p S A := by
  constructor
  · intro h
    obtain ⟨f, u, v, hu, huv, hv⟩ := finiteHullStrongSep
      (A.finite_toSet.image p) ((S \ A).finite_toSet.image p) h
    obtain ⟨a, b, hab⟩ := linear_coords f
    refine ⟨a, b, (u + v) / 2, ?_, ?_⟩
    · intro i hi
      have hfi := hu (p i) (subset_convexHull ℝ _ ⟨i, hi, rfl⟩)
      rw [hab] at hfi
      linarith
    · intro i hi
      have hfi := hv (p i) (subset_convexHull ℝ _ ⟨i, hi, rfl⟩)
      rw [hab] at hfi
      linarith
  · rintro ⟨u, v, c, hu, hv⟩
    let f : Point →ₗ[ℝ] ℝ := u • LinearMap.proj 0 + v • LinearMap.proj 1
    have hf (z : Point) : f z = linVal u v z := by simp [f, linVal]
    have hleft : convexHull ℝ (p '' (A : Set (Fin n))) ⊆ {z | f z < c} := by
      apply convexHull_min ?_ (convex_halfSpace_lt f.isLinear c)
      rintro z ⟨i, hi, rfl⟩
      change f (p i) < c
      rw [hf]
      exact hu i hi
    have hright : convexHull ℝ (p '' ((S \ A : Finset (Fin n)) : Set (Fin n))) ⊆ {z | c < f z} := by
      apply convexHull_min ?_ (convex_halfSpace_gt f.isLinear c)
      rintro z ⟨i, hi, rfl⟩
      change c < f (p i)
      rw [hf]
      exact hv i hi
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hl : f z < c := hleft hz
    have hr : c < f z := hright hz'
    exact (not_lt_of_ge (le_of_lt hr)) hl

end SweepingProblem
