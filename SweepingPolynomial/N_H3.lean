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
public import SweepingPolynomial.N_H2

@[expose] public section

namespace SweepingProblem

variable {n : ℕ} {p : Fin n → Point} {i j k a b q : Fin n}
  {A D S T : Finset (Fin n)} {E : Step n} {l l₁ l₂ : List (Fin n)}
  {r : ℕ} {t : ℝ} {up : Bool}

lemma aux_H3_numer {i j : Fin n} (hij : i < j)
    (hr : min (rank i) (rank j) = r) (hrn : r + 1 < n) :
    height j - height i ≤ -(4 * (n : ℤ) - 1) * mass n (r+1) := by
  have hn := mass_succ (n := n) hrn
  have hne : rank i ≠ rank j := by
    intro h
    have := rank_spec.1 h
    exact (ne_of_lt hij) this
  have hh : rank i = r ∨ rank j = r := by omega
  rcases hh with hi | hj
  · have hjr : r + 1 ≤ rank j := by omega
    have hb := height_bound (i := j) hjr
    have heven : rank i % 2 = 0 := by
      by_contra hodd
      have hlt : rank i < rank j := by omega
      have := (rank_spec.2.2 i j hlt).2 hodd
      exact (not_lt_of_ge (le_of_lt hij)) this
    have hhi : height i = mass n r := by unfold height; rw [if_pos heven, hi]
    rw [hhi, hn.2]
    have := (abs_le.mp hb).2
    linarith only [this]
  · have hir : r + 1 ≤ rank i := by omega
    have hb := height_bound (i := i) hir
    have hodd : rank j % 2 ≠ 0 := by
      intro heven
      have hlt : rank j < rank i := by omega
      have := (rank_spec.2.2 j i hlt).1 heven
      exact (not_lt_of_ge (le_of_lt hij)) this
    have hhj : height j = -mass n r := by unfold height; rw [if_neg hodd, hj]
    rw [hhj, hn.2]
    have := (abs_le.mp hb).1
    linarith only [this]

theorem slope_block_order (hn : 2 ≤ n) {i j k l : Fin n} (hij : i < j) (hkl : k < l)
    (h : min (rank i) (rank j) < min (rank k) (rank l)) :
    slope (pts n) i j < slope (pts n) k l := by
  let r := min (rank i) (rank j)
  have hrn : r + 1 < n := by
    have := rank_spec.2.1 k
    have := rank_spec.2.1 l
    dsimp [r] at *
    omega
  have hm := mass_succ (n := n) hrn
  have hf := aux_H3_numer hij rfl hrn
  have hk := height_bound (i := k) (r := r+1) (by dsimp [r] at *; omega)
  have hl := height_bound (i := l) (r := r+1) (by dsimp [r] at *; omega)
  have hb : -(2 : ℤ) * mass n (r+1) ≤ height l - height k := by
    have := (abs_le.mp hk).2
    have := (abs_le.mp hl).1
    omega
  have hd1 : (1 : ℤ) ≤ (j.val : ℤ) - i.val := by
    have hlt : (i.val : ℤ) < j.val := by exact_mod_cast hij
    omega
  have hd2 : (j.val : ℤ) - i.val ≤ (n : ℤ) - 1 := by
    have := j.isLt
    omega
  have hd3 : (1 : ℤ) ≤ (l.val : ℤ) - k.val := by
    have hlt : (k.val : ℤ) < l.val := by exact_mod_cast hkl
    omega
  have hnz : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hmpos := hm.1
  have hfront : height j - height i < (-2 * mass n (r+1)) * ((j.val : ℤ) - i.val) := by
    have hp := mul_nonneg (show 0 ≤ (n : ℤ) - 1 - ((j.val : ℤ) - i.val) by omega) (le_of_lt hmpos)
    have hnprod := mul_nonneg (show 0 ≤ (n : ℤ) by omega) (le_of_lt hmpos)
    nlinarith only [hf, hp, hnprod, hmpos]
  have hback : (-2 * mass n (r+1)) * ((l.val : ℤ) - k.val) ≤ height l - height k := by
    have hp := mul_nonneg (show 0 ≤ ((l.val : ℤ) - k.val) - 1 by omega) (le_of_lt hmpos)
    nlinarith only [hb, hp]
  have hfrontR : (height j : ℝ) - height i < (-2 * (mass n (r+1) : ℝ)) * ((j.val : ℝ) - i.val) := by exact_mod_cast hfront
  have hbackR : (-2 * (mass n (r+1) : ℝ)) * ((l.val : ℝ) - k.val) ≤ (height l : ℝ) - height k := by exact_mod_cast hback
  have hd1R : (0 : ℝ) < (j.val : ℝ) - i.val := by exact_mod_cast (show 0 < (j.val : ℤ) - i.val by omega)
  have hd3R : (0 : ℤ) < (l.val : ℤ) - k.val := by omega
  have hd3R' : (0 : ℝ) < (l.val : ℝ) - k.val := by exact_mod_cast hd3R
  have h1 := (div_lt_iff₀ hd1R).2 hfrontR
  have h2 := (le_div_iff₀ hd3R').2 hbackR
  simpa [slope, pts] using lt_of_lt_of_le h1 h2

end SweepingProblem
