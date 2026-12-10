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
public import SweepingPolynomial.N_H4

@[expose] public section

namespace SweepingProblem

variable {n : ℕ} {p : Fin n → Point} {i j k a b q : Fin n}
  {A D S T : Finset (Fin n)} {E : Step n} {l l₁ l₂ : List (Fin n)}
  {r : ℕ} {t : ℝ} {up : Bool}

lemma aux_H5_ordered (hn : 2 ≤ n) (a b c : Fin n) (hab : a < b) (hac : a < c)
    (hbc : b ≠ c) (h : Collinear ℝ ({pts n a, pts n b, pts n c} : Set Point)) : False := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (show pts n a ∈ ({pts n a, pts n b, pts n c} : Set Point) by simp)).1 h
  obtain ⟨s, hs⟩ := hv (pts n b) (by simp)
  obtain ⟨t, ht⟩ := hv (pts n c) (by simp)
  have hs0 := congrFun hs 0
  have hs1 := congrFun hs 1
  have ht0 := congrFun ht 0
  have ht1 := congrFun ht 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vadd_eq_add] at hs0 hs1 ht0 ht1
  have hx1 : pts n b 0 - pts n a 0 ≠ 0 := ne_of_gt (sub_pos.mpr ((pts_injective n).1 hab))
  have hx2 : pts n c 0 - pts n a 0 ≠ 0 := ne_of_gt (sub_pos.mpr ((pts_injective n).1 hac))
  have hdet : (pts n b 1 - pts n a 1) * (pts n c 0 - pts n a 0) =
      (pts n c 1 - pts n a 1) * (pts n b 0 - pts n a 0) := by
    rw [hs0, hs1, ht0, ht1]
    ring
  have heq : slope (pts n) a b = slope (pts n) a c := by
    unfold slope
    exact (div_eq_div_iff hx1 hx2).2 hdet
  have hp := slopes_distinct hn (show (a,b) ∈ {ij | ij.1 < ij.2} from hab)
    (show (a,c) ∈ {ij | ij.1 < ij.2} from hac) heq
  exact hbc (congrArg Prod.snd hp)

theorem pts_generalPosition (hn : 2 ≤ n) : GeneralPosition (pts n) := by
  intro i j k hij hik hjk h
  rcases lt_or_gt_of_ne hij with hij' | hji
  · rcases lt_or_gt_of_ne hik with hik' | hki
    · exact aux_H5_ordered hn i j k hij' hik' hjk h
    · apply aux_H5_ordered hn k i j hki (lt_trans hki hij') hij
      convert h using 1 <;> ext x <;> simp [or_comm, or_left_comm, or_assoc]
  · rcases lt_or_gt_of_ne hjk with hjk' | hkj
    · apply aux_H5_ordered hn j i k hji hjk' hik
      convert h using 1 <;> ext x <;> simp [or_comm, or_left_comm, or_assoc]
    · apply aux_H5_ordered hn k j i hkj (lt_trans hkj hji) hij.symm
      convert h using 1 <;> ext x <;> simp [or_comm, or_left_comm, or_assoc]

end SweepingProblem
