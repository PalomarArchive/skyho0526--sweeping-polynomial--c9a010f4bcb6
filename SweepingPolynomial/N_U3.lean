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
public import SweepingPolynomial.N_C1
public import SweepingPolynomial.N_C3
public import SweepingPolynomial.N_U1

@[expose] public section

namespace SweepingProblem

variable {n : ℕ} {p : Fin n → Point} {i j k a b q : Fin n}
  {A D S T : Finset (Fin n)} {E : Step n} {l l₁ l₂ : List (Fin n)}
  {r : ℕ} {t : ℝ} {up : Bool}

theorem upper_core_sorted_of_left_first (hab : a < b) (hsym : a.val + b.val + 1 = n)
    (hn : 2 ≤ n) (h : PathOrders (signedEdge true (pts n) (Finset.Icc a b)) (Finset.Icc a b))
    (hfirst : h.val.head? = some a) : h.val = (Finset.Icc a b).sort := by
  apply eq_sorted_of_prefixes h.property.1 h.property.2.1
  intro k hk
  by_cases hk0 : k = 0
  · subst k
    simp [pref, CutBy]
  by_cases hkfull : k = h.val.length
  · subst k
    simp [pref, h.property.2.1, CutBy]
  have hkl : k < h.val.length := by omega
  have he := (steps_iff_prefix.mp h.property.2.2) ⟨k, hkl⟩
  simp only [Finset.empty_union] at he
  obtain ⟨t, hc, _⟩ := edge_end_cuts he
  by_cases hfull : pref h.val k = Finset.Icc a b
  · simp [hfull, CutBy]
  have ha : a ∈ pref h.val k := by
    cases hl : h.val with
    | nil => simp [hl] at hfirst
    | cons x xs =>
      have hx : x = a := by simpa [hl] using hfirst
      subst x
      cases k with
      | zero => contradiction
      | succ k => simp [pref]
  exact (upper_cut_shape hab hsym hn hfull hc).1 ha

end SweepingProblem
