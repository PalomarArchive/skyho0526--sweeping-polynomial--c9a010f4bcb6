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
public import SweepingPolynomial.N_C2

@[expose] public section

namespace SweepingProblem

variable {n : ℕ} {p : Fin n → Point} {i j k a b q : Fin n}
  {A D S T : Finset (Fin n)} {E : Step n} {l l₁ l₂ : List (Fin n)}
  {r : ℕ} {t : ℝ} {up : Bool}

lemma aux_C3_cut_prefix (k : ℕ) : CutBy (· < ·) S (pref S.sort k) := by
  constructor
  · intro x hx
    simp only [pref, List.mem_toFinset] at hx
    exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hx)
  · intro x hx y hy
    simp only [pref, List.mem_toFinset] at hx hy
    have hyS : y ∈ S.sort := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_sdiff.mp hy).1
    have hyn : y ∉ S.sort.take k := by
      simpa only [List.mem_toFinset] using (Finset.mem_sdiff.mp hy).2
    have hyd : y ∈ S.sort.drop k := by
      have : y ∈ S.sort.take k ++ S.sort.drop k := by simpa using hyS
      exact (List.mem_append.mp this).resolve_left hyn
    exact S.sortedLT_sort.pairwise.rel_of_mem_take_of_mem_drop hx hyd

theorem cut_iff_mem_chain :
    CutBy (· < ·) S A ↔ A ∈ Chain S.sort := by
  constructor
  · intro h
    have hs : A.sort ++ (S \ A).sort = S.sort := by
      apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
      · apply List.pairwise_append.mpr
        refine ⟨A.sortedLT_sort.pairwise, (S \ A).sortedLT_sort.pairwise, ?_⟩
        intro x hx y hy
        exact h.2 x ((Finset.mem_sort (· ≤ ·)).mp hx) y ((Finset.mem_sort (· ≤ ·)).mp hy)
      · exact S.sortedLT_sort.pairwise
      · intro x
        simp only [List.mem_append, Finset.mem_sort, Finset.mem_sdiff]
        constructor
        · rintro (hx | ⟨hx, _⟩)
          · exact h.1 hx
          · exact hx
        · intro hx
          by_cases ha : x ∈ A
          · exact Or.inl ha
          · exact Or.inr ⟨hx, ha⟩
    have hp : pref S.sort A.card = A := by
      unfold pref
      rw [← hs, ← Finset.length_sort (s := A) (· ≤ ·), List.take_left, Finset.sort_toFinset]
    unfold Chain
    apply Finset.mem_image.mpr
    refine ⟨A.card, Finset.mem_range.mpr ?_, hp⟩
    have := Finset.card_le_card h.1
    simp only [Finset.length_sort]
    omega
  · intro h
    rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
    rw [← hk]
    exact aux_C3_cut_prefix k

theorem eq_sorted_of_prefixes (hl : l.Nodup) (hS : l.toFinset = S)
    (h : ∀ k ≤ l.length, CutBy (· < ·) S (pref l k)) : l = S.sort := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have hcut := h j (Nat.le_of_lt hj)
    have hi' : l[i] ∈ pref l j := by
      simp only [pref, List.mem_toFinset, List.mem_take_iff_getElem]
      exact ⟨i, by omega, rfl⟩
    have hjS : l[j] ∈ S := by
      rw [← hS]
      exact List.mem_toFinset.mpr (List.getElem_mem hj)
    have hjn : l[j] ∉ pref l j := by
      simp only [pref, List.mem_toFinset, List.mem_take_iff_getElem]
      rintro ⟨v, hv, heq⟩
      have hvj : v = j := (hl.getElem_inj_iff).mp heq
      omega
    exact hcut.2 _ hi' _ (Finset.mem_sdiff.mpr ⟨hjS, hjn⟩)
  · exact S.sortedLT_sort.pairwise
  · intro x
    rw [← List.mem_toFinset, hS, Finset.mem_sort]

end SweepingProblem
