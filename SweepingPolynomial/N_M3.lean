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
public import SweepingPolynomial.N_M2
public import SweepingPolynomial.N_M2b

@[expose] public section

namespace SweepingProblem

variable {n : ℕ} {p : Fin n → Point} {i j k a b q : Fin n}
  {A D S T : Finset (Fin n)} {E : Step n} {l l₁ l₂ : List (Fin n)}
  {r : ℕ} {t : ℝ} {up : Bool}

lemma aux_M3_before (ha : a.val = 0) (hb : b.val + 1 = n) (hab : a < b)
    (h : a ∉ insert q A) (he : mixEdge (pts n) Finset.univ A q) :
    signedEdge true (pts n) Finset.univ A q := by
  rcases he with he | he
  · exact he
  · exact (recolor_edges ha hb hab rfl).1 h he

lemma aux_M3_after (ha : a.val = 0) (hb : b.val + 1 = n) (hab : a < b)
    (h : a ∈ A) (he : mixEdge (pts n) Finset.univ A q) :
    signedEdge false (pts n) Finset.univ A q := by
  rcases he with he | he
  · exact (recolor_edges ha hb hab rfl).2 h he
  · exact he

lemma aux_M3_after_steps (ha : a.val = 0) (hb : b.val + 1 = n) (hab : a < b)
    (hA : a ∈ A) (hs : Steps (mixEdge (pts n) Finset.univ) A l) :
    Steps (signedEdge false (pts n) Finset.univ) A l := by
  induction l generalizing A with
  | nil => trivial
  | cons q l ih =>
    exact ⟨aux_M3_after ha hb hab hA hs.1, ih (Finset.mem_insert_of_mem hA) hs.2⟩

lemma aux_M3_split (ha : a.val = 0) (hb : b.val + 1 = n) (hab : a < b)
    (hA : a ∉ A) (hl : a ∈ l)
    (hs : Steps (mixEdge (pts n) Finset.univ) A l) :
    ∃ (D : Finset (Fin n)) (l₁ l₂ : List (Fin n)),
      D ∈ Delta (Finset.univ : Finset (Fin n)) ∧ l = l₁ ++ l₂ ∧
      A ∪ l₁.toFinset = D ∧
      Steps (signedEdge true (pts n) Finset.univ) A l₁ ∧
      Steps (signedEdge false (pts n) Finset.univ) D l₂ := by
  induction l generalizing A with
  | nil => simp at hl
  | cons q l ih =>
    by_cases hq : q = a
    · subst q
      rcases hs.1 with hp | hm
      · refine ⟨insert a A, [a], l, ?_, rfl, ?_, ?_, ?_⟩
        · exact Finset.mem_union_left _ ((positive_edge_endpoints_chain ha hb hab rfl hp).2 (Finset.mem_insert_self _ _))
        · simp
        · exact ⟨hp, trivial⟩
        · exact aux_M3_after_steps ha hb hab (Finset.mem_insert_self _ _) hs.2
      · refine ⟨A, [], a :: l, ?_, rfl, by simp, trivial, ?_⟩
        · exact Finset.mem_union_right _ ((negative_edge_endpoints_chain ha hb hab rfl hm).1 hA)
        · exact ⟨hm, aux_M3_after_steps ha hb hab (Finset.mem_insert_self _ _) hs.2⟩
    · have hl' : a ∈ l := by simpa [hq, Ne.symm hq] using hl
      have hA' : a ∉ insert q A := by simp [hA, Ne.symm hq]
      rcases ih hA' hl' hs.2 with ⟨D, l₁, l₂, hd, heq, hD, hp, hm⟩
      refine ⟨D, q :: l₁, l₂, hd, ?_, ?_, ?_, hm⟩
      · simp [heq]
      · simpa [List.toFinset_cons, Finset.union_insert, Finset.insert_union, Finset.union_comm] using hD
      · exact ⟨aux_M3_before ha hb hab hA' hs.1, hp⟩

theorem exists_signed_split (hn : 2 ≤ n)
    (h : PathOrders (mixEdge (pts n) Finset.univ) Finset.univ) :
    ∃ (D : Finset (Fin n)) (l₁ l₂ : List (Fin n)),
      D ∈ Delta (Finset.univ : Finset (Fin n)) ∧ h.val = l₁ ++ l₂ ∧ l₁.toFinset = D ∧
      Steps (signedEdge true (pts n) Finset.univ) ∅ l₁ ∧
      Steps (signedEdge false (pts n) Finset.univ) D l₂ := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have ha : a.val = 0 := rfl
  have hb : b.val + 1 = n := by simp [b]; omega
  have hab : a < b := by change 0 < n - 1; omega
  have hl : a ∈ h.val := by
    have : a ∈ h.val.toFinset := by rw [h.property.2.1]; simp
    simpa using this
  obtain ⟨D, l₁, l₂, hd, heq, hD, hp, hm⟩ :=
    aux_M3_split ha hb hab (by simp) hl h.property.2.2
  exact ⟨D, l₁, l₂, hd, heq, by simpa using hD, hp, hm⟩

end SweepingProblem
