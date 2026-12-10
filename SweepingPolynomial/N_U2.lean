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

theorem restrict_edge (hT : T ⊆ S) (hq : q ∈ T) (h : signedEdge up p S A q) :
    signedEdge up p T (A ∩ T) q := by
  classical
  obtain ⟨t, hsub, hqS, hleft, hright⟩ := h
  refine ⟨t, Finset.inter_subset_right, ?_, ?_, ?_⟩
  · simp only [Finset.mem_sdiff, Finset.mem_inter] at *
    exact ⟨hq, fun h => hqS.2 h.1⟩
  · intro i hi
    exact hleft i (Finset.mem_inter.mp hi).1
  · intro j hj
    apply hright j
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_inter] at hj ⊢
    exact ⟨hT hj.1, fun hj' => hj.2 (hj'.elim Or.inl (fun hja => Or.inr ⟨hja, hj.1⟩))⟩

theorem aux_U2_restrict_path (hT : T ⊆ S) :
    ∀ (l : List (Fin n)) (A : Finset (Fin n)),
    Steps (signedEdge up p S) A l →
    Steps (signedEdge up p T) (A ∩ T) (dropTo T l) := by
  classical
  intro l
  induction l with
  | nil => simp [dropTo, Steps]
  | cons q l ih =>
    intro A h
    have he : signedEdge up p S A q := h.1
    have ht : Steps (signedEdge up p S) (insert q A) l := h.2
    by_cases hq : q ∈ T
    · have hrec := ih (insert q A) ht
      have heq : insert q A ∩ T = insert q (A ∩ T) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨h | h, hx⟩
          · exact Or.inl h
          · exact Or.inr ⟨h, hx⟩
        · rintro (rfl | h)
          · exact ⟨Or.inl rfl, hq⟩
          · exact ⟨Or.inr h.1, h.2⟩
      simpa [dropTo, hq, Steps, heq] using And.intro (restrict_edge hT hq he) hrec
    · have hrec := ih (insert q A) ht
      have heq : insert q A ∩ T = A ∩ T := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨h | h, hx⟩
          · subst x; exact False.elim (hq hx)
          · exact ⟨h, hx⟩
        · rintro ⟨h, hx⟩
          exact ⟨Or.inr h, hx⟩
      simpa [dropTo, hq, heq] using hrec

theorem restrict_path (hT : T ⊆ S) (hl : l.Nodup) (hS : l.toFinset = S)
    (h : Steps (signedEdge up p S) A l) :
    Steps (signedEdge up p T) (A ∩ T) (dropTo T l) := by
  exact aux_U2_restrict_path hT l A h

end SweepingProblem
