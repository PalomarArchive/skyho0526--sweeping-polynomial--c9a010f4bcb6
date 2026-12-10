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
public import SweepingPolynomial.N_C3
public import SweepingPolynomial.N_U1
public import SweepingPolynomial.N_M1

@[expose] public section

namespace SweepingProblem

variable {n : ℕ} {p : Fin n → Point} {i j k a b q : Fin n}
  {A D S T : Finset (Fin n)} {E : Step n} {l l₁ l₂ : List (Fin n)}
  {r : ℕ} {t : ℝ} {up : Bool}

lemma aux_M2b_interval (ha : a.val = 0) (hb : b.val + 1 = n) :
    Finset.Icc a b = Finset.univ := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_univ, iff_true]
  constructor <;> apply Fin.le_def.mpr <;> omega

lemma aux_M2b_positive_cut (ha : a.val = 0) (hb : b.val + 1 = n)
    (hab : a < b) (hc : CutBy (signedRel true (pts n) t) Finset.univ A)
    (haA : a ∈ A) : A ∈ Chain (Finset.univ : Finset (Fin n)).sort := by
  have hI := aux_M2b_interval ha hb
  by_cases hfull : A = Finset.univ
  · subst A
    apply cut_iff_mem_chain.mp
    simp [CutBy]
  · apply cut_iff_mem_chain.mp
    rw [← hI] at hc ⊢
    exact (upper_cut_shape hab (by omega) (by have := b.isLt; omega)
      (by simpa [hI] using hfull) hc).1 haA

theorem positive_edge_endpoints_chain (ha : a.val = 0) (hb : b.val + 1 = n)
    (hab : a < b) (hS : S = Finset.univ) (h : signedEdge true (pts n) S A q) :
    (a ∈ A → A ∈ Chain S.sort) ∧
    (a ∈ insert q A → insert q A ∈ Chain S.sort) := by
  subst S
  obtain ⟨t, hA, hB⟩ := edge_end_cuts h
  exact ⟨aux_M2b_positive_cut ha hb hab hA, aux_M2b_positive_cut ha hb hab hB⟩

lemma aux_M2b_compl_chain (hD : D ∈ Chain S.sort) : S \ D ∈ Chain S.sort.reverse := by
  obtain ⟨k, hk, hkD⟩ := Finset.mem_image.mp hD
  have hk' : k ≤ S.sort.length := by
    have := Finset.mem_range.mp hk
    omega
  have hD : D = (S.sort.take k).toFinset := hkD.symm
  have hsplit : (S.sort.take k).toFinset ∪ (S.sort.drop k).toFinset = S := by
    rw [← List.toFinset_append, List.take_append_drop, Finset.sort_toFinset]
  have hdis : Disjoint (S.sort.take k).toFinset (S.sort.drop k).toFinset := by
    exact List.disjoint_toFinset_iff_disjoint.mpr
      (List.disjoint_take_drop (Finset.sort_nodup S (· ≤ ·)) (le_refl k))
  have hdiff : S \ D = (S.sort.drop k).toFinset := by
    rw [hD]
    ext x
    have hmem : x ∈ S ↔ x ∈ (S.sort.take k).toFinset ∨ x ∈ (S.sort.drop k).toFinset := by
      exact (Iff.of_eq (congrArg (fun s : Finset (Fin n) => x ∈ s) hsplit.symm)).trans Finset.mem_union
    rw [Finset.mem_sdiff, hmem]
    have hh : x ∈ (S.sort.take k).toFinset → x ∉ (S.sort.drop k).toFinset :=
      fun hx => (Finset.disjoint_left.mp hdis) hx
    tauto
  unfold Chain
  apply Finset.mem_image.mpr
  refine ⟨S.sort.length - k, ?_, ?_⟩
  · simp only [Finset.mem_range, List.length_reverse]
    omega
  · simp only [pref, List.take_reverse, List.toFinset_reverse]
    rw [Nat.sub_sub_self hk']
    exact hdiff.symm

theorem negative_edge_endpoints_chain (ha : a.val = 0) (hb : b.val + 1 = n)
    (hab : a < b) (hS : S = Finset.univ) (h : signedEdge false (pts n) S A q) :
    (a ∉ A → A ∈ Chain S.sort.reverse) ∧
    (a ∉ insert q A → insert q A ∈ Chain S.sort.reverse) := by
  obtain ⟨t, hp⟩ := h
  have hAs : A ⊆ S := hp.1
  have hq : q ∈ S \ A := hp.2.1
  have hc : signedEdge true (pts n) S (S \ insert q A) q := by
    simpa using (signedEdge_compl hAs hq).mp ⟨t, hp⟩
  have hchain := positive_edge_endpoints_chain ha hb hab hS hc
  have hqS : q ∈ S := (Finset.mem_sdiff.mp hq).1
  have hqA : q ∉ A := (Finset.mem_sdiff.mp hq).2
  have hBsub : insert q A ⊆ S := Finset.insert_subset hqS hAs
  have heq : insert q (S \ insert q A) = S \ A := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_sdiff]
    constructor
    · rintro (rfl | ⟨hx, hn⟩)
      · exact ⟨hqS, hqA⟩
      · exact ⟨hx, fun hxA => hn (Or.inr hxA)⟩
    · rintro ⟨hx, hn⟩
      by_cases hxq : x = q
      · exact Or.inl hxq
      · exact Or.inr ⟨hx, fun h => h.elim hxq hn⟩
  constructor
  · intro haA
    have haS : a ∈ S := by rw [hS]; exact Finset.mem_univ _
    have hcA : a ∈ insert q (S \ insert q A) := by
      rw [heq]
      exact Finset.mem_sdiff.mpr ⟨haS, haA⟩
    have hm := aux_M2b_compl_chain (hchain.2 hcA)
    rw [heq, Finset.sdiff_sdiff_eq_self hAs] at hm
    exact hm
  · intro haB
    have haS : a ∈ S := by rw [hS]; exact Finset.mem_univ _
    have hm := aux_M2b_compl_chain (hchain.1 (Finset.mem_sdiff.mpr ⟨haS, haB⟩))
    rw [Finset.sdiff_sdiff_eq_self hBsub] at hm
    exact hm

end SweepingProblem
