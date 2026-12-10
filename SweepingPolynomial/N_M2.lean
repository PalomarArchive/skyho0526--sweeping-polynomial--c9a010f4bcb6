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
public import SweepingPolynomial.N_G4
public import SweepingPolynomial.N_U1
public import SweepingPolynomial.N_M1

@[expose] public section

namespace SweepingProblem

variable {n : ℕ} {p : Fin n → Point} {i j k a b q : Fin n}
  {A D S T : Finset (Fin n)} {E : Step n} {l l₁ l₂ : List (Fin n)}
  {r : ℕ} {t : ℝ} {up : Bool}

lemma aux_M2_sorted_steps (f : Fin n → ℝ) (up : Bool) (t : ℝ)
    (hf : ∀ i j, (if up then f i < f j else f j < f i) ↔ signedRel up p t i j)
    (l : List (Fin n)) (A S : Finset (Fin n))
    (hpair : l.Pairwise (fun i j => if up then f i < f j else f j < f i))
    (hnod : l.Nodup) (hdis : Disjoint A l.toFinset)
    (hcover : A ∪ l.toFinset = S)
    (hbefore : ∀ i ∈ A, ∀ j ∈ l, if up then f i < f j else f j < f i) :
    Steps (signedEdge up p S) A l := by
  induction l generalizing A with
  | nil => trivial
  | cons q l ih =>
    rw [List.pairwise_cons] at hpair
    rw [List.nodup_cons] at hnod
    have hqA : q ∉ A := by
      intro hq
      have : q ∈ (q :: l).toFinset := by simp
      exact (Finset.disjoint_left.mp hdis hq this)
    have hqS : q ∈ S := by rw [← hcover]; simp
    have hsub : A ⊆ S := by rw [← hcover]; exact Finset.subset_union_left
    have hrest : ∀ j ∈ S \ insert q A, j ∈ l := by
      intro j hj
      have hjS : j ∈ A ∪ (q :: l).toFinset := by rw [hcover]; exact (Finset.mem_sdiff.mp hj).1
      have hjnot : j ∉ insert q A := (Finset.mem_sdiff.mp hj).2
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hjS
      simp only [Finset.mem_insert, not_or] at hjnot
      tauto
    constructor
    · refine ⟨t, hsub, ?_, ?_, ?_⟩
      · exact Finset.mem_sdiff.mpr ⟨hqS, hqA⟩
      · intro i hi; exact (hf i q).mp (hbefore i hi q (by simp))
      · intro j hj; exact (hf q j).mp (hpair.1 j (hrest j hj))
    · apply ih (insert q A) hpair.2 hnod.2
      · apply Finset.disjoint_left.mpr
        intro x hx hxL
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact hnod.1 (List.mem_toFinset.mp hxL)
        · exact Finset.disjoint_left.mp hdis hx (by simp [hxL])
      · simpa [Finset.insert_union] using hcover
      · intro i hi j hj
        simp only [Finset.mem_insert] at hi
        rcases hi with rfl | hi
        · exact hpair.1 j hj
        · exact hbefore i hi j (by simp [hj])

lemma aux_M2_mono_steps (hmono : StrictMono (score p t)) (up : Bool) :
    (if up then Steps (signedEdge up p S) ∅ S.sort
     else Steps (signedEdge up p S) ∅ S.sort.reverse) := by
  cases up with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply aux_M2_sorted_steps (score p t) false t (by intro i j; rfl)
    · rw [List.pairwise_reverse]
      exact List.Pairwise.imp (fun h => hmono h) S.sortedLT_sort.pairwise
    · simpa using (Finset.sort_nodup S (· ≤ ·)).reverse
    · simp
    · simp
    · simp
  | true =>
    simp only [↓reduceIte]
    apply aux_M2_sorted_steps (score p t) true t (by intro i j; rfl)
    · exact List.Pairwise.imp (fun h => hmono h) S.sortedLT_sort.pairwise
    · exact Finset.sort_nodup S (· ≤ ·)
    · simp
    · simp
    · simp

lemma aux_M2_anti_steps (hanti : StrictAnti (score p t)) (up : Bool) :
    (if up then Steps (signedEdge up p S) ∅ S.sort.reverse
     else Steps (signedEdge up p S) ∅ S.sort) := by
  cases up with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply aux_M2_sorted_steps (score p t) false t (by intro i j; rfl)
    · exact List.Pairwise.imp (fun h => hanti h) S.sortedLT_sort.pairwise
    · exact Finset.sort_nodup S (· ≤ ·)
    · simp
    · simp
    · simp
  | true =>
    simp only [↓reduceIte]
    apply aux_M2_sorted_steps (score p t) true t (by intro i j; rfl)
    · rw [List.pairwise_reverse]
      exact List.Pairwise.imp (fun h => hanti h) S.sortedLT_sort.pairwise
    · simpa using (Finset.sort_nodup S (· ≤ ·)).reverse
    · simp
    · simp
    · simp

theorem chain_paths (hx : StrictMono (fun i : Fin n => p i 0)) :
    ∀ up : Bool, Steps (signedEdge up p S) ∅ S.sort ∧
      Steps (signedEdge up p S) ∅ S.sort.reverse := by
  obtain ⟨lo, hi, hlo, hhi⟩ := extreme_scores hx
  intro up
  cases up with
  | false => exact ⟨aux_M2_anti_steps hhi false, aux_M2_mono_steps hlo false⟩
  | true => exact ⟨aux_M2_mono_steps hlo true, aux_M2_anti_steps hhi true⟩


set_option maxHeartbeats 30000 in
lemma aux_M2_pref_card (l : List (Fin n)) (hl : l.Nodup) (k : ℕ) (hk : k ≤ l.length) :
    (pref l k).card = k := by
  have hn : (l.take k).Nodup := List.Sublist.nodup (List.take_sublist k l) hl
  change (l.take k).toFinset.card = k
  rw [List.toFinset_card_of_nodup hn, List.length_take, Nat.min_eq_left hk]

set_option maxHeartbeats 50000 in
lemma aux_M2_chain_card (l : List (Fin n)) (hl : l.Nodup) :
    (Chain l).card = l.length + 1 := by
  have hinj : Set.InjOn (pref l) (Finset.range (l.length + 1)) := by
    intro a ha b hb hab
    have ha' : a ≤ l.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hb' : b ≤ l.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have h := congrArg Finset.card hab
    rw [aux_M2_pref_card l hl a ha', aux_M2_pref_card l hl b hb'] at h
    exact h
  change ((Finset.range (l.length + 1)).image (pref l)).card = l.length + 1
  rw [Finset.card_image_of_injOn hinj, Finset.card_range]

lemma aux_M2_chain_cut (l : List (Fin n)) (R : Fin n → Fin n → Prop)
    (hl : l.Pairwise R) (k : ℕ) : CutBy R l.toFinset (pref l k) := by
  constructor
  · intro i hi
    have : i ∈ l.take k := List.mem_toFinset.mp hi
    exact List.mem_toFinset.mpr (List.mem_of_mem_take this)
  · intro i hi j hj
    have hi' : i ∈ l.take k := List.mem_toFinset.mp hi
    have hj' : j ∈ l.drop k := by
      have : j ∈ l := List.mem_toFinset.mp (Finset.mem_sdiff.mp hj).1
      have hnot : j ∉ l.take k := by
        intro hj''
        exact (Finset.mem_sdiff.mp hj).2 (List.mem_toFinset.mpr hj'')
      have hm : j ∈ l.take k ++ l.drop k := by rwa [List.take_append_drop]
      exact (List.mem_append.mp hm).resolve_left hnot
    have hp : (l.take k ++ l.drop k).Pairwise R := by simpa using hl
    exact (List.pairwise_append.mp hp).2.2 i hi' j hj'


lemma aux_M2_chain_cut_of_mem (l : List (Fin n)) (R : Fin n → Fin n → Prop)
    (hl : l.Pairwise R) {B : Finset (Fin n)} (hB : B ∈ Chain l) :
    CutBy R l.toFinset B := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hB
  exact aux_M2_chain_cut l R hl k

lemma aux_M2_chain_ends (l : List (Fin n)) :
    ∅ ∈ Chain l ∧ l.toFinset ∈ Chain l := by
  constructor
  · apply Finset.mem_image.mpr
    exact ⟨0, by simp, by simp [pref]⟩
  · apply Finset.mem_image.mpr
    exact ⟨l.length, by simp, by simp [pref]⟩

lemma aux_M2_reverse_cut (hB : A ∈ Chain S.sort.reverse) :
    CutBy (fun i j : Fin n => j < i) S A := by
  have hr : S.sort.reverse.Pairwise (fun i j : Fin n => j < i) := by
    rw [List.pairwise_reverse]
    exact S.sortedLT_sort.pairwise
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hB
  subst A
  have hc := aux_M2_chain_cut S.sort.reverse (fun i j : Fin n => j < i) hr k
  rw [List.toFinset_reverse, Finset.sort_toFinset] at hc
  exact hc

lemma aux_M2_inter : Chain S.sort ∩ Chain S.sort.reverse = {∅, S} := by
  apply Finset.ext
  intro B
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    have hc1 : CutBy (· < ·) S B := cut_iff_mem_chain.mpr h1
    have hc2 : CutBy (fun i j : Fin n => j < i) S B := aux_M2_reverse_cut h2
    by_cases h : B = ∅
    · exact Or.inl h
    · right
      apply Finset.Subset.antisymm hc1.1
      intro x hx
      by_contra hn
      obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr h
      have hxy : x ∈ S \ B := Finset.mem_sdiff.mpr ⟨hx, hn⟩
      exact (lt_asymm (hc1.2 y hy x hxy)) (hc2.2 y hy x hxy)
  · intro h
    rcases h with h | h
    · subst B
      constructor <;> exact Finset.mem_image.mpr ⟨0, by simp, by simp only [pref, List.take_zero, List.toFinset_nil]⟩
    · subst B
      constructor
      · refine Finset.mem_image.mpr ⟨S.sort.length, by simp, ?_⟩
        change (S.sort.take S.sort.length).toFinset = S
        rw [List.take_length, Finset.sort_toFinset]
      · refine Finset.mem_image.mpr ⟨S.sort.reverse.length, by simp, ?_⟩
        change (S.sort.reverse.take S.sort.reverse.length).toFinset = S
        rw [List.take_length, List.toFinset_reverse, Finset.sort_toFinset]

lemma aux_M2_card_union {α : Type*} [DecidableEq α] (X Y : Finset α) (m : ℕ)
    (hx : X.card = m + 1) (hy : Y.card = m + 1) (hi : (X ∩ Y).card = 2) :
    (X ∪ Y).card = 2 * m := by
  have h := Finset.card_union_add_card_inter X Y
  omega

lemma aux_M2_asc_card : (Chain S.sort).card = S.card + 1 := by
  have h := aux_M2_chain_card S.sort (Finset.sort_nodup S (· ≤ ·))
  rw [Finset.length_sort] at h
  exact h

lemma aux_M2_desc_card : (Chain S.sort.reverse).card = S.card + 1 := by
  have hrev : S.sort.reverse.Nodup := by
    simpa using (Finset.sort_nodup S (· ≤ ·)).reverse
  have h := aux_M2_chain_card S.sort.reverse hrev
  rw [List.length_reverse, Finset.length_sort] at h
  exact h

lemma aux_M2_inter_card (hS : S.Nonempty) : (Chain S.sort ∩ Chain S.sort.reverse).card = 2 := by
  have hn : (∅ : Finset (Fin n)) ≠ S := by
    intro h
    exact hS.ne_empty h.symm
  rw [aux_M2_inter, Finset.card_pair hn]

theorem delta_card (hS : S.Nonempty) : (Delta S).card = 2 * S.card := by
  have h1 : (Chain S.sort).card = S.card + 1 := aux_M2_asc_card (S := S)
  have h2 : (Chain S.sort.reverse).card = S.card + 1 := aux_M2_desc_card (S := S)
  have h3 : (Chain S.sort ∩ Chain S.sort.reverse).card = 2 := aux_M2_inter_card (S := S) hS
  have hc := Finset.card_union_add_card_inter (Chain S.sort) (Chain S.sort.reverse)
  rw [h1, h2, h3] at hc
  have hn : (Chain S.sort ∪ Chain S.sort.reverse).card = 2 * S.card := by omega
  exact hn

lemma aux_M2_interval (ha : a.val = 0) (hb : b.val + 1 = n) :
    Finset.Icc a b = Finset.univ := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_univ, iff_true]
  constructor <;> apply Fin.le_def.mpr <;> omega

lemma aux_M2_positive_cut (ha : a.val = 0) (hb : b.val + 1 = n)
    (hab : a < b) (hc : CutBy (signedRel true (pts n) t) Finset.univ A)
    (haA : a ∈ A) : CutBy (· < ·) Finset.univ A := by
  have hI := aux_M2_interval ha hb
  by_cases hfull : A = Finset.univ
  · subst A
    simp [CutBy]
  · rw [← hI] at hc ⊢
    exact (upper_cut_shape hab (by omega) (by have := b.isLt; omega)
      (by simpa only [hI] using hfull) hc).1 haA

lemma aux_M2_pts_mono : StrictMono (fun i : Fin n => pts n i 0) := by
  intro i j hij
  simpa [pts] using (show (i.val : ℝ) < j.val by exact_mod_cast hij)

lemma aux_M2_positive_to_negative (ha : a.val = 0) (hb : b.val + 1 = n)
    (hab : a < b) (haA : a ∈ A)
    (h : signedEdge true (pts n) Finset.univ A q) :
    signedEdge false (pts n) Finset.univ A q := by
  obtain ⟨t, hp⟩ := h
  have hq := hp.2.1
  obtain ⟨u, hcutA, hcutB⟩ := edge_end_cuts ⟨t, hp⟩
  have hA := aux_M2_positive_cut ha hb hab hcutA haA
  have hB := aux_M2_positive_cut ha hb hab hcutB (Finset.mem_insert_of_mem haA)
  obtain ⟨_, v, _, hv⟩ := extreme_scores (p := pts n) aux_M2_pts_mono
  refine ⟨v, hp.1, hq, ?_, ?_⟩
  · intro i hi
    exact hv (hA.2 i hi q hq)
  · intro j hj
    exact hv (hB.2 q (Finset.mem_insert_self q A) j hj)

theorem recolor_edges (ha : a.val = 0) (hb : b.val + 1 = n) (hab : a < b)
    (hS : S = Finset.univ) :
    (a ∉ insert q A → signedEdge false (pts n) S A q → signedEdge true (pts n) S A q) ∧
    (a ∈ A → signedEdge true (pts n) S A q → signedEdge false (pts n) S A q) := by
  subst S
  constructor
  · intro hnot h
    obtain ⟨t, hp⟩ := h
    have hA := hp.1
    have hq := hp.2.1
    have hc : signedEdge true (pts n) Finset.univ (Finset.univ \ insert q A) q := by
      simpa using (signedEdge_compl (up := false) hA hq).mp ⟨t, hp⟩
    have haC : a ∈ (Finset.univ : Finset (Fin n)) \ insert q A := by simp [hnot]
    have hc' := aux_M2_positive_to_negative ha hb hab haC hc
    have hsub : Finset.univ \ insert q A ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
    have hq' : q ∈ (Finset.univ : Finset (Fin n)) \ (Finset.univ \ insert q A) := by simp
    have hout := (signedEdge_compl (up := false) hsub hq').mp hc'
    have heq : (Finset.univ : Finset (Fin n)) \ insert q (Finset.univ \ insert q A) = A := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or, not_not]
      have hqA : q ∉ A := (Finset.mem_sdiff.mp hq).2
      by_cases hx : x = q <;> simp [hx, hqA]
    rw [heq] at hout
    simpa using hout
  · exact aux_M2_positive_to_negative ha hb hab

end SweepingProblem
