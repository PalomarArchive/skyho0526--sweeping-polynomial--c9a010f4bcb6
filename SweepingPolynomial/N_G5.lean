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
public import SweepingPolynomial.N_G2
public import SweepingPolynomial.N_G3
public import SweepingPolynomial.N_G4

@[expose] public section

namespace SweepingProblem

variable {n : ℕ} {p : Fin n → Point} {i j k a b q : Fin n}
  {A D S T : Finset (Fin n)} {E : Step n} {l l₁ l₂ : List (Fin n)}
  {r : ℕ} {t : ℝ} {up : Bool}

lemma aux_G5_mono {r s : Fin n → Fin n → Prop}
    (h : PivotBy r S A q) (hs : ∀ i j, r i j → s i j) : PivotBy s S A q := by
  rcases h with ⟨hA, hq, hleft, hright⟩
  exact ⟨hA, hq, fun i hi => hs i q (hleft i hi),
    fun j hj => hs q j (hright j hj)⟩

theorem normalize_pivot (hx : StrictMono (fun i : Fin n => p i 0)) :
    (∃ u v : ℝ, PivotBy (fun i j => linVal u v (p i) < linVal u v (p j)) S A q) ↔
      mixEdge p S A q := by
  constructor
  · rintro ⟨u, v, h⟩
    rcases lt_trichotomy v 0 with hv | hv | hv
    · right
      refine ⟨-u / v, aux_G5_mono h ?_⟩
      intro i j hij
      simp only [signedRel, Bool.false_eq_true, ↓reduceIte, score, linVal] 
      have heq (i : Fin n) : v * (p i 1 - (-u / v) * p i 0) = u * p i 0 + v * p i 1 := by
        field_simp [ne_of_lt hv]
        <;> ring
      have hh := hij
      simp only [linVal] at hh
      rw [← heq i, ← heq j] at hh
      exact (mul_lt_mul_left_of_neg hv).mp hh
    · subst v
      rcases lt_trichotomy u 0 with hu | hu | hu
      · obtain ⟨_, thi, _, hanti⟩ := extreme_scores hx
        left
        refine ⟨thi, aux_G5_mono h ?_⟩
        intro i j hij
        simp only [linVal, mul_zero, zero_mul, add_zero] at hij
        have hp : p j 0 < p i 0 := (mul_lt_mul_left_of_neg hu).mp hij
        have hji : j < i := (hx.lt_iff_lt).mp hp
        simpa [signedRel] using hanti hji
      · subst u
        obtain ⟨tlo, _, hmono, _⟩ := extreme_scores hx
        left
        refine ⟨tlo, aux_G5_mono h ?_⟩
        intro i j hij
        simp [linVal] at hij
      · obtain ⟨tlo, _, hmono, _⟩ := extreme_scores hx
        left
        refine ⟨tlo, aux_G5_mono h ?_⟩
        intro i j hij
        simp only [linVal, mul_zero, zero_mul, add_zero] at hij
        have hp : p i 0 < p j 0 := (mul_lt_mul_iff_right₀ hu).mp hij
        have hij' : i < j := (hx.lt_iff_lt).mp hp
        simpa [signedRel] using hmono hij'
    · left
      refine ⟨-u / v, aux_G5_mono h ?_⟩
      intro i j hij
      simp only [signedRel, ↓reduceIte, score, linVal]
      have heq (i : Fin n) : v * (p i 1 - (-u / v) * p i 0) = u * p i 0 + v * p i 1 := by
        field_simp [ne_of_gt hv]
        <;> ring
      have hh := hij
      simp only [linVal] at hh
      rw [← heq i, ← heq j] at hh
      exact (mul_lt_mul_iff_right₀ hv).mp hh
  · rintro (⟨t, h⟩ | ⟨t, h⟩)
    · refine ⟨-t, 1, aux_G5_mono h ?_⟩
      intro i j hij
      simp only [signedRel, ↓reduceIte, score] at hij
      simp only [linVal]
      linarith only [hij]
    · refine ⟨t, -1, aux_G5_mono h ?_⟩
      intro i j hij
      simp only [signedRel, Bool.false_eq_true, ↓reduceIte, score] at hij
      simp only [linVal]
      linarith only [hij]

lemma aux_G5_pref (σ : Equiv.Perm (Fin n)) (k : ℕ) (x : Fin n) :
    x ∈ pref (List.ofFn (fun i => σ i)) k ↔ (σ.symm x).val < k := by
  simp only [pref, List.mem_toFinset, List.mem_take_iff_getElem, List.length_ofFn]
  constructor
  · rintro ⟨j, hj, he⟩
    have he' : σ ⟨j, (lt_min_iff.mp hj).2⟩ = x := by simpa using he
    have : (σ.symm x).val = j := by rw [← he']; simp
    omega
  · intro hk
    refine ⟨(σ.symm x).val, ?_, ?_⟩
    · exact lt_min hk (σ.symm x).isLt
    · simp

lemma aux_G5_pref_succ (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    pref (List.ofFn (fun i => σ i)) (k.val + 1) =
      insert (σ k) (pref (List.ofFn (fun i => σ i)) k.val) := by
  ext x
  simp only [aux_G5_pref, Finset.mem_insert]
  constructor
  · intro h
    by_cases he : σ.symm x = k
    · left
      have := congrArg σ he
      simpa using this
    · right
      have : (σ.symm x).val ≠ k.val := fun h => he (Fin.ext h)
      omega
  · rintro (rfl | h)
    · simp
    · omega

lemma aux_G5_cut (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    Disjoint (convexHull ℝ {x | ∃ j : Fin n, j.val < k ∧ p (σ j) = x})
      (convexHull ℝ {x | ∃ j : Fin n, k ≤ j.val ∧ p (σ j) = x}) ↔
      cutSep p Finset.univ (pref (List.ofFn (fun i => σ i)) k) := by
  rw [← hullDisjoint_iff_cutSep]
  have h₁ : {x | ∃ j : Fin n, j.val < k ∧ p (σ j) = x} =
      p '' (pref (List.ofFn (fun i => σ i)) k : Set (Fin n)) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, aux_G5_pref]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨σ j, by simpa using hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨σ.symm j, hj, by simp⟩
  have h₂ : {x | ∃ j : Fin n, k ≤ j.val ∧ p (σ j) = x} =
      p '' ((Finset.univ \ pref (List.ofFn (fun i => σ i)) k : Finset (Fin n)) : Set (Fin n)) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, Finset.mem_sdiff,
      Finset.mem_univ, true_and, aux_G5_pref, not_lt]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨σ j, by simpa using hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨σ.symm j, hj, by simp⟩
  rw [h₁, h₂]

lemma aux_G5_all_cuts (σ : Equiv.Perm (Fin n)) (h : Sweeping p σ)
    (k : ℕ) (hk : k ≤ n) :
    cutSep p Finset.univ (pref (List.ofFn (fun i => σ i)) k) := by
  by_cases h0 : k = 0
  · subst k
    refine ⟨0, 0, -1, ?_, ?_⟩
    · intro i hi
      simp [aux_G5_pref] at hi
    · intro i hi
      simp [linVal]
  by_cases hn : k = n
  · subst k
    refine ⟨0, 0, 1, ?_, ?_⟩
    · intro i hi
      simp [linVal]
    · intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, aux_G5_pref] at hi
      exact (hi (σ.symm i).isLt).elim
  exact (aux_G5_cut σ k).mp (h k (Nat.pos_of_ne_zero h0) (lt_of_le_of_ne hk hn))

theorem sweeping_iff_steps (hx : StrictMono (fun i : Fin n => p i 0))
    (σ : Equiv.Perm (Fin n)) :
    Sweeping p σ ↔ Steps (mixEdge p Finset.univ) ∅ (List.ofFn (fun i => σ i)) := by
  rw [steps_iff_prefix]
  simp only [List.length_ofFn, Finset.empty_union, List.get_eq_getElem, List.getElem_ofFn]
  constructor
  · intro h k
    have hk : k.val < n := by simpa using k.isLt
    apply (normalize_pivot hx).mp
    apply pivot_of_two_cuts (Finset.subset_univ _) 
    · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, aux_G5_pref]
      simp
    · exact aux_G5_all_cuts σ h k.val (Nat.le_of_lt hk)
    · rw [← aux_G5_pref_succ σ ⟨k.val, hk⟩]
      exact aux_G5_all_cuts σ h (k.val + 1) hk
  · intro h k h0 hk
    apply (aux_G5_cut σ k).mpr
    have hp := (normalize_pivot hx).mpr (h ⟨k, by simpa using hk⟩)
    obtain ⟨u, v, hp⟩ := hp
    exact (pivot_to_cuts hp).1

theorem sweepingCount_eq_paths (hx : StrictMono (fun i : Fin n => p i 0)) :
    sweepingCount p = Nat.card (PathOrders (mixEdge p Finset.univ) Finset.univ) := by
  classical
  let F : Equiv.Perm (Fin n) → {l : List (Fin n) // l.Nodup ∧ l.toFinset = Finset.univ} :=
    fun σ => ⟨List.ofFn (fun i => σ i), List.nodup_ofFn.mpr σ.injective, by
      ext x
      simp only [List.mem_toFinset, Finset.mem_univ, iff_true, List.mem_ofFn]
      exact ⟨σ.symm x, σ.apply_symm_apply x⟩⟩
  have hFi : Function.Injective F := by
    intro σ τ h
    apply Equiv.ext
    intro i
    have he : (fun i => σ i) = (fun i => τ i) := List.ofFn_injective (congrArg Subtype.val h)
    exact congrFun he i
  let e := Classical.choice (permListEquiv n)
  letI : Fintype {l : List (Fin n) // l.Nodup ∧ l.toFinset = Finset.univ} :=
    Fintype.ofEquiv (Equiv.Perm (Fin n)) e
  have hFs : Function.Surjective F := (Finite.injective_iff_surjective_of_equiv e).mp hFi
  let f : {σ : Equiv.Perm (Fin n) // Sweeping p σ} →
      PathOrders (mixEdge p Finset.univ) Finset.univ := fun σ =>
    ⟨(F σ.val).val, (F σ.val).property.1, (F σ.val).property.2,
      (sweeping_iff_steps hx σ.val).mp σ.property⟩
  have hfi : Function.Injective f := by
    intro σ τ h
    apply Subtype.ext
    apply hFi
    apply Subtype.ext
    change (f σ).val = (f τ).val
    exact congrArg Subtype.val h
  have hfs : Function.Surjective f := by
    intro l
    obtain ⟨σ, hσ⟩ := hFs ⟨l.val, l.property.1, l.property.2.1⟩
    have hl : (List.ofFn (fun i => σ i)) = l.val := congrArg Subtype.val hσ
    have hs : Sweeping p σ := (sweeping_iff_steps hx σ).mpr (by rw [hl]; exact l.property.2.2)
    exact ⟨⟨σ, hs⟩, Subtype.ext hl⟩
  exact Nat.card_congr (Equiv.ofBijective f ⟨hfi, hfs⟩)

end SweepingProblem
