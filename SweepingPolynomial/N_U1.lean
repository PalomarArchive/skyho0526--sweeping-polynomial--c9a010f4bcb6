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
public import SweepingPolynomial.N_G4
public import SweepingPolynomial.N_H1
public import SweepingPolynomial.N_H3
public import SweepingPolynomial.N_H4

@[expose] public section

namespace SweepingProblem

variable {n : ℕ} {p : Fin n → Point} {i j k a b q : Fin n}
  {A D S T : Finset (Fin n)} {E : Step n} {l l₁ l₂ : List (Fin n)}
  {r : ℕ} {t : ℝ} {up : Bool}

lemma aux_U1_slopes (hab : a < b) (hsym : a.val + b.val + 1 = n) (hn : 2 ≤ n)
    {x : Fin n} (hax : a < x) (hxb : x < b) :
    slope (pts n) a x < slope (pts n) a b ∧
      slope (pts n) a b < slope (pts n) x b := by
  have hr := rank_endpoints hab hsym
  have hx : rank b < rank x := hr.2.2 x (Finset.mem_Ioo.mpr ⟨hax, hxb⟩)
  have h : slope (pts n) a x < slope (pts n) x b := by
    apply slope_block_order hn hax hxb
    rw [min_eq_left (by omega : rank a ≤ rank x), min_eq_right (by omega : rank b ≤ rank x)]
    omega
  exact (slope_between (pts_injective n).1 hax hxb).1 h

lemma aux_U1_inversion (hab : a < b) (hsym : a.val + b.val + 1 = n) (hn : 2 ≤ n)
    {x y : Fin n} (hax : a < x) (hxy : x < y) (hyb : y < b) :
    slope (pts n) y b < slope (pts n) x y := by
  have hr := rank_endpoints hab hsym
  have hx : rank b < rank x := hr.2.2 x (Finset.mem_Ioo.mpr ⟨hax, lt_trans hxy hyb⟩)
  have hy : rank b < rank y := hr.2.2 y (Finset.mem_Ioo.mpr ⟨lt_trans hax hxy, hyb⟩)
  apply slope_block_order hn hyb hxy
  rw [min_eq_right (by omega : rank b ≤ rank y)]
  exact lt_min hx hy

lemma aux_U1_endpoints (hab : a < b) (hsym : a.val + b.val + 1 = n) (hn : 2 ≤ n)
    (hA : A ≠ Finset.Icc a b)
    (hc : CutBy (signedRel true (pts n) t) (Finset.Icc a b) A) :
    ¬ (a ∈ A ∧ b ∈ A) := by
  intro ⟨ha, hb⟩
  have hex : ∃ x ∈ Finset.Icc a b, x ∉ A := by
    by_contra h
    push Not at h
    apply hA
    exact Finset.Subset.antisymm hc.1 h
  obtain ⟨x, hx, hxA⟩ := hex
  have hax : a < x := lt_of_le_of_ne (Finset.mem_Icc.mp hx).1 (by intro h; subst x; exact hxA ha)
  have hxb : x < b := lt_of_le_of_ne (Finset.mem_Icc.mp hx).2 (by intro h; subst x; exact hxA hb)
  have hs := aux_U1_slopes hab hsym hn hax hxb
  have h1 := hc.2 a ha x (Finset.mem_sdiff.mpr ⟨hx, hxA⟩)
  have h2 := hc.2 b hb x (Finset.mem_sdiff.mpr ⟨hx, hxA⟩)
  change score (pts n) t a < score (pts n) t x at h1
  change score (pts n) t b < score (pts n) t x at h2
  have ht1 := ((score_sign (pts_injective n).1 hax t).1).mp h1
  have ht2 := ((score_sign (pts_injective n).1 hxb t).2).mp h2
  linarith

theorem upper_cut_shape (hab : a < b) (hsym : a.val + b.val + 1 = n) (hn : 2 ≤ n)
    (hA : A ≠ Finset.Icc a b)
    (hc : CutBy (signedRel true (pts n) t) (Finset.Icc a b) A) :
    (a ∈ A → CutBy (· < ·) (Finset.Icc a b) A) ∧
    (a ∉ A → b ∉ A → CutBy (· < ·) (Finset.Ioo a b) A) ∧
    ¬ (a ∈ A ∧ b ∈ A) := by
  have he := aux_U1_endpoints hab hsym hn hA hc
  have hsorted : ∀ x ∈ A, ∀ y ∈ Finset.Icc a b \ A, a < y → y < x → b ∈ A := by
    intro x hx y hy hay hyx
    have hxS := hc.1 hx
    have hyS := (Finset.mem_sdiff.mp hy).1
    by_cases hxb : x = b
    · simpa [hxb] using hx
    · have hxb' : x < b := lt_of_le_of_ne (Finset.mem_Icc.mp hxS).2 hxb
      have hsl := aux_U1_inversion hab hsym hn hay hyx hxb'
      have hcomp := hc.2 x hx y hy
      change score (pts n) t x < score (pts n) t y at hcomp
      have ht := ((score_sign (pts_injective n).1 hyx t).2).mp hcomp
      have hbx : score (pts n) t b < score (pts n) t x :=
        ((score_sign (pts_injective n).1 hxb' t).2).mpr (lt_trans hsl ht)
      by_contra hb
      have hcb := hc.2 x hx b (Finset.mem_sdiff.mpr ⟨Finset.right_mem_Icc.mpr (le_of_lt hab), hb⟩)
      change score (pts n) t x < score (pts n) t b at hcb
      linarith
  refine ⟨?_, ?_, he⟩
  · intro ha
    refine ⟨hc.1, ?_⟩
    intro x hx y hy
    by_contra h
    have hne : y ≠ x := by intro h; subst y; exact (Finset.mem_sdiff.mp hy).2 hx
    have hyx : y < x := lt_of_le_of_ne (le_of_not_gt h) hne
    have hay : a < y := lt_of_le_of_ne (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hy).1).1 (by
      intro h; subst y; exact (Finset.mem_sdiff.mp hy).2 ha)
    exact he ⟨ha, hsorted x hx y hy hay hyx⟩
  · intro ha hb
    have hsub : A ⊆ Finset.Ioo a b := by
      intro x hx
      have h := Finset.mem_Icc.mp (hc.1 hx)
      exact Finset.mem_Ioo.mpr ⟨lt_of_le_of_ne h.1 (by intro heq; subst x; exact ha hx),
        lt_of_le_of_ne h.2 (by intro heq; subst x; exact hb hx)⟩
    refine ⟨hsub, ?_⟩
    intro x hx y hy
    by_contra h
    have hyA := (Finset.mem_sdiff.mp hy).2
    have hyS : y ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨le_of_lt (Finset.mem_Ioo.mp (Finset.mem_sdiff.mp hy).1).1, le_of_lt (Finset.mem_Ioo.mp (Finset.mem_sdiff.mp hy).1).2⟩
    have hne : y ≠ x := by intro h; subst y; exact hyA hx
    have hyx : y < x := lt_of_le_of_ne (le_of_not_gt h) hne
    exact hb (hsorted x hx y (Finset.mem_sdiff.mpr ⟨hyS, hyA⟩) (Finset.mem_Ioo.mp (Finset.mem_sdiff.mp hy).1).1 hyx)

lemma aux_U1_trans (hij : signedRel up p t i j) (hjk : signedRel up p t j k) :
    signedRel up p t i k := by
  cases up with
  | false => exact lt_trans hjk hij
  | true => exact lt_trans hij hjk

theorem edge_end_cuts (h : signedEdge up p S A q) :
    ∃ t : ℝ, CutBy (signedRel up p t) S A ∧ CutBy (signedRel up p t) S (insert q A) := by
  obtain ⟨t, hsub, hq, hl, hr⟩ := h
  refine ⟨t, ⟨hsub, ?_⟩, ⟨?_, ?_⟩⟩
  · intro i hi j hj
    by_cases hjq : j = q
    · subst j; exact hl i hi
    · have hj' : j ∈ S \ insert q A := by
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hj).1, by
          simp only [Finset.mem_insert, not_or]; exact ⟨hjq, (Finset.mem_sdiff.mp hj).2⟩⟩
      exact aux_U1_trans (hl i hi) (hr j hj')
  · exact Finset.insert_subset ((Finset.mem_sdiff.mp hq).1) hsub
  · intro i hi j hj
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hr j hj
    · exact aux_U1_trans (hl i hi) (hr j hj)

end SweepingProblem
