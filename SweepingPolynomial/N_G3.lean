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

@[expose] public section

namespace SweepingProblem

variable {n : ℕ} {p : Fin n → Point} {i j k a b q : Fin n}
  {A D S T : Finset (Fin n)} {E : Step n} {l l₁ l₂ : List (Fin n)}
  {r : ℕ} {t : ℝ} {up : Bool}

theorem pivot_of_two_cuts (hA : A ⊆ S) (hq : q ∈ S \ A)
    (h₀ : cutSep p S A) (h₁ : cutSep p S (insert q A)) :
    ∃ u v : ℝ, PivotBy (fun i j => linVal u v (p i) < linVal u v (p j)) S A q := by
  obtain ⟨u₀, v₀, c₀, ha₀, hb₀⟩ := h₀
  obtain ⟨u₁, v₁, c₁, ha₁, hb₁⟩ := h₁
  let α := c₁ - linVal u₁ v₁ (p q)
  let β := linVal u₀ v₀ (p q) - c₀
  have hα : 0 < α := sub_pos.mpr (ha₁ q (Finset.mem_insert_self q A))
  have hβ : 0 < β := sub_pos.mpr (hb₀ q hq)
  have comb (z : Point) :
      linVal (α * u₀ + β * u₁) (α * v₀ + β * v₁) z =
        α * linVal u₀ v₀ z + β * linVal u₁ v₁ z := by
    simp only [linVal]
    ring
  refine ⟨α * u₀ + β * u₁, α * v₀ + β * v₁, hA, hq, ?_, ?_⟩
  · intro x hx
    have hx₀ := ha₀ x hx
    have hx₁ := ha₁ x (Finset.mem_insert_of_mem hx)
    rw [comb, comb]
    have hmul₀ := mul_lt_mul_of_pos_left hx₀ hα
    have hmul₁ := mul_lt_mul_of_pos_left hx₁ hβ
    dsimp [α, β] at *
    nlinarith
  · intro x hx
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
    have hxnot : x ∉ insert q A := (Finset.mem_sdiff.mp hx).2
    have hxA : x ∉ A := by
      intro hxA
      exact hxnot (Finset.mem_insert_of_mem hxA)
    have hx₀ := hb₀ x (Finset.mem_sdiff.mpr ⟨hxS, hxA⟩)
    have hx₁ := hb₁ x hx
    rw [comb, comb]
    have hmul₀ := mul_lt_mul_of_pos_left hx₀ hα
    have hmul₁ := mul_lt_mul_of_pos_left hx₁ hβ
    dsimp [α, β] at *
    nlinarith

lemma aux_G3_threshold (f : Fin n → ℝ) (B : Finset (Fin n)) (q : Fin n)
    (h : ∀ x ∈ B, f x < f q) : ∃ c : ℝ, (∀ x ∈ B, f x < c) ∧ c < f q := by
  classical
  by_cases hB : B.Nonempty
  · obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image B f hB
    refine ⟨(f x + f q) / 2, ?_, ?_⟩
    · intro y hy
      have := hmax y hy
      have := h x hx
      linarith
    · have := h x hx
      linarith
  · refine ⟨f q - 1, ?_, by linarith⟩
    intro x hx
    exact (hB ⟨x, hx⟩).elim

theorem pivot_to_cuts {u v : ℝ}
    (h : PivotBy (fun i j => linVal u v (p i) < linVal u v (p j)) S A q) :
    cutSep p S A ∧ cutSep p S (insert q A) := by
  rcases h with ⟨hA, hq, hleft, hright⟩
  let f : Fin n → ℝ := fun i => linVal u v (p i)
  obtain ⟨c₀, hc₀, hc₀q⟩ := aux_G3_threshold f A q hleft
  have hr : ∀ x ∈ S \ insert q A, -f x < -f q := by
    intro x hx
    have := hright x hx
    dsimp [f]
    linarith
  obtain ⟨d, hd, hdq⟩ := aux_G3_threshold (fun x => -f x) (S \ insert q A) q hr
  refine ⟨⟨u, v, c₀, hc₀, ?_⟩, ⟨u, v, -d, ?_, ?_⟩⟩
  · intro x hx
    by_cases hxq : x = q
    · subst x
      exact hc₀q
    · have hx' : x ∈ S \ insert q A := by
        simp only [Finset.mem_sdiff, Finset.mem_insert] at hx ⊢
        exact ⟨hx.1, fun h => h.elim hxq hx.2⟩
      have := hright x hx'
      dsimp [f] at hc₀q
      linarith
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · dsimp [f] at hdq
      linarith
    · have := hleft x hx
      dsimp [f] at hdq
      linarith
  · intro x hx
    have := hd x hx
    dsimp [f] at this
    linarith

end SweepingProblem
