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
public import SweepingPolynomial.N_C2
public import SweepingPolynomial.N_M1
public import SweepingPolynomial.N_M2
public import SweepingPolynomial.N_M4

@[expose] public section

namespace SweepingProblem

variable {n : ℕ} {p : Fin n → Point} {i j k a b q : Fin n}
  {A D S T : Finset (Fin n)} {E : Step n} {l l₁ l₂ : List (Fin n)}
  {r : ℕ} {t : ℝ} {up : Bool}

theorem mixed_count_le (hn : 2 ≤ n) :
    let S : Finset (Fin n) := Finset.univ
    Nat.card (PathOrders (mixEdge (pts n) S) S) ≤ 2 * n * (Acount S) ^ 2 := by
  classical
  let S : Finset (Fin n) := Finset.univ
  letI : Finite (PathOrders (signedEdge true (pts n) S) S) := pathOrders_finite
  letI : Finite (PathOrders (signedEdge false (pts n) S) S) := pathOrders_finite
  obtain ⟨f⟩ := encode_mixed hn
  have hc := Nat.card_le_card_of_injective f f.injective
  have he : Nat.card (PathOrders (signedEdge false (pts n) S) S) = Acount S := by
    have h := Nat.card_congr (Classical.choice (reverseOrders (p := pts n) (S := S) true))
    simpa [Acount] using h.symm
  have hd : Nat.card {D : Finset (Fin n) // D ∈ Delta S} = 2 * n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, delta_card]
    · simp [S]
    · exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [Nat.card_prod, Nat.card_prod, hd, he] at hc
  change Nat.card (PathOrders (mixEdge (pts n) S) S) ≤ 2 * n * Acount S ^ 2
  simpa [Acount, pow_two, Nat.mul_assoc] using hc

end SweepingProblem
