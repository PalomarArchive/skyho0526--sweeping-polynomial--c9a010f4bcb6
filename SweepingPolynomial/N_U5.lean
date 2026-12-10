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
public import SweepingPolynomial.N_U4

@[expose] public section

namespace SweepingProblem

variable {n : ℕ} {p : Fin n → Point} {i j k a b q : Fin n}
  {A D S T : Finset (Fin n)} {E : Step n} {l l₁ l₂ : List (Fin n)}
  {r : ℕ} {t : ℝ} {up : Bool}

lemma aux_U5_factorial (S : Finset (Fin n)) : Acount S ≤ S.card.factorial := by
  classical
  let L := S.sort
  let F := L.permutations.toFinset
  let f : PathOrders (signedEdge true (pts n) S) S → F := fun x =>
    ⟨x.val, by
      apply List.mem_toFinset.mpr
      apply List.mem_permutations.mpr
      apply (List.perm_ext_iff_of_nodup x.property.1 (Finset.sort_nodup S (· ≤ ·))).2
      intro y
      simpa [L, ← List.mem_toFinset, x.property.2]⟩
  have h := Nat.card_le_card_of_injective f (by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : F => z.val) h)
  have hF : Nat.card F = F.card := by simp
  calc
    Acount S ≤ Nat.card F := h
    _ = F.card := hF
    _ ≤ L.permutations.length := List.toFinset_card_le _
    _ = S.card.factorial := by simp [L, List.length_permutations]

lemma aux_U5_ind (m : ℕ) : ∀ (a b : Fin n), (Finset.Icc a b).card = m →
    a ≤ b → a.val + b.val + 1 = n →
    Acount (Finset.Icc a b) ≤ m ^ 2 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a b hm hab hsym
    by_cases hsmall : m ≤ 2
    · have hfac := aux_U5_factorial (Finset.Icc a b)
      rw [hm] at hfac
      have hpos : 0 < m := by
        have : a ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨le_rfl, hab⟩
        have := Finset.card_pos.mpr ⟨a, this⟩
        omega
      interval_cases m <;> norm_num [Nat.factorial] at * <;> omega
    · have hm3 : 3 ≤ (Finset.Icc a b).card := by omega
      have hcard := Fin.card_Icc a b
      have habv : a.val ≤ b.val := hab
      have hn : a.val + 1 < n := by have := b.isLt; omega
      have hb : 0 < b.val := by omega
      let a' : Fin n := ⟨a.val + 1, hn⟩
      let b' : Fin n := ⟨b.val - 1, by have := b.isLt; omega⟩
      have hab' : a' ≤ b' := by change a.val + 1 ≤ b.val - 1; omega
      have hsym' : a'.val + b'.val + 1 = n := by dsimp [a', b']; omega
      have hI : Finset.Ioo a b = Finset.Icc a' b' := by
        ext x
        simp only [Finset.mem_Ioo, Finset.mem_Icc, Fin.lt_def, Fin.le_def]
        dsimp [a', b']
        omega
      have hJ : (Finset.Ioo a b).card = m - 2 := by
        rw [Finset.card_Ioo_eq_card_Icc_sub_two, hm]
      have hind : Acount (Finset.Ioo a b) ≤ (m - 2)^2 := by
        rw [hI] at hJ ⊢
        exact ih (m - 2) (by omega) a' b' hJ hab' hsym'
      letI := pathOrders_finite (E := signedEdge true (pts n) (Finset.Icc a b)) (S := Finset.Icc a b)
      letI := pathOrders_finite (E := signedEdge true (pts n) (Finset.Ioo a b)) (S := Finset.Ioo a b)
      obtain ⟨f⟩ := upper_encode_three_cases hab hsym hm3
      have hc := Nat.card_le_card_of_injective f f.injective
      change Acount (Finset.Icc a b) ≤ _ at hc
      rw [Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_fin] at hc
      change Acount (Finset.Icc a b) ≤ _ at hc
      rw [hm] at hc
      change Acount (Finset.Icc a b) ≤ (m - 1) + (Acount (Finset.Ioo a b) + (m - 2)) at hc
      have h1 : m - 1 + 1 = m := by omega
      have h2 : m - 2 + 2 = m := by omega
      nlinarith

theorem upper_count_le_square (hab : a ≤ b) (hsym : a.val + b.val + 1 = n) :
    Acount (Finset.Icc a b) ≤ (Finset.Icc a b).card ^ 2 := by
  exact aux_U5_ind _ a b rfl hab hsym

end SweepingProblem
