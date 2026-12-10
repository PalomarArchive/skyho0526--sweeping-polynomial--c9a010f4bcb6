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

theorem signedEdge_compl (hA : A ⊆ S) (hq : q ∈ S \ A) :
    signedEdge up p S A q ↔ signedEdge (!up) p S (S \ insert q A) q := by
  have hqS : q ∈ S := (Finset.mem_sdiff.mp hq).1
  have hqA : q ∉ A := (Finset.mem_sdiff.mp hq).2
  have hset : S \ insert q (S \ insert q A) = A := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    have hxq : x = q → x ∉ A := by intro he; subst x; exact hqA
    aesop
  have hrel : ∀ (t : ℝ) x y, signedRel (!up) p t x y ↔ signedRel up p t y x := by
    intro t x y
    cases up <;> simp [signedRel]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rcases ht with ⟨_, _, hl, hr⟩
    refine ⟨Finset.sdiff_subset, ?_, ?_, ?_⟩
    · simp [hqS]
    · intro x hx
      exact (hrel t x q).2 (hr x hx)
    · intro x hx
      rw [hset] at hx
      exact (hrel t q x).2 (hl x hx)
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rcases ht with ⟨_, _, hl, hr⟩
    refine ⟨hA, hq, ?_, ?_⟩
    · intro x hx
      exact (hrel t q x).1 (hr x (by simpa [hset] using hx))
    · intro x hx
      exact (hrel t x q).1 (hl x hx)


lemma aux_M1_reverse_steps (l : List (Fin n)) :
    ∀ (A : Finset (Fin n)), l.Nodup → Disjoint A l.toFinset →
      A ∪ l.toFinset ⊆ S → Steps (signedEdge up p S) A l →
      Steps (signedEdge (!up) p S) (S \ (A ∪ l.toFinset)) l.reverse := by
  induction l with
  | nil => simp [Steps]
  | cons q l ih =>
    intro A hn hd hs hsteps
    have hn' : l.Nodup := (List.nodup_cons.mp hn).2
    have hqnot : q ∉ l := (List.nodup_cons.mp hn).1
    have hqA : q ∉ A := by
      intro h
      have : q ∈ (q :: l).toFinset := by simp
      exact Finset.disjoint_left.mp hd h this
    have hA : A ⊆ S := by
      intro x hx
      exact hs (Finset.mem_union_left _ hx)
    have hqS : q ∈ S := hs (by simp)
    have hd' : Disjoint (insert q A) l.toFinset := by
      apply Finset.disjoint_left.mpr
      intro x hx hxl
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hqnot (List.mem_toFinset.mp hxl)
      · exact Finset.disjoint_left.mp hd hx (by simp [hxl])
    have hs' : insert q A ∪ l.toFinset ⊆ S := by
      intro x hx
      apply hs
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert] at *
      tauto
    have htotal : insert q A ∪ l.toFinset = A ∪ (q :: l).toFinset := by
      ext x
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
      tauto
    have hind := ih (insert q A) hn' hd' hs' hsteps.2
    rw [htotal] at hind
    rw [List.reverse_cons, steps_append]
    refine ⟨hind, ?_⟩
    have hstart : (S \ (A ∪ (q :: l).toFinset)) ∪ l.reverse.toFinset =
        S \ insert q A := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, List.toFinset_cons,
        List.toFinset_reverse, Finset.mem_insert]
      have hxS : x ∈ l.toFinset → x ∈ S := by
        intro hx
        exact hs (by simp [hx])
      have hxA : x ∈ A → x ∉ l.toFinset := fun hx hl => Finset.disjoint_left.mp hd hx (by simp [hl])
      have hxq : x = q → x ∉ l.toFinset := by
        intro he; subst x; simpa using hqnot
      tauto
    rw [hstart]
    exact ⟨(signedEdge_compl hA (Finset.mem_sdiff.mpr ⟨hqS, hqA⟩)).mp hsteps.1, trivial⟩

theorem reverseOrders (up : Bool) :
    Nonempty (PathOrders (signedEdge up p S) S ≃ PathOrders (signedEdge (!up) p S) S) := by
  let rev : ∀ (b : Bool), PathOrders (signedEdge b p S) S →
      PathOrders (signedEdge (!b) p S) S := fun b x =>
    ⟨x.val.reverse, by
      refine ⟨List.nodup_reverse.mpr x.property.1, by simpa using x.property.2.1, ?_⟩
      have h := aux_M1_reverse_steps (p := p) (up := b) (S := S) x.val ∅
        x.property.1 (by simp) (by simpa [x.property.2.1]) x.property.2.2
      simpa [x.property.2.1] using h⟩
  refine ⟨{ toFun := rev up
            invFun := fun x => ⟨x.val.reverse, by
              refine ⟨List.nodup_reverse.mpr x.property.1, by simpa using x.property.2.1, ?_⟩
              have h := aux_M1_reverse_steps (p := p) (up := !up) (S := S) x.val ∅
                x.property.1 (by simp) (by simpa [x.property.2.1]) x.property.2.2
              simpa [x.property.2.1] using h⟩
            left_inv := ?_
            right_inv := ?_ }⟩
  · intro x
    cases up <;> apply Subtype.ext <;> simp [rev]
  · intro x
    cases up <;> apply Subtype.ext <;> simp [rev]

end SweepingProblem
