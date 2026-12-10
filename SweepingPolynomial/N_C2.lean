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

theorem pathOrders_finite : Finite (PathOrders E S) := by
  classical
  exact Finite.of_injective (fun x : PathOrders E S => (⟨x.1, x.2.1⟩ : {l : List (Fin n) // l.Nodup}))
    (fun x y h => Subtype.ext (congrArg (fun z : {l : List (Fin n) // l.Nodup} => z.val) h))

theorem permListEquiv (n : ℕ) :
    Nonempty (Equiv.Perm (Fin n) ≃ {l : List (Fin n) // l.Nodup ∧ l.toFinset = Finset.univ}) := by
  classical
  let f : Equiv.Perm (Fin n) → {l : List (Fin n) // l.Nodup ∧ l.toFinset = Finset.univ} :=
    fun σ => ⟨List.ofFn σ, List.nodup_ofFn.mpr σ.injective, by
      ext x
      simp only [List.mem_toFinset, Finset.mem_univ, iff_true, List.mem_ofFn]
      exact σ.surjective x⟩
  apply Nonempty.intro (Equiv.ofBijective f ?_)
  constructor
  · intro σ τ h
    apply Equiv.ext
    have hh : List.ofFn (fun i => σ i) = List.ofFn (fun i => τ i) := congrArg Subtype.val h
    exact congrFun (List.ofFn_injective hh)
  · intro ⟨l, hnodup, huniv⟩
    have hlen : l.length = n := by
      have h := List.toFinset_card_of_nodup hnodup
      rw [huniv, Finset.card_univ, Fintype.card_fin] at h
      exact h.symm
    have hall : ∀ x : Fin n, x ∈ l := by
      intro x
      have : x ∈ l.toFinset := by rw [huniv]; exact Finset.mem_univ x
      simpa using this
    let σ : Equiv.Perm (Fin n) := (finCongr hlen.symm).trans (hnodup.getEquivOfForallMemList l hall)
    refine ⟨σ, Subtype.ext ?_⟩
    apply List.ext_get
    · simp [f, hlen]
    · intro i hi₁ hi₂
      simp [f, σ, List.getElem_ofFn]

end SweepingProblem
