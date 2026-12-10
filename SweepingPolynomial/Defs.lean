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

public import Mathlib

@[expose] public section

namespace SweepingProblem

abbrev Point := Fin 2 → ℝ

/-- A finite indexed point set has no three distinct collinear points. -/
def GeneralPosition {n : ℕ} (p : Fin n → Point) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    ¬ Collinear ℝ ({p i, p j, p k} : Set Point)

/-- The two portions of the ordering have disjoint convex hulls at every cut. -/
def Sweeping {n : ℕ} (p : Fin n → Point) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : ℕ, 0 < i → i < n →
    Disjoint (convexHull ℝ {x | ∃ j : Fin n, j.val < i ∧ p (σ j) = x})
      (convexHull ℝ {x | ∃ j : Fin n, i ≤ j.val ∧ p (σ j) = x})

/-- Permutations are counted individually. -/
noncomputable def sweepingCount {n : ℕ} (p : Fin n → Point) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin n) // Sweeping p σ}

abbrev Step (n : ℕ) := Finset (Fin n) → Fin n → Prop

def rank {n : ℕ} (i : Fin n) : ℕ :=
  if 2 * i.val < n then 2 * i.val else 2 * (n - 1 - i.val) + 1
def mass (n r : ℕ) : ℤ := (4 * (n : ℤ)) ^ (n - 1 - r)
def height {n : ℕ} (i : Fin n) : ℤ :=
  if rank i % 2 = 0 then mass n (rank i) else -mass n (rank i)
def pts (n : ℕ) (i : Fin n) : Point := ![(i.val : ℝ), (height i : ℝ)]
def score {n : ℕ} (p : Fin n → Point) (t : ℝ) (i : Fin n) : ℝ :=
  p i 1 - t * p i 0
noncomputable def slope {n : ℕ} (p : Fin n → Point) (i j : Fin n) : ℝ :=
  (p j 1 - p i 1) / (p j 0 - p i 0)

def CutBy {n : ℕ} (r : Fin n → Fin n → Prop) (S A : Finset (Fin n)) : Prop :=
  A ⊆ S ∧ ∀ i ∈ A, ∀ j ∈ S \ A, r i j
def PivotBy {n : ℕ} (r : Fin n → Fin n → Prop)
    (S A : Finset (Fin n)) (q : Fin n) : Prop :=
  A ⊆ S ∧ q ∈ S \ A ∧ (∀ i ∈ A, r i q) ∧ (∀ j ∈ S \ insert q A, r q j)
def signedRel {n : ℕ} (up : Bool) (p : Fin n → Point) (t : ℝ) (i j : Fin n) : Prop :=
  if up then score p t i < score p t j else score p t j < score p t i
def signedEdge {n : ℕ} (up : Bool) (p : Fin n → Point) (S : Finset (Fin n)) : Step n :=
  fun A q => ∃ t : ℝ, PivotBy (signedRel up p t) S A q
def mixEdge {n : ℕ} (p : Fin n → Point) (S : Finset (Fin n)) : Step n :=
  fun A q => signedEdge true p S A q ∨ signedEdge false p S A q

def Steps {n : ℕ} (E : Step n) (A : Finset (Fin n)) : List (Fin n) → Prop
  | [] => True
  | q :: l => E A q ∧ Steps E (insert q A) l
def PathOrders {n : ℕ} (E : Step n) (S : Finset (Fin n)) :=
  {l : List (Fin n) // l.Nodup ∧ l.toFinset = S ∧ Steps E ∅ l}
def pref {n : ℕ} (l : List (Fin n)) (k : ℕ) : Finset (Fin n) := (l.take k).toFinset
def dropTo {n : ℕ} (T : Finset (Fin n)) (l : List (Fin n)) : List (Fin n) :=
  l.filter (fun i => decide (i ∈ T))
def Chain {n : ℕ} (l : List (Fin n)) : Finset (Finset (Fin n)) :=
  (Finset.range (l.length + 1)).image (pref l)
def Delta {n : ℕ} (S : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  Chain S.sort ∪ Chain S.sort.reverse
noncomputable def Acount {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  Nat.card (PathOrders (signedEdge true (pts n) S) S)

def linVal (u v : ℝ) (z : Point) : ℝ := u * z 0 + v * z 1
def cutSep {n : ℕ} (p : Fin n → Point) (S A : Finset (Fin n)) : Prop :=
  ∃ u v c : ℝ, (∀ i ∈ A, linVal u v (p i) < c) ∧
    (∀ j ∈ S \ A, c < linVal u v (p j))

end SweepingProblem
