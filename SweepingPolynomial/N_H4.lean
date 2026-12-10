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

@[expose] public section

namespace SweepingProblem

variable {n : ℕ} {p : Fin n → Point} {i j k a b q : Fin n}
  {A D S T : Finset (Fin n)} {E : Step n} {l l₁ l₂ : List (Fin n)}
  {r : ℕ} {t : ℝ} {up : Bool}

theorem slope_between (hx : StrictMono (fun i : Fin n => p i 0)) (hij : i < j) (hjk : j < k) :
    (slope p i j < slope p j k → slope p i j < slope p i k ∧ slope p i k < slope p j k) ∧
    (slope p j k < slope p i j → slope p j k < slope p i k ∧ slope p i k < slope p i j) := by
  have h₁ : 0 < p j 0 - p i 0 := sub_pos.mpr (hx hij)
  have h₂ : 0 < p k 0 - p j 0 := sub_pos.mpr (hx hjk)
  have h₃ : 0 < p k 0 - p i 0 := sub_pos.mpr (hx (lt_trans hij hjk))
  have e : slope p i k * (p k 0 - p i 0) =
      slope p i j * (p j 0 - p i 0) + slope p j k * (p k 0 - p j 0) := by
    unfold slope
    field_simp
    <;> ring
  constructor <;> intro h <;> constructor <;>
    nlinarith [mul_pos (sub_pos.mpr h) h₁, mul_pos (sub_pos.mpr h) h₂]

lemma aux_H4_left (hn : 2 ≤ n) {x y z : Fin n} (hxy : x < y) (hyz : y < z)
    (hrxy : rank x < rank y) (hrxz : rank x < rank z) :
    slope (pts n) x y < slope (pts n) x z := by
  have h := slope_block_order hn hxy hyz (show min (rank x) (rank y) < min (rank y) (rank z) by omega)
  exact ((slope_between (pts_injective n).1 hxy hyz).1 h).1

lemma aux_H4_right (hn : 2 ≤ n) {x y z : Fin n} (hxy : x < y) (hyz : y < z)
    (hrzx : rank z < rank x) (hrzy : rank z < rank y) :
    slope (pts n) y z < slope (pts n) x z := by
  have h := slope_block_order hn hyz hxy (show min (rank y) (rank z) < min (rank x) (rank y) by omega)
  exact ((slope_between (pts_injective n).1 hxy hyz).2 h).1

theorem slopes_distinct (hn : 2 ≤ n) :
    Set.InjOn (fun ij : Fin n × Fin n => slope (pts n) ij.1 ij.2) {ij | ij.1 < ij.2} := by
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
  change a < b at hab
  change c < d at hcd
  change slope (pts n) a b = slope (pts n) c d at heq
  have hm : min (rank a) (rank b) = min (rank c) (rank d) := by
    rcases lt_trichotomy (min (rank a) (rank b)) (min (rank c) (rank d)) with h | h | h
    · exact False.elim (ne_of_lt (slope_block_order hn hab hcd h) heq)
    · exact h
    · exact False.elim (ne_of_gt (slope_block_order hn hcd hab h) heq)
  have habr : rank a ≠ rank b := fun h => (ne_of_lt hab) (rank_spec.1 h)
  have hcdr : rank c ≠ rank d := fun h => (ne_of_lt hcd) (rank_spec.1 h)
  rcases lt_or_gt_of_ne habr with habr | habr <;>
    rcases lt_or_gt_of_ne hcdr with hcdr | hcdr
  · have hac : a = c := rank_spec.1 (by omega)
    subst c
    have hbd : b = d := by
      rcases lt_trichotomy b d with h | h | h
      · exact False.elim (ne_of_lt (aux_H4_left hn hab h habr hcdr) heq)
      · exact h
      · exact False.elim (ne_of_gt (aux_H4_left hn hcd h hcdr habr) heq)
    subst d
    rfl
  · have had : a = d := rank_spec.1 (by omega)
    subst d
    have hpar₁ := rank_spec.2.2 a b habr
    have hpar₂ := rank_spec.2.2 a c hcdr
    by_cases hp : rank a % 2 = 0
    · exact False.elim ((not_lt_of_ge (le_of_lt (hpar₂.1 hp))) hcd)
    · exact False.elim ((not_lt_of_ge (le_of_lt (hpar₁.2 hp))) hab)
  · have hbc : b = c := rank_spec.1 (by omega)
    subst c
    have hpar₁ := rank_spec.2.2 b a habr
    have hpar₂ := rank_spec.2.2 b d hcdr
    by_cases hp : rank b % 2 = 0
    · exact False.elim ((not_lt_of_ge (le_of_lt (hpar₁.1 hp))) hab)
    · exact False.elim ((not_lt_of_ge (le_of_lt (hpar₂.2 hp))) hcd)
  · have hbd : b = d := rank_spec.1 (by omega)
    subst d
    have hac : a = c := by
      rcases lt_trichotomy a c with h | h | h
      · exact False.elim (ne_of_gt (aux_H4_right hn h hcd habr hcdr) heq)
      · exact h
      · exact False.elim (ne_of_lt (aux_H4_right hn h hab hcdr habr) heq)
    subst c
    rfl

end SweepingProblem
