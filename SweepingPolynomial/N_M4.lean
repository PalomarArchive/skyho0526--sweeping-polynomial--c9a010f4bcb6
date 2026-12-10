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
public import SweepingPolynomial.N_C3
public import SweepingPolynomial.N_M2
public import SweepingPolynomial.N_M3

@[expose] public section

namespace SweepingProblem

variable {n : ℕ} {p : Fin n → Point} {i j k a b q : Fin n}
  {A D S T : Finset (Fin n)} {E : Step n} {l l₁ l₂ : List (Fin n)}
  {r : ℕ} {t : ℝ} {up : Bool}

lemma aux_M4_swap {α : Type*} [DecidableEq α] {a b c d : List α}
    (h₁ : (a ++ b).Nodup) (h₂ : (c ++ d).Nodup)
    (h : a.toFinset = c.toFinset) :
    (a ++ d).Perm (c ++ d) ∧ (c ++ b).Perm (a ++ b) := by
  have hp : a.Perm c := (List.perm_ext_iff_of_nodup h₁.of_append_left h₂.of_append_left).2 (by
    intro x
    simpa only [List.mem_toFinset] using (Finset.ext_iff.mp h x))
  exact ⟨hp.append_right d, hp.symm.append_right b⟩

lemma aux_M4_extend (l₁ l₂ c : List (Fin n)) (D S : Finset (Fin n))
    (hnd : (l₁ ++ l₂).Nodup) (hset : (l₁ ++ l₂).toFinset = S)
    (hcnd : c.Nodup) (hcset : c.toFinset = S)
    (hD : l₁.toFinset = D) (hcD : (c.take D.card).toFinset = D)
    (hplus : Steps (signedEdge true (pts n) S) ∅ l₁)
    (hminus : Steps (signedEdge false (pts n) S) D l₂)
    (hcplus : Steps (signedEdge true (pts n) S) ∅ c)
    (hcminus : Steps (signedEdge false (pts n) S) ∅ c) :
    ∃ u : PathOrders (signedEdge true (pts n) S) S,
    ∃ v : PathOrders (signedEdge false (pts n) S) S,
      u.val.take D.card = l₁ ∧ v.val.drop D.card = l₂ := by
  let x := c.take D.card
  let y := c.drop D.card
  have hxy : x ++ y = c := List.take_append_drop _ _
  have hndxy : (x ++ y).Nodup := hxy ▸ hcnd
  have hxyset : (x ++ y).toFinset = S := hxy ▸ hcset
  have hxeq : l₁.toFinset = x.toFinset := hD.trans hcD.symm
  obtain ⟨hp, hq⟩ := aux_M4_swap hnd hndxy hxeq
  have hlen : l₁.length = D.card := by
    rw [← hD, List.toFinset_card_of_nodup hnd.of_append_left]
  have hxlen : x.length = D.card := by
    have hh := List.toFinset_card_of_nodup hndxy.of_append_left
    rw [hcD] at hh
    exact hh.symm
  have hcp : Steps (signedEdge true (pts n) S) ∅ x ∧
      Steps (signedEdge true (pts n) S) (∅ ∪ x.toFinset) y :=
    steps_append.mp (hxy.symm ▸ hcplus)
  have hcm : Steps (signedEdge false (pts n) S) ∅ x ∧
      Steps (signedEdge false (pts n) S) (∅ ∪ x.toFinset) y :=
    steps_append.mp (hxy.symm ▸ hcminus)
  have hu : Steps (signedEdge true (pts n) S) ∅ (l₁ ++ y) := by
    apply steps_append.mpr
    refine ⟨hplus, ?_⟩
    simpa [hD, x, hcD] using hcp.2
  have hv : Steps (signedEdge false (pts n) S) ∅ (x ++ l₂) := by
    apply steps_append.mpr
    exact ⟨hcm.1, by simpa [x, hcD] using hminus⟩
  refine ⟨⟨l₁ ++ y, hp.nodup_iff.mpr hndxy, ?_, hu⟩,
    ⟨x ++ l₂, hq.nodup_iff.mpr hnd, ?_, hv⟩, ?_, ?_⟩
  · exact (List.toFinset_eq_of_perm _ _ hp).trans hxyset
  · exact (List.toFinset_eq_of_perm _ _ hq).trans hset
  · simp [← hlen]
  · simp [← hxlen]

set_option maxHeartbeats 50000 in
lemma aux_M4_chain (S : Finset (Fin n))
    (hx : StrictMono (fun i : Fin n => pts n i 0)) :
    ∀ D ∈ Delta S, ∃ c : List (Fin n), c.Nodup ∧ c.toFinset = S ∧
      (c.take D.card).toFinset = D ∧
      Steps (signedEdge true (pts n) S) ∅ c ∧
      Steps (signedEdge false (pts n) S) ∅ c := by
    classical
    intro D hD
    have hchain : D ∈ Chain S.sort ∨ D ∈ Chain S.sort.reverse := Finset.mem_union.mp hD
    have pick (c : List (Fin n)) (hcnd : c.Nodup) (hcset : c.toFinset = S)
        (hcp : Steps (signedEdge true (pts n) S) ∅ c)
        (hcm : Steps (signedEdge false (pts n) S) ∅ c)
        (hD : D ∈ Chain c) : ∃ c : List (Fin n), c.Nodup ∧ c.toFinset = S ∧
          (c.take D.card).toFinset = D ∧
          Steps (signedEdge true (pts n) S) ∅ c ∧
          Steps (signedEdge false (pts n) S) ∅ c := by
      obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hD
      have hkle : k ≤ c.length := by
        have := Finset.mem_range.mp hk
        omega
      have htake : (c.take k).Nodup := by
        have hh : (c.take k ++ c.drop k).Nodup := by simpa using hcnd
        exact hh.of_append_left
      have hcard : D.card = k := by
        rw [← heq]
        simp only [pref, List.toFinset_card_of_nodup htake, List.length_take,
          Nat.min_eq_left hkle]
      exact ⟨c, hcnd, hcset, by simpa [hcard, pref] using heq, hcp, hcm⟩
    have hp := chain_paths (p := pts n) (S := S) hx true
    have hm := chain_paths (p := pts n) (S := S) hx false
    rcases hchain with h | h
    · apply pick S.sort (Finset.sort_nodup S (· ≤ ·)) (Finset.sort_toFinset S (· ≤ ·))
      · exact hp.1
      · exact hm.1
      · exact h
    · apply pick S.sort.reverse (List.nodup_reverse.mpr (Finset.sort_nodup S (· ≤ ·)))
        (List.toFinset_reverse.trans (Finset.sort_toFinset S (· ≤ ·)))
      · exact hp.2
      · exact hm.2
      · exact h


set_option maxHeartbeats 50000 in
theorem encode_mixed (hn : 2 ≤ n) :
    let S : Finset (Fin n) := Finset.univ
    Nonempty (PathOrders (mixEdge (pts n) S) S ↪
      Prod {D : Finset (Fin n) // D ∈ Delta S}
        (Prod (PathOrders (signedEdge true (pts n) S) S)
              (PathOrders (signedEdge false (pts n) S) S))) := by
  classical
  let S : Finset (Fin n) := Finset.univ
  have hx : StrictMono (fun i : Fin n => pts n i 0) := by
    intro i j hij
    change (i.val : ℝ) < (j.val : ℝ)
    exact_mod_cast hij
  have hc := aux_M4_chain S hx
  have he : ∀ h : PathOrders (mixEdge (pts n) S) S,
      ∃ z : Prod {D : Finset (Fin n) // D ∈ Delta S}
        (Prod (PathOrders (signedEdge true (pts n) S) S)
              (PathOrders (signedEdge false (pts n) S) S)),
        h.val = z.2.1.val.take z.1.val.card ++ z.2.2.val.drop z.1.val.card := by
    intro h
    obtain ⟨D, l₁, l₂, hD, hl, hlD, hlp, hlm⟩ := exists_signed_split hn h
    obtain ⟨c, hcnd, hcset, hcD, hcp, hcm⟩ := hc D hD
    obtain ⟨u, v, hu, hv⟩ := aux_M4_extend l₁ l₂ c D S
      (hl ▸ h.property.1) (hl ▸ h.property.2.1) hcnd hcset hlD hcD hlp hlm hcp hcm
    exact ⟨⟨⟨D, hD⟩, u, v⟩, by simpa [hu, hv] using hl⟩
  choose f hf using he
  refine ⟨⟨f, ?_⟩⟩
  intro h₁ h₂ h
  apply Subtype.ext
  rw [hf h₁, hf h₂, h]

end SweepingProblem
