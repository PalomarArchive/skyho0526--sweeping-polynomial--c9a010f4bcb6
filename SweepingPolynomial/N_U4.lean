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
public import SweepingPolynomial.N_U1
public import SweepingPolynomial.N_U2
public import SweepingPolynomial.N_U3

@[expose] public section

namespace SweepingProblem

variable {n : ℕ} {p : Fin n → Point} {i j k a b q : Fin n}
  {A D S T : Finset (Fin n)} {E : Step n} {l l₁ l₂ : List (Fin n)}
  {r : ℕ} {t : ℝ} {up : Bool}

noncomputable def aux_U4_restrict (hT : T ⊆ S)
    (h : PathOrders (signedEdge up p S) S) :
    PathOrders (signedEdge up p T) T := by
  refine ⟨dropTo T h.val, ?_, ?_, ?_⟩
  · exact h.property.1.filter _
  · simp only [dropTo, List.toFinset_filter, h.property.2.1]
    ext x
    simp only [Finset.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => hx.2, fun hx => ⟨hT hx, hx⟩⟩
  · simpa using restrict_path hT h.property.1 h.property.2.1 h.property.2.2

lemma aux_U4_prefix_not_both {k : ℕ} (hab : a < b) (hsym : a.val + b.val + 1 = n)
    (hn : 2 ≤ n)
    (h : PathOrders (signedEdge true (pts n) (Finset.Icc a b)) (Finset.Icc a b))
    (hk : k < h.val.length) : ¬ (a ∈ pref h.val k ∧ b ∈ pref h.val k) := by
  have hedge : signedEdge true (pts n) (Finset.Icc a b) (pref h.val k)
      (h.val.get ⟨k, hk⟩) := by
    have hh := (steps_iff_prefix.mp h.property.2.2) ⟨k, hk⟩
    simpa using hh
  obtain ⟨t, hc, _⟩ := edge_end_cuts hedge
  have hne : pref h.val k ≠ Finset.Icc a b := by
    intro heq
    have hcard := congrArg Finset.card heq
    have hfull := List.toFinset_card_of_nodup h.property.1
    rw [h.property.2.1] at hfull
    have hpre : (pref h.val k).card = k := by
      simp [pref, List.toFinset_card_of_nodup (h.property.1.take), Nat.min_eq_left (Nat.le_of_lt hk)]
    rw [hpre, hfull] at hcard
    omega
  exact (upper_cut_shape hab hsym hn hne hc).2.2

lemma aux_U4_later_endpoint_last (hab : a < b) (hsym : a.val + b.val + 1 = n)
    (hn : 2 ≤ n)
    (h : PathOrders (signedEdge true (pts n) (Finset.Icc a b)) (Finset.Icc a b)) :
    max (h.val.idxOf a) (h.val.idxOf b) + 1 = h.val.length := by
  have ha : a ∈ h.val := by
    rw [← List.mem_toFinset, h.property.2.1]
    exact Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hab⟩
  have hb : b ∈ h.val := by
    rw [← List.mem_toFinset, h.property.2.1]
    exact Finset.mem_Icc.mpr ⟨le_of_lt hab, le_rfl⟩
  have ha' := List.idxOf_lt_length_of_mem ha
  have hb' := List.idxOf_lt_length_of_mem hb
  have hbound : max (h.val.idxOf a) (h.val.idxOf b) + 1 ≤ h.val.length := by omega
  by_contra hne
  have hk : max (h.val.idxOf a) (h.val.idxOf b) + 1 < h.val.length := by omega
  apply aux_U4_prefix_not_both hab hsym hn h hk
  constructor <;> simp only [pref, List.mem_toFinset]
  · apply (List.mem_take_iff_idxOf_lt ha).2
    omega
  · apply (List.mem_take_iff_idxOf_lt hb).2
    omega

lemma aux_U4_prefix_shape {k : ℕ} (hab : a < b) (hsym : a.val + b.val + 1 = n)
    (hn : 2 ≤ n)
    (h : PathOrders (signedEdge true (pts n) (Finset.Icc a b)) (Finset.Icc a b))
    (hk : k < h.val.length) :
    (a ∈ pref h.val k → CutBy (· < ·) (Finset.Icc a b) (pref h.val k)) ∧
    (a ∉ pref h.val k → b ∉ pref h.val k →
      CutBy (· < ·) (Finset.Ioo a b) (pref h.val k)) := by
  have hedge : signedEdge true (pts n) (Finset.Icc a b) (pref h.val k)
      (h.val.get ⟨k, hk⟩) := by
    have hh := (steps_iff_prefix.mp h.property.2.2) ⟨k, hk⟩
    simpa using hh
  obtain ⟨t, hc, _⟩ := edge_end_cuts hedge
  have hne : pref h.val k ≠ Finset.Icc a b := by
    intro heq
    have hcard := congrArg Finset.card heq
    have hfull := List.toFinset_card_of_nodup h.property.1
    rw [h.property.2.1] at hfull
    have hpre : (pref h.val k).card = k := by
      simp [pref, List.toFinset_card_of_nodup (h.property.1.take), Nat.min_eq_left (Nat.le_of_lt hk)]
    rw [hpre, hfull] at hcard
    omega
  exact ⟨(upper_cut_shape hab hsym hn hne hc).1,
    (upper_cut_shape hab hsym hn hne hc).2.1⟩

lemma aux_U4_endpoint_indices (hab : a < b) (hsym : a.val + b.val + 1 = n)
    (hn : 2 ≤ n)
    (h : PathOrders (signedEdge true (pts n) (Finset.Icc a b)) (Finset.Icc a b)) :
    (h.val.idxOf a < h.val.idxOf b ∧ h.val.idxOf b + 1 = h.val.length) ∨
    (h.val.idxOf b < h.val.idxOf a ∧ h.val.idxOf a + 1 = h.val.length) := by
  have ha : a ∈ h.val := by
    rw [← List.mem_toFinset, h.property.2.1]
    exact Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hab⟩
  have hne : h.val.idxOf a ≠ h.val.idxOf b := by
    intro heq
    exact (ne_of_lt hab) ((List.idxOf_inj ha).mp heq)
  have hlast := aux_U4_later_endpoint_last hab hsym hn h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    exact ⟨hlt, by simpa [max_eq_right (le_of_lt hlt)] using hlast⟩
  · right
    exact ⟨hgt, by simpa [max_eq_left (le_of_lt hgt)] using hlast⟩

lemma aux_U4_interval_bounds (hab : a ≤ b) (hm : 3 ≤ (Finset.Icc a b).card) :
    a.val + 2 ≤ b.val ∧ 2 ≤ n ∧ Finset.Ioo a b ⊆ Finset.Icc a b := by
  have hc : (Finset.Icc a b).card = b.val + 1 - a.val := Fin.card_Icc a b
  have hv : a.val ≤ b.val := hab
  constructor
  · omega
  constructor
  · have hb := b.isLt
    omega
  · intro x hx
    simp only [Finset.mem_Ioo] at hx
    exact Finset.mem_Icc.mpr ⟨le_of_lt hx.1, le_of_lt hx.2⟩

lemma aux_U4_inner_interval (hab : a ≤ b) (hsym : a.val + b.val + 1 = n)
    (hm : 3 ≤ (Finset.Icc a b).card) :
    ∃ c d : Fin n, c ≤ d ∧ c.val + d.val + 1 = n ∧
      Finset.Ioo a b = Finset.Icc c d ∧ c.val = a.val + 1 ∧ d.val + 1 = b.val := by
  have hbounds := aux_U4_interval_bounds hab hm
  have hb := b.isLt
  let c : Fin n := ⟨a.val + 1, by omega⟩
  let d : Fin n := ⟨b.val - 1, by omega⟩
  refine ⟨c, d, ?_, ?_, ?_, rfl, ?_⟩
  · change a.val + 1 ≤ b.val - 1
    omega
  · change a.val + 1 + (b.val - 1) + 1 = n
    omega
  · ext x
    simp only [Finset.mem_Ioo, Finset.mem_Icc]
    change (a.val < x.val ∧ x.val < b.val) ↔
      (a.val + 1 ≤ x.val ∧ x.val ≤ b.val - 1)
    omega
  · change b.val - 1 + 1 = b.val
    omega

lemma aux_U4_first_inner_is_min (hab : a < b) (hsym : a.val + b.val + 1 = n)
    (hn : 2 ≤ n)
    (h : PathOrders (signedEdge true (pts n) (Finset.Icc a b)) (Finset.Icc a b))
    (hq : q ∈ Finset.Ioo a b) (hl : h.val = q :: l) (hlen : 1 < h.val.length) :
    ∀ x ∈ Finset.Ioo a b, q ≤ x := by
  have hshape := (aux_U4_prefix_shape hab hsym hn h hlen).2
  have hpre : pref h.val 1 = {q} := by simp [pref, hl]
  rw [hpre] at hshape
  have haq : a ≠ q := ne_of_lt (Finset.mem_Ioo.mp hq).1
  have hbq : b ≠ q := Ne.symm (ne_of_lt (Finset.mem_Ioo.mp hq).2)
  have hc := hshape (by simpa using haq) (by simpa using hbq)
  intro x hx
  by_cases heq : x = q
  · simpa [heq]
  · exact le_of_lt (hc.2 q (by simp) x (Finset.mem_sdiff.mpr ⟨hx, by simpa using heq⟩))

lemma aux_U4_first_inner_val (hab : a ≤ b) (hsym : a.val + b.val + 1 = n)
    (hm : 3 ≤ (Finset.Icc a b).card)
    (h : PathOrders (signedEdge true (pts n) (Finset.Icc a b)) (Finset.Icc a b))
    (hq : q ∈ Finset.Ioo a b) (hl : h.val = q :: l) : q.val = a.val + 1 := by
  have hb := aux_U4_interval_bounds hab hm
  have hab' : a < b := by change a.val < b.val; omega
  have hlen : 1 < h.val.length := by
    have hc := List.toFinset_card_of_nodup h.property.1
    rw [h.property.2.1] at hc
    omega
  let c : Fin n := ⟨a.val + 1, by have := b.isLt; omega⟩
  have hc : c ∈ Finset.Ioo a b := by
    apply Finset.mem_Ioo.mpr
    change a.val < a.val + 1 ∧ a.val + 1 < b.val
    omega
  have hmin := aux_U4_first_inner_is_min hab' hsym hb.2.1 h hq hl hlen c hc
  have hq' := Finset.mem_Ioo.mp hq
  change q.val ≤ a.val + 1 at hmin
  have : a.val < q.val := hq'.1
  omega

lemma aux_U4_inner_sorted_of_first (hab : a ≤ b) (hsym : a.val + b.val + 1 = n)
    (hm : 3 ≤ (Finset.Icc a b).card)
    (h : PathOrders (signedEdge true (pts n) (Finset.Icc a b)) (Finset.Icc a b))
    (hq : q ∈ Finset.Ioo a b) (hl : h.val = q :: l) :
    (dropTo (Finset.Ioo a b) h.val) = (Finset.Ioo a b).sort := by
  obtain ⟨c, d, hcd, hsym', hJ, hc, hd⟩ := aux_U4_inner_interval hab hsym hm
  have hqval := aux_U4_first_inner_val hab hsym hm h hq hl
  have hqc : q = c := Fin.ext (by omega)
  have hT := (aux_U4_interval_bounds hab hm).2.2
  let g := aux_U4_restrict hT h
  have hcJ : c ∈ Finset.Ioo a b := hqc ▸ hq
  have hhead : g.val.head? = some c := by
    have hh := Finset.mem_Ioo.mp hcJ
    simp [g, aux_U4_restrict, dropTo, hl, hqc, hh.1, hh.2]
  by_cases hlt : c < d
  · let hg : PathOrders (signedEdge true (pts n) (Finset.Icc c d)) (Finset.Icc c d) :=
      ⟨g.val, g.property.1, by simpa only [← hJ] using g.property.2.1,
        by simpa only [← hJ] using g.property.2.2⟩
    have hgval : hg.val = g.val := rfl
    have hhead' : hg.val.head? = some c := by rw [hgval]; exact hhead
    have hsorted := upper_core_sorted_of_left_first hlt hsym' (aux_U4_interval_bounds hab hm).2.1 hg hhead'
    rw [hgval] at hsorted
    change dropTo (Finset.Ioo a b) h.val = _ at hsorted
    simpa only [hJ] using hsorted
  · have hcd' : c = d := le_antisymm hcd (le_of_not_gt hlt)
    subst d
    have hJ' : Finset.Ioo a b = {c} := by simpa using hJ
    have hgset : g.val.toFinset = {c} := by rw [← hJ']; exact g.property.2.1
    have hglen : g.val.length = 1 := by
      have hh := List.toFinset_card_of_nodup g.property.1
      rw [hgset] at hh
      simpa using hh.symm
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hglen
    have hx' : x = c := by simpa [hx] using hhead
    change g.val = (Finset.Ioo a b).sort
    simpa [hJ', hx, hx']

lemma aux_U4_recover_first_last (hab : a < b)
    (hl : l.Nodup) (hset : l.toFinset = Finset.Icc a b)
    (heq : l = b :: (l₁ ++ [a])) :
    l = b :: (dropTo (Finset.Ioo a b) l ++ [a]) := by
  have hnd : (b :: (l₁ ++ [a])).Nodup := heq ▸ hl
  have hba : b ∉ l₁ := by
    have hh := (List.nodup_cons.mp hnd).1
    simp only [List.mem_append, List.mem_singleton, not_or] at hh
    exact hh.1
  have haa : a ∉ l₁ := by
    have hh := (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.2
    intro ha
    exact hh a ha a (by simp) rfl
  have hmid : ∀ x ∈ l₁, x ∈ Finset.Ioo a b := by
    intro x hx
    have hxS : x ∈ Finset.Icc a b := by
      rw [← hset, List.mem_toFinset, heq]
      simp [hx]
    have hx' := Finset.mem_Icc.mp hxS
    have hxa : x ≠ a := by intro he; subst x; exact haa hx
    have hxb : x ≠ b := by intro he; subst x; exact hba hx
    exact Finset.mem_Ioo.mpr ⟨lt_of_le_of_ne hx'.1 (Ne.symm hxa), lt_of_le_of_ne hx'.2 hxb⟩
  have hf : l₁.filter (fun i => decide (i ∈ Finset.Ioo a b)) = l₁ := by
    apply List.filter_eq_self.mpr
    intro x hx
    simpa using hmid x hx
  rw [heq]
  have haout : a ∉ Finset.Ioo a b := by simp
  have hbout : b ∉ Finset.Ioo a b := by simp
  simp only [dropTo, List.filter_cons, List.filter_append, List.filter_singleton,
    decide_eq_false haout, decide_eq_false hbout, Bool.false_eq_true, ↓reduceIte,
    hf, List.filter_nil, List.append_nil, List.nil_append]

lemma aux_U4_idx_last {x : Fin n} (hx : l.idxOf x + 1 = l.length) :
    l = l.take (l.idxOf x) ++ [x] := by
  have hi : l.idxOf x < l.length := by omega
  have hg : l[l.idxOf x] = x := List.getElem_idxOf hi
  have hh := List.take_concat_get' l (l.idxOf x) hi
  rw [hg, hx, List.take_length] at hh
  exact hh.symm

lemma aux_U4_first_b_recover (hab : a < b) (hsym : a.val + b.val + 1 = n)
    (hn : 2 ≤ n)
    (h : PathOrders (signedEdge true (pts n) (Finset.Icc a b)) (Finset.Icc a b))
    (hfirst : h.val.head? = some b) :
    h.val = b :: (dropTo (Finset.Ioo a b) h.val ++ [a]) := by
  have hbidx : h.val.idxOf b = 0 := by
    cases hh : h.val with
    | nil => simp [hh] at hfirst
    | cons x xs =>
      have hx : x = b := by simpa [hh] using hfirst
      simp [hh, hx]
  have hi := aux_U4_endpoint_indices hab hsym hn h
  have haidx : h.val.idxOf a + 1 = h.val.length := by omega
  have hl := aux_U4_idx_last haidx
  cases hh : h.val with
  | nil => simp [hh] at hfirst
  | cons x xs =>
    have hx : x = b := by simpa [hh] using hfirst
    subst x
    have htake : ∃ ys, h.val.take (h.val.idxOf a) = b :: ys := by
      cases ht : h.val.take (h.val.idxOf a) with
      | nil =>
        rw [ht] at hl
        simp only [List.nil_append] at hl
        have : b = a := by simpa [hh] using congrArg List.head? hl
        exact False.elim ((ne_of_gt hab) this)
      | cons y ys =>
        refine ⟨ys, ?_⟩
        rw [ht] at hl
        have hy : b = y := by simpa [hh] using congrArg List.head? hl
        subst y
        rfl
    obtain ⟨ys, hys⟩ := htake
    have hre : h.val = b :: (dropTo (Finset.Ioo a b) h.val ++ [a]) := by
      apply aux_U4_recover_first_last hab h.property.1 h.property.2.1
      rw [hl, hys]
      rfl
    simpa only [hh] using hre

lemma aux_U4_inner_sorted_when_b_last (hab : a < b) (hsym : a.val + b.val + 1 = n)
    (hn : 2 ≤ n)
    (h : PathOrders (signedEdge true (pts n) (Finset.Icc a b)) (Finset.Icc a b))
    (hb : h.val.idxOf b + 1 = h.val.length) :
    dropTo (Finset.Ioo a b) h.val = (Finset.Ioo a b).sort := by
  have hbmem : b ∈ h.val := by
    rw [← List.mem_toFinset, h.property.2.1]
    exact Finset.mem_Icc.mpr ⟨le_of_lt hab, le_rfl⟩
  have hp : h.val.Pairwise (fun x y => x ∈ Finset.Ioo a b → y ∈ Finset.Ioo a b → x ≤ y) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij hxi hxj
    have hk : i + 1 < h.val.length := by omega
    have hxmem : h.val[i] ∈ pref h.val (i + 1) := by
      simp only [pref, List.mem_toFinset]
      rw [List.mem_take_iff_idxOf_lt (List.getElem_mem hi)]
      rw [h.property.1.idxOf_getElem i]
      omega
    have hymem : h.val[j] ∉ pref h.val (i + 1) := by
      simp only [pref, List.mem_toFinset]
      rw [List.mem_take_iff_idxOf_lt (List.getElem_mem hj)]
      rw [h.property.1.idxOf_getElem j]
      omega
    have hbn : b ∉ pref h.val (i + 1) := by
      simp only [pref, List.mem_toFinset]
      rw [List.mem_take_iff_idxOf_lt hbmem]
      omega
    have hs := aux_U4_prefix_shape hab hsym hn h hk
    by_cases ha : a ∈ pref h.val (i + 1)
    · have hc := hs.1 ha
      have hxj' := Finset.mem_Ioo.mp hxj
      exact le_of_lt (hc.2 _ hxmem _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_Icc.mpr ⟨le_of_lt hxj'.1, le_of_lt hxj'.2⟩, hymem⟩))
    · have hc := hs.2 ha hbn
      exact le_of_lt (hc.2 _ hxmem _ (Finset.mem_sdiff.mpr ⟨hxj, hymem⟩))
  have hf := hp.filter (fun x => decide (x ∈ Finset.Ioo a b))
  have hs : (dropTo (Finset.Ioo a b) h.val).Pairwise (· ≤ ·) := by
    apply hf.imp_of_mem
    intro x y hx hy hxy
    exact hxy (by simpa using (List.mem_filter.mp hx).2)
      (by simpa using (List.mem_filter.mp hy).2)
  have hnd : (dropTo (Finset.Ioo a b) h.val).Nodup := h.property.1.filter _
  have hset : (dropTo (Finset.Ioo a b) h.val).toFinset = Finset.Ioo a b :=
    (aux_U4_restrict (p := pts n) (up := true) (by
      intro x hx
      have hx' := Finset.mem_Ioo.mp hx
      exact Finset.mem_Icc.mpr ⟨le_of_lt hx'.1, le_of_lt hx'.2⟩) h).property.2.1
  simpa only [hset] using ((List.toFinset_sort (· ≤ ·) hnd).2 hs).symm

lemma aux_U4_insert_recover (hx : q ∈ l) (hl : l.Nodup) :
    (l.filter (fun z => z != q)).insertIdx (l.idxOf q) q = l := by
  rw [← hl.erase_eq_filter, List.erase_eq_eraseIdx_of_idxOf rfl]
  have hi := List.idxOf_lt_length_of_mem hx
  have he := List.insertIdx_eraseIdx_getElem hi
  rw [List.getElem_idxOf hi] at he
  exact he

lemma aux_U4_recover_from_interior (hab : a < b)
    (h : PathOrders (signedEdge true (pts n) (Finset.Icc a b)) (Finset.Icc a b))
    (horder : h.val.idxOf a < h.val.idxOf b)
    (hlast : h.val.idxOf b + 1 = h.val.length) :
    h.val = (dropTo (Finset.Ioo a b) h.val).insertIdx (h.val.idxOf a) a ++ [b] := by
  let pre := h.val.take (h.val.idxOf b)
  have heq : h.val = pre ++ [b] := aux_U4_idx_last hlast
  have hnd : (pre ++ [b]).Nodup := heq ▸ h.property.1
  have hpre : pre.Nodup := (List.nodup_append.mp hnd).1
  have ha : a ∈ pre := by
    apply (List.mem_take_iff_idxOf_lt ?_).2 horder
    rw [← List.mem_toFinset, h.property.2.1]
    exact Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hab⟩
  have hbpre : b ∉ pre := by
    intro hb
    exact (List.nodup_append.mp hnd).2.2 b hb b (by simp) rfl
  have hidx : h.val.idxOf a = pre.idxOf a := by
    rw [heq, List.idxOf_append_of_mem ha]
  have hfilter : dropTo (Finset.Ioo a b) h.val = pre.filter (fun z => z != a) := by
    rw [heq]
    simp only [dropTo, List.filter_append, List.filter_singleton]
    have hbout : b ∉ Finset.Ioo a b := by simp
    simp only [decide_eq_false hbout, cond_false, List.append_nil]
    apply List.filter_congr
    intro x hx
    have hxS : x ∈ Finset.Icc a b := by
      rw [← h.property.2.1, List.mem_toFinset, heq]
      simp [hx]
    have hx' := Finset.mem_Icc.mp hxS
    have hxb : x ≠ b := by intro he; subst x; exact hbpre hx
    by_cases hxa : x = a
    · subst x; simp
    · have hxin : x ∈ Finset.Ioo a b := Finset.mem_Ioo.mpr
        ⟨lt_of_le_of_ne hx'.1 (Ne.symm hxa), lt_of_le_of_ne hx'.2 hxb⟩
      simp [hxin, hxa]
  rw [hfilter, hidx, aux_U4_insert_recover ha hpre]
  exact heq

lemma aux_U4_recover_from_interior_rev (hab : a < b)
    (h : PathOrders (signedEdge true (pts n) (Finset.Icc a b)) (Finset.Icc a b))
    (horder : h.val.idxOf b < h.val.idxOf a)
    (hlast : h.val.idxOf a + 1 = h.val.length) :
    h.val = (dropTo (Finset.Ioo a b) h.val).insertIdx (h.val.idxOf b) b ++ [a] := by
  let pre := h.val.take (h.val.idxOf a)
  have heq : h.val = pre ++ [a] := aux_U4_idx_last hlast
  have hnd : (pre ++ [a]).Nodup := heq ▸ h.property.1
  have hpre : pre.Nodup := (List.nodup_append.mp hnd).1
  have hb : b ∈ pre := by
    apply (List.mem_take_iff_idxOf_lt ?_).2 horder
    rw [← List.mem_toFinset, h.property.2.1]
    exact Finset.mem_Icc.mpr ⟨le_of_lt hab, le_rfl⟩
  have hapre : a ∉ pre := by
    intro ha
    exact (List.nodup_append.mp hnd).2.2 a ha a (by simp) rfl
  have hidx : h.val.idxOf b = pre.idxOf b := by
    rw [heq, List.idxOf_append_of_mem hb]
  have hfilter : dropTo (Finset.Ioo a b) h.val = pre.filter (fun z => z != b) := by
    rw [heq]
    simp only [dropTo, List.filter_append, List.filter_singleton]
    have haout : a ∉ Finset.Ioo a b := by simp
    simp only [decide_eq_false haout, cond_false, List.append_nil]
    apply List.filter_congr
    intro x hx
    have hxS : x ∈ Finset.Icc a b := by
      rw [← h.property.2.1, List.mem_toFinset, heq]
      simp [hx]
    have hx' := Finset.mem_Icc.mp hxS
    have hxa : x ≠ a := by intro he; subst x; exact hapre hx
    by_cases hxb : x = b
    · subst x; simp
    · have hxin : x ∈ Finset.Ioo a b := Finset.mem_Ioo.mpr
        ⟨lt_of_le_of_ne hx'.1 (Ne.symm hxa), lt_of_le_of_ne hx'.2 hxb⟩
      simp [hxin, hxb]
  rw [hfilter, hidx, aux_U4_insert_recover hb hpre]
  exact heq

lemma aux_U4_inner_sorted_when_b_not_first (hab : a ≤ b) (hsym : a.val + b.val + 1 = n)
    (hm : 3 ≤ (Finset.Icc a b).card)
    (h : PathOrders (signedEdge true (pts n) (Finset.Icc a b)) (Finset.Icc a b))
    (horder : h.val.idxOf b < h.val.idxOf a) (hpos : 0 < h.val.idxOf b) :
    dropTo (Finset.Ioo a b) h.val = (Finset.Ioo a b).sort := by
  cases hl : h.val with
  | nil => simp [hl] at hpos
  | cons x xs =>
    have hxS : x ∈ Finset.Icc a b := by
      rw [← h.property.2.1, List.mem_toFinset, hl]
      simp
    have hxb : x ≠ b := by
      intro he; subst x; simp [hl] at hpos
    have hxa : x ≠ a := by
      intro he; subst x; simp [hl] at horder
    have hx' := Finset.mem_Icc.mp hxS
    have hxJ : x ∈ Finset.Ioo a b := Finset.mem_Ioo.mpr
      ⟨lt_of_le_of_ne hx'.1 (Ne.symm hxa), lt_of_le_of_ne hx'.2 hxb⟩
    simpa only [hl] using aux_U4_inner_sorted_of_first hab hsym hm h hxJ hl

theorem upper_encode_three_cases (hab : a ≤ b) (hsym : a.val + b.val + 1 = n)
    (hm : 3 ≤ (Finset.Icc a b).card) :
    let S := Finset.Icc a b
    let J := Finset.Ioo a b
    let m := S.card
    Nonempty (PathOrders (signedEdge true (pts n) S) S ↪
      (Fin (m - 1) ⊕ (PathOrders (signedEdge true (pts n) J) J ⊕ Fin (m - 2)))) := by
  classical
  dsimp only
  have hab' : a < b := by
    have hbnd := aux_U4_interval_bounds hab hm
    change a.val < b.val
    omega
  have hn : 2 ≤ n := (aux_U4_interval_bounds hab hm).2.1
  have hsub : Finset.Ioo a b ⊆ Finset.Icc a b := (aux_U4_interval_bounds hab hm).2.2
  have hlen (h : PathOrders (signedEdge true (pts n) (Finset.Icc a b)) (Finset.Icc a b)) :
      h.val.length = (Finset.Icc a b).card := by
    simpa only [h.property.2.1] using (List.toFinset_card_of_nodup h.property.1).symm
  let f : PathOrders (signedEdge true (pts n) (Finset.Icc a b)) (Finset.Icc a b) →
      Fin ((Finset.Icc a b).card - 1) ⊕
        (PathOrders (signedEdge true (pts n) (Finset.Ioo a b)) (Finset.Ioo a b) ⊕
          Fin ((Finset.Icc a b).card - 2)) := fun h =>
    if ha : h.val.idxOf a < h.val.idxOf b then
      Sum.inl ⟨h.val.idxOf a, by
        have hh := aux_U4_endpoint_indices hab' hsym hn h
        have hl := hlen h
        omega⟩
    else if hb : h.val.idxOf b = 0 then
      Sum.inr (Sum.inl (aux_U4_restrict hsub h))
    else
      Sum.inr (Sum.inr ⟨h.val.idxOf b - 1, by
        have hh := aux_U4_endpoint_indices hab' hsym hn h
        have hl := hlen h
        omega⟩)
  refine ⟨⟨f, ?_⟩⟩
  intro x y hxy
  by_cases xa : x.val.idxOf a < x.val.idxOf b <;>
  by_cases ya : y.val.idxOf a < y.val.idxOf b
  · have hc : x.val.idxOf a = y.val.idxOf a := by
      simpa [f, xa, ya, Fin.ext_iff] using hxy
    have xe := aux_U4_endpoint_indices hab' hsym hn x
    have ye := aux_U4_endpoint_indices hab' hsym hn y
    have xl : x.val.idxOf b + 1 = x.val.length := by omega
    have yl : y.val.idxOf b + 1 = y.val.length := by omega
    apply Subtype.ext
    rw [aux_U4_recover_from_interior hab' x xa xl,
      aux_U4_recover_from_interior hab' y ya yl,
      aux_U4_inner_sorted_when_b_last hab' hsym hn x xl,
      aux_U4_inner_sorted_when_b_last hab' hsym hn y yl, hc]
  · by_cases hy : y.val.idxOf b = 0 <;> simp [f, xa, ya, hy] at hxy
  · by_cases hx : x.val.idxOf b = 0 <;> simp [f, xa, ya, hx] at hxy
  · have xe := aux_U4_endpoint_indices hab' hsym hn x
    have ye := aux_U4_endpoint_indices hab' hsym hn y
    have xo : x.val.idxOf b < x.val.idxOf a := by omega
    have yo : y.val.idxOf b < y.val.idxOf a := by omega
    have xl : x.val.idxOf a + 1 = x.val.length := by omega
    have yl : y.val.idxOf a + 1 = y.val.length := by omega
    by_cases xb : x.val.idxOf b = 0 <;> by_cases yb : y.val.idxOf b = 0
    · have he : aux_U4_restrict hsub x = aux_U4_restrict hsub y := by
        simpa [f, xa, ya, xb, yb] using hxy
      have hd : dropTo (Finset.Ioo a b) x.val = dropTo (Finset.Ioo a b) y.val :=
        congrArg Subtype.val he
      have xhead : x.val.head? = some b := by
        have hbmem : b ∈ x.val := by
          rw [← List.mem_toFinset, x.property.2.1]
          exact Finset.mem_Icc.mpr ⟨le_of_lt hab', le_rfl⟩
        cases hval : x.val with
        | nil => simp [hval] at hbmem
        | cons q qs =>
          by_cases hq : q = b
          · simp [hval, hq]
          · simp [hval, hq, Ne.symm hq] at xb
      have yhead : y.val.head? = some b := by
        have hbmem : b ∈ y.val := by
          rw [← List.mem_toFinset, y.property.2.1]
          exact Finset.mem_Icc.mpr ⟨le_of_lt hab', le_rfl⟩
        cases hval : y.val with
        | nil => simp [hval] at hbmem
        | cons q qs =>
          by_cases hq : q = b
          · simp [hval, hq]
          · simp [hval, hq, Ne.symm hq] at yb
      apply Subtype.ext
      rw [aux_U4_first_b_recover hab' hsym hn x xhead,
        aux_U4_first_b_recover hab' hsym hn y yhead, hd]
    · simp [f, xa, ya, xb, yb] at hxy
    · simp [f, xa, ya, xb, yb] at hxy
    · have hc : x.val.idxOf b = y.val.idxOf b := by
        have hh : x.val.idxOf b - 1 = y.val.idxOf b - 1 := by
          simpa [f, xa, ya, xb, yb, Fin.ext_iff] using hxy
        omega
      have xs := aux_U4_inner_sorted_when_b_not_first hab hsym hm x xo (by omega)
      have ys := aux_U4_inner_sorted_when_b_not_first hab hsym hm y yo (by omega)
      apply Subtype.ext
      rw [aux_U4_recover_from_interior_rev hab' x xo xl,
        aux_U4_recover_from_interior_rev hab' y yo yl, xs, ys, hc]

end SweepingProblem
