module

public import SweepingPolynomial.N_G5
public import SweepingPolynomial.N_M2

@[expose] public section

namespace SweepingProblem

private lemma sanity_mix_steps {n : ℕ} {p : Fin n → Point} {S A : Finset (Fin n)}
    {l : List (Fin n)} (h : Steps (signedEdge true p S) A l) :
    Steps (mixEdge p S) A l := by
  induction l generalizing A with
  | nil => trivial
  | cons q l ih => exact ⟨Or.inl h.1, ih h.2⟩

theorem sweepingCount_pts_pos {n : ℕ} (hn : 2 ≤ n) : 2 ≤ sweepingCount (pts n) := by
  classical
  rw [sweepingCount_eq_paths aux_M2_pts_mono]
  let l := (Finset.univ : Finset (Fin n)).sort
  have hs := chain_paths (p := pts n) (S := Finset.univ) aux_M2_pts_mono true
  let a : PathOrders (mixEdge (pts n) Finset.univ) Finset.univ :=
    ⟨l, Finset.sort_nodup _ _, by simp [l], sanity_mix_steps hs.1⟩
  let b : PathOrders (mixEdge (pts n) Finset.univ) Finset.univ :=
    ⟨l.reverse, by simpa [l] using (Finset.sort_nodup (Finset.univ : Finset (Fin n)) (· ≤ ·)).reverse, by simp [l], sanity_mix_steps hs.2⟩
  have hlen : l.length = n := by simp [l]
  have hab : a ≠ b := by
    intro h
    have he : l = l.reverse := congrArg Subtype.val h
    have hp : l.Pairwise (· < ·) := Finset.sortedLT_sort _ |>.pairwise
    have hr : l.Pairwise (fun x y => y < x) := by
      rw [he, List.pairwise_reverse]
      exact hp
    have h0 : 0 < l.length := by omega
    have h1 : 1 < l.length := by omega
    have hlt := hp.rel_get_of_lt (a := ⟨0, h0⟩) (b := ⟨1, h1⟩) (by simp)
    have hgt := hr.rel_get_of_lt (a := ⟨0, h0⟩) (b := ⟨1, h1⟩) (by simp)
    exact lt_asymm hlt hgt
  letI : Finite (PathOrders (mixEdge (pts n) Finset.univ) Finset.univ) := pathOrders_finite
  letI := Fintype.ofFinite (PathOrders (mixEdge (pts n) Finset.univ) Finset.univ)
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩

end SweepingProblem
