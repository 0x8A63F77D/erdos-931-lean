module
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

/-- A source list is completely covered by consecutive slices when their
starts are monotone, the first is zero and the last reaches the length.
This avoids kernel normalization of a large list-equality certificate. -/
theorem fourThreeSourceSlicesAppend {α : Type*} (l : List α) (b : ℕ → ℕ)
    (n : ℕ) (hstart : b 0 = 0) (hm : ∀ i < n, b i ≤ b (i+1)) :
    ((List.range n).flatMap (fun i => (l.drop (b i)).take (b (i+1)-b i))) ++
      l.drop (b n) = l := by
  revert hm
  induction n with
  | zero =>
    intro _
    simp [hstart]
  | succ n ih =>
    intro hm
    have hstep : b n ≤ b (n+1) := hm n (Nat.lt_succ_self n)
    have hn : b n + (b (n+1)-b n) = b (n+1) := Nat.add_sub_of_le hstep
    have hs := List.take_append_drop (b (n+1)-b n) (l.drop (b n))
    rw [List.drop_drop, hn] at hs
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [List.append_assoc, hs]
    exact ih (fun i hi => hm i (Nat.lt_trans hi (Nat.lt_succ_self n)))

theorem fourThreeSourceSlicesCover {α : Type*} (l : List α) (b : ℕ → ℕ)
    (n : ℕ) (hstart : b 0 = 0) (hm : ∀ i < n, b i ≤ b (i+1))
    (hend : l.length ≤ b n) :
    l = (List.range n).flatMap (fun i => (l.drop (b i)).take (b (i+1)-b i)) := by
  have h := fourThreeSourceSlicesAppend l b n hstart hm
  rw [List.drop_of_length_le hend, List.append_nil] at h
  exact h.symm

theorem fourThreeSourceDisjointOfAll {α : Type*} [DecidableEq α] (l r : List α)
    (h : l.all (fun k => decide (k ∉ r)) = true) : List.Disjoint l r := by
  intro a ha hb
  exact (of_decide_eq_true (List.all_eq_true.mp h a ha)) hb

#print axioms fourThreeSourceSlicesAppend
#print axioms fourThreeSourceSlicesCover
#print axioms fourThreeSourceDisjointOfAll

end Conjectures.Erdos.P931.FourThree
