module
public import Mathlib.Data.Finset.Basic

@[expose] public section

/-! Pure frozen integer-triple enumeration, isolated from the heavy geometry import. -/
namespace Conjectures.Erdos.P931.IntegerCenteredDispatch
noncomputable section

def IntegerTriple (k l d : ℕ) : Prop :=
  3 ≤ k ∧ k ≤ 24 ∧ 3 ≤ l ∧ l ≤ k ∧ 2 ≤ d ∧ d ≤ 11 ∧ (l - 1) * d < k ∧ k ≤ l * d

def verifiedTriples : List (ℕ × ℕ × ℕ) := [
  (7, 3, 3), (7, 4, 2), (8, 4, 2), (9, 3, 3), (9, 3, 4), (9, 5, 2),
  (10, 3, 4), (10, 4, 3), (10, 5, 2), (11, 3, 4), (11, 3, 5), (11, 4, 3),
  (11, 6, 2), (12, 3, 4), (12, 3, 5), (12, 4, 3), (12, 6, 2), (13, 3, 5),
  (13, 3, 6), (13, 4, 4), (13, 5, 3), (13, 7, 2), (14, 3, 5), (14, 3, 6),
  (14, 4, 4), (14, 5, 3), (14, 7, 2), (15, 3, 5), (15, 3, 6), (15, 3, 7),
  (15, 4, 4), (15, 5, 3), (15, 8, 2), (16, 3, 7), (16, 4, 4), (16, 4, 5),
  (16, 6, 3), (16, 8, 2), (17, 3, 6), (17, 3, 7), (17, 3, 8), (17, 4, 5),
  (17, 5, 4), (17, 6, 3), (17, 9, 2), (18, 3, 6), (18, 3, 7), (18, 3, 8),
  (18, 4, 5), (18, 5, 4), (18, 6, 3), (18, 9, 2), (19, 3, 7), (19, 3, 8),
  (19, 3, 9), (19, 4, 5), (19, 5, 4), (19, 7, 3), (19, 10, 2), (20, 3, 7),
  (20, 3, 8), (20, 3, 9), (20, 4, 5), (20, 4, 6), (20, 5, 4), (20, 7, 3),
  (20, 10, 2), (21, 3, 7), (21, 3, 9), (21, 3, 10), (21, 4, 6), (21, 5, 5),
  (21, 6, 4), (21, 7, 3), (21, 11, 2), (22, 3, 8), (22, 3, 10), (22, 4, 6),
  (22, 5, 5), (22, 6, 4), (22, 8, 3), (22, 11, 2), (23, 3, 8), (23, 3, 10),
  (23, 3, 11), (23, 4, 6), (23, 4, 7), (23, 5, 5), (23, 6, 4), (23, 8, 3),
  (23, 12, 2), (24, 3, 8), (24, 3, 9), (24, 3, 11), (24, 4, 6), (24, 4, 7),
  (24, 5, 5), (24, 6, 4), (24, 8, 3), (24, 12, 2)
]

def pendingTriples : List (ℕ × ℕ × ℕ) := [
  (5, 3, 2), (6, 3, 2), (8, 3, 3), (16, 3, 6), (19, 4, 6), (21, 3, 8),
  (22, 3, 9), (22, 4, 7), (23, 3, 9), (24, 3, 10)
]

def allTriples : List (ℕ × ℕ × ℕ) :=
  (List.range 25).flatMap fun k =>
    (List.range 25).flatMap fun l =>
      (List.range 12).filterMap fun d =>
        if 3 ≤ k ∧ k ≤ 24 ∧ 3 ≤ l ∧ l ≤ k ∧ 2 ≤ d ∧ d ≤ 11 ∧ (l - 1) * d < k ∧ k ≤ l * d then
          some (k, l, d)
        else none

theorem verifiedTriples_length : verifiedTriples.length = 100 := by decide +kernel
theorem pendingTriples_length : pendingTriples.length = 10 := by decide +kernel
theorem allTriples_length : allTriples.length = 110 := by decide +kernel
theorem partition_exact :
    allTriples.toFinset = (verifiedTriples ++ pendingTriples).toFinset ∧
    Disjoint verifiedTriples.toFinset pendingTriples.toFinset ∧
    verifiedTriples.Nodup ∧ pendingTriples.Nodup := by
  constructor
  · decide +kernel
  · constructor
    · decide +kernel
    · constructor <;> decide +kernel

theorem integerTriple_mem_all (k l d : ℕ) : IntegerTriple k l d ↔ (k,l,d) ∈ allTriples := by
  constructor
  · intro ht
    unfold allTriples
    refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by have := ht.2.1; omega), ?_⟩
    refine List.mem_flatMap.mpr ⟨l, List.mem_range.mpr (by have := ht.2.1; have := ht.2.2.2.1; omega), ?_⟩
    exact List.mem_filterMap.mpr ⟨d, List.mem_range.mpr (by have := ht.2.2.2.2.2.1; omega),
      by dsimp [IntegerTriple] at ht; rw [ite_eq_left ht]⟩
  · intro h
    unfold allTriples at h
    obtain ⟨a,_,ha⟩:=List.mem_flatMap.mp h
    obtain ⟨b,_,hb⟩:=List.mem_flatMap.mp ha
    obtain ⟨c,_,hc⟩:=List.mem_filterMap.mp hb
    split at hc
    · rename_i ht
      injection hc with heq
      rcases heq with ⟨rfl,rfl,rfl⟩
      exact ht
    · contradiction

theorem integerTriple_partition (k l d : ℕ) :
    IntegerTriple k l d ↔ (k,l,d)∈verifiedTriples ∨ (k,l,d)∈pendingTriples := by
  rw [integerTriple_mem_all,←List.mem_toFinset,partition_exact.1,List.mem_toFinset,List.mem_append]

end
end Conjectures.Erdos.P931.IntegerCenteredDispatch

#print axioms Conjectures.Erdos.P931.IntegerCenteredDispatch.partition_exact
#print axioms Conjectures.Erdos.P931.IntegerCenteredDispatch.integerTriple_mem_all
#print axioms Conjectures.Erdos.P931.IntegerCenteredDispatch.integerTriple_partition
