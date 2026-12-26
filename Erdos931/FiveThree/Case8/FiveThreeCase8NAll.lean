module
public import Erdos931.FiveThree.Case8.FiveThreeCase8N0
public import Erdos931.FiveThree.Case8.FiveThreeCase8N1
public import Erdos931.FiveThree.Case8.FiveThreeCase8N2
public import Erdos931.FiveThree.Case8.FiveThreeCase8N3

@[expose] public section
namespace Conjectures.Erdos.P931
def case8NTree_0_2 : List ℕ := case8NShard_0 ++ case8NShard_1
theorem case8NTree_0_2_len : case8NTree_0_2.length = 644 := by simp only [case8NTree_0_2, List.length_append, case8NShard_0_length, case8NShard_1_length]
def case8NTree_2_4 : List ℕ := case8NShard_2 ++ case8NShard_3
theorem case8NTree_2_4_len : case8NTree_2_4.length = 642 := by simp only [case8NTree_2_4, List.length_append, case8NShard_2_length, case8NShard_3_length]
def case8NTree_0_4 : List ℕ := case8NTree_0_2 ++ case8NTree_2_4
theorem case8NTree_0_4_len : case8NTree_0_4.length = 1286 := by simp only [case8NTree_0_4, List.length_append, case8NTree_0_2_len, case8NTree_2_4_len]
abbrev case8NPacked : List ℕ := case8NTree_0_4
theorem case8NPacked_length : case8NPacked.length = 1286 := case8NTree_0_4_len
def case8N : List (List ℕ) := case8NPacked.map (fun x => (List.range 1286).map (getLimb 32 x))
theorem case8N_length : case8N.length = 1286 := by simp [case8N, case8NPacked_length]
end Conjectures.Erdos.P931
