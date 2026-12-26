module
public import Erdos931.FiveThree.Case4.FiveThreeCase4N0
public import Erdos931.FiveThree.Case4.FiveThreeCase4N1
public import Erdos931.FiveThree.Case4.FiveThreeCase4N2
public import Erdos931.FiveThree.Case4.FiveThreeCase4N3
public import Erdos931.FiveThree.Case4.FiveThreeCase4N4

@[expose] public section
namespace Conjectures.Erdos.P931
def case4NTree_0_2 : List ℕ := case4NShard_0 ++ case4NShard_1
theorem case4NTree_0_2_len : case4NTree_0_2.length = 666 := by simp only [case4NTree_0_2, List.length_append, case4NShard_0_length, case4NShard_1_length]
def case4NTree_3_5 : List ℕ := case4NShard_3 ++ case4NShard_4
theorem case4NTree_3_5_len : case4NTree_3_5.length = 665 := by simp only [case4NTree_3_5, List.length_append, case4NShard_3_length, case4NShard_4_length]
def case4NTree_2_5 : List ℕ := case4NShard_2 ++ case4NTree_3_5
theorem case4NTree_2_5_len : case4NTree_2_5.length = 998 := by simp only [case4NTree_2_5, List.length_append, case4NShard_2_length, case4NTree_3_5_len]
def case4NTree_0_5 : List ℕ := case4NTree_0_2 ++ case4NTree_2_5
theorem case4NTree_0_5_len : case4NTree_0_5.length = 1664 := by simp only [case4NTree_0_5, List.length_append, case4NTree_0_2_len, case4NTree_2_5_len]
abbrev case4NPacked : List ℕ := case4NTree_0_5
theorem case4NPacked_length : case4NPacked.length = 1664 := case4NTree_0_5_len
def case4N : List (List ℕ) := case4NPacked.map (fun x => (List.range 1664).map (getLimb 32 x))
theorem case4N_length : case4N.length = 1664 := by simp [case4N, case4NPacked_length]
end Conjectures.Erdos.P931
