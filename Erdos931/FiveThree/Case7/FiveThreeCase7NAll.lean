module
public import Erdos931.FiveThree.Case7.FiveThreeCase7N0
public import Erdos931.FiveThree.Case7.FiveThreeCase7N1
public import Erdos931.FiveThree.Case7.FiveThreeCase7N2
public import Erdos931.FiveThree.Case7.FiveThreeCase7N3
public import Erdos931.FiveThree.Case7.FiveThreeCase7N4

@[expose] public section
namespace Conjectures.Erdos.P931
def case7NTree_0_2 : List ℕ := case7NShard_0 ++ case7NShard_1
theorem case7NTree_0_2_len : case7NTree_0_2.length = 642 := by simp only [case7NTree_0_2, List.length_append, case7NShard_0_length, case7NShard_1_length]
def case7NTree_3_5 : List ℕ := case7NShard_3 ++ case7NShard_4
theorem case7NTree_3_5_len : case7NTree_3_5.length = 638 := by simp only [case7NTree_3_5, List.length_append, case7NShard_3_length, case7NShard_4_length]
def case7NTree_2_5 : List ℕ := case7NShard_2 ++ case7NTree_3_5
theorem case7NTree_2_5_len : case7NTree_2_5.length = 959 := by simp only [case7NTree_2_5, List.length_append, case7NShard_2_length, case7NTree_3_5_len]
def case7NTree_0_5 : List ℕ := case7NTree_0_2 ++ case7NTree_2_5
theorem case7NTree_0_5_len : case7NTree_0_5.length = 1601 := by simp only [case7NTree_0_5, List.length_append, case7NTree_0_2_len, case7NTree_2_5_len]
abbrev case7NPacked : List ℕ := case7NTree_0_5
theorem case7NPacked_length : case7NPacked.length = 1601 := case7NTree_0_5_len
def case7N : List (List ℕ) := case7NPacked.map (fun x => (List.range 1601).map (getLimb 32 x))
theorem case7N_length : case7N.length = 1601 := by simp [case7N, case7NPacked_length]
end Conjectures.Erdos.P931
