module
public import Erdos931.FiveThree.Case3.FiveThreeCase3N0
public import Erdos931.FiveThree.Case3.FiveThreeCase3N1
public import Erdos931.FiveThree.Case3.FiveThreeCase3N2
public import Erdos931.FiveThree.Case3.FiveThreeCase3N3
public import Erdos931.FiveThree.Case3.FiveThreeCase3N4

@[expose] public section
namespace Conjectures.Erdos.P931
def case3NTree_0_2 : List ℕ := case3NShard_0 ++ case3NShard_1
theorem case3NTree_0_2_len : case3NTree_0_2.length = 660 := by simp only [case3NTree_0_2, List.length_append, case3NShard_0_length, case3NShard_1_length]
def case3NTree_3_5 : List ℕ := case3NShard_3 ++ case3NShard_4
theorem case3NTree_3_5_len : case3NTree_3_5.length = 659 := by simp only [case3NTree_3_5, List.length_append, case3NShard_3_length, case3NShard_4_length]
def case3NTree_2_5 : List ℕ := case3NShard_2 ++ case3NTree_3_5
theorem case3NTree_2_5_len : case3NTree_2_5.length = 989 := by simp only [case3NTree_2_5, List.length_append, case3NShard_2_length, case3NTree_3_5_len]
def case3NTree_0_5 : List ℕ := case3NTree_0_2 ++ case3NTree_2_5
theorem case3NTree_0_5_len : case3NTree_0_5.length = 1649 := by simp only [case3NTree_0_5, List.length_append, case3NTree_0_2_len, case3NTree_2_5_len]
abbrev case3NPacked : List ℕ := case3NTree_0_5
theorem case3NPacked_length : case3NPacked.length = 1649 := case3NTree_0_5_len
def case3N : List (List ℕ) := case3NPacked.map (fun x => (List.range 1649).map (getLimb 32 x))
theorem case3N_length : case3N.length = 1649 := by simp [case3N, case3NPacked_length]
end Conjectures.Erdos.P931
