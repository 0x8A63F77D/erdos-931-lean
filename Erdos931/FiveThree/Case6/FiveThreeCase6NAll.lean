module
public import Erdos931.FiveThree.Case6.FiveThreeCase6N0
public import Erdos931.FiveThree.Case6.FiveThreeCase6N1
public import Erdos931.FiveThree.Case6.FiveThreeCase6N2
public import Erdos931.FiveThree.Case6.FiveThreeCase6N3
public import Erdos931.FiveThree.Case6.FiveThreeCase6N4

@[expose] public section
namespace Conjectures.Erdos.P931
def case6NTree_0_2 : List ℕ := case6NShard_0 ++ case6NShard_1
theorem case6NTree_0_2_len : case6NTree_0_2.length = 642 := by simp only [case6NTree_0_2, List.length_append, case6NShard_0_length, case6NShard_1_length]
def case6NTree_3_5 : List ℕ := case6NShard_3 ++ case6NShard_4
theorem case6NTree_3_5_len : case6NTree_3_5.length = 638 := by simp only [case6NTree_3_5, List.length_append, case6NShard_3_length, case6NShard_4_length]
def case6NTree_2_5 : List ℕ := case6NShard_2 ++ case6NTree_3_5
theorem case6NTree_2_5_len : case6NTree_2_5.length = 959 := by simp only [case6NTree_2_5, List.length_append, case6NShard_2_length, case6NTree_3_5_len]
def case6NTree_0_5 : List ℕ := case6NTree_0_2 ++ case6NTree_2_5
theorem case6NTree_0_5_len : case6NTree_0_5.length = 1601 := by simp only [case6NTree_0_5, List.length_append, case6NTree_0_2_len, case6NTree_2_5_len]
abbrev case6NPacked : List ℕ := case6NTree_0_5
theorem case6NPacked_length : case6NPacked.length = 1601 := case6NTree_0_5_len
def case6N : List (List ℕ) := case6NPacked.map (fun x => (List.range 1601).map (getLimb 32 x))
theorem case6N_length : case6N.length = 1601 := by simp [case6N, case6NPacked_length]
end Conjectures.Erdos.P931
