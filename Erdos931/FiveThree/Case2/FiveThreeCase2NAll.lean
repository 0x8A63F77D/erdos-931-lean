module
public import Erdos931.FiveThree.Case2.FiveThreeCase2N0
public import Erdos931.FiveThree.Case2.FiveThreeCase2N1
public import Erdos931.FiveThree.Case2.FiveThreeCase2N2

@[expose] public section
namespace Conjectures.Erdos.P931
def case2NTree_1_3 : List ℕ := case2NShard_1 ++ case2NShard_2
theorem case2NTree_1_3_len : case2NTree_1_3.length = 700 := by simp only [case2NTree_1_3, List.length_append, case2NShard_1_length, case2NShard_2_length]
def case2NTree_0_3 : List ℕ := case2NShard_0 ++ case2NTree_1_3
theorem case2NTree_0_3_len : case2NTree_0_3.length = 1050 := by simp only [case2NTree_0_3, List.length_append, case2NShard_0_length, case2NTree_1_3_len]
abbrev case2NPacked : List ℕ := case2NTree_0_3
theorem case2NPacked_length : case2NPacked.length = 1050 := case2NTree_0_3_len
def case2N : List (List ℕ) := case2NPacked.map (fun x => (List.range 1050).map (getLimb 32 x))
theorem case2N_length : case2N.length = 1050 := by simp [case2N, case2NPacked_length]
end Conjectures.Erdos.P931
