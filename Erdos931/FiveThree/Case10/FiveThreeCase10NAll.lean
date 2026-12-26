module
public import Erdos931.FiveThree.Case10.FiveThreeCase10N0
public import Erdos931.FiveThree.Case10.FiveThreeCase10N1
public import Erdos931.FiveThree.Case10.FiveThreeCase10N2

@[expose] public section
namespace Conjectures.Erdos.P931
def case10NTree_1_3 : List ℕ := case10NShard_1 ++ case10NShard_2
theorem case10NTree_1_3_len : case10NTree_1_3.length = 678 := by simp only [case10NTree_1_3, List.length_append, case10NShard_1_length, case10NShard_2_length]
def case10NTree_0_3 : List ℕ := case10NShard_0 ++ case10NTree_1_3
theorem case10NTree_0_3_len : case10NTree_0_3.length = 1017 := by simp only [case10NTree_0_3, List.length_append, case10NShard_0_length, case10NTree_1_3_len]
abbrev case10NPacked : List ℕ := case10NTree_0_3
theorem case10NPacked_length : case10NPacked.length = 1017 := case10NTree_0_3_len
def case10N : List (List ℕ) := case10NPacked.map (fun x => (List.range 1017).map (getLimb 32 x))
theorem case10N_length : case10N.length = 1017 := by simp [case10N, case10NPacked_length]
end Conjectures.Erdos.P931
