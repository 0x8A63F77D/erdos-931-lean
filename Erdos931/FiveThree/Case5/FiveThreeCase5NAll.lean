module
public import Erdos931.FiveThree.Case5.FiveThreeCase5N0
public import Erdos931.FiveThree.Case5.FiveThreeCase5N1
public import Erdos931.FiveThree.Case5.FiveThreeCase5N2
public import Erdos931.FiveThree.Case5.FiveThreeCase5N3

@[expose] public section
namespace Conjectures.Erdos.P931
def case5NTree_0_2 : List ℕ := case5NShard_0 ++ case5NShard_1
theorem case5NTree_0_2_len : case5NTree_0_2.length = 700 := by simp only [case5NTree_0_2, List.length_append, case5NShard_0_length, case5NShard_1_length]
def case5NTree_2_4 : List ℕ := case5NShard_2 ++ case5NShard_3
theorem case5NTree_2_4_len : case5NTree_2_4.length = 697 := by simp only [case5NTree_2_4, List.length_append, case5NShard_2_length, case5NShard_3_length]
def case5NTree_0_4 : List ℕ := case5NTree_0_2 ++ case5NTree_2_4
theorem case5NTree_0_4_len : case5NTree_0_4.length = 1397 := by simp only [case5NTree_0_4, List.length_append, case5NTree_0_2_len, case5NTree_2_4_len]
abbrev case5NPacked : List ℕ := case5NTree_0_4
theorem case5NPacked_length : case5NPacked.length = 1397 := case5NTree_0_4_len
def case5N : List (List ℕ) := case5NPacked.map (fun x => (List.range 1397).map (getLimb 32 x))
theorem case5N_length : case5N.length = 1397 := by simp [case5N, case5NPacked_length]
end Conjectures.Erdos.P931
