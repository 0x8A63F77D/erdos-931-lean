module
public import Erdos931.FiveThree.Case9.FiveThreeCase9N0
public import Erdos931.FiveThree.Case9.FiveThreeCase9N1
public import Erdos931.FiveThree.Case9.FiveThreeCase9N2
public import Erdos931.FiveThree.Case9.FiveThreeCase9N3
public import Erdos931.FiveThree.Case9.FiveThreeCase9N4
public import Erdos931.FiveThree.Case9.FiveThreeCase9N5

@[expose] public section
namespace Conjectures.Erdos.P931
def case9NTree_1_3 : List ℕ := case9NShard_1 ++ case9NShard_2
theorem case9NTree_1_3_len : case9NTree_1_3.length = 640 := by simp only [case9NTree_1_3, List.length_append, case9NShard_1_length, case9NShard_2_length]
def case9NTree_0_3 : List ℕ := case9NShard_0 ++ case9NTree_1_3
theorem case9NTree_0_3_len : case9NTree_0_3.length = 960 := by simp only [case9NTree_0_3, List.length_append, case9NShard_0_length, case9NTree_1_3_len]
def case9NTree_4_6 : List ℕ := case9NShard_4 ++ case9NShard_5
theorem case9NTree_4_6_len : case9NTree_4_6.length = 639 := by simp only [case9NTree_4_6, List.length_append, case9NShard_4_length, case9NShard_5_length]
def case9NTree_3_6 : List ℕ := case9NShard_3 ++ case9NTree_4_6
theorem case9NTree_3_6_len : case9NTree_3_6.length = 959 := by simp only [case9NTree_3_6, List.length_append, case9NShard_3_length, case9NTree_4_6_len]
def case9NTree_0_6 : List ℕ := case9NTree_0_3 ++ case9NTree_3_6
theorem case9NTree_0_6_len : case9NTree_0_6.length = 1919 := by simp only [case9NTree_0_6, List.length_append, case9NTree_0_3_len, case9NTree_3_6_len]
abbrev case9NPacked : List ℕ := case9NTree_0_6
theorem case9NPacked_length : case9NPacked.length = 1919 := case9NTree_0_6_len
def case9N : List (List ℕ) := case9NPacked.map (fun x => (List.range 1919).map (getLimb 32 x))
theorem case9N_length : case9N.length = 1919 := by simp [case9N, case9NPacked_length]
end Conjectures.Erdos.P931
