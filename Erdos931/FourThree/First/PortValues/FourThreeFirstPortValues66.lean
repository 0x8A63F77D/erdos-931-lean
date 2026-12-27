module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue66_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 66) firstBEntry110.2) && (sparseRow (firstLookupBlock firstBlockCache 66) firstBEntry111.2)) && ((sparseRow (firstLookupBlock firstBlockCache 66) firstBEntry154.2) && (sparseRow (firstLookupBlock firstBlockCache 66) firstBEntry155.2))) && (((sparseRow (firstLookupBlock firstBlockCache 66) firstBEntry156.2) && (sparseRow (firstLookupBlock firstBlockCache 66) firstBEntry159.2)) && ((sparseRow (firstLookupBlock firstBlockCache 66) firstBEntry162.2) && (sparseRow (firstLookupBlock firstBlockCache 66) firstBEntry168.2)))) = true := by decide +kernel

theorem firstPortValue66_0_0 : firstRowOk ((66,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 66 firstBEntry110 firstPortBLookup110 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue66_0_0_batch).1).1).1))
#print axioms firstPortValue66_0_0

theorem firstPortKey66_0_0 : decide (((66,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey66_0_0

theorem firstPortValue66_0_1 : firstRowOk ((66,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 66 firstBEntry111 firstPortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue66_0_0_batch).1).1).2))
#print axioms firstPortValue66_0_1

theorem firstPortKey66_0_1 : decide (((66,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey66_0_1

theorem firstPortValue66_0_2 : firstRowOk ((66,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 66 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue66_0_0_batch).1).2).1))
#print axioms firstPortValue66_0_2

theorem firstPortKey66_0_2 : decide (((66,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey66_0_2

theorem firstPortValue66_0_3 : firstRowOk ((66,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 66 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue66_0_0_batch).1).2).2))
#print axioms firstPortValue66_0_3

theorem firstPortKey66_0_3 : decide (((66,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey66_0_3

theorem firstPortValue66_0_4 : firstRowOk ((66,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 66 firstBEntry156 firstPortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue66_0_0_batch).2).1).1))
#print axioms firstPortValue66_0_4

theorem firstPortKey66_0_4 : decide (((66,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey66_0_4

theorem firstPortValue66_0_5 : firstRowOk ((66,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 66 firstBEntry159 firstPortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue66_0_0_batch).2).1).2))
#print axioms firstPortValue66_0_5

theorem firstPortKey66_0_5 : decide (((66,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey66_0_5

theorem firstPortValue66_0_6 : firstRowOk ((66,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 66 firstBEntry162 firstPortBLookup162 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue66_0_0_batch).2).2).1))
#print axioms firstPortValue66_0_6

theorem firstPortKey66_0_6 : decide (((66,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey66_0_6

theorem firstPortValue66_0_7 : firstRowOk ((66,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 66 firstBEntry168 firstPortBLookup168 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue66_0_0_batch).2).2).2))
#print axioms firstPortValue66_0_7

theorem firstPortKey66_0_7 : decide (((66,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem168)
#print axioms firstPortKey66_0_7

theorem firstPortValues66Part0 : firstR66Part0.all firstRowOk = true := by
  simp only [firstR66Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue66_0_0, firstPortValue66_0_1, firstPortValue66_0_2, firstPortValue66_0_3, firstPortValue66_0_4, firstPortValue66_0_5, firstPortValue66_0_6, firstPortValue66_0_7]
#print axioms firstPortValues66Part0

theorem firstPortKeys66Part0 : firstR66Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR66Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey66_0_0, firstPortKey66_0_1, firstPortKey66_0_2, firstPortKey66_0_3, firstPortKey66_0_4, firstPortKey66_0_5, firstPortKey66_0_6, firstPortKey66_0_7, True.intro⟩
#print axioms firstPortKeys66Part0

private theorem firstPortValue66_1_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 66) firstBEntry157.2) && (sparseRow (firstLookupBlock firstBlockCache 66) firstBEntry160.2)) && ((sparseRow (firstLookupBlock firstBlockCache 66) firstBEntry163.2) && (sparseRow (firstLookupBlock firstBlockCache 66) firstBEntry169.2))) && (((sparseRow (firstLookupBlock firstBlockCache 66) firstBEntry164.2) && (sparseRow (firstLookupBlock firstBlockCache 66) firstBEntry170.2)) && ((sparseRow (firstLookupBlock firstBlockCache 66) firstBEntry158.2) && (sparseRow (firstLookupBlock firstBlockCache 66) firstBEntry161.2)))) = true := by decide +kernel

theorem firstPortValue66_1_0 : firstRowOk ((66,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 66 firstBEntry157 firstPortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue66_1_0_batch).1).1).1))
#print axioms firstPortValue66_1_0

theorem firstPortKey66_1_0 : decide (((66,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey66_1_0

theorem firstPortValue66_1_1 : firstRowOk ((66,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 66 firstBEntry160 firstPortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue66_1_0_batch).1).1).2))
#print axioms firstPortValue66_1_1

theorem firstPortKey66_1_1 : decide (((66,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey66_1_1

theorem firstPortValue66_1_2 : firstRowOk ((66,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 66 firstBEntry163 firstPortBLookup163 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue66_1_0_batch).1).2).1))
#print axioms firstPortValue66_1_2

theorem firstPortKey66_1_2 : decide (((66,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey66_1_2

theorem firstPortValue66_1_3 : firstRowOk ((66,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 66 firstBEntry169 firstPortBLookup169 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue66_1_0_batch).1).2).2))
#print axioms firstPortValue66_1_3

theorem firstPortKey66_1_3 : decide (((66,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem169)
#print axioms firstPortKey66_1_3

theorem firstPortValue66_1_4 : firstRowOk ((66,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 66 firstBEntry164 firstPortBLookup164 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue66_1_0_batch).2).1).1))
#print axioms firstPortValue66_1_4

theorem firstPortKey66_1_4 : decide (((66,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey66_1_4

theorem firstPortValue66_1_5 : firstRowOk ((66,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 66 firstBEntry170 firstPortBLookup170 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue66_1_0_batch).2).1).2))
#print axioms firstPortValue66_1_5

theorem firstPortKey66_1_5 : decide (((66,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem170)
#print axioms firstPortKey66_1_5

theorem firstPortValue66_1_6 : firstRowOk ((66,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 66 firstBEntry158 firstPortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue66_1_0_batch).2).2).1))
#print axioms firstPortValue66_1_6

theorem firstPortKey66_1_6 : decide (((66,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey66_1_6

theorem firstPortValue66_1_7 : firstRowOk ((66,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 66 firstBEntry161 firstPortBLookup161 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue66_1_0_batch).2).2).2))
#print axioms firstPortValue66_1_7

theorem firstPortKey66_1_7 : decide (((66,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem161)
#print axioms firstPortKey66_1_7

theorem firstPortValues66Part1 : firstR66Part1.all firstRowOk = true := by
  simp only [firstR66Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue66_1_0, firstPortValue66_1_1, firstPortValue66_1_2, firstPortValue66_1_3, firstPortValue66_1_4, firstPortValue66_1_5, firstPortValue66_1_6, firstPortValue66_1_7]
#print axioms firstPortValues66Part1

theorem firstPortKeys66Part1 : firstR66Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR66Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey66_1_0, firstPortKey66_1_1, firstPortKey66_1_2, firstPortKey66_1_3, firstPortKey66_1_4, firstPortKey66_1_5, firstPortKey66_1_6, firstPortKey66_1_7, True.intro⟩
#print axioms firstPortKeys66Part1

private theorem firstPortValue66_2_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 66) firstBEntry165.2) && ((sparseRow (firstLookupBlock firstBlockCache 66) firstBEntry171.2) && (sparseRow (firstLookupBlock firstBlockCache 66) firstBEntry166.2))) && ((sparseRow (firstLookupBlock firstBlockCache 66) firstBEntry172.2) && ((sparseRow (firstLookupBlock firstBlockCache 66) firstBEntry167.2) && (sparseRow (firstLookupBlock firstBlockCache 66) firstBEntry173.2)))) = true := by decide +kernel

theorem firstPortValue66_2_0 : firstRowOk ((66,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 66 firstBEntry165 firstPortBLookup165 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue66_2_0_batch).1).1))
#print axioms firstPortValue66_2_0

theorem firstPortKey66_2_0 : decide (((66,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem165)
#print axioms firstPortKey66_2_0

theorem firstPortValue66_2_1 : firstRowOk ((66,⟨3,1,2,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 66 firstBEntry171 firstPortBLookup171 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue66_2_0_batch).1).2).1))
#print axioms firstPortValue66_2_1

theorem firstPortKey66_2_1 : decide (((66,⟨3,1,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem171)
#print axioms firstPortKey66_2_1

theorem firstPortValue66_2_2 : firstRowOk ((66,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 66 firstBEntry166 firstPortBLookup166 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue66_2_0_batch).1).2).2))
#print axioms firstPortValue66_2_2

theorem firstPortKey66_2_2 : decide (((66,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem166)
#print axioms firstPortKey66_2_2

theorem firstPortValue66_2_3 : firstRowOk ((66,⟨3,1,2,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 66 firstBEntry172 firstPortBLookup172 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue66_2_0_batch).2).1))
#print axioms firstPortValue66_2_3

theorem firstPortKey66_2_3 : decide (((66,⟨3,1,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem172)
#print axioms firstPortKey66_2_3

theorem firstPortValue66_2_4 : firstRowOk ((66,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 66 firstBEntry167 firstPortBLookup167 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue66_2_0_batch).2).2).1))
#print axioms firstPortValue66_2_4

theorem firstPortKey66_2_4 : decide (((66,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem167)
#print axioms firstPortKey66_2_4

theorem firstPortValue66_2_5 : firstRowOk ((66,⟨3,1,3,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 66 firstBEntry173 firstPortBLookup173 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue66_2_0_batch).2).2).2))
#print axioms firstPortValue66_2_5

theorem firstPortKey66_2_5 : decide (((66,⟨3,1,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem173)
#print axioms firstPortKey66_2_5

theorem firstPortValues66Part2 : firstR66Part2.all firstRowOk = true := by
  simp only [firstR66Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue66_2_0, firstPortValue66_2_1, firstPortValue66_2_2, firstPortValue66_2_3, firstPortValue66_2_4, firstPortValue66_2_5]
#print axioms firstPortValues66Part2

theorem firstPortKeys66Part2 : firstR66Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR66Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey66_2_0, firstPortKey66_2_1, firstPortKey66_2_2, firstPortKey66_2_3, firstPortKey66_2_4, firstPortKey66_2_5, True.intro⟩
#print axioms firstPortKeys66Part2

theorem firstPortValues66 : firstR66.all firstRowOk = true := by
  simp only [firstR66, List.all_append, Bool.true_and, firstPortValues66Part0, firstPortValues66Part1, firstPortValues66Part2]
#print axioms firstPortValues66

theorem firstPortKeys66 : firstR66.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR66, List.all_append, Bool.true_and, firstPortKeys66Part0, firstPortKeys66Part1, firstPortKeys66Part2]
#print axioms firstPortKeys66

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue67_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry154.2) && (sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry155.2)) && ((sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry156.2) && (sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry159.2))) && (((sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry162.2) && (sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry168.2)) && ((sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry174.2) && (sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry157.2)))) = true := by decide +kernel

theorem firstPortValue67_0_0 : firstRowOk ((67,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_0_0_batch).1).1).1))
#print axioms firstPortValue67_0_0

theorem firstPortKey67_0_0 : decide (((67,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey67_0_0

theorem firstPortValue67_0_1 : firstRowOk ((67,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_0_0_batch).1).1).2))
#print axioms firstPortValue67_0_1

theorem firstPortKey67_0_1 : decide (((67,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey67_0_1

theorem firstPortValue67_0_2 : firstRowOk ((67,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry156 firstPortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_0_0_batch).1).2).1))
#print axioms firstPortValue67_0_2

theorem firstPortKey67_0_2 : decide (((67,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey67_0_2

theorem firstPortValue67_0_3 : firstRowOk ((67,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry159 firstPortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_0_0_batch).1).2).2))
#print axioms firstPortValue67_0_3

theorem firstPortKey67_0_3 : decide (((67,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey67_0_3

theorem firstPortValue67_0_4 : firstRowOk ((67,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry162 firstPortBLookup162 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_0_0_batch).2).1).1))
#print axioms firstPortValue67_0_4

theorem firstPortKey67_0_4 : decide (((67,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey67_0_4

theorem firstPortValue67_0_5 : firstRowOk ((67,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry168 firstPortBLookup168 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_0_0_batch).2).1).2))
#print axioms firstPortValue67_0_5

theorem firstPortKey67_0_5 : decide (((67,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem168)
#print axioms firstPortKey67_0_5

theorem firstPortValue67_0_6 : firstRowOk ((67,⟨3,1,1,1,6,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry174 firstPortBLookup174 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_0_0_batch).2).2).1))
#print axioms firstPortValue67_0_6

theorem firstPortKey67_0_6 : decide (((67,⟨3,1,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem174)
#print axioms firstPortKey67_0_6

theorem firstPortValue67_0_7 : firstRowOk ((67,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry157 firstPortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_0_0_batch).2).2).2))
#print axioms firstPortValue67_0_7

theorem firstPortKey67_0_7 : decide (((67,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey67_0_7

theorem firstPortValues67Part0 : firstR67Part0.all firstRowOk = true := by
  simp only [firstR67Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue67_0_0, firstPortValue67_0_1, firstPortValue67_0_2, firstPortValue67_0_3, firstPortValue67_0_4, firstPortValue67_0_5, firstPortValue67_0_6, firstPortValue67_0_7]
#print axioms firstPortValues67Part0

theorem firstPortKeys67Part0 : firstR67Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR67Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey67_0_0, firstPortKey67_0_1, firstPortKey67_0_2, firstPortKey67_0_3, firstPortKey67_0_4, firstPortKey67_0_5, firstPortKey67_0_6, firstPortKey67_0_7, True.intro⟩
#print axioms firstPortKeys67Part0

private theorem firstPortValue67_1_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry160.2) && (sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry163.2)) && ((sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry169.2) && (sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry175.2))) && (((sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry164.2) && (sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry170.2)) && ((sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry176.2) && (sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry177.2)))) = true := by decide +kernel

theorem firstPortValue67_1_0 : firstRowOk ((67,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry160 firstPortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_1_0_batch).1).1).1))
#print axioms firstPortValue67_1_0

theorem firstPortKey67_1_0 : decide (((67,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey67_1_0

theorem firstPortValue67_1_1 : firstRowOk ((67,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry163 firstPortBLookup163 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_1_0_batch).1).1).2))
#print axioms firstPortValue67_1_1

theorem firstPortKey67_1_1 : decide (((67,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey67_1_1

theorem firstPortValue67_1_2 : firstRowOk ((67,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry169 firstPortBLookup169 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_1_0_batch).1).2).1))
#print axioms firstPortValue67_1_2

theorem firstPortKey67_1_2 : decide (((67,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem169)
#print axioms firstPortKey67_1_2

theorem firstPortValue67_1_3 : firstRowOk ((67,⟨3,1,1,1,4,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry175 firstPortBLookup175 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_1_0_batch).1).2).2))
#print axioms firstPortValue67_1_3

theorem firstPortKey67_1_3 : decide (((67,⟨3,1,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem175)
#print axioms firstPortKey67_1_3

theorem firstPortValue67_1_4 : firstRowOk ((67,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry164 firstPortBLookup164 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_1_0_batch).2).1).1))
#print axioms firstPortValue67_1_4

theorem firstPortKey67_1_4 : decide (((67,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey67_1_4

theorem firstPortValue67_1_5 : firstRowOk ((67,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry170 firstPortBLookup170 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_1_0_batch).2).1).2))
#print axioms firstPortValue67_1_5

theorem firstPortKey67_1_5 : decide (((67,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem170)
#print axioms firstPortKey67_1_5

theorem firstPortValue67_1_6 : firstRowOk ((67,⟨3,1,1,1,2,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry176 firstPortBLookup176 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_1_0_batch).2).2).1))
#print axioms firstPortValue67_1_6

theorem firstPortKey67_1_6 : decide (((67,⟨3,1,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem176)
#print axioms firstPortKey67_1_6

theorem firstPortValue67_1_7 : firstRowOk ((67,⟨3,1,1,1,0,3⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry177 firstPortBLookup177 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_1_0_batch).2).2).2))
#print axioms firstPortValue67_1_7

theorem firstPortKey67_1_7 : decide (((67,⟨3,1,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem177)
#print axioms firstPortKey67_1_7

theorem firstPortValues67Part1 : firstR67Part1.all firstRowOk = true := by
  simp only [firstR67Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue67_1_0, firstPortValue67_1_1, firstPortValue67_1_2, firstPortValue67_1_3, firstPortValue67_1_4, firstPortValue67_1_5, firstPortValue67_1_6, firstPortValue67_1_7]
#print axioms firstPortValues67Part1

theorem firstPortKeys67Part1 : firstR67Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR67Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey67_1_0, firstPortKey67_1_1, firstPortKey67_1_2, firstPortKey67_1_3, firstPortKey67_1_4, firstPortKey67_1_5, firstPortKey67_1_6, firstPortKey67_1_7, True.intro⟩
#print axioms firstPortKeys67Part1

private theorem firstPortValue67_2_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry178.2) && (sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry158.2)) && ((sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry161.2) && (sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry165.2))) && (((sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry171.2) && (sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry179.2)) && ((sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry166.2) && (sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry172.2)))) = true := by decide +kernel

theorem firstPortValue67_2_0 : firstRowOk ((67,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry178 firstPortBLookup178 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_2_0_batch).1).1).1))
#print axioms firstPortValue67_2_0

theorem firstPortKey67_2_0 : decide (((67,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem178)
#print axioms firstPortKey67_2_0

theorem firstPortValue67_2_1 : firstRowOk ((67,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry158 firstPortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_2_0_batch).1).1).2))
#print axioms firstPortValue67_2_1

theorem firstPortKey67_2_1 : decide (((67,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey67_2_1

theorem firstPortValue67_2_2 : firstRowOk ((67,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry161 firstPortBLookup161 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_2_0_batch).1).2).1))
#print axioms firstPortValue67_2_2

theorem firstPortKey67_2_2 : decide (((67,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem161)
#print axioms firstPortKey67_2_2

theorem firstPortValue67_2_3 : firstRowOk ((67,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry165 firstPortBLookup165 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_2_0_batch).1).2).2))
#print axioms firstPortValue67_2_3

theorem firstPortKey67_2_3 : decide (((67,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem165)
#print axioms firstPortKey67_2_3

theorem firstPortValue67_2_4 : firstRowOk ((67,⟨3,1,2,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry171 firstPortBLookup171 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_2_0_batch).2).1).1))
#print axioms firstPortValue67_2_4

theorem firstPortKey67_2_4 : decide (((67,⟨3,1,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem171)
#print axioms firstPortKey67_2_4

theorem firstPortValue67_2_5 : firstRowOk ((67,⟨3,1,2,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry179 firstPortBLookup179 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_2_0_batch).2).1).2))
#print axioms firstPortValue67_2_5

theorem firstPortKey67_2_5 : decide (((67,⟨3,1,2,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem179)
#print axioms firstPortKey67_2_5

theorem firstPortValue67_2_6 : firstRowOk ((67,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry166 firstPortBLookup166 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_2_0_batch).2).2).1))
#print axioms firstPortValue67_2_6

theorem firstPortKey67_2_6 : decide (((67,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem166)
#print axioms firstPortKey67_2_6

theorem firstPortValue67_2_7 : firstRowOk ((67,⟨3,1,2,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry172 firstPortBLookup172 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_2_0_batch).2).2).2))
#print axioms firstPortValue67_2_7

theorem firstPortKey67_2_7 : decide (((67,⟨3,1,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem172)
#print axioms firstPortKey67_2_7

theorem firstPortValues67Part2 : firstR67Part2.all firstRowOk = true := by
  simp only [firstR67Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue67_2_0, firstPortValue67_2_1, firstPortValue67_2_2, firstPortValue67_2_3, firstPortValue67_2_4, firstPortValue67_2_5, firstPortValue67_2_6, firstPortValue67_2_7]
#print axioms firstPortValues67Part2

theorem firstPortKeys67Part2 : firstR67Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR67Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey67_2_0, firstPortKey67_2_1, firstPortKey67_2_2, firstPortKey67_2_3, firstPortKey67_2_4, firstPortKey67_2_5, firstPortKey67_2_6, firstPortKey67_2_7, True.intro⟩
#print axioms firstPortKeys67Part2

private theorem firstPortValue67_3_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry180.2) && ((sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry181.2) && (sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry167.2))) && (((sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry173.2) && (sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry182.2)) && ((sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry183.2) && (sparseRow (firstLookupBlock firstBlockCache 67) firstBEntry184.2)))) = true := by decide +kernel

theorem firstPortValue67_3_0 : firstRowOk ((67,⟨3,1,2,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry180 firstPortBLookup180 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue67_3_0_batch).1).1))
#print axioms firstPortValue67_3_0

theorem firstPortKey67_3_0 : decide (((67,⟨3,1,2,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem180)
#print axioms firstPortKey67_3_0

theorem firstPortValue67_3_1 : firstRowOk ((67,⟨3,1,2,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry181 firstPortBLookup181 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_3_0_batch).1).2).1))
#print axioms firstPortValue67_3_1

theorem firstPortKey67_3_1 : decide (((67,⟨3,1,2,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem181)
#print axioms firstPortKey67_3_1

theorem firstPortValue67_3_2 : firstRowOk ((67,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry167 firstPortBLookup167 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_3_0_batch).1).2).2))
#print axioms firstPortValue67_3_2

theorem firstPortKey67_3_2 : decide (((67,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem167)
#print axioms firstPortKey67_3_2

theorem firstPortValue67_3_3 : firstRowOk ((67,⟨3,1,3,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry173 firstPortBLookup173 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_3_0_batch).2).1).1))
#print axioms firstPortValue67_3_3

theorem firstPortKey67_3_3 : decide (((67,⟨3,1,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem173)
#print axioms firstPortKey67_3_3

theorem firstPortValue67_3_4 : firstRowOk ((67,⟨3,1,3,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry182 firstPortBLookup182 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_3_0_batch).2).1).2))
#print axioms firstPortValue67_3_4

theorem firstPortKey67_3_4 : decide (((67,⟨3,1,3,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem182)
#print axioms firstPortKey67_3_4

theorem firstPortValue67_3_5 : firstRowOk ((67,⟨3,1,3,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry183 firstPortBLookup183 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_3_0_batch).2).2).1))
#print axioms firstPortValue67_3_5

theorem firstPortKey67_3_5 : decide (((67,⟨3,1,3,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem183)
#print axioms firstPortKey67_3_5

theorem firstPortValue67_3_6 : firstRowOk ((67,⟨3,1,4,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 67 firstBEntry184 firstPortBLookup184 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue67_3_0_batch).2).2).2))
#print axioms firstPortValue67_3_6

theorem firstPortKey67_3_6 : decide (((67,⟨3,1,4,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem184)
#print axioms firstPortKey67_3_6

theorem firstPortValues67Part3 : firstR67Part3.all firstRowOk = true := by
  simp only [firstR67Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue67_3_0, firstPortValue67_3_1, firstPortValue67_3_2, firstPortValue67_3_3, firstPortValue67_3_4, firstPortValue67_3_5, firstPortValue67_3_6]
#print axioms firstPortValues67Part3

theorem firstPortKeys67Part3 : firstR67Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR67Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey67_3_0, firstPortKey67_3_1, firstPortKey67_3_2, firstPortKey67_3_3, firstPortKey67_3_4, firstPortKey67_3_5, firstPortKey67_3_6, True.intro⟩
#print axioms firstPortKeys67Part3

theorem firstPortValues67 : firstR67.all firstRowOk = true := by
  simp only [firstR67, List.all_append, Bool.true_and, firstPortValues67Part0, firstPortValues67Part1, firstPortValues67Part2, firstPortValues67Part3]
#print axioms firstPortValues67

theorem firstPortKeys67 : firstR67.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR67, List.all_append, Bool.true_and, firstPortKeys67Part0, firstPortKeys67Part1, firstPortKeys67Part2, firstPortKeys67Part3]
#print axioms firstPortKeys67

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue68_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry154.2) && (sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry155.2)) && ((sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry156.2) && (sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry159.2))) && (((sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry162.2) && (sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry168.2)) && ((sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry174.2) && (sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry185.2)))) = true := by decide +kernel

theorem firstPortValue68_0_0 : firstRowOk ((68,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_0_0_batch).1).1).1))
#print axioms firstPortValue68_0_0

theorem firstPortKey68_0_0 : decide (((68,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey68_0_0

theorem firstPortValue68_0_1 : firstRowOk ((68,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_0_0_batch).1).1).2))
#print axioms firstPortValue68_0_1

theorem firstPortKey68_0_1 : decide (((68,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey68_0_1

theorem firstPortValue68_0_2 : firstRowOk ((68,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry156 firstPortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_0_0_batch).1).2).1))
#print axioms firstPortValue68_0_2

theorem firstPortKey68_0_2 : decide (((68,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey68_0_2

theorem firstPortValue68_0_3 : firstRowOk ((68,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry159 firstPortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_0_0_batch).1).2).2))
#print axioms firstPortValue68_0_3

theorem firstPortKey68_0_3 : decide (((68,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey68_0_3

theorem firstPortValue68_0_4 : firstRowOk ((68,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry162 firstPortBLookup162 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_0_0_batch).2).1).1))
#print axioms firstPortValue68_0_4

theorem firstPortKey68_0_4 : decide (((68,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey68_0_4

theorem firstPortValue68_0_5 : firstRowOk ((68,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry168 firstPortBLookup168 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_0_0_batch).2).1).2))
#print axioms firstPortValue68_0_5

theorem firstPortKey68_0_5 : decide (((68,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem168)
#print axioms firstPortKey68_0_5

theorem firstPortValue68_0_6 : firstRowOk ((68,⟨3,1,1,1,6,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry174 firstPortBLookup174 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_0_0_batch).2).2).1))
#print axioms firstPortValue68_0_6

theorem firstPortKey68_0_6 : decide (((68,⟨3,1,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem174)
#print axioms firstPortKey68_0_6

theorem firstPortValue68_0_7 : firstRowOk ((68,⟨3,1,1,1,7,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry185 firstPortBLookup185 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_0_0_batch).2).2).2))
#print axioms firstPortValue68_0_7

theorem firstPortKey68_0_7 : decide (((68,⟨3,1,1,1,7,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem185)
#print axioms firstPortKey68_0_7

theorem firstPortValues68Part0 : firstR68Part0.all firstRowOk = true := by
  simp only [firstR68Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue68_0_0, firstPortValue68_0_1, firstPortValue68_0_2, firstPortValue68_0_3, firstPortValue68_0_4, firstPortValue68_0_5, firstPortValue68_0_6, firstPortValue68_0_7]
#print axioms firstPortValues68Part0

theorem firstPortKeys68Part0 : firstR68Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR68Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey68_0_0, firstPortKey68_0_1, firstPortKey68_0_2, firstPortKey68_0_3, firstPortKey68_0_4, firstPortKey68_0_5, firstPortKey68_0_6, firstPortKey68_0_7, True.intro⟩
#print axioms firstPortKeys68Part0

private theorem firstPortValue68_1_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry157.2) && (sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry160.2)) && ((sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry163.2) && (sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry169.2))) && (((sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry175.2) && (sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry186.2)) && ((sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry164.2) && (sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry170.2)))) = true := by decide +kernel

theorem firstPortValue68_1_0 : firstRowOk ((68,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry157 firstPortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_1_0_batch).1).1).1))
#print axioms firstPortValue68_1_0

theorem firstPortKey68_1_0 : decide (((68,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey68_1_0

theorem firstPortValue68_1_1 : firstRowOk ((68,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry160 firstPortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_1_0_batch).1).1).2))
#print axioms firstPortValue68_1_1

theorem firstPortKey68_1_1 : decide (((68,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey68_1_1

theorem firstPortValue68_1_2 : firstRowOk ((68,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry163 firstPortBLookup163 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_1_0_batch).1).2).1))
#print axioms firstPortValue68_1_2

theorem firstPortKey68_1_2 : decide (((68,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey68_1_2

theorem firstPortValue68_1_3 : firstRowOk ((68,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry169 firstPortBLookup169 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_1_0_batch).1).2).2))
#print axioms firstPortValue68_1_3

theorem firstPortKey68_1_3 : decide (((68,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem169)
#print axioms firstPortKey68_1_3

theorem firstPortValue68_1_4 : firstRowOk ((68,⟨3,1,1,1,4,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry175 firstPortBLookup175 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_1_0_batch).2).1).1))
#print axioms firstPortValue68_1_4

theorem firstPortKey68_1_4 : decide (((68,⟨3,1,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem175)
#print axioms firstPortKey68_1_4

theorem firstPortValue68_1_5 : firstRowOk ((68,⟨3,1,1,1,5,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry186 firstPortBLookup186 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_1_0_batch).2).1).2))
#print axioms firstPortValue68_1_5

theorem firstPortKey68_1_5 : decide (((68,⟨3,1,1,1,5,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem186)
#print axioms firstPortKey68_1_5

theorem firstPortValue68_1_6 : firstRowOk ((68,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry164 firstPortBLookup164 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_1_0_batch).2).2).1))
#print axioms firstPortValue68_1_6

theorem firstPortKey68_1_6 : decide (((68,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey68_1_6

theorem firstPortValue68_1_7 : firstRowOk ((68,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry170 firstPortBLookup170 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_1_0_batch).2).2).2))
#print axioms firstPortValue68_1_7

theorem firstPortKey68_1_7 : decide (((68,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem170)
#print axioms firstPortKey68_1_7

theorem firstPortValues68Part1 : firstR68Part1.all firstRowOk = true := by
  simp only [firstR68Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue68_1_0, firstPortValue68_1_1, firstPortValue68_1_2, firstPortValue68_1_3, firstPortValue68_1_4, firstPortValue68_1_5, firstPortValue68_1_6, firstPortValue68_1_7]
#print axioms firstPortValues68Part1

theorem firstPortKeys68Part1 : firstR68Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR68Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey68_1_0, firstPortKey68_1_1, firstPortKey68_1_2, firstPortKey68_1_3, firstPortKey68_1_4, firstPortKey68_1_5, firstPortKey68_1_6, firstPortKey68_1_7, True.intro⟩
#print axioms firstPortKeys68Part1

private theorem firstPortValue68_2_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry176.2) && (sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry187.2)) && ((sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry177.2) && (sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry188.2))) && (((sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry178.2) && (sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry189.2)) && ((sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry190.2) && (sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry191.2)))) = true := by decide +kernel

theorem firstPortValue68_2_0 : firstRowOk ((68,⟨3,1,1,1,2,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry176 firstPortBLookup176 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_2_0_batch).1).1).1))
#print axioms firstPortValue68_2_0

theorem firstPortKey68_2_0 : decide (((68,⟨3,1,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem176)
#print axioms firstPortKey68_2_0

theorem firstPortValue68_2_1 : firstRowOk ((68,⟨3,1,1,1,3,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry187 firstPortBLookup187 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_2_0_batch).1).1).2))
#print axioms firstPortValue68_2_1

theorem firstPortKey68_2_1 : decide (((68,⟨3,1,1,1,3,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem187)
#print axioms firstPortKey68_2_1

theorem firstPortValue68_2_2 : firstRowOk ((68,⟨3,1,1,1,0,3⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry177 firstPortBLookup177 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_2_0_batch).1).2).1))
#print axioms firstPortValue68_2_2

theorem firstPortKey68_2_2 : decide (((68,⟨3,1,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem177)
#print axioms firstPortKey68_2_2

theorem firstPortValue68_2_3 : firstRowOk ((68,⟨3,1,1,1,1,3⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry188 firstPortBLookup188 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_2_0_batch).1).2).2))
#print axioms firstPortValue68_2_3

theorem firstPortKey68_2_3 : decide (((68,⟨3,1,1,1,1,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem188)
#print axioms firstPortKey68_2_3

theorem firstPortValue68_2_4 : firstRowOk ((68,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry178 firstPortBLookup178 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_2_0_batch).2).1).1))
#print axioms firstPortValue68_2_4

theorem firstPortKey68_2_4 : decide (((68,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem178)
#print axioms firstPortKey68_2_4

theorem firstPortValue68_2_5 : firstRowOk ((68,⟨3,1,1,2,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry189 firstPortBLookup189 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_2_0_batch).2).1).2))
#print axioms firstPortValue68_2_5

theorem firstPortKey68_2_5 : decide (((68,⟨3,1,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem189)
#print axioms firstPortKey68_2_5

theorem firstPortValue68_2_6 : firstRowOk ((68,⟨3,1,1,2,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry190 firstPortBLookup190 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_2_0_batch).2).2).1))
#print axioms firstPortValue68_2_6

theorem firstPortKey68_2_6 : decide (((68,⟨3,1,1,2,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem190)
#print axioms firstPortKey68_2_6

theorem firstPortValue68_2_7 : firstRowOk ((68,⟨3,1,1,2,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry191 firstPortBLookup191 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_2_0_batch).2).2).2))
#print axioms firstPortValue68_2_7

theorem firstPortKey68_2_7 : decide (((68,⟨3,1,1,2,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem191)
#print axioms firstPortKey68_2_7

theorem firstPortValues68Part2 : firstR68Part2.all firstRowOk = true := by
  simp only [firstR68Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue68_2_0, firstPortValue68_2_1, firstPortValue68_2_2, firstPortValue68_2_3, firstPortValue68_2_4, firstPortValue68_2_5, firstPortValue68_2_6, firstPortValue68_2_7]
#print axioms firstPortValues68Part2

theorem firstPortKeys68Part2 : firstR68Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR68Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey68_2_0, firstPortKey68_2_1, firstPortKey68_2_2, firstPortKey68_2_3, firstPortKey68_2_4, firstPortKey68_2_5, firstPortKey68_2_6, firstPortKey68_2_7, True.intro⟩
#print axioms firstPortKeys68Part2

private theorem firstPortValue68_3_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry158.2) && (sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry161.2)) && ((sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry165.2) && (sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry171.2))) && (((sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry179.2) && (sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry192.2)) && ((sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry166.2) && (sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry172.2)))) = true := by decide +kernel

theorem firstPortValue68_3_0 : firstRowOk ((68,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry158 firstPortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_3_0_batch).1).1).1))
#print axioms firstPortValue68_3_0

theorem firstPortKey68_3_0 : decide (((68,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey68_3_0

theorem firstPortValue68_3_1 : firstRowOk ((68,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry161 firstPortBLookup161 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_3_0_batch).1).1).2))
#print axioms firstPortValue68_3_1

theorem firstPortKey68_3_1 : decide (((68,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem161)
#print axioms firstPortKey68_3_1

theorem firstPortValue68_3_2 : firstRowOk ((68,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry165 firstPortBLookup165 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_3_0_batch).1).2).1))
#print axioms firstPortValue68_3_2

theorem firstPortKey68_3_2 : decide (((68,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem165)
#print axioms firstPortKey68_3_2

theorem firstPortValue68_3_3 : firstRowOk ((68,⟨3,1,2,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry171 firstPortBLookup171 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_3_0_batch).1).2).2))
#print axioms firstPortValue68_3_3

theorem firstPortKey68_3_3 : decide (((68,⟨3,1,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem171)
#print axioms firstPortKey68_3_3

theorem firstPortValue68_3_4 : firstRowOk ((68,⟨3,1,2,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry179 firstPortBLookup179 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_3_0_batch).2).1).1))
#print axioms firstPortValue68_3_4

theorem firstPortKey68_3_4 : decide (((68,⟨3,1,2,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem179)
#print axioms firstPortKey68_3_4

theorem firstPortValue68_3_5 : firstRowOk ((68,⟨3,1,2,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry192 firstPortBLookup192 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_3_0_batch).2).1).2))
#print axioms firstPortValue68_3_5

theorem firstPortKey68_3_5 : decide (((68,⟨3,1,2,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem192)
#print axioms firstPortKey68_3_5

theorem firstPortValue68_3_6 : firstRowOk ((68,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry166 firstPortBLookup166 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_3_0_batch).2).2).1))
#print axioms firstPortValue68_3_6

theorem firstPortKey68_3_6 : decide (((68,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem166)
#print axioms firstPortKey68_3_6

theorem firstPortValue68_3_7 : firstRowOk ((68,⟨3,1,2,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry172 firstPortBLookup172 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_3_0_batch).2).2).2))
#print axioms firstPortValue68_3_7

theorem firstPortKey68_3_7 : decide (((68,⟨3,1,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem172)
#print axioms firstPortKey68_3_7

theorem firstPortValues68Part3 : firstR68Part3.all firstRowOk = true := by
  simp only [firstR68Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue68_3_0, firstPortValue68_3_1, firstPortValue68_3_2, firstPortValue68_3_3, firstPortValue68_3_4, firstPortValue68_3_5, firstPortValue68_3_6, firstPortValue68_3_7]
#print axioms firstPortValues68Part3

theorem firstPortKeys68Part3 : firstR68Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR68Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey68_3_0, firstPortKey68_3_1, firstPortKey68_3_2, firstPortKey68_3_3, firstPortKey68_3_4, firstPortKey68_3_5, firstPortKey68_3_6, firstPortKey68_3_7, True.intro⟩
#print axioms firstPortKeys68Part3

private theorem firstPortValue68_4_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry180.2) && (sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry193.2)) && ((sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry181.2) && (sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry194.2))) && (((sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry167.2) && (sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry173.2)) && ((sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry182.2) && (sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry195.2)))) = true := by decide +kernel

theorem firstPortValue68_4_0 : firstRowOk ((68,⟨3,1,2,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry180 firstPortBLookup180 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_4_0_batch).1).1).1))
#print axioms firstPortValue68_4_0

theorem firstPortKey68_4_0 : decide (((68,⟨3,1,2,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem180)
#print axioms firstPortKey68_4_0

theorem firstPortValue68_4_1 : firstRowOk ((68,⟨3,1,2,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry193 firstPortBLookup193 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_4_0_batch).1).1).2))
#print axioms firstPortValue68_4_1

theorem firstPortKey68_4_1 : decide (((68,⟨3,1,2,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem193)
#print axioms firstPortKey68_4_1

theorem firstPortValue68_4_2 : firstRowOk ((68,⟨3,1,2,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry181 firstPortBLookup181 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_4_0_batch).1).2).1))
#print axioms firstPortValue68_4_2

theorem firstPortKey68_4_2 : decide (((68,⟨3,1,2,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem181)
#print axioms firstPortKey68_4_2

theorem firstPortValue68_4_3 : firstRowOk ((68,⟨3,1,2,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry194 firstPortBLookup194 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_4_0_batch).1).2).2))
#print axioms firstPortValue68_4_3

theorem firstPortKey68_4_3 : decide (((68,⟨3,1,2,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem194)
#print axioms firstPortKey68_4_3

theorem firstPortValue68_4_4 : firstRowOk ((68,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry167 firstPortBLookup167 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_4_0_batch).2).1).1))
#print axioms firstPortValue68_4_4

theorem firstPortKey68_4_4 : decide (((68,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem167)
#print axioms firstPortKey68_4_4

theorem firstPortValue68_4_5 : firstRowOk ((68,⟨3,1,3,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry173 firstPortBLookup173 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_4_0_batch).2).1).2))
#print axioms firstPortValue68_4_5

theorem firstPortKey68_4_5 : decide (((68,⟨3,1,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem173)
#print axioms firstPortKey68_4_5

theorem firstPortValue68_4_6 : firstRowOk ((68,⟨3,1,3,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry182 firstPortBLookup182 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_4_0_batch).2).2).1))
#print axioms firstPortValue68_4_6

theorem firstPortKey68_4_6 : decide (((68,⟨3,1,3,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem182)
#print axioms firstPortKey68_4_6

theorem firstPortValue68_4_7 : firstRowOk ((68,⟨3,1,3,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry195 firstPortBLookup195 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue68_4_0_batch).2).2).2))
#print axioms firstPortValue68_4_7

theorem firstPortKey68_4_7 : decide (((68,⟨3,1,3,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem195)
#print axioms firstPortKey68_4_7

theorem firstPortValues68Part4 : firstR68Part4.all firstRowOk = true := by
  simp only [firstR68Part4, List.all_cons, List.all_nil, Bool.true_and, firstPortValue68_4_0, firstPortValue68_4_1, firstPortValue68_4_2, firstPortValue68_4_3, firstPortValue68_4_4, firstPortValue68_4_5, firstPortValue68_4_6, firstPortValue68_4_7]
#print axioms firstPortValues68Part4

theorem firstPortKeys68Part4 : firstR68Part4.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR68Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey68_4_0, firstPortKey68_4_1, firstPortKey68_4_2, firstPortKey68_4_3, firstPortKey68_4_4, firstPortKey68_4_5, firstPortKey68_4_6, firstPortKey68_4_7, True.intro⟩
#print axioms firstPortKeys68Part4

private theorem firstPortValue68_5_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry183.2) && (sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry196.2)) && ((sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry184.2) && (sparseRow (firstLookupBlock firstBlockCache 68) firstBEntry197.2))) = true := by decide +kernel

theorem firstPortValue68_5_0 : firstRowOk ((68,⟨3,1,3,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry183 firstPortBLookup183 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue68_5_0_batch).1).1))
#print axioms firstPortValue68_5_0

theorem firstPortKey68_5_0 : decide (((68,⟨3,1,3,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem183)
#print axioms firstPortKey68_5_0

theorem firstPortValue68_5_1 : firstRowOk ((68,⟨3,1,3,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry196 firstPortBLookup196 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue68_5_0_batch).1).2))
#print axioms firstPortValue68_5_1

theorem firstPortKey68_5_1 : decide (((68,⟨3,1,3,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem196)
#print axioms firstPortKey68_5_1

theorem firstPortValue68_5_2 : firstRowOk ((68,⟨3,1,4,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry184 firstPortBLookup184 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue68_5_0_batch).2).1))
#print axioms firstPortValue68_5_2

theorem firstPortKey68_5_2 : decide (((68,⟨3,1,4,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem184)
#print axioms firstPortKey68_5_2

theorem firstPortValue68_5_3 : firstRowOk ((68,⟨3,1,4,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 68 firstBEntry197 firstPortBLookup197 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue68_5_0_batch).2).2))
#print axioms firstPortValue68_5_3

theorem firstPortKey68_5_3 : decide (((68,⟨3,1,4,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem197)
#print axioms firstPortKey68_5_3

theorem firstPortValues68Part5 : firstR68Part5.all firstRowOk = true := by
  simp only [firstR68Part5, List.all_cons, List.all_nil, Bool.true_and, firstPortValue68_5_0, firstPortValue68_5_1, firstPortValue68_5_2, firstPortValue68_5_3]
#print axioms firstPortValues68Part5

theorem firstPortKeys68Part5 : firstR68Part5.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR68Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey68_5_0, firstPortKey68_5_1, firstPortKey68_5_2, firstPortKey68_5_3, True.intro⟩
#print axioms firstPortKeys68Part5

theorem firstPortValues68 : firstR68.all firstRowOk = true := by
  simp only [firstR68, List.all_append, Bool.true_and, firstPortValues68Part0, firstPortValues68Part1, firstPortValues68Part2, firstPortValues68Part3, firstPortValues68Part4, firstPortValues68Part5]
#print axioms firstPortValues68

theorem firstPortKeys68 : firstR68.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR68, List.all_append, Bool.true_and, firstPortKeys68Part0, firstPortKeys68Part1, firstPortKeys68Part2, firstPortKeys68Part3, firstPortKeys68Part4, firstPortKeys68Part5]
#print axioms firstPortKeys68

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue69_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry154.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry155.2)) && ((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry156.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry159.2))) && (((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry162.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry168.2)) && ((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry174.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry185.2)))) = true := by decide +kernel

theorem firstPortValue69_0_0 : firstRowOk ((69,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_0_0_batch).1).1).1))
#print axioms firstPortValue69_0_0

theorem firstPortKey69_0_0 : decide (((69,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey69_0_0

theorem firstPortValue69_0_1 : firstRowOk ((69,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_0_0_batch).1).1).2))
#print axioms firstPortValue69_0_1

theorem firstPortKey69_0_1 : decide (((69,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey69_0_1

theorem firstPortValue69_0_2 : firstRowOk ((69,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry156 firstPortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_0_0_batch).1).2).1))
#print axioms firstPortValue69_0_2

theorem firstPortKey69_0_2 : decide (((69,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey69_0_2

theorem firstPortValue69_0_3 : firstRowOk ((69,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry159 firstPortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_0_0_batch).1).2).2))
#print axioms firstPortValue69_0_3

theorem firstPortKey69_0_3 : decide (((69,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey69_0_3

theorem firstPortValue69_0_4 : firstRowOk ((69,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry162 firstPortBLookup162 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_0_0_batch).2).1).1))
#print axioms firstPortValue69_0_4

theorem firstPortKey69_0_4 : decide (((69,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey69_0_4

theorem firstPortValue69_0_5 : firstRowOk ((69,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry168 firstPortBLookup168 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_0_0_batch).2).1).2))
#print axioms firstPortValue69_0_5

theorem firstPortKey69_0_5 : decide (((69,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem168)
#print axioms firstPortKey69_0_5

theorem firstPortValue69_0_6 : firstRowOk ((69,⟨3,1,1,1,6,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry174 firstPortBLookup174 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_0_0_batch).2).2).1))
#print axioms firstPortValue69_0_6

theorem firstPortKey69_0_6 : decide (((69,⟨3,1,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem174)
#print axioms firstPortKey69_0_6

theorem firstPortValue69_0_7 : firstRowOk ((69,⟨3,1,1,1,7,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry185 firstPortBLookup185 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_0_0_batch).2).2).2))
#print axioms firstPortValue69_0_7

theorem firstPortKey69_0_7 : decide (((69,⟨3,1,1,1,7,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem185)
#print axioms firstPortKey69_0_7

theorem firstPortValues69Part0 : firstR69Part0.all firstRowOk = true := by
  simp only [firstR69Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue69_0_0, firstPortValue69_0_1, firstPortValue69_0_2, firstPortValue69_0_3, firstPortValue69_0_4, firstPortValue69_0_5, firstPortValue69_0_6, firstPortValue69_0_7]
#print axioms firstPortValues69Part0

theorem firstPortKeys69Part0 : firstR69Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR69Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey69_0_0, firstPortKey69_0_1, firstPortKey69_0_2, firstPortKey69_0_3, firstPortKey69_0_4, firstPortKey69_0_5, firstPortKey69_0_6, firstPortKey69_0_7, True.intro⟩
#print axioms firstPortKeys69Part0

private theorem firstPortValue69_1_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry198.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry157.2)) && ((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry160.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry163.2))) && (((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry169.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry175.2)) && ((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry186.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry199.2)))) = true := by decide +kernel

theorem firstPortValue69_1_0 : firstRowOk ((69,⟨3,1,1,1,8,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry198 firstPortBLookup198 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_1_0_batch).1).1).1))
#print axioms firstPortValue69_1_0

theorem firstPortKey69_1_0 : decide (((69,⟨3,1,1,1,8,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem198)
#print axioms firstPortKey69_1_0

theorem firstPortValue69_1_1 : firstRowOk ((69,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry157 firstPortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_1_0_batch).1).1).2))
#print axioms firstPortValue69_1_1

theorem firstPortKey69_1_1 : decide (((69,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey69_1_1

theorem firstPortValue69_1_2 : firstRowOk ((69,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry160 firstPortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_1_0_batch).1).2).1))
#print axioms firstPortValue69_1_2

theorem firstPortKey69_1_2 : decide (((69,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey69_1_2

theorem firstPortValue69_1_3 : firstRowOk ((69,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry163 firstPortBLookup163 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_1_0_batch).1).2).2))
#print axioms firstPortValue69_1_3

theorem firstPortKey69_1_3 : decide (((69,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey69_1_3

theorem firstPortValue69_1_4 : firstRowOk ((69,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry169 firstPortBLookup169 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_1_0_batch).2).1).1))
#print axioms firstPortValue69_1_4

theorem firstPortKey69_1_4 : decide (((69,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem169)
#print axioms firstPortKey69_1_4

theorem firstPortValue69_1_5 : firstRowOk ((69,⟨3,1,1,1,4,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry175 firstPortBLookup175 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_1_0_batch).2).1).2))
#print axioms firstPortValue69_1_5

theorem firstPortKey69_1_5 : decide (((69,⟨3,1,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem175)
#print axioms firstPortKey69_1_5

theorem firstPortValue69_1_6 : firstRowOk ((69,⟨3,1,1,1,5,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry186 firstPortBLookup186 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_1_0_batch).2).2).1))
#print axioms firstPortValue69_1_6

theorem firstPortKey69_1_6 : decide (((69,⟨3,1,1,1,5,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem186)
#print axioms firstPortKey69_1_6

theorem firstPortValue69_1_7 : firstRowOk ((69,⟨3,1,1,1,6,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry199 firstPortBLookup199 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_1_0_batch).2).2).2))
#print axioms firstPortValue69_1_7

theorem firstPortKey69_1_7 : decide (((69,⟨3,1,1,1,6,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem199)
#print axioms firstPortKey69_1_7

theorem firstPortValues69Part1 : firstR69Part1.all firstRowOk = true := by
  simp only [firstR69Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue69_1_0, firstPortValue69_1_1, firstPortValue69_1_2, firstPortValue69_1_3, firstPortValue69_1_4, firstPortValue69_1_5, firstPortValue69_1_6, firstPortValue69_1_7]
#print axioms firstPortValues69Part1

theorem firstPortKeys69Part1 : firstR69Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR69Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey69_1_0, firstPortKey69_1_1, firstPortKey69_1_2, firstPortKey69_1_3, firstPortKey69_1_4, firstPortKey69_1_5, firstPortKey69_1_6, firstPortKey69_1_7, True.intro⟩
#print axioms firstPortKeys69Part1

private theorem firstPortValue69_2_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry164.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry170.2)) && ((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry176.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry187.2))) && (((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry200.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry177.2)) && ((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry188.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry201.2)))) = true := by decide +kernel

theorem firstPortValue69_2_0 : firstRowOk ((69,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry164 firstPortBLookup164 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_2_0_batch).1).1).1))
#print axioms firstPortValue69_2_0

theorem firstPortKey69_2_0 : decide (((69,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey69_2_0

theorem firstPortValue69_2_1 : firstRowOk ((69,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry170 firstPortBLookup170 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_2_0_batch).1).1).2))
#print axioms firstPortValue69_2_1

theorem firstPortKey69_2_1 : decide (((69,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem170)
#print axioms firstPortKey69_2_1

theorem firstPortValue69_2_2 : firstRowOk ((69,⟨3,1,1,1,2,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry176 firstPortBLookup176 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_2_0_batch).1).2).1))
#print axioms firstPortValue69_2_2

theorem firstPortKey69_2_2 : decide (((69,⟨3,1,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem176)
#print axioms firstPortKey69_2_2

theorem firstPortValue69_2_3 : firstRowOk ((69,⟨3,1,1,1,3,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry187 firstPortBLookup187 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_2_0_batch).1).2).2))
#print axioms firstPortValue69_2_3

theorem firstPortKey69_2_3 : decide (((69,⟨3,1,1,1,3,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem187)
#print axioms firstPortKey69_2_3

theorem firstPortValue69_2_4 : firstRowOk ((69,⟨3,1,1,1,4,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry200 firstPortBLookup200 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_2_0_batch).2).1).1))
#print axioms firstPortValue69_2_4

theorem firstPortKey69_2_4 : decide (((69,⟨3,1,1,1,4,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem200)
#print axioms firstPortKey69_2_4

theorem firstPortValue69_2_5 : firstRowOk ((69,⟨3,1,1,1,0,3⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry177 firstPortBLookup177 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_2_0_batch).2).1).2))
#print axioms firstPortValue69_2_5

theorem firstPortKey69_2_5 : decide (((69,⟨3,1,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem177)
#print axioms firstPortKey69_2_5

theorem firstPortValue69_2_6 : firstRowOk ((69,⟨3,1,1,1,1,3⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry188 firstPortBLookup188 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_2_0_batch).2).2).1))
#print axioms firstPortValue69_2_6

theorem firstPortKey69_2_6 : decide (((69,⟨3,1,1,1,1,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem188)
#print axioms firstPortKey69_2_6

theorem firstPortValue69_2_7 : firstRowOk ((69,⟨3,1,1,1,2,3⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry201 firstPortBLookup201 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_2_0_batch).2).2).2))
#print axioms firstPortValue69_2_7

theorem firstPortKey69_2_7 : decide (((69,⟨3,1,1,1,2,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem201)
#print axioms firstPortKey69_2_7

theorem firstPortValues69Part2 : firstR69Part2.all firstRowOk = true := by
  simp only [firstR69Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue69_2_0, firstPortValue69_2_1, firstPortValue69_2_2, firstPortValue69_2_3, firstPortValue69_2_4, firstPortValue69_2_5, firstPortValue69_2_6, firstPortValue69_2_7]
#print axioms firstPortValues69Part2

theorem firstPortKeys69Part2 : firstR69Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR69Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey69_2_0, firstPortKey69_2_1, firstPortKey69_2_2, firstPortKey69_2_3, firstPortKey69_2_4, firstPortKey69_2_5, firstPortKey69_2_6, firstPortKey69_2_7, True.intro⟩
#print axioms firstPortKeys69Part2

private theorem firstPortValue69_3_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry202.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry178.2)) && ((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry189.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry190.2))) && (((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry203.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry204.2)) && ((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry191.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry205.2)))) = true := by decide +kernel

theorem firstPortValue69_3_0 : firstRowOk ((69,⟨3,1,1,1,0,4⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry202 firstPortBLookup202 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_3_0_batch).1).1).1))
#print axioms firstPortValue69_3_0

theorem firstPortKey69_3_0 : decide (((69,⟨3,1,1,1,0,4⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem202)
#print axioms firstPortKey69_3_0

theorem firstPortValue69_3_1 : firstRowOk ((69,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry178 firstPortBLookup178 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_3_0_batch).1).1).2))
#print axioms firstPortValue69_3_1

theorem firstPortKey69_3_1 : decide (((69,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem178)
#print axioms firstPortKey69_3_1

theorem firstPortValue69_3_2 : firstRowOk ((69,⟨3,1,1,2,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry189 firstPortBLookup189 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_3_0_batch).1).2).1))
#print axioms firstPortValue69_3_2

theorem firstPortKey69_3_2 : decide (((69,⟨3,1,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem189)
#print axioms firstPortKey69_3_2

theorem firstPortValue69_3_3 : firstRowOk ((69,⟨3,1,1,2,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry190 firstPortBLookup190 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_3_0_batch).1).2).2))
#print axioms firstPortValue69_3_3

theorem firstPortKey69_3_3 : decide (((69,⟨3,1,1,2,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem190)
#print axioms firstPortKey69_3_3

theorem firstPortValue69_3_4 : firstRowOk ((69,⟨3,1,1,2,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry203 firstPortBLookup203 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_3_0_batch).2).1).1))
#print axioms firstPortValue69_3_4

theorem firstPortKey69_3_4 : decide (((69,⟨3,1,1,2,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem203)
#print axioms firstPortKey69_3_4

theorem firstPortValue69_3_5 : firstRowOk ((69,⟨3,1,1,2,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry204 firstPortBLookup204 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_3_0_batch).2).1).2))
#print axioms firstPortValue69_3_5

theorem firstPortKey69_3_5 : decide (((69,⟨3,1,1,2,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem204)
#print axioms firstPortKey69_3_5

theorem firstPortValue69_3_6 : firstRowOk ((69,⟨3,1,1,2,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry191 firstPortBLookup191 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_3_0_batch).2).2).1))
#print axioms firstPortValue69_3_6

theorem firstPortKey69_3_6 : decide (((69,⟨3,1,1,2,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem191)
#print axioms firstPortKey69_3_6

theorem firstPortValue69_3_7 : firstRowOk ((69,⟨3,1,1,2,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry205 firstPortBLookup205 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_3_0_batch).2).2).2))
#print axioms firstPortValue69_3_7

theorem firstPortKey69_3_7 : decide (((69,⟨3,1,1,2,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem205)
#print axioms firstPortKey69_3_7

theorem firstPortValues69Part3 : firstR69Part3.all firstRowOk = true := by
  simp only [firstR69Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue69_3_0, firstPortValue69_3_1, firstPortValue69_3_2, firstPortValue69_3_3, firstPortValue69_3_4, firstPortValue69_3_5, firstPortValue69_3_6, firstPortValue69_3_7]
#print axioms firstPortValues69Part3

theorem firstPortKeys69Part3 : firstR69Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR69Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey69_3_0, firstPortKey69_3_1, firstPortKey69_3_2, firstPortKey69_3_3, firstPortKey69_3_4, firstPortKey69_3_5, firstPortKey69_3_6, firstPortKey69_3_7, True.intro⟩
#print axioms firstPortKeys69Part3

private theorem firstPortValue69_4_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry206.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry207.2)) && ((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry208.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry158.2))) && (((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry161.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry165.2)) && ((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry171.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry179.2)))) = true := by decide +kernel

theorem firstPortValue69_4_0 : firstRowOk ((69,⟨3,1,1,2,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry206 firstPortBLookup206 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_4_0_batch).1).1).1))
#print axioms firstPortValue69_4_0

theorem firstPortKey69_4_0 : decide (((69,⟨3,1,1,2,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem206)
#print axioms firstPortKey69_4_0

theorem firstPortValue69_4_1 : firstRowOk ((69,⟨3,1,1,2,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry207 firstPortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_4_0_batch).1).1).2))
#print axioms firstPortValue69_4_1

theorem firstPortKey69_4_1 : decide (((69,⟨3,1,1,2,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem207)
#print axioms firstPortKey69_4_1

theorem firstPortValue69_4_2 : firstRowOk ((69,⟨3,1,1,3,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry208 firstPortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_4_0_batch).1).2).1))
#print axioms firstPortValue69_4_2

theorem firstPortKey69_4_2 : decide (((69,⟨3,1,1,3,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem208)
#print axioms firstPortKey69_4_2

theorem firstPortValue69_4_3 : firstRowOk ((69,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry158 firstPortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_4_0_batch).1).2).2))
#print axioms firstPortValue69_4_3

theorem firstPortKey69_4_3 : decide (((69,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey69_4_3

theorem firstPortValue69_4_4 : firstRowOk ((69,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry161 firstPortBLookup161 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_4_0_batch).2).1).1))
#print axioms firstPortValue69_4_4

theorem firstPortKey69_4_4 : decide (((69,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem161)
#print axioms firstPortKey69_4_4

theorem firstPortValue69_4_5 : firstRowOk ((69,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry165 firstPortBLookup165 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_4_0_batch).2).1).2))
#print axioms firstPortValue69_4_5

theorem firstPortKey69_4_5 : decide (((69,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem165)
#print axioms firstPortKey69_4_5

theorem firstPortValue69_4_6 : firstRowOk ((69,⟨3,1,2,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry171 firstPortBLookup171 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_4_0_batch).2).2).1))
#print axioms firstPortValue69_4_6

theorem firstPortKey69_4_6 : decide (((69,⟨3,1,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem171)
#print axioms firstPortKey69_4_6

theorem firstPortValue69_4_7 : firstRowOk ((69,⟨3,1,2,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry179 firstPortBLookup179 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_4_0_batch).2).2).2))
#print axioms firstPortValue69_4_7

theorem firstPortKey69_4_7 : decide (((69,⟨3,1,2,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem179)
#print axioms firstPortKey69_4_7

theorem firstPortValues69Part4 : firstR69Part4.all firstRowOk = true := by
  simp only [firstR69Part4, List.all_cons, List.all_nil, Bool.true_and, firstPortValue69_4_0, firstPortValue69_4_1, firstPortValue69_4_2, firstPortValue69_4_3, firstPortValue69_4_4, firstPortValue69_4_5, firstPortValue69_4_6, firstPortValue69_4_7]
#print axioms firstPortValues69Part4

theorem firstPortKeys69Part4 : firstR69Part4.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR69Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey69_4_0, firstPortKey69_4_1, firstPortKey69_4_2, firstPortKey69_4_3, firstPortKey69_4_4, firstPortKey69_4_5, firstPortKey69_4_6, firstPortKey69_4_7, True.intro⟩
#print axioms firstPortKeys69Part4

private theorem firstPortValue69_5_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry192.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry209.2)) && ((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry166.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry172.2))) && (((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry180.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry193.2)) && ((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry210.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry181.2)))) = true := by decide +kernel

theorem firstPortValue69_5_0 : firstRowOk ((69,⟨3,1,2,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry192 firstPortBLookup192 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_5_0_batch).1).1).1))
#print axioms firstPortValue69_5_0

theorem firstPortKey69_5_0 : decide (((69,⟨3,1,2,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem192)
#print axioms firstPortKey69_5_0

theorem firstPortValue69_5_1 : firstRowOk ((69,⟨3,1,2,1,6,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry209 firstPortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_5_0_batch).1).1).2))
#print axioms firstPortValue69_5_1

theorem firstPortKey69_5_1 : decide (((69,⟨3,1,2,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem209)
#print axioms firstPortKey69_5_1

theorem firstPortValue69_5_2 : firstRowOk ((69,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry166 firstPortBLookup166 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_5_0_batch).1).2).1))
#print axioms firstPortValue69_5_2

theorem firstPortKey69_5_2 : decide (((69,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem166)
#print axioms firstPortKey69_5_2

theorem firstPortValue69_5_3 : firstRowOk ((69,⟨3,1,2,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry172 firstPortBLookup172 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_5_0_batch).1).2).2))
#print axioms firstPortValue69_5_3

theorem firstPortKey69_5_3 : decide (((69,⟨3,1,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem172)
#print axioms firstPortKey69_5_3

theorem firstPortValue69_5_4 : firstRowOk ((69,⟨3,1,2,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry180 firstPortBLookup180 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_5_0_batch).2).1).1))
#print axioms firstPortValue69_5_4

theorem firstPortKey69_5_4 : decide (((69,⟨3,1,2,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem180)
#print axioms firstPortKey69_5_4

theorem firstPortValue69_5_5 : firstRowOk ((69,⟨3,1,2,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry193 firstPortBLookup193 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_5_0_batch).2).1).2))
#print axioms firstPortValue69_5_5

theorem firstPortKey69_5_5 : decide (((69,⟨3,1,2,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem193)
#print axioms firstPortKey69_5_5

theorem firstPortValue69_5_6 : firstRowOk ((69,⟨3,1,2,1,4,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry210 firstPortBLookup210 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_5_0_batch).2).2).1))
#print axioms firstPortValue69_5_6

theorem firstPortKey69_5_6 : decide (((69,⟨3,1,2,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem210)
#print axioms firstPortKey69_5_6

theorem firstPortValue69_5_7 : firstRowOk ((69,⟨3,1,2,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry181 firstPortBLookup181 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_5_0_batch).2).2).2))
#print axioms firstPortValue69_5_7

theorem firstPortKey69_5_7 : decide (((69,⟨3,1,2,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem181)
#print axioms firstPortKey69_5_7

theorem firstPortValues69Part5 : firstR69Part5.all firstRowOk = true := by
  simp only [firstR69Part5, List.all_cons, List.all_nil, Bool.true_and, firstPortValue69_5_0, firstPortValue69_5_1, firstPortValue69_5_2, firstPortValue69_5_3, firstPortValue69_5_4, firstPortValue69_5_5, firstPortValue69_5_6, firstPortValue69_5_7]
#print axioms firstPortValues69Part5

theorem firstPortKeys69Part5 : firstR69Part5.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR69Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey69_5_0, firstPortKey69_5_1, firstPortKey69_5_2, firstPortKey69_5_3, firstPortKey69_5_4, firstPortKey69_5_5, firstPortKey69_5_6, firstPortKey69_5_7, True.intro⟩
#print axioms firstPortKeys69Part5

private theorem firstPortValue69_6_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry194.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry211.2)) && ((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry212.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry167.2))) && (((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry173.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry182.2)) && ((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry195.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry213.2)))) = true := by decide +kernel

theorem firstPortValue69_6_0 : firstRowOk ((69,⟨3,1,2,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry194 firstPortBLookup194 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_6_0_batch).1).1).1))
#print axioms firstPortValue69_6_0

theorem firstPortKey69_6_0 : decide (((69,⟨3,1,2,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem194)
#print axioms firstPortKey69_6_0

theorem firstPortValue69_6_1 : firstRowOk ((69,⟨3,1,2,1,2,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry211 firstPortBLookup211 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_6_0_batch).1).1).2))
#print axioms firstPortValue69_6_1

theorem firstPortKey69_6_1 : decide (((69,⟨3,1,2,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem211)
#print axioms firstPortKey69_6_1

theorem firstPortValue69_6_2 : firstRowOk ((69,⟨3,1,2,1,0,3⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry212 firstPortBLookup212 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_6_0_batch).1).2).1))
#print axioms firstPortValue69_6_2

theorem firstPortKey69_6_2 : decide (((69,⟨3,1,2,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem212)
#print axioms firstPortKey69_6_2

theorem firstPortValue69_6_3 : firstRowOk ((69,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry167 firstPortBLookup167 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_6_0_batch).1).2).2))
#print axioms firstPortValue69_6_3

theorem firstPortKey69_6_3 : decide (((69,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem167)
#print axioms firstPortKey69_6_3

theorem firstPortValue69_6_4 : firstRowOk ((69,⟨3,1,3,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry173 firstPortBLookup173 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_6_0_batch).2).1).1))
#print axioms firstPortValue69_6_4

theorem firstPortKey69_6_4 : decide (((69,⟨3,1,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem173)
#print axioms firstPortKey69_6_4

theorem firstPortValue69_6_5 : firstRowOk ((69,⟨3,1,3,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry182 firstPortBLookup182 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_6_0_batch).2).1).2))
#print axioms firstPortValue69_6_5

theorem firstPortKey69_6_5 : decide (((69,⟨3,1,3,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem182)
#print axioms firstPortKey69_6_5

theorem firstPortValue69_6_6 : firstRowOk ((69,⟨3,1,3,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry195 firstPortBLookup195 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_6_0_batch).2).2).1))
#print axioms firstPortValue69_6_6

theorem firstPortKey69_6_6 : decide (((69,⟨3,1,3,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem195)
#print axioms firstPortKey69_6_6

theorem firstPortValue69_6_7 : firstRowOk ((69,⟨3,1,3,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry213 firstPortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_6_0_batch).2).2).2))
#print axioms firstPortValue69_6_7

theorem firstPortKey69_6_7 : decide (((69,⟨3,1,3,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem213)
#print axioms firstPortKey69_6_7

theorem firstPortValues69Part6 : firstR69Part6.all firstRowOk = true := by
  simp only [firstR69Part6, List.all_cons, List.all_nil, Bool.true_and, firstPortValue69_6_0, firstPortValue69_6_1, firstPortValue69_6_2, firstPortValue69_6_3, firstPortValue69_6_4, firstPortValue69_6_5, firstPortValue69_6_6, firstPortValue69_6_7]
#print axioms firstPortValues69Part6

theorem firstPortKeys69Part6 : firstR69Part6.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR69Part6, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey69_6_0, firstPortKey69_6_1, firstPortKey69_6_2, firstPortKey69_6_3, firstPortKey69_6_4, firstPortKey69_6_5, firstPortKey69_6_6, firstPortKey69_6_7, True.intro⟩
#print axioms firstPortKeys69Part6

private theorem firstPortValue69_7_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry183.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry196.2)) && ((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry214.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry215.2))) && (((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry216.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry184.2)) && ((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry197.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry217.2)))) = true := by decide +kernel

theorem firstPortValue69_7_0 : firstRowOk ((69,⟨3,1,3,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry183 firstPortBLookup183 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_7_0_batch).1).1).1))
#print axioms firstPortValue69_7_0

theorem firstPortKey69_7_0 : decide (((69,⟨3,1,3,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem183)
#print axioms firstPortKey69_7_0

theorem firstPortValue69_7_1 : firstRowOk ((69,⟨3,1,3,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry196 firstPortBLookup196 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_7_0_batch).1).1).2))
#print axioms firstPortValue69_7_1

theorem firstPortKey69_7_1 : decide (((69,⟨3,1,3,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem196)
#print axioms firstPortKey69_7_1

theorem firstPortValue69_7_2 : firstRowOk ((69,⟨3,1,3,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry214 firstPortBLookup214 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_7_0_batch).1).2).1))
#print axioms firstPortValue69_7_2

theorem firstPortKey69_7_2 : decide (((69,⟨3,1,3,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem214)
#print axioms firstPortKey69_7_2

theorem firstPortValue69_7_3 : firstRowOk ((69,⟨3,1,3,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry215 firstPortBLookup215 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_7_0_batch).1).2).2))
#print axioms firstPortValue69_7_3

theorem firstPortKey69_7_3 : decide (((69,⟨3,1,3,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem215)
#print axioms firstPortKey69_7_3

theorem firstPortValue69_7_4 : firstRowOk ((69,⟨3,1,3,2,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry216 firstPortBLookup216 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_7_0_batch).2).1).1))
#print axioms firstPortValue69_7_4

theorem firstPortKey69_7_4 : decide (((69,⟨3,1,3,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem216)
#print axioms firstPortKey69_7_4

theorem firstPortValue69_7_5 : firstRowOk ((69,⟨3,1,4,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry184 firstPortBLookup184 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_7_0_batch).2).1).2))
#print axioms firstPortValue69_7_5

theorem firstPortKey69_7_5 : decide (((69,⟨3,1,4,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem184)
#print axioms firstPortKey69_7_5

theorem firstPortValue69_7_6 : firstRowOk ((69,⟨3,1,4,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry197 firstPortBLookup197 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_7_0_batch).2).2).1))
#print axioms firstPortValue69_7_6

theorem firstPortKey69_7_6 : decide (((69,⟨3,1,4,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem197)
#print axioms firstPortKey69_7_6

theorem firstPortValue69_7_7 : firstRowOk ((69,⟨3,1,4,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry217 firstPortBLookup217 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue69_7_0_batch).2).2).2))
#print axioms firstPortValue69_7_7

theorem firstPortKey69_7_7 : decide (((69,⟨3,1,4,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem217)
#print axioms firstPortKey69_7_7

theorem firstPortValues69Part7 : firstR69Part7.all firstRowOk = true := by
  simp only [firstR69Part7, List.all_cons, List.all_nil, Bool.true_and, firstPortValue69_7_0, firstPortValue69_7_1, firstPortValue69_7_2, firstPortValue69_7_3, firstPortValue69_7_4, firstPortValue69_7_5, firstPortValue69_7_6, firstPortValue69_7_7]
#print axioms firstPortValues69Part7

theorem firstPortKeys69Part7 : firstR69Part7.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR69Part7, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey69_7_0, firstPortKey69_7_1, firstPortKey69_7_2, firstPortKey69_7_3, firstPortKey69_7_4, firstPortKey69_7_5, firstPortKey69_7_6, firstPortKey69_7_7, True.intro⟩
#print axioms firstPortKeys69Part7

private theorem firstPortValue69_8_0_batch :
    ((sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry218.2) && (sparseRow (firstLookupBlock firstBlockCache 69) firstBEntry219.2)) = true := by decide +kernel

theorem firstPortValue69_8_0 : firstRowOk ((69,⟨3,1,4,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry218 firstPortBLookup218 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue69_8_0_batch).1))
#print axioms firstPortValue69_8_0

theorem firstPortKey69_8_0 : decide (((69,⟨3,1,4,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem218)
#print axioms firstPortKey69_8_0

theorem firstPortValue69_8_1 : firstRowOk ((69,⟨3,1,5,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 69 firstBEntry219 firstPortBLookup219 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue69_8_0_batch).2))
#print axioms firstPortValue69_8_1

theorem firstPortKey69_8_1 : decide (((69,⟨3,1,5,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem219)
#print axioms firstPortKey69_8_1

theorem firstPortValues69Part8 : firstR69Part8.all firstRowOk = true := by
  simp only [firstR69Part8, List.all_cons, List.all_nil, Bool.true_and, firstPortValue69_8_0, firstPortValue69_8_1]
#print axioms firstPortValues69Part8

theorem firstPortKeys69Part8 : firstR69Part8.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR69Part8, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey69_8_0, firstPortKey69_8_1, True.intro⟩
#print axioms firstPortKeys69Part8

theorem firstPortValues69 : firstR69.all firstRowOk = true := by
  simp only [firstR69, List.all_append, Bool.true_and, firstPortValues69Part0, firstPortValues69Part1, firstPortValues69Part2, firstPortValues69Part3, firstPortValues69Part4, firstPortValues69Part5, firstPortValues69Part6, firstPortValues69Part7, firstPortValues69Part8]
#print axioms firstPortValues69

theorem firstPortKeys69 : firstR69.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR69, List.all_append, Bool.true_and, firstPortKeys69Part0, firstPortKeys69Part1, firstPortKeys69Part2, firstPortKeys69Part3, firstPortKeys69Part4, firstPortKeys69Part5, firstPortKeys69Part6, firstPortKeys69Part7, firstPortKeys69Part8]
#print axioms firstPortKeys69

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue70_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 70) firstBEntry110.2) && (sparseRow (firstLookupBlock firstBlockCache 70) firstBEntry111.2)) && ((sparseRow (firstLookupBlock firstBlockCache 70) firstBEntry112.2) && (sparseRow (firstLookupBlock firstBlockCache 70) firstBEntry113.2))) && (((sparseRow (firstLookupBlock firstBlockCache 70) firstBEntry114.2) && (sparseRow (firstLookupBlock firstBlockCache 70) firstBEntry115.2)) && ((sparseRow (firstLookupBlock firstBlockCache 70) firstBEntry116.2) && (sparseRow (firstLookupBlock firstBlockCache 70) firstBEntry118.2)))) = true := by decide +kernel

theorem firstPortValue70_0_0 : firstRowOk ((70,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 70 firstBEntry110 firstPortBLookup110 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue70_0_0_batch).1).1).1))
#print axioms firstPortValue70_0_0

theorem firstPortKey70_0_0 : decide (((70,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey70_0_0

theorem firstPortValue70_0_1 : firstRowOk ((70,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 70 firstBEntry111 firstPortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue70_0_0_batch).1).1).2))
#print axioms firstPortValue70_0_1

theorem firstPortKey70_0_1 : decide (((70,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey70_0_1

theorem firstPortValue70_0_2 : firstRowOk ((70,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 70 firstBEntry112 firstPortBLookup112 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue70_0_0_batch).1).2).1))
#print axioms firstPortValue70_0_2

theorem firstPortKey70_0_2 : decide (((70,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey70_0_2

theorem firstPortValue70_0_3 : firstRowOk ((70,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 70 firstBEntry113 firstPortBLookup113 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue70_0_0_batch).1).2).2))
#print axioms firstPortValue70_0_3

theorem firstPortKey70_0_3 : decide (((70,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem113)
#print axioms firstPortKey70_0_3

theorem firstPortValue70_0_4 : firstRowOk ((70,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 70 firstBEntry114 firstPortBLookup114 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue70_0_0_batch).2).1).1))
#print axioms firstPortValue70_0_4

theorem firstPortKey70_0_4 : decide (((70,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem114)
#print axioms firstPortKey70_0_4

theorem firstPortValue70_0_5 : firstRowOk ((70,⟨3,0,1,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 70 firstBEntry115 firstPortBLookup115 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue70_0_0_batch).2).1).2))
#print axioms firstPortValue70_0_5

theorem firstPortKey70_0_5 : decide (((70,⟨3,0,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem115)
#print axioms firstPortKey70_0_5

theorem firstPortValue70_0_6 : firstRowOk ((70,⟨3,0,1,1,6,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 70 firstBEntry116 firstPortBLookup116 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue70_0_0_batch).2).2).1))
#print axioms firstPortValue70_0_6

theorem firstPortKey70_0_6 : decide (((70,⟨3,0,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem116)
#print axioms firstPortKey70_0_6

theorem firstPortValue70_0_7 : firstRowOk ((70,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 70 firstBEntry118 firstPortBLookup118 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue70_0_0_batch).2).2).2))
#print axioms firstPortValue70_0_7

theorem firstPortKey70_0_7 : decide (((70,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey70_0_7

theorem firstPortValues70Part0 : firstR70Part0.all firstRowOk = true := by
  simp only [firstR70Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue70_0_0, firstPortValue70_0_1, firstPortValue70_0_2, firstPortValue70_0_3, firstPortValue70_0_4, firstPortValue70_0_5, firstPortValue70_0_6, firstPortValue70_0_7]
#print axioms firstPortValues70Part0

theorem firstPortKeys70Part0 : firstR70Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR70Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey70_0_0, firstPortKey70_0_1, firstPortKey70_0_2, firstPortKey70_0_3, firstPortKey70_0_4, firstPortKey70_0_5, firstPortKey70_0_6, firstPortKey70_0_7, True.intro⟩
#print axioms firstPortKeys70Part0

private theorem firstPortValue70_1_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 70) firstBEntry119.2) && (sparseRow (firstLookupBlock firstBlockCache 70) firstBEntry120.2)) && ((sparseRow (firstLookupBlock firstBlockCache 70) firstBEntry121.2) && (sparseRow (firstLookupBlock firstBlockCache 70) firstBEntry122.2))) && (((sparseRow (firstLookupBlock firstBlockCache 70) firstBEntry124.2) && (sparseRow (firstLookupBlock firstBlockCache 70) firstBEntry125.2)) && ((sparseRow (firstLookupBlock firstBlockCache 70) firstBEntry126.2) && (sparseRow (firstLookupBlock firstBlockCache 70) firstBEntry128.2)))) = true := by decide +kernel

theorem firstPortValue70_1_0 : firstRowOk ((70,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 70 firstBEntry119 firstPortBLookup119 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue70_1_0_batch).1).1).1))
#print axioms firstPortValue70_1_0

theorem firstPortKey70_1_0 : decide (((70,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem119)
#print axioms firstPortKey70_1_0

theorem firstPortValue70_1_1 : firstRowOk ((70,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 70 firstBEntry120 firstPortBLookup120 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue70_1_0_batch).1).1).2))
#print axioms firstPortValue70_1_1

theorem firstPortKey70_1_1 : decide (((70,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem120)
#print axioms firstPortKey70_1_1

theorem firstPortValue70_1_2 : firstRowOk ((70,⟨3,0,1,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 70 firstBEntry121 firstPortBLookup121 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue70_1_0_batch).1).2).1))
#print axioms firstPortValue70_1_2

theorem firstPortKey70_1_2 : decide (((70,⟨3,0,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem121)
#print axioms firstPortKey70_1_2

theorem firstPortValue70_1_3 : firstRowOk ((70,⟨3,0,1,1,4,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 70 firstBEntry122 firstPortBLookup122 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue70_1_0_batch).1).2).2))
#print axioms firstPortValue70_1_3

theorem firstPortKey70_1_3 : decide (((70,⟨3,0,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem122)
#print axioms firstPortKey70_1_3

theorem firstPortValue70_1_4 : firstRowOk ((70,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 70 firstBEntry124 firstPortBLookup124 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue70_1_0_batch).2).1).1))
#print axioms firstPortValue70_1_4

theorem firstPortKey70_1_4 : decide (((70,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem124)
#print axioms firstPortKey70_1_4

theorem firstPortValue70_1_5 : firstRowOk ((70,⟨3,0,1,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 70 firstBEntry125 firstPortBLookup125 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue70_1_0_batch).2).1).2))
#print axioms firstPortValue70_1_5

theorem firstPortKey70_1_5 : decide (((70,⟨3,0,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem125)
#print axioms firstPortKey70_1_5

theorem firstPortValue70_1_6 : firstRowOk ((70,⟨3,0,1,1,2,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 70 firstBEntry126 firstPortBLookup126 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue70_1_0_batch).2).2).1))
#print axioms firstPortValue70_1_6

theorem firstPortKey70_1_6 : decide (((70,⟨3,0,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem126)
#print axioms firstPortKey70_1_6

theorem firstPortValue70_1_7 : firstRowOk ((70,⟨3,0,1,1,0,3⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 70 firstBEntry128 firstPortBLookup128 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue70_1_0_batch).2).2).2))
#print axioms firstPortValue70_1_7

theorem firstPortKey70_1_7 : decide (((70,⟨3,0,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem128)
#print axioms firstPortKey70_1_7

theorem firstPortValues70Part1 : firstR70Part1.all firstRowOk = true := by
  simp only [firstR70Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue70_1_0, firstPortValue70_1_1, firstPortValue70_1_2, firstPortValue70_1_3, firstPortValue70_1_4, firstPortValue70_1_5, firstPortValue70_1_6, firstPortValue70_1_7]
#print axioms firstPortValues70Part1

theorem firstPortKeys70Part1 : firstR70Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR70Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey70_1_0, firstPortKey70_1_1, firstPortKey70_1_2, firstPortKey70_1_3, firstPortKey70_1_4, firstPortKey70_1_5, firstPortKey70_1_6, firstPortKey70_1_7, True.intro⟩
#print axioms firstPortKeys70Part1

private theorem firstPortValue70_2_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 70) firstBEntry130.2) && (sparseRow (firstLookupBlock firstBlockCache 70) firstBEntry131.2)) && ((sparseRow (firstLookupBlock firstBlockCache 70) firstBEntry134.2) && (sparseRow (firstLookupBlock firstBlockCache 70) firstBEntry135.2))) && (((sparseRow (firstLookupBlock firstBlockCache 70) firstBEntry136.2) && (sparseRow (firstLookupBlock firstBlockCache 70) firstBEntry137.2)) && ((sparseRow (firstLookupBlock firstBlockCache 70) firstBEntry140.2) && (sparseRow (firstLookupBlock firstBlockCache 70) firstBEntry141.2)))) = true := by decide +kernel

theorem firstPortValue70_2_0 : firstRowOk ((70,⟨3,0,1,2,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 70 firstBEntry130 firstPortBLookup130 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue70_2_0_batch).1).1).1))
#print axioms firstPortValue70_2_0

theorem firstPortKey70_2_0 : decide (((70,⟨3,0,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem130)
#print axioms firstPortKey70_2_0

theorem firstPortValue70_2_1 : firstRowOk ((70,⟨3,0,1,2,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 70 firstBEntry131 firstPortBLookup131 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue70_2_0_batch).1).1).2))
#print axioms firstPortValue70_2_1

theorem firstPortKey70_2_1 : decide (((70,⟨3,0,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem131)
#print axioms firstPortKey70_2_1

theorem firstPortValue70_2_2 : firstRowOk ((70,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 70 firstBEntry134 firstPortBLookup134 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue70_2_0_batch).1).2).1))
#print axioms firstPortValue70_2_2

theorem firstPortKey70_2_2 : decide (((70,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem134)
#print axioms firstPortKey70_2_2

theorem firstPortValue70_2_3 : firstRowOk ((70,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 70 firstBEntry135 firstPortBLookup135 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue70_2_0_batch).1).2).2))
#print axioms firstPortValue70_2_3

theorem firstPortKey70_2_3 : decide (((70,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem135)
#print axioms firstPortKey70_2_3

theorem firstPortValue70_2_4 : firstRowOk ((70,⟨3,0,2,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 70 firstBEntry136 firstPortBLookup136 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue70_2_0_batch).2).1).1))
#print axioms firstPortValue70_2_4

theorem firstPortKey70_2_4 : decide (((70,⟨3,0,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem136)
#print axioms firstPortKey70_2_4

theorem firstPortValue70_2_5 : firstRowOk ((70,⟨3,0,2,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 70 firstBEntry137 firstPortBLookup137 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue70_2_0_batch).2).1).2))
#print axioms firstPortValue70_2_5

theorem firstPortKey70_2_5 : decide (((70,⟨3,0,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem137)
#print axioms firstPortKey70_2_5

theorem firstPortValue70_2_6 : firstRowOk ((70,⟨3,0,2,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 70 firstBEntry140 firstPortBLookup140 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue70_2_0_batch).2).2).1))
#print axioms firstPortValue70_2_6

theorem firstPortKey70_2_6 : decide (((70,⟨3,0,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem140)
#print axioms firstPortKey70_2_6

theorem firstPortValue70_2_7 : firstRowOk ((70,⟨3,0,2,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 70 firstBEntry141 firstPortBLookup141 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue70_2_0_batch).2).2).2))
#print axioms firstPortValue70_2_7

theorem firstPortKey70_2_7 : decide (((70,⟨3,0,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem141)
#print axioms firstPortKey70_2_7

theorem firstPortValues70Part2 : firstR70Part2.all firstRowOk = true := by
  simp only [firstR70Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue70_2_0, firstPortValue70_2_1, firstPortValue70_2_2, firstPortValue70_2_3, firstPortValue70_2_4, firstPortValue70_2_5, firstPortValue70_2_6, firstPortValue70_2_7]
#print axioms firstPortValues70Part2

theorem firstPortKeys70Part2 : firstR70Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR70Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey70_2_0, firstPortKey70_2_1, firstPortKey70_2_2, firstPortKey70_2_3, firstPortKey70_2_4, firstPortKey70_2_5, firstPortKey70_2_6, firstPortKey70_2_7, True.intro⟩
#print axioms firstPortKeys70Part2

private theorem firstPortValue70_3_0_batch :
    ((sparseRow (firstLookupBlock firstBlockCache 70) firstBEntry146.2) && ((sparseRow (firstLookupBlock firstBlockCache 70) firstBEntry154.2) && (sparseRow (firstLookupBlock firstBlockCache 70) firstBEntry155.2))) = true := by decide +kernel

theorem firstPortValue70_3_0 : firstRowOk ((70,⟨3,0,3,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 70 firstBEntry146 firstPortBLookup146 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue70_3_0_batch).1))
#print axioms firstPortValue70_3_0

theorem firstPortKey70_3_0 : decide (((70,⟨3,0,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem146)
#print axioms firstPortKey70_3_0

theorem firstPortValue70_3_1 : firstRowOk ((70,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 70 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue70_3_0_batch).2).1))
#print axioms firstPortValue70_3_1

theorem firstPortKey70_3_1 : decide (((70,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey70_3_1

theorem firstPortValue70_3_2 : firstRowOk ((70,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 70 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue70_3_0_batch).2).2))
#print axioms firstPortValue70_3_2

theorem firstPortKey70_3_2 : decide (((70,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey70_3_2

theorem firstPortValues70Part3 : firstR70Part3.all firstRowOk = true := by
  simp only [firstR70Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue70_3_0, firstPortValue70_3_1, firstPortValue70_3_2]
#print axioms firstPortValues70Part3

theorem firstPortKeys70Part3 : firstR70Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR70Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey70_3_0, firstPortKey70_3_1, firstPortKey70_3_2, True.intro⟩
#print axioms firstPortKeys70Part3

theorem firstPortValues70 : firstR70.all firstRowOk = true := by
  simp only [firstR70, List.all_append, Bool.true_and, firstPortValues70Part0, firstPortValues70Part1, firstPortValues70Part2, firstPortValues70Part3]
#print axioms firstPortValues70

theorem firstPortKeys70 : firstR70.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR70, List.all_append, Bool.true_and, firstPortKeys70Part0, firstPortKeys70Part1, firstPortKeys70Part2, firstPortKeys70Part3]
#print axioms firstPortKeys70

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue71_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 71) firstBEntry110.2) && (sparseRow (firstLookupBlock firstBlockCache 71) firstBEntry111.2)) && ((sparseRow (firstLookupBlock firstBlockCache 71) firstBEntry112.2) && (sparseRow (firstLookupBlock firstBlockCache 71) firstBEntry113.2))) && (((sparseRow (firstLookupBlock firstBlockCache 71) firstBEntry114.2) && (sparseRow (firstLookupBlock firstBlockCache 71) firstBEntry118.2)) && ((sparseRow (firstLookupBlock firstBlockCache 71) firstBEntry119.2) && (sparseRow (firstLookupBlock firstBlockCache 71) firstBEntry120.2)))) = true := by decide +kernel

theorem firstPortValue71_0_0 : firstRowOk ((71,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 71 firstBEntry110 firstPortBLookup110 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue71_0_0_batch).1).1).1))
#print axioms firstPortValue71_0_0

theorem firstPortKey71_0_0 : decide (((71,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey71_0_0

theorem firstPortValue71_0_1 : firstRowOk ((71,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 71 firstBEntry111 firstPortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue71_0_0_batch).1).1).2))
#print axioms firstPortValue71_0_1

theorem firstPortKey71_0_1 : decide (((71,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey71_0_1

theorem firstPortValue71_0_2 : firstRowOk ((71,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 71 firstBEntry112 firstPortBLookup112 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue71_0_0_batch).1).2).1))
#print axioms firstPortValue71_0_2

theorem firstPortKey71_0_2 : decide (((71,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey71_0_2

theorem firstPortValue71_0_3 : firstRowOk ((71,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 71 firstBEntry113 firstPortBLookup113 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue71_0_0_batch).1).2).2))
#print axioms firstPortValue71_0_3

theorem firstPortKey71_0_3 : decide (((71,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem113)
#print axioms firstPortKey71_0_3

theorem firstPortValue71_0_4 : firstRowOk ((71,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 71 firstBEntry114 firstPortBLookup114 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue71_0_0_batch).2).1).1))
#print axioms firstPortValue71_0_4

theorem firstPortKey71_0_4 : decide (((71,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem114)
#print axioms firstPortKey71_0_4

theorem firstPortValue71_0_5 : firstRowOk ((71,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 71 firstBEntry118 firstPortBLookup118 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue71_0_0_batch).2).1).2))
#print axioms firstPortValue71_0_5

theorem firstPortKey71_0_5 : decide (((71,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey71_0_5

theorem firstPortValue71_0_6 : firstRowOk ((71,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 71 firstBEntry119 firstPortBLookup119 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue71_0_0_batch).2).2).1))
#print axioms firstPortValue71_0_6

theorem firstPortKey71_0_6 : decide (((71,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem119)
#print axioms firstPortKey71_0_6

theorem firstPortValue71_0_7 : firstRowOk ((71,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 71 firstBEntry120 firstPortBLookup120 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue71_0_0_batch).2).2).2))
#print axioms firstPortValue71_0_7

theorem firstPortKey71_0_7 : decide (((71,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem120)
#print axioms firstPortKey71_0_7

theorem firstPortValues71Part0 : firstR71Part0.all firstRowOk = true := by
  simp only [firstR71Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue71_0_0, firstPortValue71_0_1, firstPortValue71_0_2, firstPortValue71_0_3, firstPortValue71_0_4, firstPortValue71_0_5, firstPortValue71_0_6, firstPortValue71_0_7]
#print axioms firstPortValues71Part0

theorem firstPortKeys71Part0 : firstR71Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR71Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey71_0_0, firstPortKey71_0_1, firstPortKey71_0_2, firstPortKey71_0_3, firstPortKey71_0_4, firstPortKey71_0_5, firstPortKey71_0_6, firstPortKey71_0_7, True.intro⟩
#print axioms firstPortKeys71Part0

private theorem firstPortValue71_1_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 71) firstBEntry124.2) && ((sparseRow (firstLookupBlock firstBlockCache 71) firstBEntry134.2) && (sparseRow (firstLookupBlock firstBlockCache 71) firstBEntry135.2))) && (((sparseRow (firstLookupBlock firstBlockCache 71) firstBEntry154.2) && (sparseRow (firstLookupBlock firstBlockCache 71) firstBEntry155.2)) && ((sparseRow (firstLookupBlock firstBlockCache 71) firstBEntry156.2) && (sparseRow (firstLookupBlock firstBlockCache 71) firstBEntry157.2)))) = true := by decide +kernel

theorem firstPortValue71_1_0 : firstRowOk ((71,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 71 firstBEntry124 firstPortBLookup124 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue71_1_0_batch).1).1))
#print axioms firstPortValue71_1_0

theorem firstPortKey71_1_0 : decide (((71,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem124)
#print axioms firstPortKey71_1_0

theorem firstPortValue71_1_1 : firstRowOk ((71,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 71 firstBEntry134 firstPortBLookup134 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue71_1_0_batch).1).2).1))
#print axioms firstPortValue71_1_1

theorem firstPortKey71_1_1 : decide (((71,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem134)
#print axioms firstPortKey71_1_1

theorem firstPortValue71_1_2 : firstRowOk ((71,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 71 firstBEntry135 firstPortBLookup135 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue71_1_0_batch).1).2).2))
#print axioms firstPortValue71_1_2

theorem firstPortKey71_1_2 : decide (((71,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem135)
#print axioms firstPortKey71_1_2

theorem firstPortValue71_1_3 : firstRowOk ((71,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 71 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue71_1_0_batch).2).1).1))
#print axioms firstPortValue71_1_3

theorem firstPortKey71_1_3 : decide (((71,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey71_1_3

theorem firstPortValue71_1_4 : firstRowOk ((71,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 71 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue71_1_0_batch).2).1).2))
#print axioms firstPortValue71_1_4

theorem firstPortKey71_1_4 : decide (((71,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey71_1_4

theorem firstPortValue71_1_5 : firstRowOk ((71,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 71 firstBEntry156 firstPortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue71_1_0_batch).2).2).1))
#print axioms firstPortValue71_1_5

theorem firstPortKey71_1_5 : decide (((71,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey71_1_5

theorem firstPortValue71_1_6 : firstRowOk ((71,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 71 firstBEntry157 firstPortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue71_1_0_batch).2).2).2))
#print axioms firstPortValue71_1_6

theorem firstPortKey71_1_6 : decide (((71,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey71_1_6

theorem firstPortValues71Part1 : firstR71Part1.all firstRowOk = true := by
  simp only [firstR71Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue71_1_0, firstPortValue71_1_1, firstPortValue71_1_2, firstPortValue71_1_3, firstPortValue71_1_4, firstPortValue71_1_5, firstPortValue71_1_6]
#print axioms firstPortValues71Part1

theorem firstPortKeys71Part1 : firstR71Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR71Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey71_1_0, firstPortKey71_1_1, firstPortKey71_1_2, firstPortKey71_1_3, firstPortKey71_1_4, firstPortKey71_1_5, firstPortKey71_1_6, True.intro⟩
#print axioms firstPortKeys71Part1

theorem firstPortValues71 : firstR71.all firstRowOk = true := by
  simp only [firstR71, List.all_append, Bool.true_and, firstPortValues71Part0, firstPortValues71Part1]
#print axioms firstPortValues71

theorem firstPortKeys71 : firstR71.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR71, List.all_append, Bool.true_and, firstPortKeys71Part0, firstPortKeys71Part1]
#print axioms firstPortKeys71

end Conjectures.Erdos.P931.FourThree
