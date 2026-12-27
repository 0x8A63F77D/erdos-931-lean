module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue102_0_0_batch :
    ((sparseRow (firstLookupBlock firstBlockCache 102) firstBEntry154.2) && (sparseRow (firstLookupBlock firstBlockCache 102) firstBEntry155.2)) = true := by decide +kernel

theorem firstPortValue102_0_0 : firstRowOk ((102,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 102 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue102_0_0_batch).1))
#print axioms firstPortValue102_0_0

theorem firstPortKey102_0_0 : decide (((102,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey102_0_0

theorem firstPortValue102_0_1 : firstRowOk ((102,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 102 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue102_0_0_batch).2))
#print axioms firstPortValue102_0_1

theorem firstPortKey102_0_1 : decide (((102,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey102_0_1

theorem firstPortValues102Part0 : firstR102Part0.all firstRowOk = true := by
  simp only [firstR102Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue102_0_0, firstPortValue102_0_1]
#print axioms firstPortValues102Part0

theorem firstPortKeys102Part0 : firstR102Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR102Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey102_0_0, firstPortKey102_0_1, True.intro⟩
#print axioms firstPortKeys102Part0

theorem firstPortValues102 : firstR102.all firstRowOk = true := firstPortValues102Part0
#print axioms firstPortValues102

theorem firstPortKeys102 : firstR102.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys102Part0
#print axioms firstPortKeys102

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue103_0_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 103) firstBEntry154.2) && (sparseRow (firstLookupBlock firstBlockCache 103) firstBEntry155.2)) && ((sparseRow (firstLookupBlock firstBlockCache 103) firstBEntry156.2) && (sparseRow (firstLookupBlock firstBlockCache 103) firstBEntry157.2))) = true := by decide +kernel

theorem firstPortValue103_0_0 : firstRowOk ((103,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 103 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue103_0_0_batch).1).1))
#print axioms firstPortValue103_0_0

theorem firstPortKey103_0_0 : decide (((103,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey103_0_0

theorem firstPortValue103_0_1 : firstRowOk ((103,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 103 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue103_0_0_batch).1).2))
#print axioms firstPortValue103_0_1

theorem firstPortKey103_0_1 : decide (((103,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey103_0_1

theorem firstPortValue103_0_2 : firstRowOk ((103,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 103 firstBEntry156 firstPortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue103_0_0_batch).2).1))
#print axioms firstPortValue103_0_2

theorem firstPortKey103_0_2 : decide (((103,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey103_0_2

theorem firstPortValue103_0_3 : firstRowOk ((103,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 103 firstBEntry157 firstPortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue103_0_0_batch).2).2))
#print axioms firstPortValue103_0_3

theorem firstPortKey103_0_3 : decide (((103,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey103_0_3

theorem firstPortValues103Part0 : firstR103Part0.all firstRowOk = true := by
  simp only [firstR103Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue103_0_0, firstPortValue103_0_1, firstPortValue103_0_2, firstPortValue103_0_3]
#print axioms firstPortValues103Part0

theorem firstPortKeys103Part0 : firstR103Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR103Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey103_0_0, firstPortKey103_0_1, firstPortKey103_0_2, firstPortKey103_0_3, True.intro⟩
#print axioms firstPortKeys103Part0

theorem firstPortValues103 : firstR103.all firstRowOk = true := firstPortValues103Part0
#print axioms firstPortValues103

theorem firstPortKeys103 : firstR103.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys103Part0
#print axioms firstPortKeys103

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue104_0_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 104) firstBEntry154.2) && ((sparseRow (firstLookupBlock firstBlockCache 104) firstBEntry155.2) && (sparseRow (firstLookupBlock firstBlockCache 104) firstBEntry156.2))) && ((sparseRow (firstLookupBlock firstBlockCache 104) firstBEntry159.2) && ((sparseRow (firstLookupBlock firstBlockCache 104) firstBEntry157.2) && (sparseRow (firstLookupBlock firstBlockCache 104) firstBEntry160.2)))) = true := by decide +kernel

theorem firstPortValue104_0_0 : firstRowOk ((104,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 104 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue104_0_0_batch).1).1))
#print axioms firstPortValue104_0_0

theorem firstPortKey104_0_0 : decide (((104,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey104_0_0

theorem firstPortValue104_0_1 : firstRowOk ((104,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 104 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue104_0_0_batch).1).2).1))
#print axioms firstPortValue104_0_1

theorem firstPortKey104_0_1 : decide (((104,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey104_0_1

theorem firstPortValue104_0_2 : firstRowOk ((104,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 104 firstBEntry156 firstPortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue104_0_0_batch).1).2).2))
#print axioms firstPortValue104_0_2

theorem firstPortKey104_0_2 : decide (((104,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey104_0_2

theorem firstPortValue104_0_3 : firstRowOk ((104,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 104 firstBEntry159 firstPortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue104_0_0_batch).2).1))
#print axioms firstPortValue104_0_3

theorem firstPortKey104_0_3 : decide (((104,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey104_0_3

theorem firstPortValue104_0_4 : firstRowOk ((104,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 104 firstBEntry157 firstPortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue104_0_0_batch).2).2).1))
#print axioms firstPortValue104_0_4

theorem firstPortKey104_0_4 : decide (((104,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey104_0_4

theorem firstPortValue104_0_5 : firstRowOk ((104,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 104 firstBEntry160 firstPortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue104_0_0_batch).2).2).2))
#print axioms firstPortValue104_0_5

theorem firstPortKey104_0_5 : decide (((104,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey104_0_5

theorem firstPortValues104Part0 : firstR104Part0.all firstRowOk = true := by
  simp only [firstR104Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue104_0_0, firstPortValue104_0_1, firstPortValue104_0_2, firstPortValue104_0_3, firstPortValue104_0_4, firstPortValue104_0_5]
#print axioms firstPortValues104Part0

theorem firstPortKeys104Part0 : firstR104Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR104Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey104_0_0, firstPortKey104_0_1, firstPortKey104_0_2, firstPortKey104_0_3, firstPortKey104_0_4, firstPortKey104_0_5, True.intro⟩
#print axioms firstPortKeys104Part0

theorem firstPortValues104 : firstR104.all firstRowOk = true := firstPortValues104Part0
#print axioms firstPortValues104

theorem firstPortKeys104 : firstR104.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys104Part0
#print axioms firstPortKeys104

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue105_0_0_batch :
    ((sparseRow (firstLookupBlock firstBlockCache 105) firstBEntry110.2) && (sparseRow (firstLookupBlock firstBlockCache 105) firstBEntry111.2)) = true := by decide +kernel

theorem firstPortValue105_0_0 : firstRowOk ((105,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 105 firstBEntry110 firstPortBLookup110 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue105_0_0_batch).1))
#print axioms firstPortValue105_0_0

theorem firstPortKey105_0_0 : decide (((105,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey105_0_0

theorem firstPortValue105_0_1 : firstRowOk ((105,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 105 firstBEntry111 firstPortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue105_0_0_batch).2))
#print axioms firstPortValue105_0_1

theorem firstPortKey105_0_1 : decide (((105,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey105_0_1

theorem firstPortValues105Part0 : firstR105Part0.all firstRowOk = true := by
  simp only [firstR105Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue105_0_0, firstPortValue105_0_1]
#print axioms firstPortValues105Part0

theorem firstPortKeys105Part0 : firstR105Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR105Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey105_0_0, firstPortKey105_0_1, True.intro⟩
#print axioms firstPortKeys105Part0

theorem firstPortValues105 : firstR105.all firstRowOk = true := firstPortValues105Part0
#print axioms firstPortValues105

theorem firstPortKeys105 : firstR105.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys105Part0
#print axioms firstPortKeys105

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues106 : firstR106.all firstRowOk = true := rfl
#print axioms firstPortValues106

theorem firstPortKeys106 : firstR106.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys106

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues107 : firstR107.all firstRowOk = true := rfl
#print axioms firstPortValues107

theorem firstPortKeys107 : firstR107.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys107

end Conjectures.Erdos.P931.FourThree
