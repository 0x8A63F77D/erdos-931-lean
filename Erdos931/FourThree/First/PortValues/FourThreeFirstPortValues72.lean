module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue72_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 72) firstBEntry110.2) && (sparseRow (firstLookupBlock firstBlockCache 72) firstBEntry111.2)) && ((sparseRow (firstLookupBlock firstBlockCache 72) firstBEntry112.2) && (sparseRow (firstLookupBlock firstBlockCache 72) firstBEntry118.2))) && (((sparseRow (firstLookupBlock firstBlockCache 72) firstBEntry154.2) && (sparseRow (firstLookupBlock firstBlockCache 72) firstBEntry155.2)) && ((sparseRow (firstLookupBlock firstBlockCache 72) firstBEntry156.2) && (sparseRow (firstLookupBlock firstBlockCache 72) firstBEntry159.2)))) = true := by decide +kernel

theorem firstPortValue72_0_0 : firstRowOk ((72,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 72 firstBEntry110 firstPortBLookup110 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue72_0_0_batch).1).1).1))
#print axioms firstPortValue72_0_0

theorem firstPortKey72_0_0 : decide (((72,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey72_0_0

theorem firstPortValue72_0_1 : firstRowOk ((72,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 72 firstBEntry111 firstPortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue72_0_0_batch).1).1).2))
#print axioms firstPortValue72_0_1

theorem firstPortKey72_0_1 : decide (((72,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey72_0_1

theorem firstPortValue72_0_2 : firstRowOk ((72,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 72 firstBEntry112 firstPortBLookup112 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue72_0_0_batch).1).2).1))
#print axioms firstPortValue72_0_2

theorem firstPortKey72_0_2 : decide (((72,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey72_0_2

theorem firstPortValue72_0_3 : firstRowOk ((72,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 72 firstBEntry118 firstPortBLookup118 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue72_0_0_batch).1).2).2))
#print axioms firstPortValue72_0_3

theorem firstPortKey72_0_3 : decide (((72,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey72_0_3

theorem firstPortValue72_0_4 : firstRowOk ((72,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 72 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue72_0_0_batch).2).1).1))
#print axioms firstPortValue72_0_4

theorem firstPortKey72_0_4 : decide (((72,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey72_0_4

theorem firstPortValue72_0_5 : firstRowOk ((72,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 72 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue72_0_0_batch).2).1).2))
#print axioms firstPortValue72_0_5

theorem firstPortKey72_0_5 : decide (((72,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey72_0_5

theorem firstPortValue72_0_6 : firstRowOk ((72,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 72 firstBEntry156 firstPortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue72_0_0_batch).2).2).1))
#print axioms firstPortValue72_0_6

theorem firstPortKey72_0_6 : decide (((72,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey72_0_6

theorem firstPortValue72_0_7 : firstRowOk ((72,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 72 firstBEntry159 firstPortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue72_0_0_batch).2).2).2))
#print axioms firstPortValue72_0_7

theorem firstPortKey72_0_7 : decide (((72,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey72_0_7

theorem firstPortValues72Part0 : firstR72Part0.all firstRowOk = true := by
  simp only [firstR72Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue72_0_0, firstPortValue72_0_1, firstPortValue72_0_2, firstPortValue72_0_3, firstPortValue72_0_4, firstPortValue72_0_5, firstPortValue72_0_6, firstPortValue72_0_7]
#print axioms firstPortValues72Part0

theorem firstPortKeys72Part0 : firstR72Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR72Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey72_0_0, firstPortKey72_0_1, firstPortKey72_0_2, firstPortKey72_0_3, firstPortKey72_0_4, firstPortKey72_0_5, firstPortKey72_0_6, firstPortKey72_0_7, True.intro⟩
#print axioms firstPortKeys72Part0

private theorem firstPortValue72_1_0_batch :
    ((sparseRow (firstLookupBlock firstBlockCache 72) firstBEntry157.2) && ((sparseRow (firstLookupBlock firstBlockCache 72) firstBEntry160.2) && (sparseRow (firstLookupBlock firstBlockCache 72) firstBEntry158.2))) = true := by decide +kernel

theorem firstPortValue72_1_0 : firstRowOk ((72,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 72 firstBEntry157 firstPortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue72_1_0_batch).1))
#print axioms firstPortValue72_1_0

theorem firstPortKey72_1_0 : decide (((72,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey72_1_0

theorem firstPortValue72_1_1 : firstRowOk ((72,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 72 firstBEntry160 firstPortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue72_1_0_batch).2).1))
#print axioms firstPortValue72_1_1

theorem firstPortKey72_1_1 : decide (((72,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey72_1_1

theorem firstPortValue72_1_2 : firstRowOk ((72,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 72 firstBEntry158 firstPortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue72_1_0_batch).2).2))
#print axioms firstPortValue72_1_2

theorem firstPortKey72_1_2 : decide (((72,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey72_1_2

theorem firstPortValues72Part1 : firstR72Part1.all firstRowOk = true := by
  simp only [firstR72Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue72_1_0, firstPortValue72_1_1, firstPortValue72_1_2]
#print axioms firstPortValues72Part1

theorem firstPortKeys72Part1 : firstR72Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR72Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey72_1_0, firstPortKey72_1_1, firstPortKey72_1_2, True.intro⟩
#print axioms firstPortKeys72Part1

theorem firstPortValues72 : firstR72.all firstRowOk = true := by
  simp only [firstR72, List.all_append, Bool.true_and, firstPortValues72Part0, firstPortValues72Part1]
#print axioms firstPortValues72

theorem firstPortKeys72 : firstR72.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR72, List.all_append, Bool.true_and, firstPortKeys72Part0, firstPortKeys72Part1]
#print axioms firstPortKeys72

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue73_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 73) firstBEntry110.2) && (sparseRow (firstLookupBlock firstBlockCache 73) firstBEntry154.2)) && ((sparseRow (firstLookupBlock firstBlockCache 73) firstBEntry155.2) && (sparseRow (firstLookupBlock firstBlockCache 73) firstBEntry156.2))) && (((sparseRow (firstLookupBlock firstBlockCache 73) firstBEntry159.2) && (sparseRow (firstLookupBlock firstBlockCache 73) firstBEntry162.2)) && ((sparseRow (firstLookupBlock firstBlockCache 73) firstBEntry157.2) && (sparseRow (firstLookupBlock firstBlockCache 73) firstBEntry160.2)))) = true := by decide +kernel

theorem firstPortValue73_0_0 : firstRowOk ((73,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 73 firstBEntry110 firstPortBLookup110 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue73_0_0_batch).1).1).1))
#print axioms firstPortValue73_0_0

theorem firstPortKey73_0_0 : decide (((73,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey73_0_0

theorem firstPortValue73_0_1 : firstRowOk ((73,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 73 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue73_0_0_batch).1).1).2))
#print axioms firstPortValue73_0_1

theorem firstPortKey73_0_1 : decide (((73,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey73_0_1

theorem firstPortValue73_0_2 : firstRowOk ((73,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 73 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue73_0_0_batch).1).2).1))
#print axioms firstPortValue73_0_2

theorem firstPortKey73_0_2 : decide (((73,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey73_0_2

theorem firstPortValue73_0_3 : firstRowOk ((73,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 73 firstBEntry156 firstPortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue73_0_0_batch).1).2).2))
#print axioms firstPortValue73_0_3

theorem firstPortKey73_0_3 : decide (((73,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey73_0_3

theorem firstPortValue73_0_4 : firstRowOk ((73,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 73 firstBEntry159 firstPortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue73_0_0_batch).2).1).1))
#print axioms firstPortValue73_0_4

theorem firstPortKey73_0_4 : decide (((73,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey73_0_4

theorem firstPortValue73_0_5 : firstRowOk ((73,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 73 firstBEntry162 firstPortBLookup162 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue73_0_0_batch).2).1).2))
#print axioms firstPortValue73_0_5

theorem firstPortKey73_0_5 : decide (((73,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey73_0_5

theorem firstPortValue73_0_6 : firstRowOk ((73,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 73 firstBEntry157 firstPortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue73_0_0_batch).2).2).1))
#print axioms firstPortValue73_0_6

theorem firstPortKey73_0_6 : decide (((73,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey73_0_6

theorem firstPortValue73_0_7 : firstRowOk ((73,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 73 firstBEntry160 firstPortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue73_0_0_batch).2).2).2))
#print axioms firstPortValue73_0_7

theorem firstPortKey73_0_7 : decide (((73,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey73_0_7

theorem firstPortValues73Part0 : firstR73Part0.all firstRowOk = true := by
  simp only [firstR73Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue73_0_0, firstPortValue73_0_1, firstPortValue73_0_2, firstPortValue73_0_3, firstPortValue73_0_4, firstPortValue73_0_5, firstPortValue73_0_6, firstPortValue73_0_7]
#print axioms firstPortValues73Part0

theorem firstPortKeys73Part0 : firstR73Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR73Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey73_0_0, firstPortKey73_0_1, firstPortKey73_0_2, firstPortKey73_0_3, firstPortKey73_0_4, firstPortKey73_0_5, firstPortKey73_0_6, firstPortKey73_0_7, True.intro⟩
#print axioms firstPortKeys73Part0

private theorem firstPortValue73_1_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 73) firstBEntry163.2) && (sparseRow (firstLookupBlock firstBlockCache 73) firstBEntry164.2)) && ((sparseRow (firstLookupBlock firstBlockCache 73) firstBEntry158.2) && (sparseRow (firstLookupBlock firstBlockCache 73) firstBEntry161.2))) = true := by decide +kernel

theorem firstPortValue73_1_0 : firstRowOk ((73,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 73 firstBEntry163 firstPortBLookup163 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue73_1_0_batch).1).1))
#print axioms firstPortValue73_1_0

theorem firstPortKey73_1_0 : decide (((73,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey73_1_0

theorem firstPortValue73_1_1 : firstRowOk ((73,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 73 firstBEntry164 firstPortBLookup164 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue73_1_0_batch).1).2))
#print axioms firstPortValue73_1_1

theorem firstPortKey73_1_1 : decide (((73,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey73_1_1

theorem firstPortValue73_1_2 : firstRowOk ((73,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 73 firstBEntry158 firstPortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue73_1_0_batch).2).1))
#print axioms firstPortValue73_1_2

theorem firstPortKey73_1_2 : decide (((73,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey73_1_2

theorem firstPortValue73_1_3 : firstRowOk ((73,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 73 firstBEntry161 firstPortBLookup161 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue73_1_0_batch).2).2))
#print axioms firstPortValue73_1_3

theorem firstPortKey73_1_3 : decide (((73,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem161)
#print axioms firstPortKey73_1_3

theorem firstPortValues73Part1 : firstR73Part1.all firstRowOk = true := by
  simp only [firstR73Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue73_1_0, firstPortValue73_1_1, firstPortValue73_1_2, firstPortValue73_1_3]
#print axioms firstPortValues73Part1

theorem firstPortKeys73Part1 : firstR73Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR73Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey73_1_0, firstPortKey73_1_1, firstPortKey73_1_2, firstPortKey73_1_3, True.intro⟩
#print axioms firstPortKeys73Part1

theorem firstPortValues73 : firstR73.all firstRowOk = true := by
  simp only [firstR73, List.all_append, Bool.true_and, firstPortValues73Part0, firstPortValues73Part1]
#print axioms firstPortValues73

theorem firstPortKeys73 : firstR73.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR73, List.all_append, Bool.true_and, firstPortKeys73Part0, firstPortKeys73Part1]
#print axioms firstPortKeys73

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue74_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 74) firstBEntry154.2) && (sparseRow (firstLookupBlock firstBlockCache 74) firstBEntry155.2)) && ((sparseRow (firstLookupBlock firstBlockCache 74) firstBEntry156.2) && (sparseRow (firstLookupBlock firstBlockCache 74) firstBEntry159.2))) && (((sparseRow (firstLookupBlock firstBlockCache 74) firstBEntry162.2) && (sparseRow (firstLookupBlock firstBlockCache 74) firstBEntry168.2)) && ((sparseRow (firstLookupBlock firstBlockCache 74) firstBEntry157.2) && (sparseRow (firstLookupBlock firstBlockCache 74) firstBEntry160.2)))) = true := by decide +kernel

theorem firstPortValue74_0_0 : firstRowOk ((74,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 74 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue74_0_0_batch).1).1).1))
#print axioms firstPortValue74_0_0

theorem firstPortKey74_0_0 : decide (((74,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey74_0_0

theorem firstPortValue74_0_1 : firstRowOk ((74,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 74 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue74_0_0_batch).1).1).2))
#print axioms firstPortValue74_0_1

theorem firstPortKey74_0_1 : decide (((74,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey74_0_1

theorem firstPortValue74_0_2 : firstRowOk ((74,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 74 firstBEntry156 firstPortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue74_0_0_batch).1).2).1))
#print axioms firstPortValue74_0_2

theorem firstPortKey74_0_2 : decide (((74,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey74_0_2

theorem firstPortValue74_0_3 : firstRowOk ((74,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 74 firstBEntry159 firstPortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue74_0_0_batch).1).2).2))
#print axioms firstPortValue74_0_3

theorem firstPortKey74_0_3 : decide (((74,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey74_0_3

theorem firstPortValue74_0_4 : firstRowOk ((74,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 74 firstBEntry162 firstPortBLookup162 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue74_0_0_batch).2).1).1))
#print axioms firstPortValue74_0_4

theorem firstPortKey74_0_4 : decide (((74,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey74_0_4

theorem firstPortValue74_0_5 : firstRowOk ((74,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 74 firstBEntry168 firstPortBLookup168 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue74_0_0_batch).2).1).2))
#print axioms firstPortValue74_0_5

theorem firstPortKey74_0_5 : decide (((74,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem168)
#print axioms firstPortKey74_0_5

theorem firstPortValue74_0_6 : firstRowOk ((74,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 74 firstBEntry157 firstPortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue74_0_0_batch).2).2).1))
#print axioms firstPortValue74_0_6

theorem firstPortKey74_0_6 : decide (((74,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey74_0_6

theorem firstPortValue74_0_7 : firstRowOk ((74,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 74 firstBEntry160 firstPortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue74_0_0_batch).2).2).2))
#print axioms firstPortValue74_0_7

theorem firstPortKey74_0_7 : decide (((74,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey74_0_7

theorem firstPortValues74Part0 : firstR74Part0.all firstRowOk = true := by
  simp only [firstR74Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue74_0_0, firstPortValue74_0_1, firstPortValue74_0_2, firstPortValue74_0_3, firstPortValue74_0_4, firstPortValue74_0_5, firstPortValue74_0_6, firstPortValue74_0_7]
#print axioms firstPortValues74Part0

theorem firstPortKeys74Part0 : firstR74Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR74Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey74_0_0, firstPortKey74_0_1, firstPortKey74_0_2, firstPortKey74_0_3, firstPortKey74_0_4, firstPortKey74_0_5, firstPortKey74_0_6, firstPortKey74_0_7, True.intro⟩
#print axioms firstPortKeys74Part0

private theorem firstPortValue74_1_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 74) firstBEntry163.2) && (sparseRow (firstLookupBlock firstBlockCache 74) firstBEntry169.2)) && ((sparseRow (firstLookupBlock firstBlockCache 74) firstBEntry164.2) && (sparseRow (firstLookupBlock firstBlockCache 74) firstBEntry170.2))) && (((sparseRow (firstLookupBlock firstBlockCache 74) firstBEntry158.2) && (sparseRow (firstLookupBlock firstBlockCache 74) firstBEntry161.2)) && ((sparseRow (firstLookupBlock firstBlockCache 74) firstBEntry165.2) && (sparseRow (firstLookupBlock firstBlockCache 74) firstBEntry166.2)))) = true := by decide +kernel

theorem firstPortValue74_1_0 : firstRowOk ((74,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 74 firstBEntry163 firstPortBLookup163 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue74_1_0_batch).1).1).1))
#print axioms firstPortValue74_1_0

theorem firstPortKey74_1_0 : decide (((74,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey74_1_0

theorem firstPortValue74_1_1 : firstRowOk ((74,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 74 firstBEntry169 firstPortBLookup169 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue74_1_0_batch).1).1).2))
#print axioms firstPortValue74_1_1

theorem firstPortKey74_1_1 : decide (((74,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem169)
#print axioms firstPortKey74_1_1

theorem firstPortValue74_1_2 : firstRowOk ((74,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 74 firstBEntry164 firstPortBLookup164 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue74_1_0_batch).1).2).1))
#print axioms firstPortValue74_1_2

theorem firstPortKey74_1_2 : decide (((74,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey74_1_2

theorem firstPortValue74_1_3 : firstRowOk ((74,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 74 firstBEntry170 firstPortBLookup170 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue74_1_0_batch).1).2).2))
#print axioms firstPortValue74_1_3

theorem firstPortKey74_1_3 : decide (((74,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem170)
#print axioms firstPortKey74_1_3

theorem firstPortValue74_1_4 : firstRowOk ((74,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 74 firstBEntry158 firstPortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue74_1_0_batch).2).1).1))
#print axioms firstPortValue74_1_4

theorem firstPortKey74_1_4 : decide (((74,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey74_1_4

theorem firstPortValue74_1_5 : firstRowOk ((74,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 74 firstBEntry161 firstPortBLookup161 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue74_1_0_batch).2).1).2))
#print axioms firstPortValue74_1_5

theorem firstPortKey74_1_5 : decide (((74,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem161)
#print axioms firstPortKey74_1_5

theorem firstPortValue74_1_6 : firstRowOk ((74,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 74 firstBEntry165 firstPortBLookup165 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue74_1_0_batch).2).2).1))
#print axioms firstPortValue74_1_6

theorem firstPortKey74_1_6 : decide (((74,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem165)
#print axioms firstPortKey74_1_6

theorem firstPortValue74_1_7 : firstRowOk ((74,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 74 firstBEntry166 firstPortBLookup166 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue74_1_0_batch).2).2).2))
#print axioms firstPortValue74_1_7

theorem firstPortKey74_1_7 : decide (((74,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem166)
#print axioms firstPortKey74_1_7

theorem firstPortValues74Part1 : firstR74Part1.all firstRowOk = true := by
  simp only [firstR74Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue74_1_0, firstPortValue74_1_1, firstPortValue74_1_2, firstPortValue74_1_3, firstPortValue74_1_4, firstPortValue74_1_5, firstPortValue74_1_6, firstPortValue74_1_7]
#print axioms firstPortValues74Part1

theorem firstPortKeys74Part1 : firstR74Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR74Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey74_1_0, firstPortKey74_1_1, firstPortKey74_1_2, firstPortKey74_1_3, firstPortKey74_1_4, firstPortKey74_1_5, firstPortKey74_1_6, firstPortKey74_1_7, True.intro⟩
#print axioms firstPortKeys74Part1

theorem firstPortValues74 : firstR74.all firstRowOk = true := by
  simp only [firstR74, List.all_append, Bool.true_and, firstPortValues74Part0, firstPortValues74Part1]
#print axioms firstPortValues74

theorem firstPortKeys74 : firstR74.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR74, List.all_append, Bool.true_and, firstPortKeys74Part0, firstPortKeys74Part1]
#print axioms firstPortKeys74

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue75_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 75) firstBEntry154.2) && (sparseRow (firstLookupBlock firstBlockCache 75) firstBEntry155.2)) && ((sparseRow (firstLookupBlock firstBlockCache 75) firstBEntry156.2) && (sparseRow (firstLookupBlock firstBlockCache 75) firstBEntry159.2))) && (((sparseRow (firstLookupBlock firstBlockCache 75) firstBEntry162.2) && (sparseRow (firstLookupBlock firstBlockCache 75) firstBEntry168.2)) && ((sparseRow (firstLookupBlock firstBlockCache 75) firstBEntry174.2) && (sparseRow (firstLookupBlock firstBlockCache 75) firstBEntry157.2)))) = true := by decide +kernel

theorem firstPortValue75_0_0 : firstRowOk ((75,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 75 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue75_0_0_batch).1).1).1))
#print axioms firstPortValue75_0_0

theorem firstPortKey75_0_0 : decide (((75,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey75_0_0

theorem firstPortValue75_0_1 : firstRowOk ((75,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 75 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue75_0_0_batch).1).1).2))
#print axioms firstPortValue75_0_1

theorem firstPortKey75_0_1 : decide (((75,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey75_0_1

theorem firstPortValue75_0_2 : firstRowOk ((75,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 75 firstBEntry156 firstPortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue75_0_0_batch).1).2).1))
#print axioms firstPortValue75_0_2

theorem firstPortKey75_0_2 : decide (((75,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey75_0_2

theorem firstPortValue75_0_3 : firstRowOk ((75,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 75 firstBEntry159 firstPortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue75_0_0_batch).1).2).2))
#print axioms firstPortValue75_0_3

theorem firstPortKey75_0_3 : decide (((75,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey75_0_3

theorem firstPortValue75_0_4 : firstRowOk ((75,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 75 firstBEntry162 firstPortBLookup162 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue75_0_0_batch).2).1).1))
#print axioms firstPortValue75_0_4

theorem firstPortKey75_0_4 : decide (((75,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey75_0_4

theorem firstPortValue75_0_5 : firstRowOk ((75,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 75 firstBEntry168 firstPortBLookup168 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue75_0_0_batch).2).1).2))
#print axioms firstPortValue75_0_5

theorem firstPortKey75_0_5 : decide (((75,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem168)
#print axioms firstPortKey75_0_5

theorem firstPortValue75_0_6 : firstRowOk ((75,⟨3,1,1,1,6,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 75 firstBEntry174 firstPortBLookup174 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue75_0_0_batch).2).2).1))
#print axioms firstPortValue75_0_6

theorem firstPortKey75_0_6 : decide (((75,⟨3,1,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem174)
#print axioms firstPortKey75_0_6

theorem firstPortValue75_0_7 : firstRowOk ((75,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 75 firstBEntry157 firstPortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue75_0_0_batch).2).2).2))
#print axioms firstPortValue75_0_7

theorem firstPortKey75_0_7 : decide (((75,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey75_0_7

theorem firstPortValues75Part0 : firstR75Part0.all firstRowOk = true := by
  simp only [firstR75Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue75_0_0, firstPortValue75_0_1, firstPortValue75_0_2, firstPortValue75_0_3, firstPortValue75_0_4, firstPortValue75_0_5, firstPortValue75_0_6, firstPortValue75_0_7]
#print axioms firstPortValues75Part0

theorem firstPortKeys75Part0 : firstR75Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR75Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey75_0_0, firstPortKey75_0_1, firstPortKey75_0_2, firstPortKey75_0_3, firstPortKey75_0_4, firstPortKey75_0_5, firstPortKey75_0_6, firstPortKey75_0_7, True.intro⟩
#print axioms firstPortKeys75Part0

private theorem firstPortValue75_1_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 75) firstBEntry160.2) && (sparseRow (firstLookupBlock firstBlockCache 75) firstBEntry163.2)) && ((sparseRow (firstLookupBlock firstBlockCache 75) firstBEntry169.2) && (sparseRow (firstLookupBlock firstBlockCache 75) firstBEntry175.2))) && (((sparseRow (firstLookupBlock firstBlockCache 75) firstBEntry164.2) && (sparseRow (firstLookupBlock firstBlockCache 75) firstBEntry170.2)) && ((sparseRow (firstLookupBlock firstBlockCache 75) firstBEntry176.2) && (sparseRow (firstLookupBlock firstBlockCache 75) firstBEntry177.2)))) = true := by decide +kernel

theorem firstPortValue75_1_0 : firstRowOk ((75,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 75 firstBEntry160 firstPortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue75_1_0_batch).1).1).1))
#print axioms firstPortValue75_1_0

theorem firstPortKey75_1_0 : decide (((75,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey75_1_0

theorem firstPortValue75_1_1 : firstRowOk ((75,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 75 firstBEntry163 firstPortBLookup163 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue75_1_0_batch).1).1).2))
#print axioms firstPortValue75_1_1

theorem firstPortKey75_1_1 : decide (((75,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey75_1_1

theorem firstPortValue75_1_2 : firstRowOk ((75,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 75 firstBEntry169 firstPortBLookup169 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue75_1_0_batch).1).2).1))
#print axioms firstPortValue75_1_2

theorem firstPortKey75_1_2 : decide (((75,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem169)
#print axioms firstPortKey75_1_2

theorem firstPortValue75_1_3 : firstRowOk ((75,⟨3,1,1,1,4,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 75 firstBEntry175 firstPortBLookup175 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue75_1_0_batch).1).2).2))
#print axioms firstPortValue75_1_3

theorem firstPortKey75_1_3 : decide (((75,⟨3,1,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem175)
#print axioms firstPortKey75_1_3

theorem firstPortValue75_1_4 : firstRowOk ((75,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 75 firstBEntry164 firstPortBLookup164 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue75_1_0_batch).2).1).1))
#print axioms firstPortValue75_1_4

theorem firstPortKey75_1_4 : decide (((75,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey75_1_4

theorem firstPortValue75_1_5 : firstRowOk ((75,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 75 firstBEntry170 firstPortBLookup170 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue75_1_0_batch).2).1).2))
#print axioms firstPortValue75_1_5

theorem firstPortKey75_1_5 : decide (((75,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem170)
#print axioms firstPortKey75_1_5

theorem firstPortValue75_1_6 : firstRowOk ((75,⟨3,1,1,1,2,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 75 firstBEntry176 firstPortBLookup176 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue75_1_0_batch).2).2).1))
#print axioms firstPortValue75_1_6

theorem firstPortKey75_1_6 : decide (((75,⟨3,1,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem176)
#print axioms firstPortKey75_1_6

theorem firstPortValue75_1_7 : firstRowOk ((75,⟨3,1,1,1,0,3⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 75 firstBEntry177 firstPortBLookup177 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue75_1_0_batch).2).2).2))
#print axioms firstPortValue75_1_7

theorem firstPortKey75_1_7 : decide (((75,⟨3,1,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem177)
#print axioms firstPortKey75_1_7

theorem firstPortValues75Part1 : firstR75Part1.all firstRowOk = true := by
  simp only [firstR75Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue75_1_0, firstPortValue75_1_1, firstPortValue75_1_2, firstPortValue75_1_3, firstPortValue75_1_4, firstPortValue75_1_5, firstPortValue75_1_6, firstPortValue75_1_7]
#print axioms firstPortValues75Part1

theorem firstPortKeys75Part1 : firstR75Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR75Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey75_1_0, firstPortKey75_1_1, firstPortKey75_1_2, firstPortKey75_1_3, firstPortKey75_1_4, firstPortKey75_1_5, firstPortKey75_1_6, firstPortKey75_1_7, True.intro⟩
#print axioms firstPortKeys75Part1

private theorem firstPortValue75_2_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 75) firstBEntry178.2) && (sparseRow (firstLookupBlock firstBlockCache 75) firstBEntry189.2)) && ((sparseRow (firstLookupBlock firstBlockCache 75) firstBEntry158.2) && (sparseRow (firstLookupBlock firstBlockCache 75) firstBEntry161.2))) && (((sparseRow (firstLookupBlock firstBlockCache 75) firstBEntry165.2) && (sparseRow (firstLookupBlock firstBlockCache 75) firstBEntry171.2)) && ((sparseRow (firstLookupBlock firstBlockCache 75) firstBEntry166.2) && (sparseRow (firstLookupBlock firstBlockCache 75) firstBEntry172.2)))) = true := by decide +kernel

theorem firstPortValue75_2_0 : firstRowOk ((75,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 75 firstBEntry178 firstPortBLookup178 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue75_2_0_batch).1).1).1))
#print axioms firstPortValue75_2_0

theorem firstPortKey75_2_0 : decide (((75,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem178)
#print axioms firstPortKey75_2_0

theorem firstPortValue75_2_1 : firstRowOk ((75,⟨3,1,1,2,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 75 firstBEntry189 firstPortBLookup189 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue75_2_0_batch).1).1).2))
#print axioms firstPortValue75_2_1

theorem firstPortKey75_2_1 : decide (((75,⟨3,1,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem189)
#print axioms firstPortKey75_2_1

theorem firstPortValue75_2_2 : firstRowOk ((75,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 75 firstBEntry158 firstPortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue75_2_0_batch).1).2).1))
#print axioms firstPortValue75_2_2

theorem firstPortKey75_2_2 : decide (((75,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey75_2_2

theorem firstPortValue75_2_3 : firstRowOk ((75,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 75 firstBEntry161 firstPortBLookup161 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue75_2_0_batch).1).2).2))
#print axioms firstPortValue75_2_3

theorem firstPortKey75_2_3 : decide (((75,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem161)
#print axioms firstPortKey75_2_3

theorem firstPortValue75_2_4 : firstRowOk ((75,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 75 firstBEntry165 firstPortBLookup165 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue75_2_0_batch).2).1).1))
#print axioms firstPortValue75_2_4

theorem firstPortKey75_2_4 : decide (((75,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem165)
#print axioms firstPortKey75_2_4

theorem firstPortValue75_2_5 : firstRowOk ((75,⟨3,1,2,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 75 firstBEntry171 firstPortBLookup171 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue75_2_0_batch).2).1).2))
#print axioms firstPortValue75_2_5

theorem firstPortKey75_2_5 : decide (((75,⟨3,1,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem171)
#print axioms firstPortKey75_2_5

theorem firstPortValue75_2_6 : firstRowOk ((75,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 75 firstBEntry166 firstPortBLookup166 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue75_2_0_batch).2).2).1))
#print axioms firstPortValue75_2_6

theorem firstPortKey75_2_6 : decide (((75,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem166)
#print axioms firstPortKey75_2_6

theorem firstPortValue75_2_7 : firstRowOk ((75,⟨3,1,2,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 75 firstBEntry172 firstPortBLookup172 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue75_2_0_batch).2).2).2))
#print axioms firstPortValue75_2_7

theorem firstPortKey75_2_7 : decide (((75,⟨3,1,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem172)
#print axioms firstPortKey75_2_7

theorem firstPortValues75Part2 : firstR75Part2.all firstRowOk = true := by
  simp only [firstR75Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue75_2_0, firstPortValue75_2_1, firstPortValue75_2_2, firstPortValue75_2_3, firstPortValue75_2_4, firstPortValue75_2_5, firstPortValue75_2_6, firstPortValue75_2_7]
#print axioms firstPortValues75Part2

theorem firstPortKeys75Part2 : firstR75Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR75Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey75_2_0, firstPortKey75_2_1, firstPortKey75_2_2, firstPortKey75_2_3, firstPortKey75_2_4, firstPortKey75_2_5, firstPortKey75_2_6, firstPortKey75_2_7, True.intro⟩
#print axioms firstPortKeys75Part2

private theorem firstPortValue75_3_0_batch :
    (sparseRow (firstLookupBlock firstBlockCache 75) firstBEntry167.2) = true := by decide +kernel

theorem firstPortValue75_3_0 : firstRowOk ((75,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 75 firstBEntry167 firstPortBLookup167 (decide_eq_true (sparseRow_zero firstPortValue75_3_0_batch))
#print axioms firstPortValue75_3_0

theorem firstPortKey75_3_0 : decide (((75,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem167)
#print axioms firstPortKey75_3_0

theorem firstPortValues75Part3 : firstR75Part3.all firstRowOk = true := by
  simp only [firstR75Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue75_3_0]
#print axioms firstPortValues75Part3

theorem firstPortKeys75Part3 : firstR75Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR75Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey75_3_0, True.intro⟩
#print axioms firstPortKeys75Part3

theorem firstPortValues75 : firstR75.all firstRowOk = true := by
  simp only [firstR75, List.all_append, Bool.true_and, firstPortValues75Part0, firstPortValues75Part1, firstPortValues75Part2, firstPortValues75Part3]
#print axioms firstPortValues75

theorem firstPortKeys75 : firstR75.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR75, List.all_append, Bool.true_and, firstPortKeys75Part0, firstPortKeys75Part1, firstPortKeys75Part2, firstPortKeys75Part3]
#print axioms firstPortKeys75

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue76_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry154.2) && (sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry155.2)) && ((sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry156.2) && (sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry159.2))) && (((sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry162.2) && (sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry168.2)) && ((sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry174.2) && (sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry185.2)))) = true := by decide +kernel

theorem firstPortValue76_0_0 : firstRowOk ((76,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_0_0_batch).1).1).1))
#print axioms firstPortValue76_0_0

theorem firstPortKey76_0_0 : decide (((76,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey76_0_0

theorem firstPortValue76_0_1 : firstRowOk ((76,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_0_0_batch).1).1).2))
#print axioms firstPortValue76_0_1

theorem firstPortKey76_0_1 : decide (((76,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey76_0_1

theorem firstPortValue76_0_2 : firstRowOk ((76,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry156 firstPortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_0_0_batch).1).2).1))
#print axioms firstPortValue76_0_2

theorem firstPortKey76_0_2 : decide (((76,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey76_0_2

theorem firstPortValue76_0_3 : firstRowOk ((76,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry159 firstPortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_0_0_batch).1).2).2))
#print axioms firstPortValue76_0_3

theorem firstPortKey76_0_3 : decide (((76,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey76_0_3

theorem firstPortValue76_0_4 : firstRowOk ((76,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry162 firstPortBLookup162 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_0_0_batch).2).1).1))
#print axioms firstPortValue76_0_4

theorem firstPortKey76_0_4 : decide (((76,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey76_0_4

theorem firstPortValue76_0_5 : firstRowOk ((76,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry168 firstPortBLookup168 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_0_0_batch).2).1).2))
#print axioms firstPortValue76_0_5

theorem firstPortKey76_0_5 : decide (((76,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem168)
#print axioms firstPortKey76_0_5

theorem firstPortValue76_0_6 : firstRowOk ((76,⟨3,1,1,1,6,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry174 firstPortBLookup174 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_0_0_batch).2).2).1))
#print axioms firstPortValue76_0_6

theorem firstPortKey76_0_6 : decide (((76,⟨3,1,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem174)
#print axioms firstPortKey76_0_6

theorem firstPortValue76_0_7 : firstRowOk ((76,⟨3,1,1,1,7,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry185 firstPortBLookup185 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_0_0_batch).2).2).2))
#print axioms firstPortValue76_0_7

theorem firstPortKey76_0_7 : decide (((76,⟨3,1,1,1,7,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem185)
#print axioms firstPortKey76_0_7

theorem firstPortValues76Part0 : firstR76Part0.all firstRowOk = true := by
  simp only [firstR76Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue76_0_0, firstPortValue76_0_1, firstPortValue76_0_2, firstPortValue76_0_3, firstPortValue76_0_4, firstPortValue76_0_5, firstPortValue76_0_6, firstPortValue76_0_7]
#print axioms firstPortValues76Part0

theorem firstPortKeys76Part0 : firstR76Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR76Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey76_0_0, firstPortKey76_0_1, firstPortKey76_0_2, firstPortKey76_0_3, firstPortKey76_0_4, firstPortKey76_0_5, firstPortKey76_0_6, firstPortKey76_0_7, True.intro⟩
#print axioms firstPortKeys76Part0

private theorem firstPortValue76_1_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry157.2) && (sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry160.2)) && ((sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry163.2) && (sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry169.2))) && (((sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry175.2) && (sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry186.2)) && ((sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry164.2) && (sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry170.2)))) = true := by decide +kernel

theorem firstPortValue76_1_0 : firstRowOk ((76,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry157 firstPortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_1_0_batch).1).1).1))
#print axioms firstPortValue76_1_0

theorem firstPortKey76_1_0 : decide (((76,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey76_1_0

theorem firstPortValue76_1_1 : firstRowOk ((76,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry160 firstPortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_1_0_batch).1).1).2))
#print axioms firstPortValue76_1_1

theorem firstPortKey76_1_1 : decide (((76,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey76_1_1

theorem firstPortValue76_1_2 : firstRowOk ((76,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry163 firstPortBLookup163 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_1_0_batch).1).2).1))
#print axioms firstPortValue76_1_2

theorem firstPortKey76_1_2 : decide (((76,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey76_1_2

theorem firstPortValue76_1_3 : firstRowOk ((76,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry169 firstPortBLookup169 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_1_0_batch).1).2).2))
#print axioms firstPortValue76_1_3

theorem firstPortKey76_1_3 : decide (((76,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem169)
#print axioms firstPortKey76_1_3

theorem firstPortValue76_1_4 : firstRowOk ((76,⟨3,1,1,1,4,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry175 firstPortBLookup175 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_1_0_batch).2).1).1))
#print axioms firstPortValue76_1_4

theorem firstPortKey76_1_4 : decide (((76,⟨3,1,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem175)
#print axioms firstPortKey76_1_4

theorem firstPortValue76_1_5 : firstRowOk ((76,⟨3,1,1,1,5,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry186 firstPortBLookup186 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_1_0_batch).2).1).2))
#print axioms firstPortValue76_1_5

theorem firstPortKey76_1_5 : decide (((76,⟨3,1,1,1,5,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem186)
#print axioms firstPortKey76_1_5

theorem firstPortValue76_1_6 : firstRowOk ((76,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry164 firstPortBLookup164 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_1_0_batch).2).2).1))
#print axioms firstPortValue76_1_6

theorem firstPortKey76_1_6 : decide (((76,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey76_1_6

theorem firstPortValue76_1_7 : firstRowOk ((76,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry170 firstPortBLookup170 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_1_0_batch).2).2).2))
#print axioms firstPortValue76_1_7

theorem firstPortKey76_1_7 : decide (((76,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem170)
#print axioms firstPortKey76_1_7

theorem firstPortValues76Part1 : firstR76Part1.all firstRowOk = true := by
  simp only [firstR76Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue76_1_0, firstPortValue76_1_1, firstPortValue76_1_2, firstPortValue76_1_3, firstPortValue76_1_4, firstPortValue76_1_5, firstPortValue76_1_6, firstPortValue76_1_7]
#print axioms firstPortValues76Part1

theorem firstPortKeys76Part1 : firstR76Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR76Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey76_1_0, firstPortKey76_1_1, firstPortKey76_1_2, firstPortKey76_1_3, firstPortKey76_1_4, firstPortKey76_1_5, firstPortKey76_1_6, firstPortKey76_1_7, True.intro⟩
#print axioms firstPortKeys76Part1

private theorem firstPortValue76_2_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry176.2) && (sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry187.2)) && ((sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry177.2) && (sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry188.2))) && (((sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry178.2) && (sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry189.2)) && ((sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry190.2) && (sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry203.2)))) = true := by decide +kernel

theorem firstPortValue76_2_0 : firstRowOk ((76,⟨3,1,1,1,2,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry176 firstPortBLookup176 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_2_0_batch).1).1).1))
#print axioms firstPortValue76_2_0

theorem firstPortKey76_2_0 : decide (((76,⟨3,1,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem176)
#print axioms firstPortKey76_2_0

theorem firstPortValue76_2_1 : firstRowOk ((76,⟨3,1,1,1,3,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry187 firstPortBLookup187 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_2_0_batch).1).1).2))
#print axioms firstPortValue76_2_1

theorem firstPortKey76_2_1 : decide (((76,⟨3,1,1,1,3,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem187)
#print axioms firstPortKey76_2_1

theorem firstPortValue76_2_2 : firstRowOk ((76,⟨3,1,1,1,0,3⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry177 firstPortBLookup177 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_2_0_batch).1).2).1))
#print axioms firstPortValue76_2_2

theorem firstPortKey76_2_2 : decide (((76,⟨3,1,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem177)
#print axioms firstPortKey76_2_2

theorem firstPortValue76_2_3 : firstRowOk ((76,⟨3,1,1,1,1,3⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry188 firstPortBLookup188 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_2_0_batch).1).2).2))
#print axioms firstPortValue76_2_3

theorem firstPortKey76_2_3 : decide (((76,⟨3,1,1,1,1,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem188)
#print axioms firstPortKey76_2_3

theorem firstPortValue76_2_4 : firstRowOk ((76,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry178 firstPortBLookup178 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_2_0_batch).2).1).1))
#print axioms firstPortValue76_2_4

theorem firstPortKey76_2_4 : decide (((76,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem178)
#print axioms firstPortKey76_2_4

theorem firstPortValue76_2_5 : firstRowOk ((76,⟨3,1,1,2,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry189 firstPortBLookup189 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_2_0_batch).2).1).2))
#print axioms firstPortValue76_2_5

theorem firstPortKey76_2_5 : decide (((76,⟨3,1,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem189)
#print axioms firstPortKey76_2_5

theorem firstPortValue76_2_6 : firstRowOk ((76,⟨3,1,1,2,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry190 firstPortBLookup190 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_2_0_batch).2).2).1))
#print axioms firstPortValue76_2_6

theorem firstPortKey76_2_6 : decide (((76,⟨3,1,1,2,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem190)
#print axioms firstPortKey76_2_6

theorem firstPortValue76_2_7 : firstRowOk ((76,⟨3,1,1,2,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry203 firstPortBLookup203 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_2_0_batch).2).2).2))
#print axioms firstPortValue76_2_7

theorem firstPortKey76_2_7 : decide (((76,⟨3,1,1,2,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem203)
#print axioms firstPortKey76_2_7

theorem firstPortValues76Part2 : firstR76Part2.all firstRowOk = true := by
  simp only [firstR76Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue76_2_0, firstPortValue76_2_1, firstPortValue76_2_2, firstPortValue76_2_3, firstPortValue76_2_4, firstPortValue76_2_5, firstPortValue76_2_6, firstPortValue76_2_7]
#print axioms firstPortValues76Part2

theorem firstPortKeys76Part2 : firstR76Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR76Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey76_2_0, firstPortKey76_2_1, firstPortKey76_2_2, firstPortKey76_2_3, firstPortKey76_2_4, firstPortKey76_2_5, firstPortKey76_2_6, firstPortKey76_2_7, True.intro⟩
#print axioms firstPortKeys76Part2

private theorem firstPortValue76_3_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry191.2) && (sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry205.2)) && ((sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry158.2) && (sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry161.2))) && (((sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry165.2) && (sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry171.2)) && ((sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry179.2) && (sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry166.2)))) = true := by decide +kernel

theorem firstPortValue76_3_0 : firstRowOk ((76,⟨3,1,1,2,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry191 firstPortBLookup191 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_3_0_batch).1).1).1))
#print axioms firstPortValue76_3_0

theorem firstPortKey76_3_0 : decide (((76,⟨3,1,1,2,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem191)
#print axioms firstPortKey76_3_0

theorem firstPortValue76_3_1 : firstRowOk ((76,⟨3,1,1,2,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry205 firstPortBLookup205 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_3_0_batch).1).1).2))
#print axioms firstPortValue76_3_1

theorem firstPortKey76_3_1 : decide (((76,⟨3,1,1,2,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem205)
#print axioms firstPortKey76_3_1

theorem firstPortValue76_3_2 : firstRowOk ((76,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry158 firstPortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_3_0_batch).1).2).1))
#print axioms firstPortValue76_3_2

theorem firstPortKey76_3_2 : decide (((76,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey76_3_2

theorem firstPortValue76_3_3 : firstRowOk ((76,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry161 firstPortBLookup161 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_3_0_batch).1).2).2))
#print axioms firstPortValue76_3_3

theorem firstPortKey76_3_3 : decide (((76,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem161)
#print axioms firstPortKey76_3_3

theorem firstPortValue76_3_4 : firstRowOk ((76,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry165 firstPortBLookup165 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_3_0_batch).2).1).1))
#print axioms firstPortValue76_3_4

theorem firstPortKey76_3_4 : decide (((76,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem165)
#print axioms firstPortKey76_3_4

theorem firstPortValue76_3_5 : firstRowOk ((76,⟨3,1,2,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry171 firstPortBLookup171 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_3_0_batch).2).1).2))
#print axioms firstPortValue76_3_5

theorem firstPortKey76_3_5 : decide (((76,⟨3,1,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem171)
#print axioms firstPortKey76_3_5

theorem firstPortValue76_3_6 : firstRowOk ((76,⟨3,1,2,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry179 firstPortBLookup179 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_3_0_batch).2).2).1))
#print axioms firstPortValue76_3_6

theorem firstPortKey76_3_6 : decide (((76,⟨3,1,2,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem179)
#print axioms firstPortKey76_3_6

theorem firstPortValue76_3_7 : firstRowOk ((76,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry166 firstPortBLookup166 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_3_0_batch).2).2).2))
#print axioms firstPortValue76_3_7

theorem firstPortKey76_3_7 : decide (((76,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem166)
#print axioms firstPortKey76_3_7

theorem firstPortValues76Part3 : firstR76Part3.all firstRowOk = true := by
  simp only [firstR76Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue76_3_0, firstPortValue76_3_1, firstPortValue76_3_2, firstPortValue76_3_3, firstPortValue76_3_4, firstPortValue76_3_5, firstPortValue76_3_6, firstPortValue76_3_7]
#print axioms firstPortValues76Part3

theorem firstPortKeys76Part3 : firstR76Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR76Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey76_3_0, firstPortKey76_3_1, firstPortKey76_3_2, firstPortKey76_3_3, firstPortKey76_3_4, firstPortKey76_3_5, firstPortKey76_3_6, firstPortKey76_3_7, True.intro⟩
#print axioms firstPortKeys76Part3

private theorem firstPortValue76_4_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry172.2) && (sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry180.2)) && ((sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry181.2) && ((sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry167.2) && (sparseRow (firstLookupBlock firstBlockCache 76) firstBEntry173.2)))) = true := by decide +kernel

theorem firstPortValue76_4_0 : firstRowOk ((76,⟨3,1,2,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry172 firstPortBLookup172 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue76_4_0_batch).1).1))
#print axioms firstPortValue76_4_0

theorem firstPortKey76_4_0 : decide (((76,⟨3,1,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem172)
#print axioms firstPortKey76_4_0

theorem firstPortValue76_4_1 : firstRowOk ((76,⟨3,1,2,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry180 firstPortBLookup180 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue76_4_0_batch).1).2))
#print axioms firstPortValue76_4_1

theorem firstPortKey76_4_1 : decide (((76,⟨3,1,2,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem180)
#print axioms firstPortKey76_4_1

theorem firstPortValue76_4_2 : firstRowOk ((76,⟨3,1,2,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry181 firstPortBLookup181 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue76_4_0_batch).2).1))
#print axioms firstPortValue76_4_2

theorem firstPortKey76_4_2 : decide (((76,⟨3,1,2,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem181)
#print axioms firstPortKey76_4_2

theorem firstPortValue76_4_3 : firstRowOk ((76,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry167 firstPortBLookup167 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_4_0_batch).2).2).1))
#print axioms firstPortValue76_4_3

theorem firstPortKey76_4_3 : decide (((76,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem167)
#print axioms firstPortKey76_4_3

theorem firstPortValue76_4_4 : firstRowOk ((76,⟨3,1,3,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 76 firstBEntry173 firstPortBLookup173 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue76_4_0_batch).2).2).2))
#print axioms firstPortValue76_4_4

theorem firstPortKey76_4_4 : decide (((76,⟨3,1,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem173)
#print axioms firstPortKey76_4_4

theorem firstPortValues76Part4 : firstR76Part4.all firstRowOk = true := by
  simp only [firstR76Part4, List.all_cons, List.all_nil, Bool.true_and, firstPortValue76_4_0, firstPortValue76_4_1, firstPortValue76_4_2, firstPortValue76_4_3, firstPortValue76_4_4]
#print axioms firstPortValues76Part4

theorem firstPortKeys76Part4 : firstR76Part4.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR76Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey76_4_0, firstPortKey76_4_1, firstPortKey76_4_2, firstPortKey76_4_3, firstPortKey76_4_4, True.intro⟩
#print axioms firstPortKeys76Part4

theorem firstPortValues76 : firstR76.all firstRowOk = true := by
  simp only [firstR76, List.all_append, Bool.true_and, firstPortValues76Part0, firstPortValues76Part1, firstPortValues76Part2, firstPortValues76Part3, firstPortValues76Part4]
#print axioms firstPortValues76

theorem firstPortKeys76 : firstR76.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR76, List.all_append, Bool.true_and, firstPortKeys76Part0, firstPortKeys76Part1, firstPortKeys76Part2, firstPortKeys76Part3, firstPortKeys76Part4]
#print axioms firstPortKeys76

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue77_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 77) firstBEntry110.2) && (sparseRow (firstLookupBlock firstBlockCache 77) firstBEntry111.2)) && ((sparseRow (firstLookupBlock firstBlockCache 77) firstBEntry112.2) && (sparseRow (firstLookupBlock firstBlockCache 77) firstBEntry113.2))) && (((sparseRow (firstLookupBlock firstBlockCache 77) firstBEntry114.2) && (sparseRow (firstLookupBlock firstBlockCache 77) firstBEntry115.2)) && ((sparseRow (firstLookupBlock firstBlockCache 77) firstBEntry118.2) && (sparseRow (firstLookupBlock firstBlockCache 77) firstBEntry119.2)))) = true := by decide +kernel

theorem firstPortValue77_0_0 : firstRowOk ((77,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 77 firstBEntry110 firstPortBLookup110 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue77_0_0_batch).1).1).1))
#print axioms firstPortValue77_0_0

theorem firstPortKey77_0_0 : decide (((77,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey77_0_0

theorem firstPortValue77_0_1 : firstRowOk ((77,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 77 firstBEntry111 firstPortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue77_0_0_batch).1).1).2))
#print axioms firstPortValue77_0_1

theorem firstPortKey77_0_1 : decide (((77,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey77_0_1

theorem firstPortValue77_0_2 : firstRowOk ((77,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 77 firstBEntry112 firstPortBLookup112 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue77_0_0_batch).1).2).1))
#print axioms firstPortValue77_0_2

theorem firstPortKey77_0_2 : decide (((77,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey77_0_2

theorem firstPortValue77_0_3 : firstRowOk ((77,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 77 firstBEntry113 firstPortBLookup113 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue77_0_0_batch).1).2).2))
#print axioms firstPortValue77_0_3

theorem firstPortKey77_0_3 : decide (((77,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem113)
#print axioms firstPortKey77_0_3

theorem firstPortValue77_0_4 : firstRowOk ((77,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 77 firstBEntry114 firstPortBLookup114 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue77_0_0_batch).2).1).1))
#print axioms firstPortValue77_0_4

theorem firstPortKey77_0_4 : decide (((77,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem114)
#print axioms firstPortKey77_0_4

theorem firstPortValue77_0_5 : firstRowOk ((77,⟨3,0,1,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 77 firstBEntry115 firstPortBLookup115 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue77_0_0_batch).2).1).2))
#print axioms firstPortValue77_0_5

theorem firstPortKey77_0_5 : decide (((77,⟨3,0,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem115)
#print axioms firstPortKey77_0_5

theorem firstPortValue77_0_6 : firstRowOk ((77,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 77 firstBEntry118 firstPortBLookup118 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue77_0_0_batch).2).2).1))
#print axioms firstPortValue77_0_6

theorem firstPortKey77_0_6 : decide (((77,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey77_0_6

theorem firstPortValue77_0_7 : firstRowOk ((77,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 77 firstBEntry119 firstPortBLookup119 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue77_0_0_batch).2).2).2))
#print axioms firstPortValue77_0_7

theorem firstPortKey77_0_7 : decide (((77,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem119)
#print axioms firstPortKey77_0_7

theorem firstPortValues77Part0 : firstR77Part0.all firstRowOk = true := by
  simp only [firstR77Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue77_0_0, firstPortValue77_0_1, firstPortValue77_0_2, firstPortValue77_0_3, firstPortValue77_0_4, firstPortValue77_0_5, firstPortValue77_0_6, firstPortValue77_0_7]
#print axioms firstPortValues77Part0

theorem firstPortKeys77Part0 : firstR77Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR77Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey77_0_0, firstPortKey77_0_1, firstPortKey77_0_2, firstPortKey77_0_3, firstPortKey77_0_4, firstPortKey77_0_5, firstPortKey77_0_6, firstPortKey77_0_7, True.intro⟩
#print axioms firstPortKeys77Part0

private theorem firstPortValue77_1_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 77) firstBEntry120.2) && (sparseRow (firstLookupBlock firstBlockCache 77) firstBEntry121.2)) && ((sparseRow (firstLookupBlock firstBlockCache 77) firstBEntry124.2) && (sparseRow (firstLookupBlock firstBlockCache 77) firstBEntry125.2))) && (((sparseRow (firstLookupBlock firstBlockCache 77) firstBEntry130.2) && (sparseRow (firstLookupBlock firstBlockCache 77) firstBEntry134.2)) && ((sparseRow (firstLookupBlock firstBlockCache 77) firstBEntry135.2) && (sparseRow (firstLookupBlock firstBlockCache 77) firstBEntry154.2)))) = true := by decide +kernel

theorem firstPortValue77_1_0 : firstRowOk ((77,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 77 firstBEntry120 firstPortBLookup120 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue77_1_0_batch).1).1).1))
#print axioms firstPortValue77_1_0

theorem firstPortKey77_1_0 : decide (((77,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem120)
#print axioms firstPortKey77_1_0

theorem firstPortValue77_1_1 : firstRowOk ((77,⟨3,0,1,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 77 firstBEntry121 firstPortBLookup121 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue77_1_0_batch).1).1).2))
#print axioms firstPortValue77_1_1

theorem firstPortKey77_1_1 : decide (((77,⟨3,0,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem121)
#print axioms firstPortKey77_1_1

theorem firstPortValue77_1_2 : firstRowOk ((77,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 77 firstBEntry124 firstPortBLookup124 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue77_1_0_batch).1).2).1))
#print axioms firstPortValue77_1_2

theorem firstPortKey77_1_2 : decide (((77,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem124)
#print axioms firstPortKey77_1_2

theorem firstPortValue77_1_3 : firstRowOk ((77,⟨3,0,1,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 77 firstBEntry125 firstPortBLookup125 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue77_1_0_batch).1).2).2))
#print axioms firstPortValue77_1_3

theorem firstPortKey77_1_3 : decide (((77,⟨3,0,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem125)
#print axioms firstPortKey77_1_3

theorem firstPortValue77_1_4 : firstRowOk ((77,⟨3,0,1,2,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 77 firstBEntry130 firstPortBLookup130 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue77_1_0_batch).2).1).1))
#print axioms firstPortValue77_1_4

theorem firstPortKey77_1_4 : decide (((77,⟨3,0,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem130)
#print axioms firstPortKey77_1_4

theorem firstPortValue77_1_5 : firstRowOk ((77,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 77 firstBEntry134 firstPortBLookup134 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue77_1_0_batch).2).1).2))
#print axioms firstPortValue77_1_5

theorem firstPortKey77_1_5 : decide (((77,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem134)
#print axioms firstPortKey77_1_5

theorem firstPortValue77_1_6 : firstRowOk ((77,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 77 firstBEntry135 firstPortBLookup135 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue77_1_0_batch).2).2).1))
#print axioms firstPortValue77_1_6

theorem firstPortKey77_1_6 : decide (((77,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem135)
#print axioms firstPortKey77_1_6

theorem firstPortValue77_1_7 : firstRowOk ((77,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 77 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue77_1_0_batch).2).2).2))
#print axioms firstPortValue77_1_7

theorem firstPortKey77_1_7 : decide (((77,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey77_1_7

theorem firstPortValues77Part1 : firstR77Part1.all firstRowOk = true := by
  simp only [firstR77Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue77_1_0, firstPortValue77_1_1, firstPortValue77_1_2, firstPortValue77_1_3, firstPortValue77_1_4, firstPortValue77_1_5, firstPortValue77_1_6, firstPortValue77_1_7]
#print axioms firstPortValues77Part1

theorem firstPortKeys77Part1 : firstR77Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR77Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey77_1_0, firstPortKey77_1_1, firstPortKey77_1_2, firstPortKey77_1_3, firstPortKey77_1_4, firstPortKey77_1_5, firstPortKey77_1_6, firstPortKey77_1_7, True.intro⟩
#print axioms firstPortKeys77Part1

theorem firstPortValues77 : firstR77.all firstRowOk = true := by
  simp only [firstR77, List.all_append, Bool.true_and, firstPortValues77Part0, firstPortValues77Part1]
#print axioms firstPortValues77

theorem firstPortKeys77 : firstR77.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR77, List.all_append, Bool.true_and, firstPortKeys77Part0, firstPortKeys77Part1]
#print axioms firstPortKeys77

end Conjectures.Erdos.P931.FourThree
