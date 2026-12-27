module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue0_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry0.2) && (sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry1.2)) && ((sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry2.2) && (sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry3.2))) && (((sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry4.2) && (sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry5.2)) && ((sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry6.2) && (sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry7.2)))) = true := by decide +kernel

theorem firstPortValue0_0_0 : firstRowOk ((0,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry0 firstPortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_0_0_batch).1).1).1))
#print axioms firstPortValue0_0_0

theorem firstPortKey0_0_0 : decide (((0,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey0_0_0

theorem firstPortValue0_0_1 : firstRowOk ((0,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry1 firstPortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_0_0_batch).1).1).2))
#print axioms firstPortValue0_0_1

theorem firstPortKey0_0_1 : decide (((0,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey0_0_1

theorem firstPortValue0_0_2 : firstRowOk ((0,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry2 firstPortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_0_0_batch).1).2).1))
#print axioms firstPortValue0_0_2

theorem firstPortKey0_0_2 : decide (((0,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem2)
#print axioms firstPortKey0_0_2

theorem firstPortValue0_0_3 : firstRowOk ((0,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry3 firstPortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_0_0_batch).1).2).2))
#print axioms firstPortValue0_0_3

theorem firstPortKey0_0_3 : decide (((0,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem3)
#print axioms firstPortKey0_0_3

theorem firstPortValue0_0_4 : firstRowOk ((0,⟨1,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry4 firstPortBLookup4 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_0_0_batch).2).1).1))
#print axioms firstPortValue0_0_4

theorem firstPortKey0_0_4 : decide (((0,⟨1,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem4)
#print axioms firstPortKey0_0_4

theorem firstPortValue0_0_5 : firstRowOk ((0,⟨1,0,1,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry5 firstPortBLookup5 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_0_0_batch).2).1).2))
#print axioms firstPortValue0_0_5

theorem firstPortKey0_0_5 : decide (((0,⟨1,0,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem5)
#print axioms firstPortKey0_0_5

theorem firstPortValue0_0_6 : firstRowOk ((0,⟨1,0,1,1,6,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry6 firstPortBLookup6 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_0_0_batch).2).2).1))
#print axioms firstPortValue0_0_6

theorem firstPortKey0_0_6 : decide (((0,⟨1,0,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem6)
#print axioms firstPortKey0_0_6

theorem firstPortValue0_0_7 : firstRowOk ((0,⟨1,0,1,1,7,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry7 firstPortBLookup7 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_0_0_batch).2).2).2))
#print axioms firstPortValue0_0_7

theorem firstPortKey0_0_7 : decide (((0,⟨1,0,1,1,7,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem7)
#print axioms firstPortKey0_0_7

theorem firstPortValues0Part0 : firstR0Part0.all firstRowOk = true := by
  simp only [firstR0Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue0_0_0, firstPortValue0_0_1, firstPortValue0_0_2, firstPortValue0_0_3, firstPortValue0_0_4, firstPortValue0_0_5, firstPortValue0_0_6, firstPortValue0_0_7]
#print axioms firstPortValues0Part0

theorem firstPortKeys0Part0 : firstR0Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR0Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey0_0_0, firstPortKey0_0_1, firstPortKey0_0_2, firstPortKey0_0_3, firstPortKey0_0_4, firstPortKey0_0_5, firstPortKey0_0_6, firstPortKey0_0_7, True.intro⟩
#print axioms firstPortKeys0Part0

private theorem firstPortValue0_1_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry8.2) && (sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry9.2)) && ((sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry10.2) && (sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry11.2))) && (((sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry12.2) && (sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry13.2)) && ((sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry14.2) && (sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry15.2)))) = true := by decide +kernel

theorem firstPortValue0_1_0 : firstRowOk ((0,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry8 firstPortBLookup8 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_1_0_batch).1).1).1))
#print axioms firstPortValue0_1_0

theorem firstPortKey0_1_0 : decide (((0,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem8)
#print axioms firstPortKey0_1_0

theorem firstPortValue0_1_1 : firstRowOk ((0,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry9 firstPortBLookup9 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_1_0_batch).1).1).2))
#print axioms firstPortValue0_1_1

theorem firstPortKey0_1_1 : decide (((0,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem9)
#print axioms firstPortKey0_1_1

theorem firstPortValue0_1_2 : firstRowOk ((0,⟨1,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry10 firstPortBLookup10 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_1_0_batch).1).2).1))
#print axioms firstPortValue0_1_2

theorem firstPortKey0_1_2 : decide (((0,⟨1,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem10)
#print axioms firstPortKey0_1_2

theorem firstPortValue0_1_3 : firstRowOk ((0,⟨1,0,1,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry11 firstPortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_1_0_batch).1).2).2))
#print axioms firstPortValue0_1_3

theorem firstPortKey0_1_3 : decide (((0,⟨1,0,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem11)
#print axioms firstPortKey0_1_3

theorem firstPortValue0_1_4 : firstRowOk ((0,⟨1,0,1,1,4,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry12 firstPortBLookup12 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_1_0_batch).2).1).1))
#print axioms firstPortValue0_1_4

theorem firstPortKey0_1_4 : decide (((0,⟨1,0,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem12)
#print axioms firstPortKey0_1_4

theorem firstPortValue0_1_5 : firstRowOk ((0,⟨1,0,1,1,5,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry13 firstPortBLookup13 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_1_0_batch).2).1).2))
#print axioms firstPortValue0_1_5

theorem firstPortKey0_1_5 : decide (((0,⟨1,0,1,1,5,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem13)
#print axioms firstPortKey0_1_5

theorem firstPortValue0_1_6 : firstRowOk ((0,⟨1,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry14 firstPortBLookup14 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_1_0_batch).2).2).1))
#print axioms firstPortValue0_1_6

theorem firstPortKey0_1_6 : decide (((0,⟨1,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem14)
#print axioms firstPortKey0_1_6

theorem firstPortValue0_1_7 : firstRowOk ((0,⟨1,0,1,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry15 firstPortBLookup15 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_1_0_batch).2).2).2))
#print axioms firstPortValue0_1_7

theorem firstPortKey0_1_7 : decide (((0,⟨1,0,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem15)
#print axioms firstPortKey0_1_7

theorem firstPortValues0Part1 : firstR0Part1.all firstRowOk = true := by
  simp only [firstR0Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue0_1_0, firstPortValue0_1_1, firstPortValue0_1_2, firstPortValue0_1_3, firstPortValue0_1_4, firstPortValue0_1_5, firstPortValue0_1_6, firstPortValue0_1_7]
#print axioms firstPortValues0Part1

theorem firstPortKeys0Part1 : firstR0Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR0Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey0_1_0, firstPortKey0_1_1, firstPortKey0_1_2, firstPortKey0_1_3, firstPortKey0_1_4, firstPortKey0_1_5, firstPortKey0_1_6, firstPortKey0_1_7, True.intro⟩
#print axioms firstPortKeys0Part1

private theorem firstPortValue0_2_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry16.2) && (sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry17.2)) && ((sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry18.2) && (sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry19.2))) && (((sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry20.2) && (sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry21.2)) && ((sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry22.2) && (sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry23.2)))) = true := by decide +kernel

theorem firstPortValue0_2_0 : firstRowOk ((0,⟨1,0,1,1,2,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry16 firstPortBLookup16 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_2_0_batch).1).1).1))
#print axioms firstPortValue0_2_0

theorem firstPortKey0_2_0 : decide (((0,⟨1,0,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem16)
#print axioms firstPortKey0_2_0

theorem firstPortValue0_2_1 : firstRowOk ((0,⟨1,0,1,1,3,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry17 firstPortBLookup17 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_2_0_batch).1).1).2))
#print axioms firstPortValue0_2_1

theorem firstPortKey0_2_1 : decide (((0,⟨1,0,1,1,3,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem17)
#print axioms firstPortKey0_2_1

theorem firstPortValue0_2_2 : firstRowOk ((0,⟨1,0,1,1,0,3⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry18 firstPortBLookup18 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_2_0_batch).1).2).1))
#print axioms firstPortValue0_2_2

theorem firstPortKey0_2_2 : decide (((0,⟨1,0,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem18)
#print axioms firstPortKey0_2_2

theorem firstPortValue0_2_3 : firstRowOk ((0,⟨1,0,1,1,1,3⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry19 firstPortBLookup19 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_2_0_batch).1).2).2))
#print axioms firstPortValue0_2_3

theorem firstPortKey0_2_3 : decide (((0,⟨1,0,1,1,1,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem19)
#print axioms firstPortKey0_2_3

theorem firstPortValue0_2_4 : firstRowOk ((0,⟨1,0,1,2,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry20 firstPortBLookup20 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_2_0_batch).2).1).1))
#print axioms firstPortValue0_2_4

theorem firstPortKey0_2_4 : decide (((0,⟨1,0,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem20)
#print axioms firstPortKey0_2_4

theorem firstPortValue0_2_5 : firstRowOk ((0,⟨1,0,1,2,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry21 firstPortBLookup21 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_2_0_batch).2).1).2))
#print axioms firstPortValue0_2_5

theorem firstPortKey0_2_5 : decide (((0,⟨1,0,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem21)
#print axioms firstPortKey0_2_5

theorem firstPortValue0_2_6 : firstRowOk ((0,⟨1,0,1,2,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry22 firstPortBLookup22 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_2_0_batch).2).2).1))
#print axioms firstPortValue0_2_6

theorem firstPortKey0_2_6 : decide (((0,⟨1,0,1,2,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem22)
#print axioms firstPortKey0_2_6

theorem firstPortValue0_2_7 : firstRowOk ((0,⟨1,0,1,2,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry23 firstPortBLookup23 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_2_0_batch).2).2).2))
#print axioms firstPortValue0_2_7

theorem firstPortKey0_2_7 : decide (((0,⟨1,0,1,2,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem23)
#print axioms firstPortKey0_2_7

theorem firstPortValues0Part2 : firstR0Part2.all firstRowOk = true := by
  simp only [firstR0Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue0_2_0, firstPortValue0_2_1, firstPortValue0_2_2, firstPortValue0_2_3, firstPortValue0_2_4, firstPortValue0_2_5, firstPortValue0_2_6, firstPortValue0_2_7]
#print axioms firstPortValues0Part2

theorem firstPortKeys0Part2 : firstR0Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR0Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey0_2_0, firstPortKey0_2_1, firstPortKey0_2_2, firstPortKey0_2_3, firstPortKey0_2_4, firstPortKey0_2_5, firstPortKey0_2_6, firstPortKey0_2_7, True.intro⟩
#print axioms firstPortKeys0Part2

private theorem firstPortValue0_3_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry24.2) && (sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry25.2)) && ((sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry26.2) && (sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry27.2))) && (((sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry28.2) && (sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry29.2)) && ((sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry30.2) && (sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry31.2)))) = true := by decide +kernel

theorem firstPortValue0_3_0 : firstRowOk ((0,⟨1,0,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry24 firstPortBLookup24 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_3_0_batch).1).1).1))
#print axioms firstPortValue0_3_0

theorem firstPortKey0_3_0 : decide (((0,⟨1,0,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem24)
#print axioms firstPortKey0_3_0

theorem firstPortValue0_3_1 : firstRowOk ((0,⟨1,0,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry25 firstPortBLookup25 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_3_0_batch).1).1).2))
#print axioms firstPortValue0_3_1

theorem firstPortKey0_3_1 : decide (((0,⟨1,0,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem25)
#print axioms firstPortKey0_3_1

theorem firstPortValue0_3_2 : firstRowOk ((0,⟨1,0,2,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry26 firstPortBLookup26 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_3_0_batch).1).2).1))
#print axioms firstPortValue0_3_2

theorem firstPortKey0_3_2 : decide (((0,⟨1,0,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem26)
#print axioms firstPortKey0_3_2

theorem firstPortValue0_3_3 : firstRowOk ((0,⟨1,0,2,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry27 firstPortBLookup27 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_3_0_batch).1).2).2))
#print axioms firstPortValue0_3_3

theorem firstPortKey0_3_3 : decide (((0,⟨1,0,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem27)
#print axioms firstPortKey0_3_3

theorem firstPortValue0_3_4 : firstRowOk ((0,⟨1,0,2,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry28 firstPortBLookup28 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_3_0_batch).2).1).1))
#print axioms firstPortValue0_3_4

theorem firstPortKey0_3_4 : decide (((0,⟨1,0,2,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem28)
#print axioms firstPortKey0_3_4

theorem firstPortValue0_3_5 : firstRowOk ((0,⟨1,0,2,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry29 firstPortBLookup29 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_3_0_batch).2).1).2))
#print axioms firstPortValue0_3_5

theorem firstPortKey0_3_5 : decide (((0,⟨1,0,2,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem29)
#print axioms firstPortKey0_3_5

theorem firstPortValue0_3_6 : firstRowOk ((0,⟨1,0,2,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry30 firstPortBLookup30 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_3_0_batch).2).2).1))
#print axioms firstPortValue0_3_6

theorem firstPortKey0_3_6 : decide (((0,⟨1,0,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem30)
#print axioms firstPortKey0_3_6

theorem firstPortValue0_3_7 : firstRowOk ((0,⟨1,0,2,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry31 firstPortBLookup31 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_3_0_batch).2).2).2))
#print axioms firstPortValue0_3_7

theorem firstPortKey0_3_7 : decide (((0,⟨1,0,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem31)
#print axioms firstPortKey0_3_7

theorem firstPortValues0Part3 : firstR0Part3.all firstRowOk = true := by
  simp only [firstR0Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue0_3_0, firstPortValue0_3_1, firstPortValue0_3_2, firstPortValue0_3_3, firstPortValue0_3_4, firstPortValue0_3_5, firstPortValue0_3_6, firstPortValue0_3_7]
#print axioms firstPortValues0Part3

theorem firstPortKeys0Part3 : firstR0Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR0Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey0_3_0, firstPortKey0_3_1, firstPortKey0_3_2, firstPortKey0_3_3, firstPortKey0_3_4, firstPortKey0_3_5, firstPortKey0_3_6, firstPortKey0_3_7, True.intro⟩
#print axioms firstPortKeys0Part3

private theorem firstPortValue0_4_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry32.2) && (sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry33.2)) && ((sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry34.2) && (sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry35.2))) && (((sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry36.2) && (sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry37.2)) && ((sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry38.2) && (sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry39.2)))) = true := by decide +kernel

theorem firstPortValue0_4_0 : firstRowOk ((0,⟨1,0,2,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry32 firstPortBLookup32 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_4_0_batch).1).1).1))
#print axioms firstPortValue0_4_0

theorem firstPortKey0_4_0 : decide (((0,⟨1,0,2,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem32)
#print axioms firstPortKey0_4_0

theorem firstPortValue0_4_1 : firstRowOk ((0,⟨1,0,2,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry33 firstPortBLookup33 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_4_0_batch).1).1).2))
#print axioms firstPortValue0_4_1

theorem firstPortKey0_4_1 : decide (((0,⟨1,0,2,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem33)
#print axioms firstPortKey0_4_1

theorem firstPortValue0_4_2 : firstRowOk ((0,⟨1,0,2,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry34 firstPortBLookup34 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_4_0_batch).1).2).1))
#print axioms firstPortValue0_4_2

theorem firstPortKey0_4_2 : decide (((0,⟨1,0,2,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem34)
#print axioms firstPortKey0_4_2

theorem firstPortValue0_4_3 : firstRowOk ((0,⟨1,0,2,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry35 firstPortBLookup35 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_4_0_batch).1).2).2))
#print axioms firstPortValue0_4_3

theorem firstPortKey0_4_3 : decide (((0,⟨1,0,2,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem35)
#print axioms firstPortKey0_4_3

theorem firstPortValue0_4_4 : firstRowOk ((0,⟨1,0,3,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry36 firstPortBLookup36 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_4_0_batch).2).1).1))
#print axioms firstPortValue0_4_4

theorem firstPortKey0_4_4 : decide (((0,⟨1,0,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem36)
#print axioms firstPortKey0_4_4

theorem firstPortValue0_4_5 : firstRowOk ((0,⟨1,0,3,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry37 firstPortBLookup37 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_4_0_batch).2).1).2))
#print axioms firstPortValue0_4_5

theorem firstPortKey0_4_5 : decide (((0,⟨1,0,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem37)
#print axioms firstPortKey0_4_5

theorem firstPortValue0_4_6 : firstRowOk ((0,⟨1,0,3,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry38 firstPortBLookup38 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_4_0_batch).2).2).1))
#print axioms firstPortValue0_4_6

theorem firstPortKey0_4_6 : decide (((0,⟨1,0,3,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem38)
#print axioms firstPortKey0_4_6

theorem firstPortValue0_4_7 : firstRowOk ((0,⟨1,0,3,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry39 firstPortBLookup39 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_4_0_batch).2).2).2))
#print axioms firstPortValue0_4_7

theorem firstPortKey0_4_7 : decide (((0,⟨1,0,3,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem39)
#print axioms firstPortKey0_4_7

theorem firstPortValues0Part4 : firstR0Part4.all firstRowOk = true := by
  simp only [firstR0Part4, List.all_cons, List.all_nil, Bool.true_and, firstPortValue0_4_0, firstPortValue0_4_1, firstPortValue0_4_2, firstPortValue0_4_3, firstPortValue0_4_4, firstPortValue0_4_5, firstPortValue0_4_6, firstPortValue0_4_7]
#print axioms firstPortValues0Part4

theorem firstPortKeys0Part4 : firstR0Part4.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR0Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey0_4_0, firstPortKey0_4_1, firstPortKey0_4_2, firstPortKey0_4_3, firstPortKey0_4_4, firstPortKey0_4_5, firstPortKey0_4_6, firstPortKey0_4_7, True.intro⟩
#print axioms firstPortKeys0Part4

private theorem firstPortValue0_5_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry40.2) && (sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry41.2)) && ((sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry42.2) && (sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry43.2))) && (((sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry44.2) && (sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry45.2)) && ((sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry46.2) && (sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry47.2)))) = true := by decide +kernel

theorem firstPortValue0_5_0 : firstRowOk ((0,⟨1,0,3,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry40 firstPortBLookup40 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_5_0_batch).1).1).1))
#print axioms firstPortValue0_5_0

theorem firstPortKey0_5_0 : decide (((0,⟨1,0,3,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem40)
#print axioms firstPortKey0_5_0

theorem firstPortValue0_5_1 : firstRowOk ((0,⟨1,0,3,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry41 firstPortBLookup41 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_5_0_batch).1).1).2))
#print axioms firstPortValue0_5_1

theorem firstPortKey0_5_1 : decide (((0,⟨1,0,3,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem41)
#print axioms firstPortKey0_5_1

theorem firstPortValue0_5_2 : firstRowOk ((0,⟨1,0,4,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry42 firstPortBLookup42 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_5_0_batch).1).2).1))
#print axioms firstPortValue0_5_2

theorem firstPortKey0_5_2 : decide (((0,⟨1,0,4,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem42)
#print axioms firstPortKey0_5_2

theorem firstPortValue0_5_3 : firstRowOk ((0,⟨1,0,4,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry43 firstPortBLookup43 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_5_0_batch).1).2).2))
#print axioms firstPortValue0_5_3

theorem firstPortKey0_5_3 : decide (((0,⟨1,0,4,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem43)
#print axioms firstPortKey0_5_3

theorem firstPortValue0_5_4 : firstRowOk ((0,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_5_0_batch).2).1).1))
#print axioms firstPortValue0_5_4

theorem firstPortKey0_5_4 : decide (((0,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey0_5_4

theorem firstPortValue0_5_5 : firstRowOk ((0,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_5_0_batch).2).1).2))
#print axioms firstPortValue0_5_5

theorem firstPortKey0_5_5 : decide (((0,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey0_5_5

theorem firstPortValue0_5_6 : firstRowOk ((0,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry46 firstPortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_5_0_batch).2).2).1))
#print axioms firstPortValue0_5_6

theorem firstPortKey0_5_6 : decide (((0,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey0_5_6

theorem firstPortValue0_5_7 : firstRowOk ((0,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry47 firstPortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue0_5_0_batch).2).2).2))
#print axioms firstPortValue0_5_7

theorem firstPortKey0_5_7 : decide (((0,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey0_5_7

theorem firstPortValues0Part5 : firstR0Part5.all firstRowOk = true := by
  simp only [firstR0Part5, List.all_cons, List.all_nil, Bool.true_and, firstPortValue0_5_0, firstPortValue0_5_1, firstPortValue0_5_2, firstPortValue0_5_3, firstPortValue0_5_4, firstPortValue0_5_5, firstPortValue0_5_6, firstPortValue0_5_7]
#print axioms firstPortValues0Part5

theorem firstPortKeys0Part5 : firstR0Part5.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR0Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey0_5_0, firstPortKey0_5_1, firstPortKey0_5_2, firstPortKey0_5_3, firstPortKey0_5_4, firstPortKey0_5_5, firstPortKey0_5_6, firstPortKey0_5_7, True.intro⟩
#print axioms firstPortKeys0Part5

private theorem firstPortValue0_6_0_batch :
    (sparseRow (firstLookupBlock firstBlockCache 0) firstBEntry48.2) = true := by decide +kernel

theorem firstPortValue0_6_0 : firstRowOk ((0,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 0 firstBEntry48 firstPortBLookup48 (decide_eq_true (sparseRow_zero firstPortValue0_6_0_batch))
#print axioms firstPortValue0_6_0

theorem firstPortKey0_6_0 : decide (((0,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey0_6_0

theorem firstPortValues0Part6 : firstR0Part6.all firstRowOk = true := by
  simp only [firstR0Part6, List.all_cons, List.all_nil, Bool.true_and, firstPortValue0_6_0]
#print axioms firstPortValues0Part6

theorem firstPortKeys0Part6 : firstR0Part6.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR0Part6, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey0_6_0, True.intro⟩
#print axioms firstPortKeys0Part6

theorem firstPortValues0 : firstR0.all firstRowOk = true := by
  simp only [firstR0, List.all_append, Bool.true_and, firstPortValues0Part0, firstPortValues0Part1, firstPortValues0Part2, firstPortValues0Part3, firstPortValues0Part4, firstPortValues0Part5, firstPortValues0Part6]
#print axioms firstPortValues0

theorem firstPortKeys0 : firstR0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR0, List.all_append, Bool.true_and, firstPortKeys0Part0, firstPortKeys0Part1, firstPortKeys0Part2, firstPortKeys0Part3, firstPortKeys0Part4, firstPortKeys0Part5, firstPortKeys0Part6]
#print axioms firstPortKeys0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue1_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry0.2) && (sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry1.2)) && ((sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry2.2) && (sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry3.2))) && (((sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry4.2) && (sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry5.2)) && ((sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry8.2) && (sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry9.2)))) = true := by decide +kernel

theorem firstPortValue1_0_0 : firstRowOk ((1,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry0 firstPortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue1_0_0_batch).1).1).1))
#print axioms firstPortValue1_0_0

theorem firstPortKey1_0_0 : decide (((1,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey1_0_0

theorem firstPortValue1_0_1 : firstRowOk ((1,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry1 firstPortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue1_0_0_batch).1).1).2))
#print axioms firstPortValue1_0_1

theorem firstPortKey1_0_1 : decide (((1,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey1_0_1

theorem firstPortValue1_0_2 : firstRowOk ((1,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry2 firstPortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue1_0_0_batch).1).2).1))
#print axioms firstPortValue1_0_2

theorem firstPortKey1_0_2 : decide (((1,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem2)
#print axioms firstPortKey1_0_2

theorem firstPortValue1_0_3 : firstRowOk ((1,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry3 firstPortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue1_0_0_batch).1).2).2))
#print axioms firstPortValue1_0_3

theorem firstPortKey1_0_3 : decide (((1,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem3)
#print axioms firstPortKey1_0_3

theorem firstPortValue1_0_4 : firstRowOk ((1,⟨1,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry4 firstPortBLookup4 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue1_0_0_batch).2).1).1))
#print axioms firstPortValue1_0_4

theorem firstPortKey1_0_4 : decide (((1,⟨1,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem4)
#print axioms firstPortKey1_0_4

theorem firstPortValue1_0_5 : firstRowOk ((1,⟨1,0,1,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry5 firstPortBLookup5 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue1_0_0_batch).2).1).2))
#print axioms firstPortValue1_0_5

theorem firstPortKey1_0_5 : decide (((1,⟨1,0,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem5)
#print axioms firstPortKey1_0_5

theorem firstPortValue1_0_6 : firstRowOk ((1,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry8 firstPortBLookup8 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue1_0_0_batch).2).2).1))
#print axioms firstPortValue1_0_6

theorem firstPortKey1_0_6 : decide (((1,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem8)
#print axioms firstPortKey1_0_6

theorem firstPortValue1_0_7 : firstRowOk ((1,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry9 firstPortBLookup9 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue1_0_0_batch).2).2).2))
#print axioms firstPortValue1_0_7

theorem firstPortKey1_0_7 : decide (((1,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem9)
#print axioms firstPortKey1_0_7

theorem firstPortValues1Part0 : firstR1Part0.all firstRowOk = true := by
  simp only [firstR1Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue1_0_0, firstPortValue1_0_1, firstPortValue1_0_2, firstPortValue1_0_3, firstPortValue1_0_4, firstPortValue1_0_5, firstPortValue1_0_6, firstPortValue1_0_7]
#print axioms firstPortValues1Part0

theorem firstPortKeys1Part0 : firstR1Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR1Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey1_0_0, firstPortKey1_0_1, firstPortKey1_0_2, firstPortKey1_0_3, firstPortKey1_0_4, firstPortKey1_0_5, firstPortKey1_0_6, firstPortKey1_0_7, True.intro⟩
#print axioms firstPortKeys1Part0

private theorem firstPortValue1_1_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry10.2) && (sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry11.2)) && ((sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry14.2) && (sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry15.2))) && (((sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry24.2) && (sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry25.2)) && ((sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry26.2) && (sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry27.2)))) = true := by decide +kernel

theorem firstPortValue1_1_0 : firstRowOk ((1,⟨1,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry10 firstPortBLookup10 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue1_1_0_batch).1).1).1))
#print axioms firstPortValue1_1_0

theorem firstPortKey1_1_0 : decide (((1,⟨1,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem10)
#print axioms firstPortKey1_1_0

theorem firstPortValue1_1_1 : firstRowOk ((1,⟨1,0,1,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry11 firstPortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue1_1_0_batch).1).1).2))
#print axioms firstPortValue1_1_1

theorem firstPortKey1_1_1 : decide (((1,⟨1,0,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem11)
#print axioms firstPortKey1_1_1

theorem firstPortValue1_1_2 : firstRowOk ((1,⟨1,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry14 firstPortBLookup14 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue1_1_0_batch).1).2).1))
#print axioms firstPortValue1_1_2

theorem firstPortKey1_1_2 : decide (((1,⟨1,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem14)
#print axioms firstPortKey1_1_2

theorem firstPortValue1_1_3 : firstRowOk ((1,⟨1,0,1,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry15 firstPortBLookup15 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue1_1_0_batch).1).2).2))
#print axioms firstPortValue1_1_3

theorem firstPortKey1_1_3 : decide (((1,⟨1,0,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem15)
#print axioms firstPortKey1_1_3

theorem firstPortValue1_1_4 : firstRowOk ((1,⟨1,0,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry24 firstPortBLookup24 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue1_1_0_batch).2).1).1))
#print axioms firstPortValue1_1_4

theorem firstPortKey1_1_4 : decide (((1,⟨1,0,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem24)
#print axioms firstPortKey1_1_4

theorem firstPortValue1_1_5 : firstRowOk ((1,⟨1,0,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry25 firstPortBLookup25 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue1_1_0_batch).2).1).2))
#print axioms firstPortValue1_1_5

theorem firstPortKey1_1_5 : decide (((1,⟨1,0,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem25)
#print axioms firstPortKey1_1_5

theorem firstPortValue1_1_6 : firstRowOk ((1,⟨1,0,2,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry26 firstPortBLookup26 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue1_1_0_batch).2).2).1))
#print axioms firstPortValue1_1_6

theorem firstPortKey1_1_6 : decide (((1,⟨1,0,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem26)
#print axioms firstPortKey1_1_6

theorem firstPortValue1_1_7 : firstRowOk ((1,⟨1,0,2,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry27 firstPortBLookup27 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue1_1_0_batch).2).2).2))
#print axioms firstPortValue1_1_7

theorem firstPortKey1_1_7 : decide (((1,⟨1,0,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem27)
#print axioms firstPortKey1_1_7

theorem firstPortValues1Part1 : firstR1Part1.all firstRowOk = true := by
  simp only [firstR1Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue1_1_0, firstPortValue1_1_1, firstPortValue1_1_2, firstPortValue1_1_3, firstPortValue1_1_4, firstPortValue1_1_5, firstPortValue1_1_6, firstPortValue1_1_7]
#print axioms firstPortValues1Part1

theorem firstPortKeys1Part1 : firstR1Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR1Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey1_1_0, firstPortKey1_1_1, firstPortKey1_1_2, firstPortKey1_1_3, firstPortKey1_1_4, firstPortKey1_1_5, firstPortKey1_1_6, firstPortKey1_1_7, True.intro⟩
#print axioms firstPortKeys1Part1

private theorem firstPortValue1_2_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry30.2) && (sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry31.2)) && ((sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry36.2) && (sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry37.2))) && (((sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry44.2) && (sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry45.2)) && ((sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry46.2) && (sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry49.2)))) = true := by decide +kernel

theorem firstPortValue1_2_0 : firstRowOk ((1,⟨1,0,2,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry30 firstPortBLookup30 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue1_2_0_batch).1).1).1))
#print axioms firstPortValue1_2_0

theorem firstPortKey1_2_0 : decide (((1,⟨1,0,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem30)
#print axioms firstPortKey1_2_0

theorem firstPortValue1_2_1 : firstRowOk ((1,⟨1,0,2,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry31 firstPortBLookup31 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue1_2_0_batch).1).1).2))
#print axioms firstPortValue1_2_1

theorem firstPortKey1_2_1 : decide (((1,⟨1,0,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem31)
#print axioms firstPortKey1_2_1

theorem firstPortValue1_2_2 : firstRowOk ((1,⟨1,0,3,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry36 firstPortBLookup36 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue1_2_0_batch).1).2).1))
#print axioms firstPortValue1_2_2

theorem firstPortKey1_2_2 : decide (((1,⟨1,0,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem36)
#print axioms firstPortKey1_2_2

theorem firstPortValue1_2_3 : firstRowOk ((1,⟨1,0,3,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry37 firstPortBLookup37 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue1_2_0_batch).1).2).2))
#print axioms firstPortValue1_2_3

theorem firstPortKey1_2_3 : decide (((1,⟨1,0,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem37)
#print axioms firstPortKey1_2_3

theorem firstPortValue1_2_4 : firstRowOk ((1,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue1_2_0_batch).2).1).1))
#print axioms firstPortValue1_2_4

theorem firstPortKey1_2_4 : decide (((1,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey1_2_4

theorem firstPortValue1_2_5 : firstRowOk ((1,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue1_2_0_batch).2).1).2))
#print axioms firstPortValue1_2_5

theorem firstPortKey1_2_5 : decide (((1,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey1_2_5

theorem firstPortValue1_2_6 : firstRowOk ((1,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry46 firstPortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue1_2_0_batch).2).2).1))
#print axioms firstPortValue1_2_6

theorem firstPortKey1_2_6 : decide (((1,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey1_2_6

theorem firstPortValue1_2_7 : firstRowOk ((1,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry49 firstPortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue1_2_0_batch).2).2).2))
#print axioms firstPortValue1_2_7

theorem firstPortKey1_2_7 : decide (((1,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey1_2_7

theorem firstPortValues1Part2 : firstR1Part2.all firstRowOk = true := by
  simp only [firstR1Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue1_2_0, firstPortValue1_2_1, firstPortValue1_2_2, firstPortValue1_2_3, firstPortValue1_2_4, firstPortValue1_2_5, firstPortValue1_2_6, firstPortValue1_2_7]
#print axioms firstPortValues1Part2

theorem firstPortKeys1Part2 : firstR1Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR1Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey1_2_0, firstPortKey1_2_1, firstPortKey1_2_2, firstPortKey1_2_3, firstPortKey1_2_4, firstPortKey1_2_5, firstPortKey1_2_6, firstPortKey1_2_7, True.intro⟩
#print axioms firstPortKeys1Part2

private theorem firstPortValue1_3_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry47.2) && (sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry50.2)) && ((sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry48.2) && (sparseRow (firstLookupBlock firstBlockCache 1) firstBEntry51.2))) = true := by decide +kernel

theorem firstPortValue1_3_0 : firstRowOk ((1,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry47 firstPortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue1_3_0_batch).1).1))
#print axioms firstPortValue1_3_0

theorem firstPortKey1_3_0 : decide (((1,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey1_3_0

theorem firstPortValue1_3_1 : firstRowOk ((1,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry50 firstPortBLookup50 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue1_3_0_batch).1).2))
#print axioms firstPortValue1_3_1

theorem firstPortKey1_3_1 : decide (((1,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey1_3_1

theorem firstPortValue1_3_2 : firstRowOk ((1,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry48 firstPortBLookup48 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue1_3_0_batch).2).1))
#print axioms firstPortValue1_3_2

theorem firstPortKey1_3_2 : decide (((1,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey1_3_2

theorem firstPortValue1_3_3 : firstRowOk ((1,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 1 firstBEntry51 firstPortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue1_3_0_batch).2).2))
#print axioms firstPortValue1_3_3

theorem firstPortKey1_3_3 : decide (((1,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem51)
#print axioms firstPortKey1_3_3

theorem firstPortValues1Part3 : firstR1Part3.all firstRowOk = true := by
  simp only [firstR1Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue1_3_0, firstPortValue1_3_1, firstPortValue1_3_2, firstPortValue1_3_3]
#print axioms firstPortValues1Part3

theorem firstPortKeys1Part3 : firstR1Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR1Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey1_3_0, firstPortKey1_3_1, firstPortKey1_3_2, firstPortKey1_3_3, True.intro⟩
#print axioms firstPortKeys1Part3

theorem firstPortValues1 : firstR1.all firstRowOk = true := by
  simp only [firstR1, List.all_append, Bool.true_and, firstPortValues1Part0, firstPortValues1Part1, firstPortValues1Part2, firstPortValues1Part3]
#print axioms firstPortValues1

theorem firstPortKeys1 : firstR1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR1, List.all_append, Bool.true_and, firstPortKeys1Part0, firstPortKeys1Part1, firstPortKeys1Part2, firstPortKeys1Part3]
#print axioms firstPortKeys1

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue2_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 2) firstBEntry0.2) && (sparseRow (firstLookupBlock firstBlockCache 2) firstBEntry1.2)) && ((sparseRow (firstLookupBlock firstBlockCache 2) firstBEntry2.2) && (sparseRow (firstLookupBlock firstBlockCache 2) firstBEntry3.2))) && (((sparseRow (firstLookupBlock firstBlockCache 2) firstBEntry8.2) && (sparseRow (firstLookupBlock firstBlockCache 2) firstBEntry9.2)) && ((sparseRow (firstLookupBlock firstBlockCache 2) firstBEntry24.2) && (sparseRow (firstLookupBlock firstBlockCache 2) firstBEntry25.2)))) = true := by decide +kernel

theorem firstPortValue2_0_0 : firstRowOk ((2,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 2 firstBEntry0 firstPortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue2_0_0_batch).1).1).1))
#print axioms firstPortValue2_0_0

theorem firstPortKey2_0_0 : decide (((2,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey2_0_0

theorem firstPortValue2_0_1 : firstRowOk ((2,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 2 firstBEntry1 firstPortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue2_0_0_batch).1).1).2))
#print axioms firstPortValue2_0_1

theorem firstPortKey2_0_1 : decide (((2,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey2_0_1

theorem firstPortValue2_0_2 : firstRowOk ((2,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 2 firstBEntry2 firstPortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue2_0_0_batch).1).2).1))
#print axioms firstPortValue2_0_2

theorem firstPortKey2_0_2 : decide (((2,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem2)
#print axioms firstPortKey2_0_2

theorem firstPortValue2_0_3 : firstRowOk ((2,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 2 firstBEntry3 firstPortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue2_0_0_batch).1).2).2))
#print axioms firstPortValue2_0_3

theorem firstPortKey2_0_3 : decide (((2,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem3)
#print axioms firstPortKey2_0_3

theorem firstPortValue2_0_4 : firstRowOk ((2,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 2 firstBEntry8 firstPortBLookup8 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue2_0_0_batch).2).1).1))
#print axioms firstPortValue2_0_4

theorem firstPortKey2_0_4 : decide (((2,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem8)
#print axioms firstPortKey2_0_4

theorem firstPortValue2_0_5 : firstRowOk ((2,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 2 firstBEntry9 firstPortBLookup9 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue2_0_0_batch).2).1).2))
#print axioms firstPortValue2_0_5

theorem firstPortKey2_0_5 : decide (((2,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem9)
#print axioms firstPortKey2_0_5

theorem firstPortValue2_0_6 : firstRowOk ((2,⟨1,0,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 2 firstBEntry24 firstPortBLookup24 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue2_0_0_batch).2).2).1))
#print axioms firstPortValue2_0_6

theorem firstPortKey2_0_6 : decide (((2,⟨1,0,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem24)
#print axioms firstPortKey2_0_6

theorem firstPortValue2_0_7 : firstRowOk ((2,⟨1,0,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 2 firstBEntry25 firstPortBLookup25 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue2_0_0_batch).2).2).2))
#print axioms firstPortValue2_0_7

theorem firstPortKey2_0_7 : decide (((2,⟨1,0,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem25)
#print axioms firstPortKey2_0_7

theorem firstPortValues2Part0 : firstR2Part0.all firstRowOk = true := by
  simp only [firstR2Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue2_0_0, firstPortValue2_0_1, firstPortValue2_0_2, firstPortValue2_0_3, firstPortValue2_0_4, firstPortValue2_0_5, firstPortValue2_0_6, firstPortValue2_0_7]
#print axioms firstPortValues2Part0

theorem firstPortKeys2Part0 : firstR2Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR2Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey2_0_0, firstPortKey2_0_1, firstPortKey2_0_2, firstPortKey2_0_3, firstPortKey2_0_4, firstPortKey2_0_5, firstPortKey2_0_6, firstPortKey2_0_7, True.intro⟩
#print axioms firstPortKeys2Part0

private theorem firstPortValue2_1_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 2) firstBEntry44.2) && (sparseRow (firstLookupBlock firstBlockCache 2) firstBEntry45.2)) && ((sparseRow (firstLookupBlock firstBlockCache 2) firstBEntry46.2) && (sparseRow (firstLookupBlock firstBlockCache 2) firstBEntry49.2))) && (((sparseRow (firstLookupBlock firstBlockCache 2) firstBEntry52.2) && (sparseRow (firstLookupBlock firstBlockCache 2) firstBEntry47.2)) && ((sparseRow (firstLookupBlock firstBlockCache 2) firstBEntry50.2) && (sparseRow (firstLookupBlock firstBlockCache 2) firstBEntry53.2)))) = true := by decide +kernel

theorem firstPortValue2_1_0 : firstRowOk ((2,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 2 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue2_1_0_batch).1).1).1))
#print axioms firstPortValue2_1_0

theorem firstPortKey2_1_0 : decide (((2,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey2_1_0

theorem firstPortValue2_1_1 : firstRowOk ((2,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 2 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue2_1_0_batch).1).1).2))
#print axioms firstPortValue2_1_1

theorem firstPortKey2_1_1 : decide (((2,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey2_1_1

theorem firstPortValue2_1_2 : firstRowOk ((2,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 2 firstBEntry46 firstPortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue2_1_0_batch).1).2).1))
#print axioms firstPortValue2_1_2

theorem firstPortKey2_1_2 : decide (((2,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey2_1_2

theorem firstPortValue2_1_3 : firstRowOk ((2,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 2 firstBEntry49 firstPortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue2_1_0_batch).1).2).2))
#print axioms firstPortValue2_1_3

theorem firstPortKey2_1_3 : decide (((2,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey2_1_3

theorem firstPortValue2_1_4 : firstRowOk ((2,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 2 firstBEntry52 firstPortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue2_1_0_batch).2).1).1))
#print axioms firstPortValue2_1_4

theorem firstPortKey2_1_4 : decide (((2,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey2_1_4

theorem firstPortValue2_1_5 : firstRowOk ((2,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 2 firstBEntry47 firstPortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue2_1_0_batch).2).1).2))
#print axioms firstPortValue2_1_5

theorem firstPortKey2_1_5 : decide (((2,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey2_1_5

theorem firstPortValue2_1_6 : firstRowOk ((2,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 2 firstBEntry50 firstPortBLookup50 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue2_1_0_batch).2).2).1))
#print axioms firstPortValue2_1_6

theorem firstPortKey2_1_6 : decide (((2,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey2_1_6

theorem firstPortValue2_1_7 : firstRowOk ((2,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 2 firstBEntry53 firstPortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue2_1_0_batch).2).2).2))
#print axioms firstPortValue2_1_7

theorem firstPortKey2_1_7 : decide (((2,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey2_1_7

theorem firstPortValues2Part1 : firstR2Part1.all firstRowOk = true := by
  simp only [firstR2Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue2_1_0, firstPortValue2_1_1, firstPortValue2_1_2, firstPortValue2_1_3, firstPortValue2_1_4, firstPortValue2_1_5, firstPortValue2_1_6, firstPortValue2_1_7]
#print axioms firstPortValues2Part1

theorem firstPortKeys2Part1 : firstR2Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR2Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey2_1_0, firstPortKey2_1_1, firstPortKey2_1_2, firstPortKey2_1_3, firstPortKey2_1_4, firstPortKey2_1_5, firstPortKey2_1_6, firstPortKey2_1_7, True.intro⟩
#print axioms firstPortKeys2Part1

private theorem firstPortValue2_2_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 2) firstBEntry54.2) && ((sparseRow (firstLookupBlock firstBlockCache 2) firstBEntry48.2) && (sparseRow (firstLookupBlock firstBlockCache 2) firstBEntry51.2))) && ((sparseRow (firstLookupBlock firstBlockCache 2) firstBEntry55.2) && ((sparseRow (firstLookupBlock firstBlockCache 2) firstBEntry56.2) && (sparseRow (firstLookupBlock firstBlockCache 2) firstBEntry57.2)))) = true := by decide +kernel

theorem firstPortValue2_2_0 : firstRowOk ((2,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 2 firstBEntry54 firstPortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue2_2_0_batch).1).1))
#print axioms firstPortValue2_2_0

theorem firstPortKey2_2_0 : decide (((2,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey2_2_0

theorem firstPortValue2_2_1 : firstRowOk ((2,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 2 firstBEntry48 firstPortBLookup48 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue2_2_0_batch).1).2).1))
#print axioms firstPortValue2_2_1

theorem firstPortKey2_2_1 : decide (((2,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey2_2_1

theorem firstPortValue2_2_2 : firstRowOk ((2,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 2 firstBEntry51 firstPortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue2_2_0_batch).1).2).2))
#print axioms firstPortValue2_2_2

theorem firstPortKey2_2_2 : decide (((2,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem51)
#print axioms firstPortKey2_2_2

theorem firstPortValue2_2_3 : firstRowOk ((2,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 2 firstBEntry55 firstPortBLookup55 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue2_2_0_batch).2).1))
#print axioms firstPortValue2_2_3

theorem firstPortKey2_2_3 : decide (((2,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem55)
#print axioms firstPortKey2_2_3

theorem firstPortValue2_2_4 : firstRowOk ((2,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 2 firstBEntry56 firstPortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue2_2_0_batch).2).2).1))
#print axioms firstPortValue2_2_4

theorem firstPortKey2_2_4 : decide (((2,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem56)
#print axioms firstPortKey2_2_4

theorem firstPortValue2_2_5 : firstRowOk ((2,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 2 firstBEntry57 firstPortBLookup57 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue2_2_0_batch).2).2).2))
#print axioms firstPortValue2_2_5

theorem firstPortKey2_2_5 : decide (((2,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem57)
#print axioms firstPortKey2_2_5

theorem firstPortValues2Part2 : firstR2Part2.all firstRowOk = true := by
  simp only [firstR2Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue2_2_0, firstPortValue2_2_1, firstPortValue2_2_2, firstPortValue2_2_3, firstPortValue2_2_4, firstPortValue2_2_5]
#print axioms firstPortValues2Part2

theorem firstPortKeys2Part2 : firstR2Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR2Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey2_2_0, firstPortKey2_2_1, firstPortKey2_2_2, firstPortKey2_2_3, firstPortKey2_2_4, firstPortKey2_2_5, True.intro⟩
#print axioms firstPortKeys2Part2

theorem firstPortValues2 : firstR2.all firstRowOk = true := by
  simp only [firstR2, List.all_append, Bool.true_and, firstPortValues2Part0, firstPortValues2Part1, firstPortValues2Part2]
#print axioms firstPortValues2

theorem firstPortKeys2 : firstR2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR2, List.all_append, Bool.true_and, firstPortKeys2Part0, firstPortKeys2Part1, firstPortKeys2Part2]
#print axioms firstPortKeys2

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue3_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 3) firstBEntry0.2) && (sparseRow (firstLookupBlock firstBlockCache 3) firstBEntry1.2)) && ((sparseRow (firstLookupBlock firstBlockCache 3) firstBEntry44.2) && (sparseRow (firstLookupBlock firstBlockCache 3) firstBEntry45.2))) && (((sparseRow (firstLookupBlock firstBlockCache 3) firstBEntry46.2) && (sparseRow (firstLookupBlock firstBlockCache 3) firstBEntry49.2)) && ((sparseRow (firstLookupBlock firstBlockCache 3) firstBEntry52.2) && (sparseRow (firstLookupBlock firstBlockCache 3) firstBEntry58.2)))) = true := by decide +kernel

theorem firstPortValue3_0_0 : firstRowOk ((3,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 3 firstBEntry0 firstPortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue3_0_0_batch).1).1).1))
#print axioms firstPortValue3_0_0

theorem firstPortKey3_0_0 : decide (((3,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey3_0_0

theorem firstPortValue3_0_1 : firstRowOk ((3,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 3 firstBEntry1 firstPortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue3_0_0_batch).1).1).2))
#print axioms firstPortValue3_0_1

theorem firstPortKey3_0_1 : decide (((3,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey3_0_1

theorem firstPortValue3_0_2 : firstRowOk ((3,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 3 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue3_0_0_batch).1).2).1))
#print axioms firstPortValue3_0_2

theorem firstPortKey3_0_2 : decide (((3,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey3_0_2

theorem firstPortValue3_0_3 : firstRowOk ((3,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 3 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue3_0_0_batch).1).2).2))
#print axioms firstPortValue3_0_3

theorem firstPortKey3_0_3 : decide (((3,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey3_0_3

theorem firstPortValue3_0_4 : firstRowOk ((3,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 3 firstBEntry46 firstPortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue3_0_0_batch).2).1).1))
#print axioms firstPortValue3_0_4

theorem firstPortKey3_0_4 : decide (((3,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey3_0_4

theorem firstPortValue3_0_5 : firstRowOk ((3,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 3 firstBEntry49 firstPortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue3_0_0_batch).2).1).2))
#print axioms firstPortValue3_0_5

theorem firstPortKey3_0_5 : decide (((3,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey3_0_5

theorem firstPortValue3_0_6 : firstRowOk ((3,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 3 firstBEntry52 firstPortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue3_0_0_batch).2).2).1))
#print axioms firstPortValue3_0_6

theorem firstPortKey3_0_6 : decide (((3,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey3_0_6

theorem firstPortValue3_0_7 : firstRowOk ((3,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 3 firstBEntry58 firstPortBLookup58 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue3_0_0_batch).2).2).2))
#print axioms firstPortValue3_0_7

theorem firstPortKey3_0_7 : decide (((3,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem58)
#print axioms firstPortKey3_0_7

theorem firstPortValues3Part0 : firstR3Part0.all firstRowOk = true := by
  simp only [firstR3Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue3_0_0, firstPortValue3_0_1, firstPortValue3_0_2, firstPortValue3_0_3, firstPortValue3_0_4, firstPortValue3_0_5, firstPortValue3_0_6, firstPortValue3_0_7]
#print axioms firstPortValues3Part0

theorem firstPortKeys3Part0 : firstR3Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR3Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey3_0_0, firstPortKey3_0_1, firstPortKey3_0_2, firstPortKey3_0_3, firstPortKey3_0_4, firstPortKey3_0_5, firstPortKey3_0_6, firstPortKey3_0_7, True.intro⟩
#print axioms firstPortKeys3Part0

private theorem firstPortValue3_1_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 3) firstBEntry47.2) && (sparseRow (firstLookupBlock firstBlockCache 3) firstBEntry50.2)) && ((sparseRow (firstLookupBlock firstBlockCache 3) firstBEntry53.2) && (sparseRow (firstLookupBlock firstBlockCache 3) firstBEntry59.2))) && (((sparseRow (firstLookupBlock firstBlockCache 3) firstBEntry54.2) && (sparseRow (firstLookupBlock firstBlockCache 3) firstBEntry60.2)) && ((sparseRow (firstLookupBlock firstBlockCache 3) firstBEntry48.2) && (sparseRow (firstLookupBlock firstBlockCache 3) firstBEntry51.2)))) = true := by decide +kernel

theorem firstPortValue3_1_0 : firstRowOk ((3,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 3 firstBEntry47 firstPortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue3_1_0_batch).1).1).1))
#print axioms firstPortValue3_1_0

theorem firstPortKey3_1_0 : decide (((3,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey3_1_0

theorem firstPortValue3_1_1 : firstRowOk ((3,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 3 firstBEntry50 firstPortBLookup50 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue3_1_0_batch).1).1).2))
#print axioms firstPortValue3_1_1

theorem firstPortKey3_1_1 : decide (((3,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey3_1_1

theorem firstPortValue3_1_2 : firstRowOk ((3,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 3 firstBEntry53 firstPortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue3_1_0_batch).1).2).1))
#print axioms firstPortValue3_1_2

theorem firstPortKey3_1_2 : decide (((3,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey3_1_2

theorem firstPortValue3_1_3 : firstRowOk ((3,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 3 firstBEntry59 firstPortBLookup59 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue3_1_0_batch).1).2).2))
#print axioms firstPortValue3_1_3

theorem firstPortKey3_1_3 : decide (((3,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem59)
#print axioms firstPortKey3_1_3

theorem firstPortValue3_1_4 : firstRowOk ((3,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 3 firstBEntry54 firstPortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue3_1_0_batch).2).1).1))
#print axioms firstPortValue3_1_4

theorem firstPortKey3_1_4 : decide (((3,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey3_1_4

theorem firstPortValue3_1_5 : firstRowOk ((3,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 3 firstBEntry60 firstPortBLookup60 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue3_1_0_batch).2).1).2))
#print axioms firstPortValue3_1_5

theorem firstPortKey3_1_5 : decide (((3,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem60)
#print axioms firstPortKey3_1_5

theorem firstPortValue3_1_6 : firstRowOk ((3,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 3 firstBEntry48 firstPortBLookup48 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue3_1_0_batch).2).2).1))
#print axioms firstPortValue3_1_6

theorem firstPortKey3_1_6 : decide (((3,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey3_1_6

theorem firstPortValue3_1_7 : firstRowOk ((3,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 3 firstBEntry51 firstPortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue3_1_0_batch).2).2).2))
#print axioms firstPortValue3_1_7

theorem firstPortKey3_1_7 : decide (((3,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem51)
#print axioms firstPortKey3_1_7

theorem firstPortValues3Part1 : firstR3Part1.all firstRowOk = true := by
  simp only [firstR3Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue3_1_0, firstPortValue3_1_1, firstPortValue3_1_2, firstPortValue3_1_3, firstPortValue3_1_4, firstPortValue3_1_5, firstPortValue3_1_6, firstPortValue3_1_7]
#print axioms firstPortValues3Part1

theorem firstPortKeys3Part1 : firstR3Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR3Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey3_1_0, firstPortKey3_1_1, firstPortKey3_1_2, firstPortKey3_1_3, firstPortKey3_1_4, firstPortKey3_1_5, firstPortKey3_1_6, firstPortKey3_1_7, True.intro⟩
#print axioms firstPortKeys3Part1

private theorem firstPortValue3_2_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 3) firstBEntry55.2) && ((sparseRow (firstLookupBlock firstBlockCache 3) firstBEntry61.2) && (sparseRow (firstLookupBlock firstBlockCache 3) firstBEntry56.2))) && ((sparseRow (firstLookupBlock firstBlockCache 3) firstBEntry62.2) && ((sparseRow (firstLookupBlock firstBlockCache 3) firstBEntry57.2) && (sparseRow (firstLookupBlock firstBlockCache 3) firstBEntry63.2)))) = true := by decide +kernel

theorem firstPortValue3_2_0 : firstRowOk ((3,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 3 firstBEntry55 firstPortBLookup55 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue3_2_0_batch).1).1))
#print axioms firstPortValue3_2_0

theorem firstPortKey3_2_0 : decide (((3,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem55)
#print axioms firstPortKey3_2_0

theorem firstPortValue3_2_1 : firstRowOk ((3,⟨1,1,2,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 3 firstBEntry61 firstPortBLookup61 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue3_2_0_batch).1).2).1))
#print axioms firstPortValue3_2_1

theorem firstPortKey3_2_1 : decide (((3,⟨1,1,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem61)
#print axioms firstPortKey3_2_1

theorem firstPortValue3_2_2 : firstRowOk ((3,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 3 firstBEntry56 firstPortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue3_2_0_batch).1).2).2))
#print axioms firstPortValue3_2_2

theorem firstPortKey3_2_2 : decide (((3,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem56)
#print axioms firstPortKey3_2_2

theorem firstPortValue3_2_3 : firstRowOk ((3,⟨1,1,2,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 3 firstBEntry62 firstPortBLookup62 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue3_2_0_batch).2).1))
#print axioms firstPortValue3_2_3

theorem firstPortKey3_2_3 : decide (((3,⟨1,1,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem62)
#print axioms firstPortKey3_2_3

theorem firstPortValue3_2_4 : firstRowOk ((3,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 3 firstBEntry57 firstPortBLookup57 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue3_2_0_batch).2).2).1))
#print axioms firstPortValue3_2_4

theorem firstPortKey3_2_4 : decide (((3,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem57)
#print axioms firstPortKey3_2_4

theorem firstPortValue3_2_5 : firstRowOk ((3,⟨1,1,3,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 3 firstBEntry63 firstPortBLookup63 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue3_2_0_batch).2).2).2))
#print axioms firstPortValue3_2_5

theorem firstPortKey3_2_5 : decide (((3,⟨1,1,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem63)
#print axioms firstPortKey3_2_5

theorem firstPortValues3Part2 : firstR3Part2.all firstRowOk = true := by
  simp only [firstR3Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue3_2_0, firstPortValue3_2_1, firstPortValue3_2_2, firstPortValue3_2_3, firstPortValue3_2_4, firstPortValue3_2_5]
#print axioms firstPortValues3Part2

theorem firstPortKeys3Part2 : firstR3Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR3Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey3_2_0, firstPortKey3_2_1, firstPortKey3_2_2, firstPortKey3_2_3, firstPortKey3_2_4, firstPortKey3_2_5, True.intro⟩
#print axioms firstPortKeys3Part2

theorem firstPortValues3 : firstR3.all firstRowOk = true := by
  simp only [firstR3, List.all_append, Bool.true_and, firstPortValues3Part0, firstPortValues3Part1, firstPortValues3Part2]
#print axioms firstPortValues3

theorem firstPortKeys3 : firstR3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR3, List.all_append, Bool.true_and, firstPortKeys3Part0, firstPortKeys3Part1, firstPortKeys3Part2]
#print axioms firstPortKeys3

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue4_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry44.2) && (sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry45.2)) && ((sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry46.2) && (sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry49.2))) && (((sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry52.2) && (sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry58.2)) && ((sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry64.2) && (sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry47.2)))) = true := by decide +kernel

theorem firstPortValue4_0_0 : firstRowOk ((4,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_0_0_batch).1).1).1))
#print axioms firstPortValue4_0_0

theorem firstPortKey4_0_0 : decide (((4,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey4_0_0

theorem firstPortValue4_0_1 : firstRowOk ((4,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_0_0_batch).1).1).2))
#print axioms firstPortValue4_0_1

theorem firstPortKey4_0_1 : decide (((4,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey4_0_1

theorem firstPortValue4_0_2 : firstRowOk ((4,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry46 firstPortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_0_0_batch).1).2).1))
#print axioms firstPortValue4_0_2

theorem firstPortKey4_0_2 : decide (((4,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey4_0_2

theorem firstPortValue4_0_3 : firstRowOk ((4,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry49 firstPortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_0_0_batch).1).2).2))
#print axioms firstPortValue4_0_3

theorem firstPortKey4_0_3 : decide (((4,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey4_0_3

theorem firstPortValue4_0_4 : firstRowOk ((4,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry52 firstPortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_0_0_batch).2).1).1))
#print axioms firstPortValue4_0_4

theorem firstPortKey4_0_4 : decide (((4,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey4_0_4

theorem firstPortValue4_0_5 : firstRowOk ((4,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry58 firstPortBLookup58 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_0_0_batch).2).1).2))
#print axioms firstPortValue4_0_5

theorem firstPortKey4_0_5 : decide (((4,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem58)
#print axioms firstPortKey4_0_5

theorem firstPortValue4_0_6 : firstRowOk ((4,⟨1,1,1,1,6,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry64 firstPortBLookup64 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_0_0_batch).2).2).1))
#print axioms firstPortValue4_0_6

theorem firstPortKey4_0_6 : decide (((4,⟨1,1,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem64)
#print axioms firstPortKey4_0_6

theorem firstPortValue4_0_7 : firstRowOk ((4,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry47 firstPortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_0_0_batch).2).2).2))
#print axioms firstPortValue4_0_7

theorem firstPortKey4_0_7 : decide (((4,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey4_0_7

theorem firstPortValues4Part0 : firstR4Part0.all firstRowOk = true := by
  simp only [firstR4Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue4_0_0, firstPortValue4_0_1, firstPortValue4_0_2, firstPortValue4_0_3, firstPortValue4_0_4, firstPortValue4_0_5, firstPortValue4_0_6, firstPortValue4_0_7]
#print axioms firstPortValues4Part0

theorem firstPortKeys4Part0 : firstR4Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR4Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey4_0_0, firstPortKey4_0_1, firstPortKey4_0_2, firstPortKey4_0_3, firstPortKey4_0_4, firstPortKey4_0_5, firstPortKey4_0_6, firstPortKey4_0_7, True.intro⟩
#print axioms firstPortKeys4Part0

private theorem firstPortValue4_1_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry50.2) && (sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry53.2)) && ((sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry59.2) && (sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry65.2))) && (((sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry54.2) && (sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry60.2)) && ((sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry66.2) && (sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry67.2)))) = true := by decide +kernel

theorem firstPortValue4_1_0 : firstRowOk ((4,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry50 firstPortBLookup50 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_1_0_batch).1).1).1))
#print axioms firstPortValue4_1_0

theorem firstPortKey4_1_0 : decide (((4,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey4_1_0

theorem firstPortValue4_1_1 : firstRowOk ((4,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry53 firstPortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_1_0_batch).1).1).2))
#print axioms firstPortValue4_1_1

theorem firstPortKey4_1_1 : decide (((4,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey4_1_1

theorem firstPortValue4_1_2 : firstRowOk ((4,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry59 firstPortBLookup59 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_1_0_batch).1).2).1))
#print axioms firstPortValue4_1_2

theorem firstPortKey4_1_2 : decide (((4,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem59)
#print axioms firstPortKey4_1_2

theorem firstPortValue4_1_3 : firstRowOk ((4,⟨1,1,1,1,4,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry65 firstPortBLookup65 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_1_0_batch).1).2).2))
#print axioms firstPortValue4_1_3

theorem firstPortKey4_1_3 : decide (((4,⟨1,1,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem65)
#print axioms firstPortKey4_1_3

theorem firstPortValue4_1_4 : firstRowOk ((4,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry54 firstPortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_1_0_batch).2).1).1))
#print axioms firstPortValue4_1_4

theorem firstPortKey4_1_4 : decide (((4,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey4_1_4

theorem firstPortValue4_1_5 : firstRowOk ((4,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry60 firstPortBLookup60 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_1_0_batch).2).1).2))
#print axioms firstPortValue4_1_5

theorem firstPortKey4_1_5 : decide (((4,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem60)
#print axioms firstPortKey4_1_5

theorem firstPortValue4_1_6 : firstRowOk ((4,⟨1,1,1,1,2,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry66 firstPortBLookup66 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_1_0_batch).2).2).1))
#print axioms firstPortValue4_1_6

theorem firstPortKey4_1_6 : decide (((4,⟨1,1,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem66)
#print axioms firstPortKey4_1_6

theorem firstPortValue4_1_7 : firstRowOk ((4,⟨1,1,1,1,0,3⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry67 firstPortBLookup67 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_1_0_batch).2).2).2))
#print axioms firstPortValue4_1_7

theorem firstPortKey4_1_7 : decide (((4,⟨1,1,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem67)
#print axioms firstPortKey4_1_7

theorem firstPortValues4Part1 : firstR4Part1.all firstRowOk = true := by
  simp only [firstR4Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue4_1_0, firstPortValue4_1_1, firstPortValue4_1_2, firstPortValue4_1_3, firstPortValue4_1_4, firstPortValue4_1_5, firstPortValue4_1_6, firstPortValue4_1_7]
#print axioms firstPortValues4Part1

theorem firstPortKeys4Part1 : firstR4Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR4Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey4_1_0, firstPortKey4_1_1, firstPortKey4_1_2, firstPortKey4_1_3, firstPortKey4_1_4, firstPortKey4_1_5, firstPortKey4_1_6, firstPortKey4_1_7, True.intro⟩
#print axioms firstPortKeys4Part1

private theorem firstPortValue4_2_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry68.2) && (sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry48.2)) && ((sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry51.2) && (sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry55.2))) && (((sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry61.2) && (sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry69.2)) && ((sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry56.2) && (sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry62.2)))) = true := by decide +kernel

theorem firstPortValue4_2_0 : firstRowOk ((4,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry68 firstPortBLookup68 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_2_0_batch).1).1).1))
#print axioms firstPortValue4_2_0

theorem firstPortKey4_2_0 : decide (((4,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem68)
#print axioms firstPortKey4_2_0

theorem firstPortValue4_2_1 : firstRowOk ((4,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry48 firstPortBLookup48 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_2_0_batch).1).1).2))
#print axioms firstPortValue4_2_1

theorem firstPortKey4_2_1 : decide (((4,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey4_2_1

theorem firstPortValue4_2_2 : firstRowOk ((4,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry51 firstPortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_2_0_batch).1).2).1))
#print axioms firstPortValue4_2_2

theorem firstPortKey4_2_2 : decide (((4,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem51)
#print axioms firstPortKey4_2_2

theorem firstPortValue4_2_3 : firstRowOk ((4,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry55 firstPortBLookup55 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_2_0_batch).1).2).2))
#print axioms firstPortValue4_2_3

theorem firstPortKey4_2_3 : decide (((4,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem55)
#print axioms firstPortKey4_2_3

theorem firstPortValue4_2_4 : firstRowOk ((4,⟨1,1,2,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry61 firstPortBLookup61 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_2_0_batch).2).1).1))
#print axioms firstPortValue4_2_4

theorem firstPortKey4_2_4 : decide (((4,⟨1,1,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem61)
#print axioms firstPortKey4_2_4

theorem firstPortValue4_2_5 : firstRowOk ((4,⟨1,1,2,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry69 firstPortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_2_0_batch).2).1).2))
#print axioms firstPortValue4_2_5

theorem firstPortKey4_2_5 : decide (((4,⟨1,1,2,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem69)
#print axioms firstPortKey4_2_5

theorem firstPortValue4_2_6 : firstRowOk ((4,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry56 firstPortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_2_0_batch).2).2).1))
#print axioms firstPortValue4_2_6

theorem firstPortKey4_2_6 : decide (((4,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem56)
#print axioms firstPortKey4_2_6

theorem firstPortValue4_2_7 : firstRowOk ((4,⟨1,1,2,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry62 firstPortBLookup62 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_2_0_batch).2).2).2))
#print axioms firstPortValue4_2_7

theorem firstPortKey4_2_7 : decide (((4,⟨1,1,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem62)
#print axioms firstPortKey4_2_7

theorem firstPortValues4Part2 : firstR4Part2.all firstRowOk = true := by
  simp only [firstR4Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue4_2_0, firstPortValue4_2_1, firstPortValue4_2_2, firstPortValue4_2_3, firstPortValue4_2_4, firstPortValue4_2_5, firstPortValue4_2_6, firstPortValue4_2_7]
#print axioms firstPortValues4Part2

theorem firstPortKeys4Part2 : firstR4Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR4Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey4_2_0, firstPortKey4_2_1, firstPortKey4_2_2, firstPortKey4_2_3, firstPortKey4_2_4, firstPortKey4_2_5, firstPortKey4_2_6, firstPortKey4_2_7, True.intro⟩
#print axioms firstPortKeys4Part2

private theorem firstPortValue4_3_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry70.2) && ((sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry71.2) && (sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry57.2))) && (((sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry63.2) && (sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry72.2)) && ((sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry73.2) && (sparseRow (firstLookupBlock firstBlockCache 4) firstBEntry74.2)))) = true := by decide +kernel

theorem firstPortValue4_3_0 : firstRowOk ((4,⟨1,1,2,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry70 firstPortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue4_3_0_batch).1).1))
#print axioms firstPortValue4_3_0

theorem firstPortKey4_3_0 : decide (((4,⟨1,1,2,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem70)
#print axioms firstPortKey4_3_0

theorem firstPortValue4_3_1 : firstRowOk ((4,⟨1,1,2,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry71 firstPortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_3_0_batch).1).2).1))
#print axioms firstPortValue4_3_1

theorem firstPortKey4_3_1 : decide (((4,⟨1,1,2,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem71)
#print axioms firstPortKey4_3_1

theorem firstPortValue4_3_2 : firstRowOk ((4,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry57 firstPortBLookup57 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_3_0_batch).1).2).2))
#print axioms firstPortValue4_3_2

theorem firstPortKey4_3_2 : decide (((4,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem57)
#print axioms firstPortKey4_3_2

theorem firstPortValue4_3_3 : firstRowOk ((4,⟨1,1,3,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry63 firstPortBLookup63 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_3_0_batch).2).1).1))
#print axioms firstPortValue4_3_3

theorem firstPortKey4_3_3 : decide (((4,⟨1,1,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem63)
#print axioms firstPortKey4_3_3

theorem firstPortValue4_3_4 : firstRowOk ((4,⟨1,1,3,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry72 firstPortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_3_0_batch).2).1).2))
#print axioms firstPortValue4_3_4

theorem firstPortKey4_3_4 : decide (((4,⟨1,1,3,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem72)
#print axioms firstPortKey4_3_4

theorem firstPortValue4_3_5 : firstRowOk ((4,⟨1,1,3,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry73 firstPortBLookup73 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_3_0_batch).2).2).1))
#print axioms firstPortValue4_3_5

theorem firstPortKey4_3_5 : decide (((4,⟨1,1,3,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem73)
#print axioms firstPortKey4_3_5

theorem firstPortValue4_3_6 : firstRowOk ((4,⟨1,1,4,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 4 firstBEntry74 firstPortBLookup74 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue4_3_0_batch).2).2).2))
#print axioms firstPortValue4_3_6

theorem firstPortKey4_3_6 : decide (((4,⟨1,1,4,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem74)
#print axioms firstPortKey4_3_6

theorem firstPortValues4Part3 : firstR4Part3.all firstRowOk = true := by
  simp only [firstR4Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue4_3_0, firstPortValue4_3_1, firstPortValue4_3_2, firstPortValue4_3_3, firstPortValue4_3_4, firstPortValue4_3_5, firstPortValue4_3_6]
#print axioms firstPortValues4Part3

theorem firstPortKeys4Part3 : firstR4Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR4Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey4_3_0, firstPortKey4_3_1, firstPortKey4_3_2, firstPortKey4_3_3, firstPortKey4_3_4, firstPortKey4_3_5, firstPortKey4_3_6, True.intro⟩
#print axioms firstPortKeys4Part3

theorem firstPortValues4 : firstR4.all firstRowOk = true := by
  simp only [firstR4, List.all_append, Bool.true_and, firstPortValues4Part0, firstPortValues4Part1, firstPortValues4Part2, firstPortValues4Part3]
#print axioms firstPortValues4

theorem firstPortKeys4 : firstR4.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR4, List.all_append, Bool.true_and, firstPortKeys4Part0, firstPortKeys4Part1, firstPortKeys4Part2, firstPortKeys4Part3]
#print axioms firstPortKeys4

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue5_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry44.2) && (sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry45.2)) && ((sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry46.2) && (sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry49.2))) && (((sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry52.2) && (sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry58.2)) && ((sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry64.2) && (sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry75.2)))) = true := by decide +kernel

theorem firstPortValue5_0_0 : firstRowOk ((5,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_0_0_batch).1).1).1))
#print axioms firstPortValue5_0_0

theorem firstPortKey5_0_0 : decide (((5,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey5_0_0

theorem firstPortValue5_0_1 : firstRowOk ((5,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_0_0_batch).1).1).2))
#print axioms firstPortValue5_0_1

theorem firstPortKey5_0_1 : decide (((5,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey5_0_1

theorem firstPortValue5_0_2 : firstRowOk ((5,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry46 firstPortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_0_0_batch).1).2).1))
#print axioms firstPortValue5_0_2

theorem firstPortKey5_0_2 : decide (((5,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey5_0_2

theorem firstPortValue5_0_3 : firstRowOk ((5,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry49 firstPortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_0_0_batch).1).2).2))
#print axioms firstPortValue5_0_3

theorem firstPortKey5_0_3 : decide (((5,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey5_0_3

theorem firstPortValue5_0_4 : firstRowOk ((5,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry52 firstPortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_0_0_batch).2).1).1))
#print axioms firstPortValue5_0_4

theorem firstPortKey5_0_4 : decide (((5,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey5_0_4

theorem firstPortValue5_0_5 : firstRowOk ((5,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry58 firstPortBLookup58 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_0_0_batch).2).1).2))
#print axioms firstPortValue5_0_5

theorem firstPortKey5_0_5 : decide (((5,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem58)
#print axioms firstPortKey5_0_5

theorem firstPortValue5_0_6 : firstRowOk ((5,⟨1,1,1,1,6,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry64 firstPortBLookup64 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_0_0_batch).2).2).1))
#print axioms firstPortValue5_0_6

theorem firstPortKey5_0_6 : decide (((5,⟨1,1,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem64)
#print axioms firstPortKey5_0_6

theorem firstPortValue5_0_7 : firstRowOk ((5,⟨1,1,1,1,7,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry75 firstPortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_0_0_batch).2).2).2))
#print axioms firstPortValue5_0_7

theorem firstPortKey5_0_7 : decide (((5,⟨1,1,1,1,7,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem75)
#print axioms firstPortKey5_0_7

theorem firstPortValues5Part0 : firstR5Part0.all firstRowOk = true := by
  simp only [firstR5Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue5_0_0, firstPortValue5_0_1, firstPortValue5_0_2, firstPortValue5_0_3, firstPortValue5_0_4, firstPortValue5_0_5, firstPortValue5_0_6, firstPortValue5_0_7]
#print axioms firstPortValues5Part0

theorem firstPortKeys5Part0 : firstR5Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR5Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey5_0_0, firstPortKey5_0_1, firstPortKey5_0_2, firstPortKey5_0_3, firstPortKey5_0_4, firstPortKey5_0_5, firstPortKey5_0_6, firstPortKey5_0_7, True.intro⟩
#print axioms firstPortKeys5Part0

private theorem firstPortValue5_1_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry47.2) && (sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry50.2)) && ((sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry53.2) && (sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry59.2))) && (((sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry65.2) && (sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry76.2)) && ((sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry54.2) && (sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry60.2)))) = true := by decide +kernel

theorem firstPortValue5_1_0 : firstRowOk ((5,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry47 firstPortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_1_0_batch).1).1).1))
#print axioms firstPortValue5_1_0

theorem firstPortKey5_1_0 : decide (((5,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey5_1_0

theorem firstPortValue5_1_1 : firstRowOk ((5,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry50 firstPortBLookup50 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_1_0_batch).1).1).2))
#print axioms firstPortValue5_1_1

theorem firstPortKey5_1_1 : decide (((5,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey5_1_1

theorem firstPortValue5_1_2 : firstRowOk ((5,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry53 firstPortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_1_0_batch).1).2).1))
#print axioms firstPortValue5_1_2

theorem firstPortKey5_1_2 : decide (((5,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey5_1_2

theorem firstPortValue5_1_3 : firstRowOk ((5,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry59 firstPortBLookup59 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_1_0_batch).1).2).2))
#print axioms firstPortValue5_1_3

theorem firstPortKey5_1_3 : decide (((5,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem59)
#print axioms firstPortKey5_1_3

theorem firstPortValue5_1_4 : firstRowOk ((5,⟨1,1,1,1,4,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry65 firstPortBLookup65 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_1_0_batch).2).1).1))
#print axioms firstPortValue5_1_4

theorem firstPortKey5_1_4 : decide (((5,⟨1,1,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem65)
#print axioms firstPortKey5_1_4

theorem firstPortValue5_1_5 : firstRowOk ((5,⟨1,1,1,1,5,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry76 firstPortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_1_0_batch).2).1).2))
#print axioms firstPortValue5_1_5

theorem firstPortKey5_1_5 : decide (((5,⟨1,1,1,1,5,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem76)
#print axioms firstPortKey5_1_5

theorem firstPortValue5_1_6 : firstRowOk ((5,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry54 firstPortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_1_0_batch).2).2).1))
#print axioms firstPortValue5_1_6

theorem firstPortKey5_1_6 : decide (((5,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey5_1_6

theorem firstPortValue5_1_7 : firstRowOk ((5,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry60 firstPortBLookup60 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_1_0_batch).2).2).2))
#print axioms firstPortValue5_1_7

theorem firstPortKey5_1_7 : decide (((5,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem60)
#print axioms firstPortKey5_1_7

theorem firstPortValues5Part1 : firstR5Part1.all firstRowOk = true := by
  simp only [firstR5Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue5_1_0, firstPortValue5_1_1, firstPortValue5_1_2, firstPortValue5_1_3, firstPortValue5_1_4, firstPortValue5_1_5, firstPortValue5_1_6, firstPortValue5_1_7]
#print axioms firstPortValues5Part1

theorem firstPortKeys5Part1 : firstR5Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR5Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey5_1_0, firstPortKey5_1_1, firstPortKey5_1_2, firstPortKey5_1_3, firstPortKey5_1_4, firstPortKey5_1_5, firstPortKey5_1_6, firstPortKey5_1_7, True.intro⟩
#print axioms firstPortKeys5Part1

private theorem firstPortValue5_2_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry66.2) && (sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry77.2)) && ((sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry67.2) && (sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry78.2))) && (((sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry68.2) && (sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry79.2)) && ((sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry80.2) && (sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry81.2)))) = true := by decide +kernel

theorem firstPortValue5_2_0 : firstRowOk ((5,⟨1,1,1,1,2,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry66 firstPortBLookup66 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_2_0_batch).1).1).1))
#print axioms firstPortValue5_2_0

theorem firstPortKey5_2_0 : decide (((5,⟨1,1,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem66)
#print axioms firstPortKey5_2_0

theorem firstPortValue5_2_1 : firstRowOk ((5,⟨1,1,1,1,3,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry77 firstPortBLookup77 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_2_0_batch).1).1).2))
#print axioms firstPortValue5_2_1

theorem firstPortKey5_2_1 : decide (((5,⟨1,1,1,1,3,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem77)
#print axioms firstPortKey5_2_1

theorem firstPortValue5_2_2 : firstRowOk ((5,⟨1,1,1,1,0,3⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry67 firstPortBLookup67 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_2_0_batch).1).2).1))
#print axioms firstPortValue5_2_2

theorem firstPortKey5_2_2 : decide (((5,⟨1,1,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem67)
#print axioms firstPortKey5_2_2

theorem firstPortValue5_2_3 : firstRowOk ((5,⟨1,1,1,1,1,3⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry78 firstPortBLookup78 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_2_0_batch).1).2).2))
#print axioms firstPortValue5_2_3

theorem firstPortKey5_2_3 : decide (((5,⟨1,1,1,1,1,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem78)
#print axioms firstPortKey5_2_3

theorem firstPortValue5_2_4 : firstRowOk ((5,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry68 firstPortBLookup68 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_2_0_batch).2).1).1))
#print axioms firstPortValue5_2_4

theorem firstPortKey5_2_4 : decide (((5,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem68)
#print axioms firstPortKey5_2_4

theorem firstPortValue5_2_5 : firstRowOk ((5,⟨1,1,1,2,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry79 firstPortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_2_0_batch).2).1).2))
#print axioms firstPortValue5_2_5

theorem firstPortKey5_2_5 : decide (((5,⟨1,1,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem79)
#print axioms firstPortKey5_2_5

theorem firstPortValue5_2_6 : firstRowOk ((5,⟨1,1,1,2,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry80 firstPortBLookup80 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_2_0_batch).2).2).1))
#print axioms firstPortValue5_2_6

theorem firstPortKey5_2_6 : decide (((5,⟨1,1,1,2,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem80)
#print axioms firstPortKey5_2_6

theorem firstPortValue5_2_7 : firstRowOk ((5,⟨1,1,1,2,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry81 firstPortBLookup81 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_2_0_batch).2).2).2))
#print axioms firstPortValue5_2_7

theorem firstPortKey5_2_7 : decide (((5,⟨1,1,1,2,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem81)
#print axioms firstPortKey5_2_7

theorem firstPortValues5Part2 : firstR5Part2.all firstRowOk = true := by
  simp only [firstR5Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue5_2_0, firstPortValue5_2_1, firstPortValue5_2_2, firstPortValue5_2_3, firstPortValue5_2_4, firstPortValue5_2_5, firstPortValue5_2_6, firstPortValue5_2_7]
#print axioms firstPortValues5Part2

theorem firstPortKeys5Part2 : firstR5Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR5Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey5_2_0, firstPortKey5_2_1, firstPortKey5_2_2, firstPortKey5_2_3, firstPortKey5_2_4, firstPortKey5_2_5, firstPortKey5_2_6, firstPortKey5_2_7, True.intro⟩
#print axioms firstPortKeys5Part2

private theorem firstPortValue5_3_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry48.2) && (sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry51.2)) && ((sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry55.2) && (sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry61.2))) && (((sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry69.2) && (sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry82.2)) && ((sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry56.2) && (sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry62.2)))) = true := by decide +kernel

theorem firstPortValue5_3_0 : firstRowOk ((5,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry48 firstPortBLookup48 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_3_0_batch).1).1).1))
#print axioms firstPortValue5_3_0

theorem firstPortKey5_3_0 : decide (((5,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey5_3_0

theorem firstPortValue5_3_1 : firstRowOk ((5,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry51 firstPortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_3_0_batch).1).1).2))
#print axioms firstPortValue5_3_1

theorem firstPortKey5_3_1 : decide (((5,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem51)
#print axioms firstPortKey5_3_1

theorem firstPortValue5_3_2 : firstRowOk ((5,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry55 firstPortBLookup55 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_3_0_batch).1).2).1))
#print axioms firstPortValue5_3_2

theorem firstPortKey5_3_2 : decide (((5,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem55)
#print axioms firstPortKey5_3_2

theorem firstPortValue5_3_3 : firstRowOk ((5,⟨1,1,2,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry61 firstPortBLookup61 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_3_0_batch).1).2).2))
#print axioms firstPortValue5_3_3

theorem firstPortKey5_3_3 : decide (((5,⟨1,1,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem61)
#print axioms firstPortKey5_3_3

theorem firstPortValue5_3_4 : firstRowOk ((5,⟨1,1,2,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry69 firstPortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_3_0_batch).2).1).1))
#print axioms firstPortValue5_3_4

theorem firstPortKey5_3_4 : decide (((5,⟨1,1,2,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem69)
#print axioms firstPortKey5_3_4

theorem firstPortValue5_3_5 : firstRowOk ((5,⟨1,1,2,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry82 firstPortBLookup82 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_3_0_batch).2).1).2))
#print axioms firstPortValue5_3_5

theorem firstPortKey5_3_5 : decide (((5,⟨1,1,2,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem82)
#print axioms firstPortKey5_3_5

theorem firstPortValue5_3_6 : firstRowOk ((5,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry56 firstPortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_3_0_batch).2).2).1))
#print axioms firstPortValue5_3_6

theorem firstPortKey5_3_6 : decide (((5,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem56)
#print axioms firstPortKey5_3_6

theorem firstPortValue5_3_7 : firstRowOk ((5,⟨1,1,2,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry62 firstPortBLookup62 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_3_0_batch).2).2).2))
#print axioms firstPortValue5_3_7

theorem firstPortKey5_3_7 : decide (((5,⟨1,1,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem62)
#print axioms firstPortKey5_3_7

theorem firstPortValues5Part3 : firstR5Part3.all firstRowOk = true := by
  simp only [firstR5Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue5_3_0, firstPortValue5_3_1, firstPortValue5_3_2, firstPortValue5_3_3, firstPortValue5_3_4, firstPortValue5_3_5, firstPortValue5_3_6, firstPortValue5_3_7]
#print axioms firstPortValues5Part3

theorem firstPortKeys5Part3 : firstR5Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR5Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey5_3_0, firstPortKey5_3_1, firstPortKey5_3_2, firstPortKey5_3_3, firstPortKey5_3_4, firstPortKey5_3_5, firstPortKey5_3_6, firstPortKey5_3_7, True.intro⟩
#print axioms firstPortKeys5Part3

private theorem firstPortValue5_4_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry70.2) && (sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry83.2)) && ((sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry71.2) && (sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry84.2))) && (((sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry57.2) && (sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry63.2)) && ((sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry72.2) && (sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry85.2)))) = true := by decide +kernel

theorem firstPortValue5_4_0 : firstRowOk ((5,⟨1,1,2,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry70 firstPortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_4_0_batch).1).1).1))
#print axioms firstPortValue5_4_0

theorem firstPortKey5_4_0 : decide (((5,⟨1,1,2,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem70)
#print axioms firstPortKey5_4_0

theorem firstPortValue5_4_1 : firstRowOk ((5,⟨1,1,2,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry83 firstPortBLookup83 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_4_0_batch).1).1).2))
#print axioms firstPortValue5_4_1

theorem firstPortKey5_4_1 : decide (((5,⟨1,1,2,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem83)
#print axioms firstPortKey5_4_1

theorem firstPortValue5_4_2 : firstRowOk ((5,⟨1,1,2,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry71 firstPortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_4_0_batch).1).2).1))
#print axioms firstPortValue5_4_2

theorem firstPortKey5_4_2 : decide (((5,⟨1,1,2,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem71)
#print axioms firstPortKey5_4_2

theorem firstPortValue5_4_3 : firstRowOk ((5,⟨1,1,2,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry84 firstPortBLookup84 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_4_0_batch).1).2).2))
#print axioms firstPortValue5_4_3

theorem firstPortKey5_4_3 : decide (((5,⟨1,1,2,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem84)
#print axioms firstPortKey5_4_3

theorem firstPortValue5_4_4 : firstRowOk ((5,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry57 firstPortBLookup57 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_4_0_batch).2).1).1))
#print axioms firstPortValue5_4_4

theorem firstPortKey5_4_4 : decide (((5,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem57)
#print axioms firstPortKey5_4_4

theorem firstPortValue5_4_5 : firstRowOk ((5,⟨1,1,3,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry63 firstPortBLookup63 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_4_0_batch).2).1).2))
#print axioms firstPortValue5_4_5

theorem firstPortKey5_4_5 : decide (((5,⟨1,1,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem63)
#print axioms firstPortKey5_4_5

theorem firstPortValue5_4_6 : firstRowOk ((5,⟨1,1,3,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry72 firstPortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_4_0_batch).2).2).1))
#print axioms firstPortValue5_4_6

theorem firstPortKey5_4_6 : decide (((5,⟨1,1,3,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem72)
#print axioms firstPortKey5_4_6

theorem firstPortValue5_4_7 : firstRowOk ((5,⟨1,1,3,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry85 firstPortBLookup85 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue5_4_0_batch).2).2).2))
#print axioms firstPortValue5_4_7

theorem firstPortKey5_4_7 : decide (((5,⟨1,1,3,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem85)
#print axioms firstPortKey5_4_7

theorem firstPortValues5Part4 : firstR5Part4.all firstRowOk = true := by
  simp only [firstR5Part4, List.all_cons, List.all_nil, Bool.true_and, firstPortValue5_4_0, firstPortValue5_4_1, firstPortValue5_4_2, firstPortValue5_4_3, firstPortValue5_4_4, firstPortValue5_4_5, firstPortValue5_4_6, firstPortValue5_4_7]
#print axioms firstPortValues5Part4

theorem firstPortKeys5Part4 : firstR5Part4.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR5Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey5_4_0, firstPortKey5_4_1, firstPortKey5_4_2, firstPortKey5_4_3, firstPortKey5_4_4, firstPortKey5_4_5, firstPortKey5_4_6, firstPortKey5_4_7, True.intro⟩
#print axioms firstPortKeys5Part4

private theorem firstPortValue5_5_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry73.2) && (sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry86.2)) && ((sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry74.2) && (sparseRow (firstLookupBlock firstBlockCache 5) firstBEntry87.2))) = true := by decide +kernel

theorem firstPortValue5_5_0 : firstRowOk ((5,⟨1,1,3,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry73 firstPortBLookup73 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue5_5_0_batch).1).1))
#print axioms firstPortValue5_5_0

theorem firstPortKey5_5_0 : decide (((5,⟨1,1,3,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem73)
#print axioms firstPortKey5_5_0

theorem firstPortValue5_5_1 : firstRowOk ((5,⟨1,1,3,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry86 firstPortBLookup86 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue5_5_0_batch).1).2))
#print axioms firstPortValue5_5_1

theorem firstPortKey5_5_1 : decide (((5,⟨1,1,3,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem86)
#print axioms firstPortKey5_5_1

theorem firstPortValue5_5_2 : firstRowOk ((5,⟨1,1,4,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry74 firstPortBLookup74 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue5_5_0_batch).2).1))
#print axioms firstPortValue5_5_2

theorem firstPortKey5_5_2 : decide (((5,⟨1,1,4,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem74)
#print axioms firstPortKey5_5_2

theorem firstPortValue5_5_3 : firstRowOk ((5,⟨1,1,4,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 5 firstBEntry87 firstPortBLookup87 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue5_5_0_batch).2).2))
#print axioms firstPortValue5_5_3

theorem firstPortKey5_5_3 : decide (((5,⟨1,1,4,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem87)
#print axioms firstPortKey5_5_3

theorem firstPortValues5Part5 : firstR5Part5.all firstRowOk = true := by
  simp only [firstR5Part5, List.all_cons, List.all_nil, Bool.true_and, firstPortValue5_5_0, firstPortValue5_5_1, firstPortValue5_5_2, firstPortValue5_5_3]
#print axioms firstPortValues5Part5

theorem firstPortKeys5Part5 : firstR5Part5.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR5Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey5_5_0, firstPortKey5_5_1, firstPortKey5_5_2, firstPortKey5_5_3, True.intro⟩
#print axioms firstPortKeys5Part5

theorem firstPortValues5 : firstR5.all firstRowOk = true := by
  simp only [firstR5, List.all_append, Bool.true_and, firstPortValues5Part0, firstPortValues5Part1, firstPortValues5Part2, firstPortValues5Part3, firstPortValues5Part4, firstPortValues5Part5]
#print axioms firstPortValues5

theorem firstPortKeys5 : firstR5.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR5, List.all_append, Bool.true_and, firstPortKeys5Part0, firstPortKeys5Part1, firstPortKeys5Part2, firstPortKeys5Part3, firstPortKeys5Part4, firstPortKeys5Part5]
#print axioms firstPortKeys5

end Conjectures.Erdos.P931.FourThree
