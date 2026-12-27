module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue0_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry0.2) && (sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry1.2)) && ((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry2.2) && (sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry3.2))) && (((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry4.2) && (sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry5.2)) && ((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry6.2) && (sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry7.2)))) = true := by decide +kernel

theorem case2PortValue0_0_0 : case2RowOk ((0,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry0 case2PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_0_0_batch).1).1).1))
#print axioms case2PortValue0_0_0

theorem case2PortKey0_0_0 : decide (((0,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey0_0_0

theorem case2PortValue0_0_1 : case2RowOk ((0,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry1 case2PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_0_0_batch).1).1).2))
#print axioms case2PortValue0_0_1

theorem case2PortKey0_0_1 : decide (((0,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey0_0_1

theorem case2PortValue0_0_2 : case2RowOk ((0,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry2 case2PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_0_0_batch).1).2).1))
#print axioms case2PortValue0_0_2

theorem case2PortKey0_0_2 : decide (((0,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem2)
#print axioms case2PortKey0_0_2

theorem case2PortValue0_0_3 : case2RowOk ((0,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry3 case2PortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_0_0_batch).1).2).2))
#print axioms case2PortValue0_0_3

theorem case2PortKey0_0_3 : decide (((0,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem3)
#print axioms case2PortKey0_0_3

theorem case2PortValue0_0_4 : case2RowOk ((0,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry4 case2PortBLookup4 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_0_0_batch).2).1).1))
#print axioms case2PortValue0_0_4

theorem case2PortKey0_0_4 : decide (((0,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem4)
#print axioms case2PortKey0_0_4

theorem case2PortValue0_0_5 : case2RowOk ((0,⟨1,0,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry5 case2PortBLookup5 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_0_0_batch).2).1).2))
#print axioms case2PortValue0_0_5

theorem case2PortKey0_0_5 : decide (((0,⟨1,0,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem5)
#print axioms case2PortKey0_0_5

theorem case2PortValue0_0_6 : case2RowOk ((0,⟨1,0,1,1,6,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry6 case2PortBLookup6 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_0_0_batch).2).2).1))
#print axioms case2PortValue0_0_6

theorem case2PortKey0_0_6 : decide (((0,⟨1,0,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem6)
#print axioms case2PortKey0_0_6

theorem case2PortValue0_0_7 : case2RowOk ((0,⟨1,0,1,1,7,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry7 case2PortBLookup7 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_0_0_batch).2).2).2))
#print axioms case2PortValue0_0_7

theorem case2PortKey0_0_7 : decide (((0,⟨1,0,1,1,7,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem7)
#print axioms case2PortKey0_0_7

theorem case2PortValues0Part0 : case2R0Part0.all case2RowOk = true := by
  simp only [case2R0Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue0_0_0, case2PortValue0_0_1, case2PortValue0_0_2, case2PortValue0_0_3, case2PortValue0_0_4, case2PortValue0_0_5, case2PortValue0_0_6, case2PortValue0_0_7]
#print axioms case2PortValues0Part0

theorem case2PortKeys0Part0 : case2R0Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R0Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey0_0_0, case2PortKey0_0_1, case2PortKey0_0_2, case2PortKey0_0_3, case2PortKey0_0_4, case2PortKey0_0_5, case2PortKey0_0_6, case2PortKey0_0_7, True.intro⟩
#print axioms case2PortKeys0Part0

private theorem case2PortValue0_1_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry8.2) && (sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry9.2)) && ((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry10.2) && (sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry11.2))) && (((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry12.2) && (sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry13.2)) && ((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry14.2) && (sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry15.2)))) = true := by decide +kernel

theorem case2PortValue0_1_0 : case2RowOk ((0,⟨1,0,1,1,8,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry8 case2PortBLookup8 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_1_0_batch).1).1).1))
#print axioms case2PortValue0_1_0

theorem case2PortKey0_1_0 : decide (((0,⟨1,0,1,1,8,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem8)
#print axioms case2PortKey0_1_0

theorem case2PortValue0_1_1 : case2RowOk ((0,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry9 case2PortBLookup9 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_1_0_batch).1).1).2))
#print axioms case2PortValue0_1_1

theorem case2PortKey0_1_1 : decide (((0,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem9)
#print axioms case2PortKey0_1_1

theorem case2PortValue0_1_2 : case2RowOk ((0,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry10 case2PortBLookup10 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_1_0_batch).1).2).1))
#print axioms case2PortValue0_1_2

theorem case2PortKey0_1_2 : decide (((0,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem10)
#print axioms case2PortKey0_1_2

theorem case2PortValue0_1_3 : case2RowOk ((0,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry11 case2PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_1_0_batch).1).2).2))
#print axioms case2PortValue0_1_3

theorem case2PortKey0_1_3 : decide (((0,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem11)
#print axioms case2PortKey0_1_3

theorem case2PortValue0_1_4 : case2RowOk ((0,⟨1,0,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry12 case2PortBLookup12 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_1_0_batch).2).1).1))
#print axioms case2PortValue0_1_4

theorem case2PortKey0_1_4 : decide (((0,⟨1,0,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem12)
#print axioms case2PortKey0_1_4

theorem case2PortValue0_1_5 : case2RowOk ((0,⟨1,0,1,1,4,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry13 case2PortBLookup13 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_1_0_batch).2).1).2))
#print axioms case2PortValue0_1_5

theorem case2PortKey0_1_5 : decide (((0,⟨1,0,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem13)
#print axioms case2PortKey0_1_5

theorem case2PortValue0_1_6 : case2RowOk ((0,⟨1,0,1,1,5,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry14 case2PortBLookup14 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_1_0_batch).2).2).1))
#print axioms case2PortValue0_1_6

theorem case2PortKey0_1_6 : decide (((0,⟨1,0,1,1,5,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem14)
#print axioms case2PortKey0_1_6

theorem case2PortValue0_1_7 : case2RowOk ((0,⟨1,0,1,1,6,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry15 case2PortBLookup15 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_1_0_batch).2).2).2))
#print axioms case2PortValue0_1_7

theorem case2PortKey0_1_7 : decide (((0,⟨1,0,1,1,6,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem15)
#print axioms case2PortKey0_1_7

theorem case2PortValues0Part1 : case2R0Part1.all case2RowOk = true := by
  simp only [case2R0Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue0_1_0, case2PortValue0_1_1, case2PortValue0_1_2, case2PortValue0_1_3, case2PortValue0_1_4, case2PortValue0_1_5, case2PortValue0_1_6, case2PortValue0_1_7]
#print axioms case2PortValues0Part1

theorem case2PortKeys0Part1 : case2R0Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R0Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey0_1_0, case2PortKey0_1_1, case2PortKey0_1_2, case2PortKey0_1_3, case2PortKey0_1_4, case2PortKey0_1_5, case2PortKey0_1_6, case2PortKey0_1_7, True.intro⟩
#print axioms case2PortKeys0Part1

private theorem case2PortValue0_2_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry16.2) && (sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry17.2)) && ((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry18.2) && (sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry19.2))) && (((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry20.2) && (sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry21.2)) && ((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry22.2) && (sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry23.2)))) = true := by decide +kernel

theorem case2PortValue0_2_0 : case2RowOk ((0,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry16 case2PortBLookup16 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_2_0_batch).1).1).1))
#print axioms case2PortValue0_2_0

theorem case2PortKey0_2_0 : decide (((0,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem16)
#print axioms case2PortKey0_2_0

theorem case2PortValue0_2_1 : case2RowOk ((0,⟨1,0,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry17 case2PortBLookup17 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_2_0_batch).1).1).2))
#print axioms case2PortValue0_2_1

theorem case2PortKey0_2_1 : decide (((0,⟨1,0,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem17)
#print axioms case2PortKey0_2_1

theorem case2PortValue0_2_2 : case2RowOk ((0,⟨1,0,1,1,2,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry18 case2PortBLookup18 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_2_0_batch).1).2).1))
#print axioms case2PortValue0_2_2

theorem case2PortKey0_2_2 : decide (((0,⟨1,0,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem18)
#print axioms case2PortKey0_2_2

theorem case2PortValue0_2_3 : case2RowOk ((0,⟨1,0,1,1,3,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry19 case2PortBLookup19 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_2_0_batch).1).2).2))
#print axioms case2PortValue0_2_3

theorem case2PortKey0_2_3 : decide (((0,⟨1,0,1,1,3,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem19)
#print axioms case2PortKey0_2_3

theorem case2PortValue0_2_4 : case2RowOk ((0,⟨1,0,1,1,4,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry20 case2PortBLookup20 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_2_0_batch).2).1).1))
#print axioms case2PortValue0_2_4

theorem case2PortKey0_2_4 : decide (((0,⟨1,0,1,1,4,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem20)
#print axioms case2PortKey0_2_4

theorem case2PortValue0_2_5 : case2RowOk ((0,⟨1,0,1,1,0,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry21 case2PortBLookup21 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_2_0_batch).2).1).2))
#print axioms case2PortValue0_2_5

theorem case2PortKey0_2_5 : decide (((0,⟨1,0,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem21)
#print axioms case2PortKey0_2_5

theorem case2PortValue0_2_6 : case2RowOk ((0,⟨1,0,1,1,1,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry22 case2PortBLookup22 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_2_0_batch).2).2).1))
#print axioms case2PortValue0_2_6

theorem case2PortKey0_2_6 : decide (((0,⟨1,0,1,1,1,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem22)
#print axioms case2PortKey0_2_6

theorem case2PortValue0_2_7 : case2RowOk ((0,⟨1,0,1,1,2,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry23 case2PortBLookup23 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_2_0_batch).2).2).2))
#print axioms case2PortValue0_2_7

theorem case2PortKey0_2_7 : decide (((0,⟨1,0,1,1,2,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem23)
#print axioms case2PortKey0_2_7

theorem case2PortValues0Part2 : case2R0Part2.all case2RowOk = true := by
  simp only [case2R0Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue0_2_0, case2PortValue0_2_1, case2PortValue0_2_2, case2PortValue0_2_3, case2PortValue0_2_4, case2PortValue0_2_5, case2PortValue0_2_6, case2PortValue0_2_7]
#print axioms case2PortValues0Part2

theorem case2PortKeys0Part2 : case2R0Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R0Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey0_2_0, case2PortKey0_2_1, case2PortKey0_2_2, case2PortKey0_2_3, case2PortKey0_2_4, case2PortKey0_2_5, case2PortKey0_2_6, case2PortKey0_2_7, True.intro⟩
#print axioms case2PortKeys0Part2

private theorem case2PortValue0_3_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry24.2) && (sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry25.2)) && ((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry26.2) && (sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry27.2))) && (((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry28.2) && (sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry29.2)) && ((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry30.2) && (sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry31.2)))) = true := by decide +kernel

theorem case2PortValue0_3_0 : case2RowOk ((0,⟨1,0,1,1,0,4⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry24 case2PortBLookup24 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_3_0_batch).1).1).1))
#print axioms case2PortValue0_3_0

theorem case2PortKey0_3_0 : decide (((0,⟨1,0,1,1,0,4⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem24)
#print axioms case2PortKey0_3_0

theorem case2PortValue0_3_1 : case2RowOk ((0,⟨1,0,1,2,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry25 case2PortBLookup25 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_3_0_batch).1).1).2))
#print axioms case2PortValue0_3_1

theorem case2PortKey0_3_1 : decide (((0,⟨1,0,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem25)
#print axioms case2PortKey0_3_1

theorem case2PortValue0_3_2 : case2RowOk ((0,⟨1,0,1,2,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry26 case2PortBLookup26 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_3_0_batch).1).2).1))
#print axioms case2PortValue0_3_2

theorem case2PortKey0_3_2 : decide (((0,⟨1,0,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem26)
#print axioms case2PortKey0_3_2

theorem case2PortValue0_3_3 : case2RowOk ((0,⟨1,0,1,2,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry27 case2PortBLookup27 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_3_0_batch).1).2).2))
#print axioms case2PortValue0_3_3

theorem case2PortKey0_3_3 : decide (((0,⟨1,0,1,2,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem27)
#print axioms case2PortKey0_3_3

theorem case2PortValue0_3_4 : case2RowOk ((0,⟨1,0,1,2,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry28 case2PortBLookup28 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_3_0_batch).2).1).1))
#print axioms case2PortValue0_3_4

theorem case2PortKey0_3_4 : decide (((0,⟨1,0,1,2,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem28)
#print axioms case2PortKey0_3_4

theorem case2PortValue0_3_5 : case2RowOk ((0,⟨1,0,1,2,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry29 case2PortBLookup29 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_3_0_batch).2).1).2))
#print axioms case2PortValue0_3_5

theorem case2PortKey0_3_5 : decide (((0,⟨1,0,1,2,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem29)
#print axioms case2PortKey0_3_5

theorem case2PortValue0_3_6 : case2RowOk ((0,⟨1,0,1,2,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry30 case2PortBLookup30 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_3_0_batch).2).2).1))
#print axioms case2PortValue0_3_6

theorem case2PortKey0_3_6 : decide (((0,⟨1,0,1,2,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem30)
#print axioms case2PortKey0_3_6

theorem case2PortValue0_3_7 : case2RowOk ((0,⟨1,0,1,2,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry31 case2PortBLookup31 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_3_0_batch).2).2).2))
#print axioms case2PortValue0_3_7

theorem case2PortKey0_3_7 : decide (((0,⟨1,0,1,2,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem31)
#print axioms case2PortKey0_3_7

theorem case2PortValues0Part3 : case2R0Part3.all case2RowOk = true := by
  simp only [case2R0Part3, List.all_cons, List.all_nil, Bool.true_and, case2PortValue0_3_0, case2PortValue0_3_1, case2PortValue0_3_2, case2PortValue0_3_3, case2PortValue0_3_4, case2PortValue0_3_5, case2PortValue0_3_6, case2PortValue0_3_7]
#print axioms case2PortValues0Part3

theorem case2PortKeys0Part3 : case2R0Part3.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R0Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey0_3_0, case2PortKey0_3_1, case2PortKey0_3_2, case2PortKey0_3_3, case2PortKey0_3_4, case2PortKey0_3_5, case2PortKey0_3_6, case2PortKey0_3_7, True.intro⟩
#print axioms case2PortKeys0Part3

private theorem case2PortValue0_4_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry32.2) && (sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry33.2)) && ((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry34.2) && (sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry35.2))) && (((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry36.2) && (sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry37.2)) && ((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry38.2) && (sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry39.2)))) = true := by decide +kernel

theorem case2PortValue0_4_0 : case2RowOk ((0,⟨1,0,1,2,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry32 case2PortBLookup32 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_4_0_batch).1).1).1))
#print axioms case2PortValue0_4_0

theorem case2PortKey0_4_0 : decide (((0,⟨1,0,1,2,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem32)
#print axioms case2PortKey0_4_0

theorem case2PortValue0_4_1 : case2RowOk ((0,⟨1,0,1,2,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry33 case2PortBLookup33 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_4_0_batch).1).1).2))
#print axioms case2PortValue0_4_1

theorem case2PortKey0_4_1 : decide (((0,⟨1,0,1,2,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem33)
#print axioms case2PortKey0_4_1

theorem case2PortValue0_4_2 : case2RowOk ((0,⟨1,0,1,3,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry34 case2PortBLookup34 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_4_0_batch).1).2).1))
#print axioms case2PortValue0_4_2

theorem case2PortKey0_4_2 : decide (((0,⟨1,0,1,3,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem34)
#print axioms case2PortKey0_4_2

theorem case2PortValue0_4_3 : case2RowOk ((0,⟨1,0,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry35 case2PortBLookup35 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_4_0_batch).1).2).2))
#print axioms case2PortValue0_4_3

theorem case2PortKey0_4_3 : decide (((0,⟨1,0,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem35)
#print axioms case2PortKey0_4_3

theorem case2PortValue0_4_4 : case2RowOk ((0,⟨1,0,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry36 case2PortBLookup36 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_4_0_batch).2).1).1))
#print axioms case2PortValue0_4_4

theorem case2PortKey0_4_4 : decide (((0,⟨1,0,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem36)
#print axioms case2PortKey0_4_4

theorem case2PortValue0_4_5 : case2RowOk ((0,⟨1,0,2,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry37 case2PortBLookup37 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_4_0_batch).2).1).2))
#print axioms case2PortValue0_4_5

theorem case2PortKey0_4_5 : decide (((0,⟨1,0,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem37)
#print axioms case2PortKey0_4_5

theorem case2PortValue0_4_6 : case2RowOk ((0,⟨1,0,2,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry38 case2PortBLookup38 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_4_0_batch).2).2).1))
#print axioms case2PortValue0_4_6

theorem case2PortKey0_4_6 : decide (((0,⟨1,0,2,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem38)
#print axioms case2PortKey0_4_6

theorem case2PortValue0_4_7 : case2RowOk ((0,⟨1,0,2,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry39 case2PortBLookup39 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_4_0_batch).2).2).2))
#print axioms case2PortValue0_4_7

theorem case2PortKey0_4_7 : decide (((0,⟨1,0,2,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem39)
#print axioms case2PortKey0_4_7

theorem case2PortValues0Part4 : case2R0Part4.all case2RowOk = true := by
  simp only [case2R0Part4, List.all_cons, List.all_nil, Bool.true_and, case2PortValue0_4_0, case2PortValue0_4_1, case2PortValue0_4_2, case2PortValue0_4_3, case2PortValue0_4_4, case2PortValue0_4_5, case2PortValue0_4_6, case2PortValue0_4_7]
#print axioms case2PortValues0Part4

theorem case2PortKeys0Part4 : case2R0Part4.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R0Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey0_4_0, case2PortKey0_4_1, case2PortKey0_4_2, case2PortKey0_4_3, case2PortKey0_4_4, case2PortKey0_4_5, case2PortKey0_4_6, case2PortKey0_4_7, True.intro⟩
#print axioms case2PortKeys0Part4

private theorem case2PortValue0_5_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry40.2) && (sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry41.2)) && ((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry42.2) && (sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry43.2))) && (((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry44.2) && (sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry45.2)) && ((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry46.2) && (sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry47.2)))) = true := by decide +kernel

theorem case2PortValue0_5_0 : case2RowOk ((0,⟨1,0,2,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry40 case2PortBLookup40 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_5_0_batch).1).1).1))
#print axioms case2PortValue0_5_0

theorem case2PortKey0_5_0 : decide (((0,⟨1,0,2,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem40)
#print axioms case2PortKey0_5_0

theorem case2PortValue0_5_1 : case2RowOk ((0,⟨1,0,2,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry41 case2PortBLookup41 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_5_0_batch).1).1).2))
#print axioms case2PortValue0_5_1

theorem case2PortKey0_5_1 : decide (((0,⟨1,0,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem41)
#print axioms case2PortKey0_5_1

theorem case2PortValue0_5_2 : case2RowOk ((0,⟨1,0,2,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry42 case2PortBLookup42 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_5_0_batch).1).2).1))
#print axioms case2PortValue0_5_2

theorem case2PortKey0_5_2 : decide (((0,⟨1,0,2,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem42)
#print axioms case2PortKey0_5_2

theorem case2PortValue0_5_3 : case2RowOk ((0,⟨1,0,2,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry43 case2PortBLookup43 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_5_0_batch).1).2).2))
#print axioms case2PortValue0_5_3

theorem case2PortKey0_5_3 : decide (((0,⟨1,0,2,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem43)
#print axioms case2PortKey0_5_3

theorem case2PortValue0_5_4 : case2RowOk ((0,⟨1,0,2,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry44 case2PortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_5_0_batch).2).1).1))
#print axioms case2PortValue0_5_4

theorem case2PortKey0_5_4 : decide (((0,⟨1,0,2,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem44)
#print axioms case2PortKey0_5_4

theorem case2PortValue0_5_5 : case2RowOk ((0,⟨1,0,2,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry45 case2PortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_5_0_batch).2).1).2))
#print axioms case2PortValue0_5_5

theorem case2PortKey0_5_5 : decide (((0,⟨1,0,2,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem45)
#print axioms case2PortKey0_5_5

theorem case2PortValue0_5_6 : case2RowOk ((0,⟨1,0,2,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry46 case2PortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_5_0_batch).2).2).1))
#print axioms case2PortValue0_5_6

theorem case2PortKey0_5_6 : decide (((0,⟨1,0,2,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem46)
#print axioms case2PortKey0_5_6

theorem case2PortValue0_5_7 : case2RowOk ((0,⟨1,0,3,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry47 case2PortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_5_0_batch).2).2).2))
#print axioms case2PortValue0_5_7

theorem case2PortKey0_5_7 : decide (((0,⟨1,0,3,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem47)
#print axioms case2PortKey0_5_7

theorem case2PortValues0Part5 : case2R0Part5.all case2RowOk = true := by
  simp only [case2R0Part5, List.all_cons, List.all_nil, Bool.true_and, case2PortValue0_5_0, case2PortValue0_5_1, case2PortValue0_5_2, case2PortValue0_5_3, case2PortValue0_5_4, case2PortValue0_5_5, case2PortValue0_5_6, case2PortValue0_5_7]
#print axioms case2PortValues0Part5

theorem case2PortKeys0Part5 : case2R0Part5.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R0Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey0_5_0, case2PortKey0_5_1, case2PortKey0_5_2, case2PortKey0_5_3, case2PortKey0_5_4, case2PortKey0_5_5, case2PortKey0_5_6, case2PortKey0_5_7, True.intro⟩
#print axioms case2PortKeys0Part5

private theorem case2PortValue0_6_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry48.2) && ((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry49.2) && (sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry50.2))) && (((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry51.2) && (sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry52.2)) && ((sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry53.2) && (sparseRow (case2LookupBlock case2BlockCache 0) case2BEntry54.2)))) = true := by decide +kernel

theorem case2PortValue0_6_0 : case2RowOk ((0,⟨1,0,3,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry48 case2PortBLookup48 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue0_6_0_batch).1).1))
#print axioms case2PortValue0_6_0

theorem case2PortKey0_6_0 : decide (((0,⟨1,0,3,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem48)
#print axioms case2PortKey0_6_0

theorem case2PortValue0_6_1 : case2RowOk ((0,⟨1,0,3,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry49 case2PortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_6_0_batch).1).2).1))
#print axioms case2PortValue0_6_1

theorem case2PortKey0_6_1 : decide (((0,⟨1,0,3,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem49)
#print axioms case2PortKey0_6_1

theorem case2PortValue0_6_2 : case2RowOk ((0,⟨1,0,3,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry50 case2PortBLookup50 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_6_0_batch).1).2).2))
#print axioms case2PortValue0_6_2

theorem case2PortKey0_6_2 : decide (((0,⟨1,0,3,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem50)
#print axioms case2PortKey0_6_2

theorem case2PortValue0_6_3 : case2RowOk ((0,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_6_0_batch).2).1).1))
#print axioms case2PortValue0_6_3

theorem case2PortKey0_6_3 : decide (((0,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey0_6_3

theorem case2PortValue0_6_4 : case2RowOk ((0,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry52 case2PortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_6_0_batch).2).1).2))
#print axioms case2PortValue0_6_4

theorem case2PortKey0_6_4 : decide (((0,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey0_6_4

theorem case2PortValue0_6_5 : case2RowOk ((0,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry53 case2PortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_6_0_batch).2).2).1))
#print axioms case2PortValue0_6_5

theorem case2PortKey0_6_5 : decide (((0,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey0_6_5

theorem case2PortValue0_6_6 : case2RowOk ((0,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 0 case2BEntry54 case2PortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue0_6_0_batch).2).2).2))
#print axioms case2PortValue0_6_6

theorem case2PortKey0_6_6 : decide (((0,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey0_6_6

theorem case2PortValues0Part6 : case2R0Part6.all case2RowOk = true := by
  simp only [case2R0Part6, List.all_cons, List.all_nil, Bool.true_and, case2PortValue0_6_0, case2PortValue0_6_1, case2PortValue0_6_2, case2PortValue0_6_3, case2PortValue0_6_4, case2PortValue0_6_5, case2PortValue0_6_6]
#print axioms case2PortValues0Part6

theorem case2PortKeys0Part6 : case2R0Part6.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R0Part6, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey0_6_0, case2PortKey0_6_1, case2PortKey0_6_2, case2PortKey0_6_3, case2PortKey0_6_4, case2PortKey0_6_5, case2PortKey0_6_6, True.intro⟩
#print axioms case2PortKeys0Part6

theorem case2PortValues0 : case2R0.all case2RowOk = true := by
  simp only [case2R0, List.all_append, Bool.true_and, case2PortValues0Part0, case2PortValues0Part1, case2PortValues0Part2, case2PortValues0Part3, case2PortValues0Part4, case2PortValues0Part5, case2PortValues0Part6]
#print axioms case2PortValues0

theorem case2PortKeys0 : case2R0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R0, List.all_append, Bool.true_and, case2PortKeys0Part0, case2PortKeys0Part1, case2PortKeys0Part2, case2PortKeys0Part3, case2PortKeys0Part4, case2PortKeys0Part5, case2PortKeys0Part6]
#print axioms case2PortKeys0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue1_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry0.2) && (sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry1.2)) && ((sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry2.2) && (sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry3.2))) && (((sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry4.2) && (sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry5.2)) && ((sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry6.2) && (sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry9.2)))) = true := by decide +kernel

theorem case2PortValue1_0_0 : case2RowOk ((1,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry0 case2PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_0_0_batch).1).1).1))
#print axioms case2PortValue1_0_0

theorem case2PortKey1_0_0 : decide (((1,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey1_0_0

theorem case2PortValue1_0_1 : case2RowOk ((1,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry1 case2PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_0_0_batch).1).1).2))
#print axioms case2PortValue1_0_1

theorem case2PortKey1_0_1 : decide (((1,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey1_0_1

theorem case2PortValue1_0_2 : case2RowOk ((1,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry2 case2PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_0_0_batch).1).2).1))
#print axioms case2PortValue1_0_2

theorem case2PortKey1_0_2 : decide (((1,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem2)
#print axioms case2PortKey1_0_2

theorem case2PortValue1_0_3 : case2RowOk ((1,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry3 case2PortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_0_0_batch).1).2).2))
#print axioms case2PortValue1_0_3

theorem case2PortKey1_0_3 : decide (((1,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem3)
#print axioms case2PortKey1_0_3

theorem case2PortValue1_0_4 : case2RowOk ((1,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry4 case2PortBLookup4 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_0_0_batch).2).1).1))
#print axioms case2PortValue1_0_4

theorem case2PortKey1_0_4 : decide (((1,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem4)
#print axioms case2PortKey1_0_4

theorem case2PortValue1_0_5 : case2RowOk ((1,⟨1,0,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry5 case2PortBLookup5 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_0_0_batch).2).1).2))
#print axioms case2PortValue1_0_5

theorem case2PortKey1_0_5 : decide (((1,⟨1,0,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem5)
#print axioms case2PortKey1_0_5

theorem case2PortValue1_0_6 : case2RowOk ((1,⟨1,0,1,1,6,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry6 case2PortBLookup6 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_0_0_batch).2).2).1))
#print axioms case2PortValue1_0_6

theorem case2PortKey1_0_6 : decide (((1,⟨1,0,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem6)
#print axioms case2PortKey1_0_6

theorem case2PortValue1_0_7 : case2RowOk ((1,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry9 case2PortBLookup9 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_0_0_batch).2).2).2))
#print axioms case2PortValue1_0_7

theorem case2PortKey1_0_7 : decide (((1,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem9)
#print axioms case2PortKey1_0_7

theorem case2PortValues1Part0 : case2R1Part0.all case2RowOk = true := by
  simp only [case2R1Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue1_0_0, case2PortValue1_0_1, case2PortValue1_0_2, case2PortValue1_0_3, case2PortValue1_0_4, case2PortValue1_0_5, case2PortValue1_0_6, case2PortValue1_0_7]
#print axioms case2PortValues1Part0

theorem case2PortKeys1Part0 : case2R1Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R1Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey1_0_0, case2PortKey1_0_1, case2PortKey1_0_2, case2PortKey1_0_3, case2PortKey1_0_4, case2PortKey1_0_5, case2PortKey1_0_6, case2PortKey1_0_7, True.intro⟩
#print axioms case2PortKeys1Part0

private theorem case2PortValue1_1_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry10.2) && (sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry11.2)) && ((sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry12.2) && (sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry13.2))) && (((sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry16.2) && (sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry17.2)) && ((sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry18.2) && (sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry21.2)))) = true := by decide +kernel

theorem case2PortValue1_1_0 : case2RowOk ((1,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry10 case2PortBLookup10 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_1_0_batch).1).1).1))
#print axioms case2PortValue1_1_0

theorem case2PortKey1_1_0 : decide (((1,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem10)
#print axioms case2PortKey1_1_0

theorem case2PortValue1_1_1 : case2RowOk ((1,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry11 case2PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_1_0_batch).1).1).2))
#print axioms case2PortValue1_1_1

theorem case2PortKey1_1_1 : decide (((1,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem11)
#print axioms case2PortKey1_1_1

theorem case2PortValue1_1_2 : case2RowOk ((1,⟨1,0,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry12 case2PortBLookup12 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_1_0_batch).1).2).1))
#print axioms case2PortValue1_1_2

theorem case2PortKey1_1_2 : decide (((1,⟨1,0,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem12)
#print axioms case2PortKey1_1_2

theorem case2PortValue1_1_3 : case2RowOk ((1,⟨1,0,1,1,4,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry13 case2PortBLookup13 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_1_0_batch).1).2).2))
#print axioms case2PortValue1_1_3

theorem case2PortKey1_1_3 : decide (((1,⟨1,0,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem13)
#print axioms case2PortKey1_1_3

theorem case2PortValue1_1_4 : case2RowOk ((1,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry16 case2PortBLookup16 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_1_0_batch).2).1).1))
#print axioms case2PortValue1_1_4

theorem case2PortKey1_1_4 : decide (((1,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem16)
#print axioms case2PortKey1_1_4

theorem case2PortValue1_1_5 : case2RowOk ((1,⟨1,0,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry17 case2PortBLookup17 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_1_0_batch).2).1).2))
#print axioms case2PortValue1_1_5

theorem case2PortKey1_1_5 : decide (((1,⟨1,0,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem17)
#print axioms case2PortKey1_1_5

theorem case2PortValue1_1_6 : case2RowOk ((1,⟨1,0,1,1,2,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry18 case2PortBLookup18 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_1_0_batch).2).2).1))
#print axioms case2PortValue1_1_6

theorem case2PortKey1_1_6 : decide (((1,⟨1,0,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem18)
#print axioms case2PortKey1_1_6

theorem case2PortValue1_1_7 : case2RowOk ((1,⟨1,0,1,1,0,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry21 case2PortBLookup21 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_1_0_batch).2).2).2))
#print axioms case2PortValue1_1_7

theorem case2PortKey1_1_7 : decide (((1,⟨1,0,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem21)
#print axioms case2PortKey1_1_7

theorem case2PortValues1Part1 : case2R1Part1.all case2RowOk = true := by
  simp only [case2R1Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue1_1_0, case2PortValue1_1_1, case2PortValue1_1_2, case2PortValue1_1_3, case2PortValue1_1_4, case2PortValue1_1_5, case2PortValue1_1_6, case2PortValue1_1_7]
#print axioms case2PortValues1Part1

theorem case2PortKeys1Part1 : case2R1Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R1Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey1_1_0, case2PortKey1_1_1, case2PortKey1_1_2, case2PortKey1_1_3, case2PortKey1_1_4, case2PortKey1_1_5, case2PortKey1_1_6, case2PortKey1_1_7, True.intro⟩
#print axioms case2PortKeys1Part1

private theorem case2PortValue1_2_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry25.2) && (sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry35.2)) && ((sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry36.2) && (sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry37.2))) && (((sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry38.2) && (sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry41.2)) && ((sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry42.2) && (sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry47.2)))) = true := by decide +kernel

theorem case2PortValue1_2_0 : case2RowOk ((1,⟨1,0,1,2,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry25 case2PortBLookup25 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_2_0_batch).1).1).1))
#print axioms case2PortValue1_2_0

theorem case2PortKey1_2_0 : decide (((1,⟨1,0,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem25)
#print axioms case2PortKey1_2_0

theorem case2PortValue1_2_1 : case2RowOk ((1,⟨1,0,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry35 case2PortBLookup35 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_2_0_batch).1).1).2))
#print axioms case2PortValue1_2_1

theorem case2PortKey1_2_1 : decide (((1,⟨1,0,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem35)
#print axioms case2PortKey1_2_1

theorem case2PortValue1_2_2 : case2RowOk ((1,⟨1,0,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry36 case2PortBLookup36 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_2_0_batch).1).2).1))
#print axioms case2PortValue1_2_2

theorem case2PortKey1_2_2 : decide (((1,⟨1,0,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem36)
#print axioms case2PortKey1_2_2

theorem case2PortValue1_2_3 : case2RowOk ((1,⟨1,0,2,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry37 case2PortBLookup37 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_2_0_batch).1).2).2))
#print axioms case2PortValue1_2_3

theorem case2PortKey1_2_3 : decide (((1,⟨1,0,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem37)
#print axioms case2PortKey1_2_3

theorem case2PortValue1_2_4 : case2RowOk ((1,⟨1,0,2,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry38 case2PortBLookup38 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_2_0_batch).2).1).1))
#print axioms case2PortValue1_2_4

theorem case2PortKey1_2_4 : decide (((1,⟨1,0,2,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem38)
#print axioms case2PortKey1_2_4

theorem case2PortValue1_2_5 : case2RowOk ((1,⟨1,0,2,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry41 case2PortBLookup41 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_2_0_batch).2).1).2))
#print axioms case2PortValue1_2_5

theorem case2PortKey1_2_5 : decide (((1,⟨1,0,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem41)
#print axioms case2PortKey1_2_5

theorem case2PortValue1_2_6 : case2RowOk ((1,⟨1,0,2,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry42 case2PortBLookup42 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_2_0_batch).2).2).1))
#print axioms case2PortValue1_2_6

theorem case2PortKey1_2_6 : decide (((1,⟨1,0,2,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem42)
#print axioms case2PortKey1_2_6

theorem case2PortValue1_2_7 : case2RowOk ((1,⟨1,0,3,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry47 case2PortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_2_0_batch).2).2).2))
#print axioms case2PortValue1_2_7

theorem case2PortKey1_2_7 : decide (((1,⟨1,0,3,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem47)
#print axioms case2PortKey1_2_7

theorem case2PortValues1Part2 : case2R1Part2.all case2RowOk = true := by
  simp only [case2R1Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue1_2_0, case2PortValue1_2_1, case2PortValue1_2_2, case2PortValue1_2_3, case2PortValue1_2_4, case2PortValue1_2_5, case2PortValue1_2_6, case2PortValue1_2_7]
#print axioms case2PortValues1Part2

theorem case2PortKeys1Part2 : case2R1Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R1Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey1_2_0, case2PortKey1_2_1, case2PortKey1_2_2, case2PortKey1_2_3, case2PortKey1_2_4, case2PortKey1_2_5, case2PortKey1_2_6, case2PortKey1_2_7, True.intro⟩
#print axioms case2PortKeys1Part2

private theorem case2PortValue1_3_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry51.2) && ((sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry52.2) && (sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry53.2))) && (((sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry55.2) && (sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry54.2)) && ((sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry56.2) && (sparseRow (case2LookupBlock case2BlockCache 1) case2BEntry57.2)))) = true := by decide +kernel

theorem case2PortValue1_3_0 : case2RowOk ((1,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue1_3_0_batch).1).1))
#print axioms case2PortValue1_3_0

theorem case2PortKey1_3_0 : decide (((1,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey1_3_0

theorem case2PortValue1_3_1 : case2RowOk ((1,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry52 case2PortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_3_0_batch).1).2).1))
#print axioms case2PortValue1_3_1

theorem case2PortKey1_3_1 : decide (((1,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey1_3_1

theorem case2PortValue1_3_2 : case2RowOk ((1,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry53 case2PortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_3_0_batch).1).2).2))
#print axioms case2PortValue1_3_2

theorem case2PortKey1_3_2 : decide (((1,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey1_3_2

theorem case2PortValue1_3_3 : case2RowOk ((1,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry55 case2PortBLookup55 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_3_0_batch).2).1).1))
#print axioms case2PortValue1_3_3

theorem case2PortKey1_3_3 : decide (((1,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem55)
#print axioms case2PortKey1_3_3

theorem case2PortValue1_3_4 : case2RowOk ((1,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry54 case2PortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_3_0_batch).2).1).2))
#print axioms case2PortValue1_3_4

theorem case2PortKey1_3_4 : decide (((1,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey1_3_4

theorem case2PortValue1_3_5 : case2RowOk ((1,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry56 case2PortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_3_0_batch).2).2).1))
#print axioms case2PortValue1_3_5

theorem case2PortKey1_3_5 : decide (((1,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem56)
#print axioms case2PortKey1_3_5

theorem case2PortValue1_3_6 : case2RowOk ((1,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 1 case2BEntry57 case2PortBLookup57 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue1_3_0_batch).2).2).2))
#print axioms case2PortValue1_3_6

theorem case2PortKey1_3_6 : decide (((1,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem57)
#print axioms case2PortKey1_3_6

theorem case2PortValues1Part3 : case2R1Part3.all case2RowOk = true := by
  simp only [case2R1Part3, List.all_cons, List.all_nil, Bool.true_and, case2PortValue1_3_0, case2PortValue1_3_1, case2PortValue1_3_2, case2PortValue1_3_3, case2PortValue1_3_4, case2PortValue1_3_5, case2PortValue1_3_6]
#print axioms case2PortValues1Part3

theorem case2PortKeys1Part3 : case2R1Part3.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R1Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey1_3_0, case2PortKey1_3_1, case2PortKey1_3_2, case2PortKey1_3_3, case2PortKey1_3_4, case2PortKey1_3_5, case2PortKey1_3_6, True.intro⟩
#print axioms case2PortKeys1Part3

theorem case2PortValues1 : case2R1.all case2RowOk = true := by
  simp only [case2R1, List.all_append, Bool.true_and, case2PortValues1Part0, case2PortValues1Part1, case2PortValues1Part2, case2PortValues1Part3]
#print axioms case2PortValues1

theorem case2PortKeys1 : case2R1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R1, List.all_append, Bool.true_and, case2PortKeys1Part0, case2PortKeys1Part1, case2PortKeys1Part2, case2PortKeys1Part3]
#print axioms case2PortKeys1

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue2_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 2) case2BEntry0.2) && (sparseRow (case2LookupBlock case2BlockCache 2) case2BEntry1.2)) && ((sparseRow (case2LookupBlock case2BlockCache 2) case2BEntry2.2) && (sparseRow (case2LookupBlock case2BlockCache 2) case2BEntry3.2))) && (((sparseRow (case2LookupBlock case2BlockCache 2) case2BEntry4.2) && (sparseRow (case2LookupBlock case2BlockCache 2) case2BEntry9.2)) && ((sparseRow (case2LookupBlock case2BlockCache 2) case2BEntry10.2) && (sparseRow (case2LookupBlock case2BlockCache 2) case2BEntry11.2)))) = true := by decide +kernel

theorem case2PortValue2_0_0 : case2RowOk ((2,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 2 case2BEntry0 case2PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue2_0_0_batch).1).1).1))
#print axioms case2PortValue2_0_0

theorem case2PortKey2_0_0 : decide (((2,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey2_0_0

theorem case2PortValue2_0_1 : case2RowOk ((2,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 2 case2BEntry1 case2PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue2_0_0_batch).1).1).2))
#print axioms case2PortValue2_0_1

theorem case2PortKey2_0_1 : decide (((2,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey2_0_1

theorem case2PortValue2_0_2 : case2RowOk ((2,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 2 case2BEntry2 case2PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue2_0_0_batch).1).2).1))
#print axioms case2PortValue2_0_2

theorem case2PortKey2_0_2 : decide (((2,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem2)
#print axioms case2PortKey2_0_2

theorem case2PortValue2_0_3 : case2RowOk ((2,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 2 case2BEntry3 case2PortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue2_0_0_batch).1).2).2))
#print axioms case2PortValue2_0_3

theorem case2PortKey2_0_3 : decide (((2,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem3)
#print axioms case2PortKey2_0_3

theorem case2PortValue2_0_4 : case2RowOk ((2,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 2 case2BEntry4 case2PortBLookup4 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue2_0_0_batch).2).1).1))
#print axioms case2PortValue2_0_4

theorem case2PortKey2_0_4 : decide (((2,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem4)
#print axioms case2PortKey2_0_4

theorem case2PortValue2_0_5 : case2RowOk ((2,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 2 case2BEntry9 case2PortBLookup9 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue2_0_0_batch).2).1).2))
#print axioms case2PortValue2_0_5

theorem case2PortKey2_0_5 : decide (((2,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem9)
#print axioms case2PortKey2_0_5

theorem case2PortValue2_0_6 : case2RowOk ((2,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 2 case2BEntry10 case2PortBLookup10 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue2_0_0_batch).2).2).1))
#print axioms case2PortValue2_0_6

theorem case2PortKey2_0_6 : decide (((2,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem10)
#print axioms case2PortKey2_0_6

theorem case2PortValue2_0_7 : case2RowOk ((2,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 2 case2BEntry11 case2PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue2_0_0_batch).2).2).2))
#print axioms case2PortValue2_0_7

theorem case2PortKey2_0_7 : decide (((2,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem11)
#print axioms case2PortKey2_0_7

theorem case2PortValues2Part0 : case2R2Part0.all case2RowOk = true := by
  simp only [case2R2Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue2_0_0, case2PortValue2_0_1, case2PortValue2_0_2, case2PortValue2_0_3, case2PortValue2_0_4, case2PortValue2_0_5, case2PortValue2_0_6, case2PortValue2_0_7]
#print axioms case2PortValues2Part0

theorem case2PortKeys2Part0 : case2R2Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R2Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey2_0_0, case2PortKey2_0_1, case2PortKey2_0_2, case2PortKey2_0_3, case2PortKey2_0_4, case2PortKey2_0_5, case2PortKey2_0_6, case2PortKey2_0_7, True.intro⟩
#print axioms case2PortKeys2Part0

private theorem case2PortValue2_1_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 2) case2BEntry16.2) && (sparseRow (case2LookupBlock case2BlockCache 2) case2BEntry35.2)) && ((sparseRow (case2LookupBlock case2BlockCache 2) case2BEntry36.2) && (sparseRow (case2LookupBlock case2BlockCache 2) case2BEntry51.2))) && (((sparseRow (case2LookupBlock case2BlockCache 2) case2BEntry52.2) && (sparseRow (case2LookupBlock case2BlockCache 2) case2BEntry53.2)) && ((sparseRow (case2LookupBlock case2BlockCache 2) case2BEntry55.2) && (sparseRow (case2LookupBlock case2BlockCache 2) case2BEntry58.2)))) = true := by decide +kernel

theorem case2PortValue2_1_0 : case2RowOk ((2,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 2 case2BEntry16 case2PortBLookup16 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue2_1_0_batch).1).1).1))
#print axioms case2PortValue2_1_0

theorem case2PortKey2_1_0 : decide (((2,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem16)
#print axioms case2PortKey2_1_0

theorem case2PortValue2_1_1 : case2RowOk ((2,⟨1,0,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 2 case2BEntry35 case2PortBLookup35 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue2_1_0_batch).1).1).2))
#print axioms case2PortValue2_1_1

theorem case2PortKey2_1_1 : decide (((2,⟨1,0,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem35)
#print axioms case2PortKey2_1_1

theorem case2PortValue2_1_2 : case2RowOk ((2,⟨1,0,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 2 case2BEntry36 case2PortBLookup36 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue2_1_0_batch).1).2).1))
#print axioms case2PortValue2_1_2

theorem case2PortKey2_1_2 : decide (((2,⟨1,0,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem36)
#print axioms case2PortKey2_1_2

theorem case2PortValue2_1_3 : case2RowOk ((2,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 2 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue2_1_0_batch).1).2).2))
#print axioms case2PortValue2_1_3

theorem case2PortKey2_1_3 : decide (((2,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey2_1_3

theorem case2PortValue2_1_4 : case2RowOk ((2,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 2 case2BEntry52 case2PortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue2_1_0_batch).2).1).1))
#print axioms case2PortValue2_1_4

theorem case2PortKey2_1_4 : decide (((2,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey2_1_4

theorem case2PortValue2_1_5 : case2RowOk ((2,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 2 case2BEntry53 case2PortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue2_1_0_batch).2).1).2))
#print axioms case2PortValue2_1_5

theorem case2PortKey2_1_5 : decide (((2,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey2_1_5

theorem case2PortValue2_1_6 : case2RowOk ((2,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 2 case2BEntry55 case2PortBLookup55 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue2_1_0_batch).2).2).1))
#print axioms case2PortValue2_1_6

theorem case2PortKey2_1_6 : decide (((2,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem55)
#print axioms case2PortKey2_1_6

theorem case2PortValue2_1_7 : case2RowOk ((2,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 2 case2BEntry58 case2PortBLookup58 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue2_1_0_batch).2).2).2))
#print axioms case2PortValue2_1_7

theorem case2PortKey2_1_7 : decide (((2,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem58)
#print axioms case2PortKey2_1_7

theorem case2PortValues2Part1 : case2R2Part1.all case2RowOk = true := by
  simp only [case2R2Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue2_1_0, case2PortValue2_1_1, case2PortValue2_1_2, case2PortValue2_1_3, case2PortValue2_1_4, case2PortValue2_1_5, case2PortValue2_1_6, case2PortValue2_1_7]
#print axioms case2PortValues2Part1

theorem case2PortKeys2Part1 : case2R2Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R2Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey2_1_0, case2PortKey2_1_1, case2PortKey2_1_2, case2PortKey2_1_3, case2PortKey2_1_4, case2PortKey2_1_5, case2PortKey2_1_6, case2PortKey2_1_7, True.intro⟩
#print axioms case2PortKeys2Part1

private theorem case2PortValue2_2_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 2) case2BEntry54.2) && ((sparseRow (case2LookupBlock case2BlockCache 2) case2BEntry56.2) && (sparseRow (case2LookupBlock case2BlockCache 2) case2BEntry59.2))) && ((sparseRow (case2LookupBlock case2BlockCache 2) case2BEntry60.2) && ((sparseRow (case2LookupBlock case2BlockCache 2) case2BEntry57.2) && (sparseRow (case2LookupBlock case2BlockCache 2) case2BEntry61.2)))) = true := by decide +kernel

theorem case2PortValue2_2_0 : case2RowOk ((2,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 2 case2BEntry54 case2PortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue2_2_0_batch).1).1))
#print axioms case2PortValue2_2_0

theorem case2PortKey2_2_0 : decide (((2,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey2_2_0

theorem case2PortValue2_2_1 : case2RowOk ((2,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 2 case2BEntry56 case2PortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue2_2_0_batch).1).2).1))
#print axioms case2PortValue2_2_1

theorem case2PortKey2_2_1 : decide (((2,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem56)
#print axioms case2PortKey2_2_1

theorem case2PortValue2_2_2 : case2RowOk ((2,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 2 case2BEntry59 case2PortBLookup59 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue2_2_0_batch).1).2).2))
#print axioms case2PortValue2_2_2

theorem case2PortKey2_2_2 : decide (((2,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem59)
#print axioms case2PortKey2_2_2

theorem case2PortValue2_2_3 : case2RowOk ((2,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 2 case2BEntry60 case2PortBLookup60 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue2_2_0_batch).2).1))
#print axioms case2PortValue2_2_3

theorem case2PortKey2_2_3 : decide (((2,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem60)
#print axioms case2PortKey2_2_3

theorem case2PortValue2_2_4 : case2RowOk ((2,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 2 case2BEntry57 case2PortBLookup57 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue2_2_0_batch).2).2).1))
#print axioms case2PortValue2_2_4

theorem case2PortKey2_2_4 : decide (((2,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem57)
#print axioms case2PortKey2_2_4

theorem case2PortValue2_2_5 : case2RowOk ((2,⟨1,1,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 2 case2BEntry61 case2PortBLookup61 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue2_2_0_batch).2).2).2))
#print axioms case2PortValue2_2_5

theorem case2PortKey2_2_5 : decide (((2,⟨1,1,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem61)
#print axioms case2PortKey2_2_5

theorem case2PortValues2Part2 : case2R2Part2.all case2RowOk = true := by
  simp only [case2R2Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue2_2_0, case2PortValue2_2_1, case2PortValue2_2_2, case2PortValue2_2_3, case2PortValue2_2_4, case2PortValue2_2_5]
#print axioms case2PortValues2Part2

theorem case2PortKeys2Part2 : case2R2Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R2Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey2_2_0, case2PortKey2_2_1, case2PortKey2_2_2, case2PortKey2_2_3, case2PortKey2_2_4, case2PortKey2_2_5, True.intro⟩
#print axioms case2PortKeys2Part2

theorem case2PortValues2 : case2R2.all case2RowOk = true := by
  simp only [case2R2, List.all_append, Bool.true_and, case2PortValues2Part0, case2PortValues2Part1, case2PortValues2Part2]
#print axioms case2PortValues2

theorem case2PortKeys2 : case2R2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R2, List.all_append, Bool.true_and, case2PortKeys2Part0, case2PortKeys2Part1, case2PortKeys2Part2]
#print axioms case2PortKeys2

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue3_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 3) case2BEntry0.2) && (sparseRow (case2LookupBlock case2BlockCache 3) case2BEntry1.2)) && ((sparseRow (case2LookupBlock case2BlockCache 3) case2BEntry2.2) && (sparseRow (case2LookupBlock case2BlockCache 3) case2BEntry9.2))) && (((sparseRow (case2LookupBlock case2BlockCache 3) case2BEntry51.2) && (sparseRow (case2LookupBlock case2BlockCache 3) case2BEntry52.2)) && ((sparseRow (case2LookupBlock case2BlockCache 3) case2BEntry53.2) && (sparseRow (case2LookupBlock case2BlockCache 3) case2BEntry55.2)))) = true := by decide +kernel

theorem case2PortValue3_0_0 : case2RowOk ((3,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 3 case2BEntry0 case2PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue3_0_0_batch).1).1).1))
#print axioms case2PortValue3_0_0

theorem case2PortKey3_0_0 : decide (((3,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey3_0_0

theorem case2PortValue3_0_1 : case2RowOk ((3,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 3 case2BEntry1 case2PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue3_0_0_batch).1).1).2))
#print axioms case2PortValue3_0_1

theorem case2PortKey3_0_1 : decide (((3,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey3_0_1

theorem case2PortValue3_0_2 : case2RowOk ((3,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 3 case2BEntry2 case2PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue3_0_0_batch).1).2).1))
#print axioms case2PortValue3_0_2

theorem case2PortKey3_0_2 : decide (((3,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem2)
#print axioms case2PortKey3_0_2

theorem case2PortValue3_0_3 : case2RowOk ((3,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 3 case2BEntry9 case2PortBLookup9 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue3_0_0_batch).1).2).2))
#print axioms case2PortValue3_0_3

theorem case2PortKey3_0_3 : decide (((3,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem9)
#print axioms case2PortKey3_0_3

theorem case2PortValue3_0_4 : case2RowOk ((3,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 3 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue3_0_0_batch).2).1).1))
#print axioms case2PortValue3_0_4

theorem case2PortKey3_0_4 : decide (((3,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey3_0_4

theorem case2PortValue3_0_5 : case2RowOk ((3,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 3 case2BEntry52 case2PortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue3_0_0_batch).2).1).2))
#print axioms case2PortValue3_0_5

theorem case2PortKey3_0_5 : decide (((3,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey3_0_5

theorem case2PortValue3_0_6 : case2RowOk ((3,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 3 case2BEntry53 case2PortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue3_0_0_batch).2).2).1))
#print axioms case2PortValue3_0_6

theorem case2PortKey3_0_6 : decide (((3,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey3_0_6

theorem case2PortValue3_0_7 : case2RowOk ((3,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 3 case2BEntry55 case2PortBLookup55 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue3_0_0_batch).2).2).2))
#print axioms case2PortValue3_0_7

theorem case2PortKey3_0_7 : decide (((3,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem55)
#print axioms case2PortKey3_0_7

theorem case2PortValues3Part0 : case2R3Part0.all case2RowOk = true := by
  simp only [case2R3Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue3_0_0, case2PortValue3_0_1, case2PortValue3_0_2, case2PortValue3_0_3, case2PortValue3_0_4, case2PortValue3_0_5, case2PortValue3_0_6, case2PortValue3_0_7]
#print axioms case2PortValues3Part0

theorem case2PortKeys3Part0 : case2R3Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R3Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey3_0_0, case2PortKey3_0_1, case2PortKey3_0_2, case2PortKey3_0_3, case2PortKey3_0_4, case2PortKey3_0_5, case2PortKey3_0_6, case2PortKey3_0_7, True.intro⟩
#print axioms case2PortKeys3Part0

private theorem case2PortValue3_1_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 3) case2BEntry58.2) && (sparseRow (case2LookupBlock case2BlockCache 3) case2BEntry62.2)) && ((sparseRow (case2LookupBlock case2BlockCache 3) case2BEntry54.2) && (sparseRow (case2LookupBlock case2BlockCache 3) case2BEntry56.2))) && (((sparseRow (case2LookupBlock case2BlockCache 3) case2BEntry59.2) && (sparseRow (case2LookupBlock case2BlockCache 3) case2BEntry63.2)) && ((sparseRow (case2LookupBlock case2BlockCache 3) case2BEntry60.2) && (sparseRow (case2LookupBlock case2BlockCache 3) case2BEntry64.2)))) = true := by decide +kernel

theorem case2PortValue3_1_0 : case2RowOk ((3,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 3 case2BEntry58 case2PortBLookup58 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue3_1_0_batch).1).1).1))
#print axioms case2PortValue3_1_0

theorem case2PortKey3_1_0 : decide (((3,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem58)
#print axioms case2PortKey3_1_0

theorem case2PortValue3_1_1 : case2RowOk ((3,⟨1,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 3 case2BEntry62 case2PortBLookup62 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue3_1_0_batch).1).1).2))
#print axioms case2PortValue3_1_1

theorem case2PortKey3_1_1 : decide (((3,⟨1,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem62)
#print axioms case2PortKey3_1_1

theorem case2PortValue3_1_2 : case2RowOk ((3,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 3 case2BEntry54 case2PortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue3_1_0_batch).1).2).1))
#print axioms case2PortValue3_1_2

theorem case2PortKey3_1_2 : decide (((3,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey3_1_2

theorem case2PortValue3_1_3 : case2RowOk ((3,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 3 case2BEntry56 case2PortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue3_1_0_batch).1).2).2))
#print axioms case2PortValue3_1_3

theorem case2PortKey3_1_3 : decide (((3,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem56)
#print axioms case2PortKey3_1_3

theorem case2PortValue3_1_4 : case2RowOk ((3,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 3 case2BEntry59 case2PortBLookup59 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue3_1_0_batch).2).1).1))
#print axioms case2PortValue3_1_4

theorem case2PortKey3_1_4 : decide (((3,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem59)
#print axioms case2PortKey3_1_4

theorem case2PortValue3_1_5 : case2RowOk ((3,⟨1,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 3 case2BEntry63 case2PortBLookup63 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue3_1_0_batch).2).1).2))
#print axioms case2PortValue3_1_5

theorem case2PortKey3_1_5 : decide (((3,⟨1,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem63)
#print axioms case2PortKey3_1_5

theorem case2PortValue3_1_6 : case2RowOk ((3,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 3 case2BEntry60 case2PortBLookup60 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue3_1_0_batch).2).2).1))
#print axioms case2PortValue3_1_6

theorem case2PortKey3_1_6 : decide (((3,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem60)
#print axioms case2PortKey3_1_6

theorem case2PortValue3_1_7 : case2RowOk ((3,⟨1,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 3 case2BEntry64 case2PortBLookup64 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue3_1_0_batch).2).2).2))
#print axioms case2PortValue3_1_7

theorem case2PortKey3_1_7 : decide (((3,⟨1,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem64)
#print axioms case2PortKey3_1_7

theorem case2PortValues3Part1 : case2R3Part1.all case2RowOk = true := by
  simp only [case2R3Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue3_1_0, case2PortValue3_1_1, case2PortValue3_1_2, case2PortValue3_1_3, case2PortValue3_1_4, case2PortValue3_1_5, case2PortValue3_1_6, case2PortValue3_1_7]
#print axioms case2PortValues3Part1

theorem case2PortKeys3Part1 : case2R3Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R3Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey3_1_0, case2PortKey3_1_1, case2PortKey3_1_2, case2PortKey3_1_3, case2PortKey3_1_4, case2PortKey3_1_5, case2PortKey3_1_6, case2PortKey3_1_7, True.intro⟩
#print axioms case2PortKeys3Part1

private theorem case2PortValue3_2_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 3) case2BEntry57.2) && (sparseRow (case2LookupBlock case2BlockCache 3) case2BEntry61.2)) && ((sparseRow (case2LookupBlock case2BlockCache 3) case2BEntry65.2) && (sparseRow (case2LookupBlock case2BlockCache 3) case2BEntry66.2))) = true := by decide +kernel

theorem case2PortValue3_2_0 : case2RowOk ((3,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 3 case2BEntry57 case2PortBLookup57 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue3_2_0_batch).1).1))
#print axioms case2PortValue3_2_0

theorem case2PortKey3_2_0 : decide (((3,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem57)
#print axioms case2PortKey3_2_0

theorem case2PortValue3_2_1 : case2RowOk ((3,⟨1,1,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 3 case2BEntry61 case2PortBLookup61 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue3_2_0_batch).1).2))
#print axioms case2PortValue3_2_1

theorem case2PortKey3_2_1 : decide (((3,⟨1,1,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem61)
#print axioms case2PortKey3_2_1

theorem case2PortValue3_2_2 : case2RowOk ((3,⟨1,1,2,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 3 case2BEntry65 case2PortBLookup65 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue3_2_0_batch).2).1))
#print axioms case2PortValue3_2_2

theorem case2PortKey3_2_2 : decide (((3,⟨1,1,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem65)
#print axioms case2PortKey3_2_2

theorem case2PortValue3_2_3 : case2RowOk ((3,⟨1,1,2,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 3 case2BEntry66 case2PortBLookup66 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue3_2_0_batch).2).2))
#print axioms case2PortValue3_2_3

theorem case2PortKey3_2_3 : decide (((3,⟨1,1,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem66)
#print axioms case2PortKey3_2_3

theorem case2PortValues3Part2 : case2R3Part2.all case2RowOk = true := by
  simp only [case2R3Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue3_2_0, case2PortValue3_2_1, case2PortValue3_2_2, case2PortValue3_2_3]
#print axioms case2PortValues3Part2

theorem case2PortKeys3Part2 : case2R3Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R3Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey3_2_0, case2PortKey3_2_1, case2PortKey3_2_2, case2PortKey3_2_3, True.intro⟩
#print axioms case2PortKeys3Part2

theorem case2PortValues3 : case2R3.all case2RowOk = true := by
  simp only [case2R3, List.all_append, Bool.true_and, case2PortValues3Part0, case2PortValues3Part1, case2PortValues3Part2]
#print axioms case2PortValues3

theorem case2PortKeys3 : case2R3.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R3, List.all_append, Bool.true_and, case2PortKeys3Part0, case2PortKeys3Part1, case2PortKeys3Part2]
#print axioms case2PortKeys3

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue4_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 4) case2BEntry0.2) && (sparseRow (case2LookupBlock case2BlockCache 4) case2BEntry51.2)) && ((sparseRow (case2LookupBlock case2BlockCache 4) case2BEntry52.2) && (sparseRow (case2LookupBlock case2BlockCache 4) case2BEntry53.2))) && (((sparseRow (case2LookupBlock case2BlockCache 4) case2BEntry55.2) && (sparseRow (case2LookupBlock case2BlockCache 4) case2BEntry58.2)) && ((sparseRow (case2LookupBlock case2BlockCache 4) case2BEntry62.2) && (sparseRow (case2LookupBlock case2BlockCache 4) case2BEntry67.2)))) = true := by decide +kernel

theorem case2PortValue4_0_0 : case2RowOk ((4,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 4 case2BEntry0 case2PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue4_0_0_batch).1).1).1))
#print axioms case2PortValue4_0_0

theorem case2PortKey4_0_0 : decide (((4,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey4_0_0

theorem case2PortValue4_0_1 : case2RowOk ((4,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 4 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue4_0_0_batch).1).1).2))
#print axioms case2PortValue4_0_1

theorem case2PortKey4_0_1 : decide (((4,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey4_0_1

theorem case2PortValue4_0_2 : case2RowOk ((4,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 4 case2BEntry52 case2PortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue4_0_0_batch).1).2).1))
#print axioms case2PortValue4_0_2

theorem case2PortKey4_0_2 : decide (((4,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey4_0_2

theorem case2PortValue4_0_3 : case2RowOk ((4,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 4 case2BEntry53 case2PortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue4_0_0_batch).1).2).2))
#print axioms case2PortValue4_0_3

theorem case2PortKey4_0_3 : decide (((4,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey4_0_3

theorem case2PortValue4_0_4 : case2RowOk ((4,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 4 case2BEntry55 case2PortBLookup55 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue4_0_0_batch).2).1).1))
#print axioms case2PortValue4_0_4

theorem case2PortKey4_0_4 : decide (((4,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem55)
#print axioms case2PortKey4_0_4

theorem case2PortValue4_0_5 : case2RowOk ((4,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 4 case2BEntry58 case2PortBLookup58 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue4_0_0_batch).2).1).2))
#print axioms case2PortValue4_0_5

theorem case2PortKey4_0_5 : decide (((4,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem58)
#print axioms case2PortKey4_0_5

theorem case2PortValue4_0_6 : case2RowOk ((4,⟨1,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 4 case2BEntry62 case2PortBLookup62 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue4_0_0_batch).2).2).1))
#print axioms case2PortValue4_0_6

theorem case2PortKey4_0_6 : decide (((4,⟨1,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem62)
#print axioms case2PortKey4_0_6

theorem case2PortValue4_0_7 : case2RowOk ((4,⟨1,1,1,1,6,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 4 case2BEntry67 case2PortBLookup67 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue4_0_0_batch).2).2).2))
#print axioms case2PortValue4_0_7

theorem case2PortKey4_0_7 : decide (((4,⟨1,1,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem67)
#print axioms case2PortKey4_0_7

theorem case2PortValues4Part0 : case2R4Part0.all case2RowOk = true := by
  simp only [case2R4Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue4_0_0, case2PortValue4_0_1, case2PortValue4_0_2, case2PortValue4_0_3, case2PortValue4_0_4, case2PortValue4_0_5, case2PortValue4_0_6, case2PortValue4_0_7]
#print axioms case2PortValues4Part0

theorem case2PortKeys4Part0 : case2R4Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R4Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey4_0_0, case2PortKey4_0_1, case2PortKey4_0_2, case2PortKey4_0_3, case2PortKey4_0_4, case2PortKey4_0_5, case2PortKey4_0_6, case2PortKey4_0_7, True.intro⟩
#print axioms case2PortKeys4Part0

private theorem case2PortValue4_1_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 4) case2BEntry54.2) && (sparseRow (case2LookupBlock case2BlockCache 4) case2BEntry56.2)) && ((sparseRow (case2LookupBlock case2BlockCache 4) case2BEntry59.2) && (sparseRow (case2LookupBlock case2BlockCache 4) case2BEntry63.2))) && (((sparseRow (case2LookupBlock case2BlockCache 4) case2BEntry68.2) && (sparseRow (case2LookupBlock case2BlockCache 4) case2BEntry60.2)) && ((sparseRow (case2LookupBlock case2BlockCache 4) case2BEntry64.2) && (sparseRow (case2LookupBlock case2BlockCache 4) case2BEntry69.2)))) = true := by decide +kernel

theorem case2PortValue4_1_0 : case2RowOk ((4,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 4 case2BEntry54 case2PortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue4_1_0_batch).1).1).1))
#print axioms case2PortValue4_1_0

theorem case2PortKey4_1_0 : decide (((4,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey4_1_0

theorem case2PortValue4_1_1 : case2RowOk ((4,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 4 case2BEntry56 case2PortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue4_1_0_batch).1).1).2))
#print axioms case2PortValue4_1_1

theorem case2PortKey4_1_1 : decide (((4,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem56)
#print axioms case2PortKey4_1_1

theorem case2PortValue4_1_2 : case2RowOk ((4,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 4 case2BEntry59 case2PortBLookup59 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue4_1_0_batch).1).2).1))
#print axioms case2PortValue4_1_2

theorem case2PortKey4_1_2 : decide (((4,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem59)
#print axioms case2PortKey4_1_2

theorem case2PortValue4_1_3 : case2RowOk ((4,⟨1,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 4 case2BEntry63 case2PortBLookup63 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue4_1_0_batch).1).2).2))
#print axioms case2PortValue4_1_3

theorem case2PortKey4_1_3 : decide (((4,⟨1,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem63)
#print axioms case2PortKey4_1_3

theorem case2PortValue4_1_4 : case2RowOk ((4,⟨1,1,1,1,4,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 4 case2BEntry68 case2PortBLookup68 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue4_1_0_batch).2).1).1))
#print axioms case2PortValue4_1_4

theorem case2PortKey4_1_4 : decide (((4,⟨1,1,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem68)
#print axioms case2PortKey4_1_4

theorem case2PortValue4_1_5 : case2RowOk ((4,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 4 case2BEntry60 case2PortBLookup60 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue4_1_0_batch).2).1).2))
#print axioms case2PortValue4_1_5

theorem case2PortKey4_1_5 : decide (((4,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem60)
#print axioms case2PortKey4_1_5

theorem case2PortValue4_1_6 : case2RowOk ((4,⟨1,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 4 case2BEntry64 case2PortBLookup64 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue4_1_0_batch).2).2).1))
#print axioms case2PortValue4_1_6

theorem case2PortKey4_1_6 : decide (((4,⟨1,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem64)
#print axioms case2PortKey4_1_6

theorem case2PortValue4_1_7 : case2RowOk ((4,⟨1,1,1,1,2,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 4 case2BEntry69 case2PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue4_1_0_batch).2).2).2))
#print axioms case2PortValue4_1_7

theorem case2PortKey4_1_7 : decide (((4,⟨1,1,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem69)
#print axioms case2PortKey4_1_7

theorem case2PortValues4Part1 : case2R4Part1.all case2RowOk = true := by
  simp only [case2R4Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue4_1_0, case2PortValue4_1_1, case2PortValue4_1_2, case2PortValue4_1_3, case2PortValue4_1_4, case2PortValue4_1_5, case2PortValue4_1_6, case2PortValue4_1_7]
#print axioms case2PortValues4Part1

theorem case2PortKeys4Part1 : case2R4Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R4Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey4_1_0, case2PortKey4_1_1, case2PortKey4_1_2, case2PortKey4_1_3, case2PortKey4_1_4, case2PortKey4_1_5, case2PortKey4_1_6, case2PortKey4_1_7, True.intro⟩
#print axioms case2PortKeys4Part1

private theorem case2PortValue4_2_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 4) case2BEntry70.2) && (sparseRow (case2LookupBlock case2BlockCache 4) case2BEntry71.2)) && ((sparseRow (case2LookupBlock case2BlockCache 4) case2BEntry57.2) && (sparseRow (case2LookupBlock case2BlockCache 4) case2BEntry61.2))) && (((sparseRow (case2LookupBlock case2BlockCache 4) case2BEntry65.2) && (sparseRow (case2LookupBlock case2BlockCache 4) case2BEntry72.2)) && ((sparseRow (case2LookupBlock case2BlockCache 4) case2BEntry66.2) && (sparseRow (case2LookupBlock case2BlockCache 4) case2BEntry73.2)))) = true := by decide +kernel

theorem case2PortValue4_2_0 : case2RowOk ((4,⟨1,1,1,1,0,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 4 case2BEntry70 case2PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue4_2_0_batch).1).1).1))
#print axioms case2PortValue4_2_0

theorem case2PortKey4_2_0 : decide (((4,⟨1,1,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem70)
#print axioms case2PortKey4_2_0

theorem case2PortValue4_2_1 : case2RowOk ((4,⟨1,1,1,2,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 4 case2BEntry71 case2PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue4_2_0_batch).1).1).2))
#print axioms case2PortValue4_2_1

theorem case2PortKey4_2_1 : decide (((4,⟨1,1,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem71)
#print axioms case2PortKey4_2_1

theorem case2PortValue4_2_2 : case2RowOk ((4,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 4 case2BEntry57 case2PortBLookup57 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue4_2_0_batch).1).2).1))
#print axioms case2PortValue4_2_2

theorem case2PortKey4_2_2 : decide (((4,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem57)
#print axioms case2PortKey4_2_2

theorem case2PortValue4_2_3 : case2RowOk ((4,⟨1,1,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 4 case2BEntry61 case2PortBLookup61 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue4_2_0_batch).1).2).2))
#print axioms case2PortValue4_2_3

theorem case2PortKey4_2_3 : decide (((4,⟨1,1,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem61)
#print axioms case2PortKey4_2_3

theorem case2PortValue4_2_4 : case2RowOk ((4,⟨1,1,2,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 4 case2BEntry65 case2PortBLookup65 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue4_2_0_batch).2).1).1))
#print axioms case2PortValue4_2_4

theorem case2PortKey4_2_4 : decide (((4,⟨1,1,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem65)
#print axioms case2PortKey4_2_4

theorem case2PortValue4_2_5 : case2RowOk ((4,⟨1,1,2,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 4 case2BEntry72 case2PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue4_2_0_batch).2).1).2))
#print axioms case2PortValue4_2_5

theorem case2PortKey4_2_5 : decide (((4,⟨1,1,2,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem72)
#print axioms case2PortKey4_2_5

theorem case2PortValue4_2_6 : case2RowOk ((4,⟨1,1,2,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 4 case2BEntry66 case2PortBLookup66 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue4_2_0_batch).2).2).1))
#print axioms case2PortValue4_2_6

theorem case2PortKey4_2_6 : decide (((4,⟨1,1,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem66)
#print axioms case2PortKey4_2_6

theorem case2PortValue4_2_7 : case2RowOk ((4,⟨1,1,2,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 4 case2BEntry73 case2PortBLookup73 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue4_2_0_batch).2).2).2))
#print axioms case2PortValue4_2_7

theorem case2PortKey4_2_7 : decide (((4,⟨1,1,2,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem73)
#print axioms case2PortKey4_2_7

theorem case2PortValues4Part2 : case2R4Part2.all case2RowOk = true := by
  simp only [case2R4Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue4_2_0, case2PortValue4_2_1, case2PortValue4_2_2, case2PortValue4_2_3, case2PortValue4_2_4, case2PortValue4_2_5, case2PortValue4_2_6, case2PortValue4_2_7]
#print axioms case2PortValues4Part2

theorem case2PortKeys4Part2 : case2R4Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R4Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey4_2_0, case2PortKey4_2_1, case2PortKey4_2_2, case2PortKey4_2_3, case2PortKey4_2_4, case2PortKey4_2_5, case2PortKey4_2_6, case2PortKey4_2_7, True.intro⟩
#print axioms case2PortKeys4Part2

private theorem case2PortValue4_3_0_batch :
    (sparseRow (case2LookupBlock case2BlockCache 4) case2BEntry74.2) = true := by decide +kernel

theorem case2PortValue4_3_0 : case2RowOk ((4,⟨1,1,3,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 4 case2BEntry74 case2PortBLookup74 (decide_eq_true (sparseRow_zero case2PortValue4_3_0_batch))
#print axioms case2PortValue4_3_0

theorem case2PortKey4_3_0 : decide (((4,⟨1,1,3,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem74)
#print axioms case2PortKey4_3_0

theorem case2PortValues4Part3 : case2R4Part3.all case2RowOk = true := by
  simp only [case2R4Part3, List.all_cons, List.all_nil, Bool.true_and, case2PortValue4_3_0]
#print axioms case2PortValues4Part3

theorem case2PortKeys4Part3 : case2R4Part3.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R4Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey4_3_0, True.intro⟩
#print axioms case2PortKeys4Part3

theorem case2PortValues4 : case2R4.all case2RowOk = true := by
  simp only [case2R4, List.all_append, Bool.true_and, case2PortValues4Part0, case2PortValues4Part1, case2PortValues4Part2, case2PortValues4Part3]
#print axioms case2PortValues4

theorem case2PortKeys4 : case2R4.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R4, List.all_append, Bool.true_and, case2PortKeys4Part0, case2PortKeys4Part1, case2PortKeys4Part2, case2PortKeys4Part3]
#print axioms case2PortKeys4

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue5_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry51.2) && (sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry52.2)) && ((sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry53.2) && (sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry55.2))) && (((sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry58.2) && (sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry62.2)) && ((sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry67.2) && (sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry75.2)))) = true := by decide +kernel

theorem case2PortValue5_0_0 : case2RowOk ((5,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_0_0_batch).1).1).1))
#print axioms case2PortValue5_0_0

theorem case2PortKey5_0_0 : decide (((5,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey5_0_0

theorem case2PortValue5_0_1 : case2RowOk ((5,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry52 case2PortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_0_0_batch).1).1).2))
#print axioms case2PortValue5_0_1

theorem case2PortKey5_0_1 : decide (((5,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey5_0_1

theorem case2PortValue5_0_2 : case2RowOk ((5,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry53 case2PortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_0_0_batch).1).2).1))
#print axioms case2PortValue5_0_2

theorem case2PortKey5_0_2 : decide (((5,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey5_0_2

theorem case2PortValue5_0_3 : case2RowOk ((5,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry55 case2PortBLookup55 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_0_0_batch).1).2).2))
#print axioms case2PortValue5_0_3

theorem case2PortKey5_0_3 : decide (((5,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem55)
#print axioms case2PortKey5_0_3

theorem case2PortValue5_0_4 : case2RowOk ((5,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry58 case2PortBLookup58 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_0_0_batch).2).1).1))
#print axioms case2PortValue5_0_4

theorem case2PortKey5_0_4 : decide (((5,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem58)
#print axioms case2PortKey5_0_4

theorem case2PortValue5_0_5 : case2RowOk ((5,⟨1,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry62 case2PortBLookup62 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_0_0_batch).2).1).2))
#print axioms case2PortValue5_0_5

theorem case2PortKey5_0_5 : decide (((5,⟨1,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem62)
#print axioms case2PortKey5_0_5

theorem case2PortValue5_0_6 : case2RowOk ((5,⟨1,1,1,1,6,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry67 case2PortBLookup67 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_0_0_batch).2).2).1))
#print axioms case2PortValue5_0_6

theorem case2PortKey5_0_6 : decide (((5,⟨1,1,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem67)
#print axioms case2PortKey5_0_6

theorem case2PortValue5_0_7 : case2RowOk ((5,⟨1,1,1,1,7,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry75 case2PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_0_0_batch).2).2).2))
#print axioms case2PortValue5_0_7

theorem case2PortKey5_0_7 : decide (((5,⟨1,1,1,1,7,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem75)
#print axioms case2PortKey5_0_7

theorem case2PortValues5Part0 : case2R5Part0.all case2RowOk = true := by
  simp only [case2R5Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue5_0_0, case2PortValue5_0_1, case2PortValue5_0_2, case2PortValue5_0_3, case2PortValue5_0_4, case2PortValue5_0_5, case2PortValue5_0_6, case2PortValue5_0_7]
#print axioms case2PortValues5Part0

theorem case2PortKeys5Part0 : case2R5Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R5Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey5_0_0, case2PortKey5_0_1, case2PortKey5_0_2, case2PortKey5_0_3, case2PortKey5_0_4, case2PortKey5_0_5, case2PortKey5_0_6, case2PortKey5_0_7, True.intro⟩
#print axioms case2PortKeys5Part0

private theorem case2PortValue5_1_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry54.2) && (sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry56.2)) && ((sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry59.2) && (sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry63.2))) && (((sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry68.2) && (sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry76.2)) && ((sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry60.2) && (sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry64.2)))) = true := by decide +kernel

theorem case2PortValue5_1_0 : case2RowOk ((5,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry54 case2PortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_1_0_batch).1).1).1))
#print axioms case2PortValue5_1_0

theorem case2PortKey5_1_0 : decide (((5,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey5_1_0

theorem case2PortValue5_1_1 : case2RowOk ((5,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry56 case2PortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_1_0_batch).1).1).2))
#print axioms case2PortValue5_1_1

theorem case2PortKey5_1_1 : decide (((5,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem56)
#print axioms case2PortKey5_1_1

theorem case2PortValue5_1_2 : case2RowOk ((5,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry59 case2PortBLookup59 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_1_0_batch).1).2).1))
#print axioms case2PortValue5_1_2

theorem case2PortKey5_1_2 : decide (((5,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem59)
#print axioms case2PortKey5_1_2

theorem case2PortValue5_1_3 : case2RowOk ((5,⟨1,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry63 case2PortBLookup63 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_1_0_batch).1).2).2))
#print axioms case2PortValue5_1_3

theorem case2PortKey5_1_3 : decide (((5,⟨1,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem63)
#print axioms case2PortKey5_1_3

theorem case2PortValue5_1_4 : case2RowOk ((5,⟨1,1,1,1,4,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry68 case2PortBLookup68 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_1_0_batch).2).1).1))
#print axioms case2PortValue5_1_4

theorem case2PortKey5_1_4 : decide (((5,⟨1,1,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem68)
#print axioms case2PortKey5_1_4

theorem case2PortValue5_1_5 : case2RowOk ((5,⟨1,1,1,1,5,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry76 case2PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_1_0_batch).2).1).2))
#print axioms case2PortValue5_1_5

theorem case2PortKey5_1_5 : decide (((5,⟨1,1,1,1,5,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem76)
#print axioms case2PortKey5_1_5

theorem case2PortValue5_1_6 : case2RowOk ((5,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry60 case2PortBLookup60 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_1_0_batch).2).2).1))
#print axioms case2PortValue5_1_6

theorem case2PortKey5_1_6 : decide (((5,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem60)
#print axioms case2PortKey5_1_6

theorem case2PortValue5_1_7 : case2RowOk ((5,⟨1,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry64 case2PortBLookup64 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_1_0_batch).2).2).2))
#print axioms case2PortValue5_1_7

theorem case2PortKey5_1_7 : decide (((5,⟨1,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem64)
#print axioms case2PortKey5_1_7

theorem case2PortValues5Part1 : case2R5Part1.all case2RowOk = true := by
  simp only [case2R5Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue5_1_0, case2PortValue5_1_1, case2PortValue5_1_2, case2PortValue5_1_3, case2PortValue5_1_4, case2PortValue5_1_5, case2PortValue5_1_6, case2PortValue5_1_7]
#print axioms case2PortValues5Part1

theorem case2PortKeys5Part1 : case2R5Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R5Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey5_1_0, case2PortKey5_1_1, case2PortKey5_1_2, case2PortKey5_1_3, case2PortKey5_1_4, case2PortKey5_1_5, case2PortKey5_1_6, case2PortKey5_1_7, True.intro⟩
#print axioms case2PortKeys5Part1

private theorem case2PortValue5_2_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry69.2) && (sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry77.2)) && ((sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry70.2) && (sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry78.2))) && (((sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry71.2) && (sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry79.2)) && ((sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry80.2) && (sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry81.2)))) = true := by decide +kernel

theorem case2PortValue5_2_0 : case2RowOk ((5,⟨1,1,1,1,2,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry69 case2PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_2_0_batch).1).1).1))
#print axioms case2PortValue5_2_0

theorem case2PortKey5_2_0 : decide (((5,⟨1,1,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem69)
#print axioms case2PortKey5_2_0

theorem case2PortValue5_2_1 : case2RowOk ((5,⟨1,1,1,1,3,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry77 case2PortBLookup77 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_2_0_batch).1).1).2))
#print axioms case2PortValue5_2_1

theorem case2PortKey5_2_1 : decide (((5,⟨1,1,1,1,3,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem77)
#print axioms case2PortKey5_2_1

theorem case2PortValue5_2_2 : case2RowOk ((5,⟨1,1,1,1,0,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry70 case2PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_2_0_batch).1).2).1))
#print axioms case2PortValue5_2_2

theorem case2PortKey5_2_2 : decide (((5,⟨1,1,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem70)
#print axioms case2PortKey5_2_2

theorem case2PortValue5_2_3 : case2RowOk ((5,⟨1,1,1,1,1,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry78 case2PortBLookup78 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_2_0_batch).1).2).2))
#print axioms case2PortValue5_2_3

theorem case2PortKey5_2_3 : decide (((5,⟨1,1,1,1,1,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem78)
#print axioms case2PortKey5_2_3

theorem case2PortValue5_2_4 : case2RowOk ((5,⟨1,1,1,2,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry71 case2PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_2_0_batch).2).1).1))
#print axioms case2PortValue5_2_4

theorem case2PortKey5_2_4 : decide (((5,⟨1,1,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem71)
#print axioms case2PortKey5_2_4

theorem case2PortValue5_2_5 : case2RowOk ((5,⟨1,1,1,2,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry79 case2PortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_2_0_batch).2).1).2))
#print axioms case2PortValue5_2_5

theorem case2PortKey5_2_5 : decide (((5,⟨1,1,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem79)
#print axioms case2PortKey5_2_5

theorem case2PortValue5_2_6 : case2RowOk ((5,⟨1,1,1,2,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry80 case2PortBLookup80 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_2_0_batch).2).2).1))
#print axioms case2PortValue5_2_6

theorem case2PortKey5_2_6 : decide (((5,⟨1,1,1,2,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem80)
#print axioms case2PortKey5_2_6

theorem case2PortValue5_2_7 : case2RowOk ((5,⟨1,1,1,2,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry81 case2PortBLookup81 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_2_0_batch).2).2).2))
#print axioms case2PortValue5_2_7

theorem case2PortKey5_2_7 : decide (((5,⟨1,1,1,2,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem81)
#print axioms case2PortKey5_2_7

theorem case2PortValues5Part2 : case2R5Part2.all case2RowOk = true := by
  simp only [case2R5Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue5_2_0, case2PortValue5_2_1, case2PortValue5_2_2, case2PortValue5_2_3, case2PortValue5_2_4, case2PortValue5_2_5, case2PortValue5_2_6, case2PortValue5_2_7]
#print axioms case2PortValues5Part2

theorem case2PortKeys5Part2 : case2R5Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R5Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey5_2_0, case2PortKey5_2_1, case2PortKey5_2_2, case2PortKey5_2_3, case2PortKey5_2_4, case2PortKey5_2_5, case2PortKey5_2_6, case2PortKey5_2_7, True.intro⟩
#print axioms case2PortKeys5Part2

private theorem case2PortValue5_3_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry57.2) && (sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry61.2)) && ((sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry65.2) && (sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry72.2))) && (((sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry82.2) && (sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry66.2)) && ((sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry73.2) && (sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry83.2)))) = true := by decide +kernel

theorem case2PortValue5_3_0 : case2RowOk ((5,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry57 case2PortBLookup57 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_3_0_batch).1).1).1))
#print axioms case2PortValue5_3_0

theorem case2PortKey5_3_0 : decide (((5,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem57)
#print axioms case2PortKey5_3_0

theorem case2PortValue5_3_1 : case2RowOk ((5,⟨1,1,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry61 case2PortBLookup61 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_3_0_batch).1).1).2))
#print axioms case2PortValue5_3_1

theorem case2PortKey5_3_1 : decide (((5,⟨1,1,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem61)
#print axioms case2PortKey5_3_1

theorem case2PortValue5_3_2 : case2RowOk ((5,⟨1,1,2,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry65 case2PortBLookup65 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_3_0_batch).1).2).1))
#print axioms case2PortValue5_3_2

theorem case2PortKey5_3_2 : decide (((5,⟨1,1,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem65)
#print axioms case2PortKey5_3_2

theorem case2PortValue5_3_3 : case2RowOk ((5,⟨1,1,2,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry72 case2PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_3_0_batch).1).2).2))
#print axioms case2PortValue5_3_3

theorem case2PortKey5_3_3 : decide (((5,⟨1,1,2,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem72)
#print axioms case2PortKey5_3_3

theorem case2PortValue5_3_4 : case2RowOk ((5,⟨1,1,2,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry82 case2PortBLookup82 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_3_0_batch).2).1).1))
#print axioms case2PortValue5_3_4

theorem case2PortKey5_3_4 : decide (((5,⟨1,1,2,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem82)
#print axioms case2PortKey5_3_4

theorem case2PortValue5_3_5 : case2RowOk ((5,⟨1,1,2,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry66 case2PortBLookup66 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_3_0_batch).2).1).2))
#print axioms case2PortValue5_3_5

theorem case2PortKey5_3_5 : decide (((5,⟨1,1,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem66)
#print axioms case2PortKey5_3_5

theorem case2PortValue5_3_6 : case2RowOk ((5,⟨1,1,2,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry73 case2PortBLookup73 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_3_0_batch).2).2).1))
#print axioms case2PortValue5_3_6

theorem case2PortKey5_3_6 : decide (((5,⟨1,1,2,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem73)
#print axioms case2PortKey5_3_6

theorem case2PortValue5_3_7 : case2RowOk ((5,⟨1,1,2,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry83 case2PortBLookup83 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue5_3_0_batch).2).2).2))
#print axioms case2PortValue5_3_7

theorem case2PortKey5_3_7 : decide (((5,⟨1,1,2,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem83)
#print axioms case2PortKey5_3_7

theorem case2PortValues5Part3 : case2R5Part3.all case2RowOk = true := by
  simp only [case2R5Part3, List.all_cons, List.all_nil, Bool.true_and, case2PortValue5_3_0, case2PortValue5_3_1, case2PortValue5_3_2, case2PortValue5_3_3, case2PortValue5_3_4, case2PortValue5_3_5, case2PortValue5_3_6, case2PortValue5_3_7]
#print axioms case2PortValues5Part3

theorem case2PortKeys5Part3 : case2R5Part3.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R5Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey5_3_0, case2PortKey5_3_1, case2PortKey5_3_2, case2PortKey5_3_3, case2PortKey5_3_4, case2PortKey5_3_5, case2PortKey5_3_6, case2PortKey5_3_7, True.intro⟩
#print axioms case2PortKeys5Part3

private theorem case2PortValue5_4_0_batch :
    ((sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry84.2) && ((sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry74.2) && (sparseRow (case2LookupBlock case2BlockCache 5) case2BEntry85.2))) = true := by decide +kernel

theorem case2PortValue5_4_0 : case2RowOk ((5,⟨1,1,2,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry84 case2PortBLookup84 (decide_eq_true (sparseRow_zero (sparseRow_split case2PortValue5_4_0_batch).1))
#print axioms case2PortValue5_4_0

theorem case2PortKey5_4_0 : decide (((5,⟨1,1,2,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem84)
#print axioms case2PortKey5_4_0

theorem case2PortValue5_4_1 : case2RowOk ((5,⟨1,1,3,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry74 case2PortBLookup74 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue5_4_0_batch).2).1))
#print axioms case2PortValue5_4_1

theorem case2PortKey5_4_1 : decide (((5,⟨1,1,3,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem74)
#print axioms case2PortKey5_4_1

theorem case2PortValue5_4_2 : case2RowOk ((5,⟨1,1,3,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 5 case2BEntry85 case2PortBLookup85 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue5_4_0_batch).2).2))
#print axioms case2PortValue5_4_2

theorem case2PortKey5_4_2 : decide (((5,⟨1,1,3,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem85)
#print axioms case2PortKey5_4_2

theorem case2PortValues5Part4 : case2R5Part4.all case2RowOk = true := by
  simp only [case2R5Part4, List.all_cons, List.all_nil, Bool.true_and, case2PortValue5_4_0, case2PortValue5_4_1, case2PortValue5_4_2]
#print axioms case2PortValues5Part4

theorem case2PortKeys5Part4 : case2R5Part4.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R5Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey5_4_0, case2PortKey5_4_1, case2PortKey5_4_2, True.intro⟩
#print axioms case2PortKeys5Part4

theorem case2PortValues5 : case2R5.all case2RowOk = true := by
  simp only [case2R5, List.all_append, Bool.true_and, case2PortValues5Part0, case2PortValues5Part1, case2PortValues5Part2, case2PortValues5Part3, case2PortValues5Part4]
#print axioms case2PortValues5

theorem case2PortKeys5 : case2R5.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R5, List.all_append, Bool.true_and, case2PortKeys5Part0, case2PortKeys5Part1, case2PortKeys5Part2, case2PortKeys5Part3, case2PortKeys5Part4]
#print axioms case2PortKeys5

end Conjectures.Erdos.P931.FourThree
