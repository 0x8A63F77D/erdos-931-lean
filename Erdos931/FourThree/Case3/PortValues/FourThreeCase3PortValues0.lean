module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue0_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry0.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry1.2)) && ((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry2.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry3.2))) && (((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry4.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry5.2)) && ((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry6.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry7.2)))) = true := by decide +kernel

theorem case3PortValue0_0_0 : case3RowOk ((0,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_0_0_batch).1).1).1))
#print axioms case3PortValue0_0_0

theorem case3PortKey0_0_0 : decide (((0,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey0_0_0

theorem case3PortValue0_0_1 : case3RowOk ((0,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry1 case3PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_0_0_batch).1).1).2))
#print axioms case3PortValue0_0_1

theorem case3PortKey0_0_1 : decide (((0,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey0_0_1

theorem case3PortValue0_0_2 : case3RowOk ((0,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry2 case3PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_0_0_batch).1).2).1))
#print axioms case3PortValue0_0_2

theorem case3PortKey0_0_2 : decide (((0,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey0_0_2

theorem case3PortValue0_0_3 : case3RowOk ((0,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry3 case3PortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_0_0_batch).1).2).2))
#print axioms case3PortValue0_0_3

theorem case3PortKey0_0_3 : decide (((0,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey0_0_3

theorem case3PortValue0_0_4 : case3RowOk ((0,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry4 case3PortBLookup4 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_0_0_batch).2).1).1))
#print axioms case3PortValue0_0_4

theorem case3PortKey0_0_4 : decide (((0,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem4)
#print axioms case3PortKey0_0_4

theorem case3PortValue0_0_5 : case3RowOk ((0,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry5 case3PortBLookup5 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_0_0_batch).2).1).2))
#print axioms case3PortValue0_0_5

theorem case3PortKey0_0_5 : decide (((0,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem5)
#print axioms case3PortKey0_0_5

theorem case3PortValue0_0_6 : case3RowOk ((0,⟨1,0,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry6 case3PortBLookup6 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_0_0_batch).2).2).1))
#print axioms case3PortValue0_0_6

theorem case3PortKey0_0_6 : decide (((0,⟨1,0,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem6)
#print axioms case3PortKey0_0_6

theorem case3PortValue0_0_7 : case3RowOk ((0,⟨1,0,1,1,7,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry7 case3PortBLookup7 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_0_0_batch).2).2).2))
#print axioms case3PortValue0_0_7

theorem case3PortKey0_0_7 : decide (((0,⟨1,0,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem7)
#print axioms case3PortKey0_0_7

theorem case3PortValues0Part0 : case3R0Part0.all case3RowOk = true := by
  simp only [case3R0Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue0_0_0, case3PortValue0_0_1, case3PortValue0_0_2, case3PortValue0_0_3, case3PortValue0_0_4, case3PortValue0_0_5, case3PortValue0_0_6, case3PortValue0_0_7]
#print axioms case3PortValues0Part0

theorem case3PortKeys0Part0 : case3R0Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R0Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey0_0_0, case3PortKey0_0_1, case3PortKey0_0_2, case3PortKey0_0_3, case3PortKey0_0_4, case3PortKey0_0_5, case3PortKey0_0_6, case3PortKey0_0_7, True.intro⟩
#print axioms case3PortKeys0Part0

private theorem case3PortValue0_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry8.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry9.2)) && ((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry10.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry11.2))) && (((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry12.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry13.2)) && ((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry14.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry15.2)))) = true := by decide +kernel

theorem case3PortValue0_1_0 : case3RowOk ((0,⟨1,0,1,1,8,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry8 case3PortBLookup8 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_1_0_batch).1).1).1))
#print axioms case3PortValue0_1_0

theorem case3PortKey0_1_0 : decide (((0,⟨1,0,1,1,8,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem8)
#print axioms case3PortKey0_1_0

theorem case3PortValue0_1_1 : case3RowOk ((0,⟨1,0,1,1,9,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry9 case3PortBLookup9 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_1_0_batch).1).1).2))
#print axioms case3PortValue0_1_1

theorem case3PortKey0_1_1 : decide (((0,⟨1,0,1,1,9,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem9)
#print axioms case3PortKey0_1_1

theorem case3PortValue0_1_2 : case3RowOk ((0,⟨1,0,1,1,10,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry10 case3PortBLookup10 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_1_0_batch).1).2).1))
#print axioms case3PortValue0_1_2

theorem case3PortKey0_1_2 : decide (((0,⟨1,0,1,1,10,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem10)
#print axioms case3PortKey0_1_2

theorem case3PortValue0_1_3 : case3RowOk ((0,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry11 case3PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_1_0_batch).1).2).2))
#print axioms case3PortValue0_1_3

theorem case3PortKey0_1_3 : decide (((0,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey0_1_3

theorem case3PortValue0_1_4 : case3RowOk ((0,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry12 case3PortBLookup12 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_1_0_batch).2).1).1))
#print axioms case3PortValue0_1_4

theorem case3PortKey0_1_4 : decide (((0,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey0_1_4

theorem case3PortValue0_1_5 : case3RowOk ((0,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry13 case3PortBLookup13 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_1_0_batch).2).1).2))
#print axioms case3PortValue0_1_5

theorem case3PortKey0_1_5 : decide (((0,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem13)
#print axioms case3PortKey0_1_5

theorem case3PortValue0_1_6 : case3RowOk ((0,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry14 case3PortBLookup14 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_1_0_batch).2).2).1))
#print axioms case3PortValue0_1_6

theorem case3PortKey0_1_6 : decide (((0,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem14)
#print axioms case3PortKey0_1_6

theorem case3PortValue0_1_7 : case3RowOk ((0,⟨1,0,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry15 case3PortBLookup15 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_1_0_batch).2).2).2))
#print axioms case3PortValue0_1_7

theorem case3PortKey0_1_7 : decide (((0,⟨1,0,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem15)
#print axioms case3PortKey0_1_7

theorem case3PortValues0Part1 : case3R0Part1.all case3RowOk = true := by
  simp only [case3R0Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue0_1_0, case3PortValue0_1_1, case3PortValue0_1_2, case3PortValue0_1_3, case3PortValue0_1_4, case3PortValue0_1_5, case3PortValue0_1_6, case3PortValue0_1_7]
#print axioms case3PortValues0Part1

theorem case3PortKeys0Part1 : case3R0Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R0Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey0_1_0, case3PortKey0_1_1, case3PortKey0_1_2, case3PortKey0_1_3, case3PortKey0_1_4, case3PortKey0_1_5, case3PortKey0_1_6, case3PortKey0_1_7, True.intro⟩
#print axioms case3PortKeys0Part1

private theorem case3PortValue0_2_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry16.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry17.2)) && ((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry18.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry19.2))) && (((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry20.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry21.2)) && ((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry22.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry23.2)))) = true := by decide +kernel

theorem case3PortValue0_2_0 : case3RowOk ((0,⟨1,0,1,1,5,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry16 case3PortBLookup16 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_2_0_batch).1).1).1))
#print axioms case3PortValue0_2_0

theorem case3PortKey0_2_0 : decide (((0,⟨1,0,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem16)
#print axioms case3PortKey0_2_0

theorem case3PortValue0_2_1 : case3RowOk ((0,⟨1,0,1,1,6,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry17 case3PortBLookup17 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_2_0_batch).1).1).2))
#print axioms case3PortValue0_2_1

theorem case3PortKey0_2_1 : decide (((0,⟨1,0,1,1,6,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem17)
#print axioms case3PortKey0_2_1

theorem case3PortValue0_2_2 : case3RowOk ((0,⟨1,0,1,1,7,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry18 case3PortBLookup18 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_2_0_batch).1).2).1))
#print axioms case3PortValue0_2_2

theorem case3PortKey0_2_2 : decide (((0,⟨1,0,1,1,7,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem18)
#print axioms case3PortKey0_2_2

theorem case3PortValue0_2_3 : case3RowOk ((0,⟨1,0,1,1,8,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry19 case3PortBLookup19 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_2_0_batch).1).2).2))
#print axioms case3PortValue0_2_3

theorem case3PortKey0_2_3 : decide (((0,⟨1,0,1,1,8,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem19)
#print axioms case3PortKey0_2_3

theorem case3PortValue0_2_4 : case3RowOk ((0,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry20 case3PortBLookup20 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_2_0_batch).2).1).1))
#print axioms case3PortValue0_2_4

theorem case3PortKey0_2_4 : decide (((0,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem20)
#print axioms case3PortKey0_2_4

theorem case3PortValue0_2_5 : case3RowOk ((0,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry21 case3PortBLookup21 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_2_0_batch).2).1).2))
#print axioms case3PortValue0_2_5

theorem case3PortKey0_2_5 : decide (((0,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem21)
#print axioms case3PortKey0_2_5

theorem case3PortValue0_2_6 : case3RowOk ((0,⟨1,0,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry22 case3PortBLookup22 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_2_0_batch).2).2).1))
#print axioms case3PortValue0_2_6

theorem case3PortKey0_2_6 : decide (((0,⟨1,0,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem22)
#print axioms case3PortKey0_2_6

theorem case3PortValue0_2_7 : case3RowOk ((0,⟨1,0,1,1,3,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry23 case3PortBLookup23 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_2_0_batch).2).2).2))
#print axioms case3PortValue0_2_7

theorem case3PortKey0_2_7 : decide (((0,⟨1,0,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem23)
#print axioms case3PortKey0_2_7

theorem case3PortValues0Part2 : case3R0Part2.all case3RowOk = true := by
  simp only [case3R0Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue0_2_0, case3PortValue0_2_1, case3PortValue0_2_2, case3PortValue0_2_3, case3PortValue0_2_4, case3PortValue0_2_5, case3PortValue0_2_6, case3PortValue0_2_7]
#print axioms case3PortValues0Part2

theorem case3PortKeys0Part2 : case3R0Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R0Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey0_2_0, case3PortKey0_2_1, case3PortKey0_2_2, case3PortKey0_2_3, case3PortKey0_2_4, case3PortKey0_2_5, case3PortKey0_2_6, case3PortKey0_2_7, True.intro⟩
#print axioms case3PortKeys0Part2

private theorem case3PortValue0_3_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry24.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry25.2)) && ((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry26.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry27.2))) && (((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry28.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry29.2)) && ((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry30.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry31.2)))) = true := by decide +kernel

theorem case3PortValue0_3_0 : case3RowOk ((0,⟨1,0,1,1,4,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry24 case3PortBLookup24 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_3_0_batch).1).1).1))
#print axioms case3PortValue0_3_0

theorem case3PortKey0_3_0 : decide (((0,⟨1,0,1,1,4,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem24)
#print axioms case3PortKey0_3_0

theorem case3PortValue0_3_1 : case3RowOk ((0,⟨1,0,1,1,5,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry25 case3PortBLookup25 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_3_0_batch).1).1).2))
#print axioms case3PortValue0_3_1

theorem case3PortKey0_3_1 : decide (((0,⟨1,0,1,1,5,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem25)
#print axioms case3PortKey0_3_1

theorem case3PortValue0_3_2 : case3RowOk ((0,⟨1,0,1,1,6,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry26 case3PortBLookup26 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_3_0_batch).1).2).1))
#print axioms case3PortValue0_3_2

theorem case3PortKey0_3_2 : decide (((0,⟨1,0,1,1,6,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem26)
#print axioms case3PortKey0_3_2

theorem case3PortValue0_3_3 : case3RowOk ((0,⟨1,0,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry27 case3PortBLookup27 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_3_0_batch).1).2).2))
#print axioms case3PortValue0_3_3

theorem case3PortKey0_3_3 : decide (((0,⟨1,0,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem27)
#print axioms case3PortKey0_3_3

theorem case3PortValue0_3_4 : case3RowOk ((0,⟨1,0,1,1,1,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry28 case3PortBLookup28 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_3_0_batch).2).1).1))
#print axioms case3PortValue0_3_4

theorem case3PortKey0_3_4 : decide (((0,⟨1,0,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem28)
#print axioms case3PortKey0_3_4

theorem case3PortValue0_3_5 : case3RowOk ((0,⟨1,0,1,1,2,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry29 case3PortBLookup29 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_3_0_batch).2).1).2))
#print axioms case3PortValue0_3_5

theorem case3PortKey0_3_5 : decide (((0,⟨1,0,1,1,2,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem29)
#print axioms case3PortKey0_3_5

theorem case3PortValue0_3_6 : case3RowOk ((0,⟨1,0,1,1,3,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry30 case3PortBLookup30 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_3_0_batch).2).2).1))
#print axioms case3PortValue0_3_6

theorem case3PortKey0_3_6 : decide (((0,⟨1,0,1,1,3,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem30)
#print axioms case3PortKey0_3_6

theorem case3PortValue0_3_7 : case3RowOk ((0,⟨1,0,1,1,4,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry31 case3PortBLookup31 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_3_0_batch).2).2).2))
#print axioms case3PortValue0_3_7

theorem case3PortKey0_3_7 : decide (((0,⟨1,0,1,1,4,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem31)
#print axioms case3PortKey0_3_7

theorem case3PortValues0Part3 : case3R0Part3.all case3RowOk = true := by
  simp only [case3R0Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue0_3_0, case3PortValue0_3_1, case3PortValue0_3_2, case3PortValue0_3_3, case3PortValue0_3_4, case3PortValue0_3_5, case3PortValue0_3_6, case3PortValue0_3_7]
#print axioms case3PortValues0Part3

theorem case3PortKeys0Part3 : case3R0Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R0Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey0_3_0, case3PortKey0_3_1, case3PortKey0_3_2, case3PortKey0_3_3, case3PortKey0_3_4, case3PortKey0_3_5, case3PortKey0_3_6, case3PortKey0_3_7, True.intro⟩
#print axioms case3PortKeys0Part3

private theorem case3PortValue0_4_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry32.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry33.2)) && ((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry34.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry35.2))) && (((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry36.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry37.2)) && ((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry38.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry39.2)))) = true := by decide +kernel

theorem case3PortValue0_4_0 : case3RowOk ((0,⟨1,0,1,1,0,4⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry32 case3PortBLookup32 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_4_0_batch).1).1).1))
#print axioms case3PortValue0_4_0

theorem case3PortKey0_4_0 : decide (((0,⟨1,0,1,1,0,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem32)
#print axioms case3PortKey0_4_0

theorem case3PortValue0_4_1 : case3RowOk ((0,⟨1,0,1,1,1,4⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry33 case3PortBLookup33 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_4_0_batch).1).1).2))
#print axioms case3PortValue0_4_1

theorem case3PortKey0_4_1 : decide (((0,⟨1,0,1,1,1,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem33)
#print axioms case3PortKey0_4_1

theorem case3PortValue0_4_2 : case3RowOk ((0,⟨1,0,1,1,2,4⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry34 case3PortBLookup34 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_4_0_batch).1).2).1))
#print axioms case3PortValue0_4_2

theorem case3PortKey0_4_2 : decide (((0,⟨1,0,1,1,2,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem34)
#print axioms case3PortKey0_4_2

theorem case3PortValue0_4_3 : case3RowOk ((0,⟨1,0,1,1,0,5⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry35 case3PortBLookup35 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_4_0_batch).1).2).2))
#print axioms case3PortValue0_4_3

theorem case3PortKey0_4_3 : decide (((0,⟨1,0,1,1,0,5⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem35)
#print axioms case3PortKey0_4_3

theorem case3PortValue0_4_4 : case3RowOk ((0,⟨1,0,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry36 case3PortBLookup36 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_4_0_batch).2).1).1))
#print axioms case3PortValue0_4_4

theorem case3PortKey0_4_4 : decide (((0,⟨1,0,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem36)
#print axioms case3PortKey0_4_4

theorem case3PortValue0_4_5 : case3RowOk ((0,⟨1,0,1,2,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry37 case3PortBLookup37 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_4_0_batch).2).1).2))
#print axioms case3PortValue0_4_5

theorem case3PortKey0_4_5 : decide (((0,⟨1,0,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem37)
#print axioms case3PortKey0_4_5

theorem case3PortValue0_4_6 : case3RowOk ((0,⟨1,0,1,2,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry38 case3PortBLookup38 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_4_0_batch).2).2).1))
#print axioms case3PortValue0_4_6

theorem case3PortKey0_4_6 : decide (((0,⟨1,0,1,2,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem38)
#print axioms case3PortKey0_4_6

theorem case3PortValue0_4_7 : case3RowOk ((0,⟨1,0,1,2,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry39 case3PortBLookup39 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_4_0_batch).2).2).2))
#print axioms case3PortValue0_4_7

theorem case3PortKey0_4_7 : decide (((0,⟨1,0,1,2,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem39)
#print axioms case3PortKey0_4_7

theorem case3PortValues0Part4 : case3R0Part4.all case3RowOk = true := by
  simp only [case3R0Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue0_4_0, case3PortValue0_4_1, case3PortValue0_4_2, case3PortValue0_4_3, case3PortValue0_4_4, case3PortValue0_4_5, case3PortValue0_4_6, case3PortValue0_4_7]
#print axioms case3PortValues0Part4

theorem case3PortKeys0Part4 : case3R0Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R0Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey0_4_0, case3PortKey0_4_1, case3PortKey0_4_2, case3PortKey0_4_3, case3PortKey0_4_4, case3PortKey0_4_5, case3PortKey0_4_6, case3PortKey0_4_7, True.intro⟩
#print axioms case3PortKeys0Part4

private theorem case3PortValue0_5_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry40.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry41.2)) && ((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry42.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry43.2))) && (((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry44.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry45.2)) && ((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry46.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry47.2)))) = true := by decide +kernel

theorem case3PortValue0_5_0 : case3RowOk ((0,⟨1,0,1,2,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry40 case3PortBLookup40 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_5_0_batch).1).1).1))
#print axioms case3PortValue0_5_0

theorem case3PortKey0_5_0 : decide (((0,⟨1,0,1,2,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem40)
#print axioms case3PortKey0_5_0

theorem case3PortValue0_5_1 : case3RowOk ((0,⟨1,0,1,2,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry41 case3PortBLookup41 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_5_0_batch).1).1).2))
#print axioms case3PortValue0_5_1

theorem case3PortKey0_5_1 : decide (((0,⟨1,0,1,2,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem41)
#print axioms case3PortKey0_5_1

theorem case3PortValue0_5_2 : case3RowOk ((0,⟨1,0,1,2,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry42 case3PortBLookup42 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_5_0_batch).1).2).1))
#print axioms case3PortValue0_5_2

theorem case3PortKey0_5_2 : decide (((0,⟨1,0,1,2,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem42)
#print axioms case3PortKey0_5_2

theorem case3PortValue0_5_3 : case3RowOk ((0,⟨1,0,1,2,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry43 case3PortBLookup43 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_5_0_batch).1).2).2))
#print axioms case3PortValue0_5_3

theorem case3PortKey0_5_3 : decide (((0,⟨1,0,1,2,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem43)
#print axioms case3PortKey0_5_3

theorem case3PortValue0_5_4 : case3RowOk ((0,⟨1,0,1,2,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry44 case3PortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_5_0_batch).2).1).1))
#print axioms case3PortValue0_5_4

theorem case3PortKey0_5_4 : decide (((0,⟨1,0,1,2,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem44)
#print axioms case3PortKey0_5_4

theorem case3PortValue0_5_5 : case3RowOk ((0,⟨1,0,1,2,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry45 case3PortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_5_0_batch).2).1).2))
#print axioms case3PortValue0_5_5

theorem case3PortKey0_5_5 : decide (((0,⟨1,0,1,2,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem45)
#print axioms case3PortKey0_5_5

theorem case3PortValue0_5_6 : case3RowOk ((0,⟨1,0,1,2,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry46 case3PortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_5_0_batch).2).2).1))
#print axioms case3PortValue0_5_6

theorem case3PortKey0_5_6 : decide (((0,⟨1,0,1,2,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem46)
#print axioms case3PortKey0_5_6

theorem case3PortValue0_5_7 : case3RowOk ((0,⟨1,0,1,2,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry47 case3PortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_5_0_batch).2).2).2))
#print axioms case3PortValue0_5_7

theorem case3PortKey0_5_7 : decide (((0,⟨1,0,1,2,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem47)
#print axioms case3PortKey0_5_7

theorem case3PortValues0Part5 : case3R0Part5.all case3RowOk = true := by
  simp only [case3R0Part5, List.all_cons, List.all_nil, Bool.true_and, case3PortValue0_5_0, case3PortValue0_5_1, case3PortValue0_5_2, case3PortValue0_5_3, case3PortValue0_5_4, case3PortValue0_5_5, case3PortValue0_5_6, case3PortValue0_5_7]
#print axioms case3PortValues0Part5

theorem case3PortKeys0Part5 : case3R0Part5.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R0Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey0_5_0, case3PortKey0_5_1, case3PortKey0_5_2, case3PortKey0_5_3, case3PortKey0_5_4, case3PortKey0_5_5, case3PortKey0_5_6, case3PortKey0_5_7, True.intro⟩
#print axioms case3PortKeys0Part5

private theorem case3PortValue0_6_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry48.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry49.2)) && ((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry50.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry51.2))) && (((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry52.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry53.2)) && ((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry54.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry55.2)))) = true := by decide +kernel

theorem case3PortValue0_6_0 : case3RowOk ((0,⟨1,0,1,3,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry48 case3PortBLookup48 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_6_0_batch).1).1).1))
#print axioms case3PortValue0_6_0

theorem case3PortKey0_6_0 : decide (((0,⟨1,0,1,3,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem48)
#print axioms case3PortKey0_6_0

theorem case3PortValue0_6_1 : case3RowOk ((0,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry49 case3PortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_6_0_batch).1).1).2))
#print axioms case3PortValue0_6_1

theorem case3PortKey0_6_1 : decide (((0,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem49)
#print axioms case3PortKey0_6_1

theorem case3PortValue0_6_2 : case3RowOk ((0,⟨1,0,2,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry50 case3PortBLookup50 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_6_0_batch).1).2).1))
#print axioms case3PortValue0_6_2

theorem case3PortKey0_6_2 : decide (((0,⟨1,0,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem50)
#print axioms case3PortKey0_6_2

theorem case3PortValue0_6_3 : case3RowOk ((0,⟨1,0,2,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry51 case3PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_6_0_batch).1).2).2))
#print axioms case3PortValue0_6_3

theorem case3PortKey0_6_3 : decide (((0,⟨1,0,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem51)
#print axioms case3PortKey0_6_3

theorem case3PortValue0_6_4 : case3RowOk ((0,⟨1,0,2,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry52 case3PortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_6_0_batch).2).1).1))
#print axioms case3PortValue0_6_4

theorem case3PortKey0_6_4 : decide (((0,⟨1,0,2,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem52)
#print axioms case3PortKey0_6_4

theorem case3PortValue0_6_5 : case3RowOk ((0,⟨1,0,2,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry53 case3PortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_6_0_batch).2).1).2))
#print axioms case3PortValue0_6_5

theorem case3PortKey0_6_5 : decide (((0,⟨1,0,2,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem53)
#print axioms case3PortKey0_6_5

theorem case3PortValue0_6_6 : case3RowOk ((0,⟨1,0,2,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry54 case3PortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_6_0_batch).2).2).1))
#print axioms case3PortValue0_6_6

theorem case3PortKey0_6_6 : decide (((0,⟨1,0,2,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem54)
#print axioms case3PortKey0_6_6

theorem case3PortValue0_6_7 : case3RowOk ((0,⟨1,0,2,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry55 case3PortBLookup55 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_6_0_batch).2).2).2))
#print axioms case3PortValue0_6_7

theorem case3PortKey0_6_7 : decide (((0,⟨1,0,2,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem55)
#print axioms case3PortKey0_6_7

theorem case3PortValues0Part6 : case3R0Part6.all case3RowOk = true := by
  simp only [case3R0Part6, List.all_cons, List.all_nil, Bool.true_and, case3PortValue0_6_0, case3PortValue0_6_1, case3PortValue0_6_2, case3PortValue0_6_3, case3PortValue0_6_4, case3PortValue0_6_5, case3PortValue0_6_6, case3PortValue0_6_7]
#print axioms case3PortValues0Part6

theorem case3PortKeys0Part6 : case3R0Part6.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R0Part6, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey0_6_0, case3PortKey0_6_1, case3PortKey0_6_2, case3PortKey0_6_3, case3PortKey0_6_4, case3PortKey0_6_5, case3PortKey0_6_6, case3PortKey0_6_7, True.intro⟩
#print axioms case3PortKeys0Part6

private theorem case3PortValue0_7_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry56.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry57.2)) && ((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry58.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry59.2))) && (((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry60.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry61.2)) && ((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry62.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry63.2)))) = true := by decide +kernel

theorem case3PortValue0_7_0 : case3RowOk ((0,⟨1,0,2,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry56 case3PortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_7_0_batch).1).1).1))
#print axioms case3PortValue0_7_0

theorem case3PortKey0_7_0 : decide (((0,⟨1,0,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem56)
#print axioms case3PortKey0_7_0

theorem case3PortValue0_7_1 : case3RowOk ((0,⟨1,0,2,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry57 case3PortBLookup57 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_7_0_batch).1).1).2))
#print axioms case3PortValue0_7_1

theorem case3PortKey0_7_1 : decide (((0,⟨1,0,2,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem57)
#print axioms case3PortKey0_7_1

theorem case3PortValue0_7_2 : case3RowOk ((0,⟨1,0,2,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry58 case3PortBLookup58 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_7_0_batch).1).2).1))
#print axioms case3PortValue0_7_2

theorem case3PortKey0_7_2 : decide (((0,⟨1,0,2,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem58)
#print axioms case3PortKey0_7_2

theorem case3PortValue0_7_3 : case3RowOk ((0,⟨1,0,2,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry59 case3PortBLookup59 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_7_0_batch).1).2).2))
#print axioms case3PortValue0_7_3

theorem case3PortKey0_7_3 : decide (((0,⟨1,0,2,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem59)
#print axioms case3PortKey0_7_3

theorem case3PortValue0_7_4 : case3RowOk ((0,⟨1,0,2,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry60 case3PortBLookup60 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_7_0_batch).2).1).1))
#print axioms case3PortValue0_7_4

theorem case3PortKey0_7_4 : decide (((0,⟨1,0,2,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem60)
#print axioms case3PortKey0_7_4

theorem case3PortValue0_7_5 : case3RowOk ((0,⟨1,0,2,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry61 case3PortBLookup61 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_7_0_batch).2).1).2))
#print axioms case3PortValue0_7_5

theorem case3PortKey0_7_5 : decide (((0,⟨1,0,2,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem61)
#print axioms case3PortKey0_7_5

theorem case3PortValue0_7_6 : case3RowOk ((0,⟨1,0,2,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry62 case3PortBLookup62 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_7_0_batch).2).2).1))
#print axioms case3PortValue0_7_6

theorem case3PortKey0_7_6 : decide (((0,⟨1,0,2,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem62)
#print axioms case3PortKey0_7_6

theorem case3PortValue0_7_7 : case3RowOk ((0,⟨1,0,2,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry63 case3PortBLookup63 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_7_0_batch).2).2).2))
#print axioms case3PortValue0_7_7

theorem case3PortKey0_7_7 : decide (((0,⟨1,0,2,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem63)
#print axioms case3PortKey0_7_7

theorem case3PortValues0Part7 : case3R0Part7.all case3RowOk = true := by
  simp only [case3R0Part7, List.all_cons, List.all_nil, Bool.true_and, case3PortValue0_7_0, case3PortValue0_7_1, case3PortValue0_7_2, case3PortValue0_7_3, case3PortValue0_7_4, case3PortValue0_7_5, case3PortValue0_7_6, case3PortValue0_7_7]
#print axioms case3PortValues0Part7

theorem case3PortKeys0Part7 : case3R0Part7.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R0Part7, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey0_7_0, case3PortKey0_7_1, case3PortKey0_7_2, case3PortKey0_7_3, case3PortKey0_7_4, case3PortKey0_7_5, case3PortKey0_7_6, case3PortKey0_7_7, True.intro⟩
#print axioms case3PortKeys0Part7

private theorem case3PortValue0_8_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry64.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry65.2)) && ((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry66.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry67.2))) && (((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry68.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry69.2)) && ((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry70.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry71.2)))) = true := by decide +kernel

theorem case3PortValue0_8_0 : case3RowOk ((0,⟨1,0,2,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry64 case3PortBLookup64 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_8_0_batch).1).1).1))
#print axioms case3PortValue0_8_0

theorem case3PortKey0_8_0 : decide (((0,⟨1,0,2,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem64)
#print axioms case3PortKey0_8_0

theorem case3PortValue0_8_1 : case3RowOk ((0,⟨1,0,3,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry65 case3PortBLookup65 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_8_0_batch).1).1).2))
#print axioms case3PortValue0_8_1

theorem case3PortKey0_8_1 : decide (((0,⟨1,0,3,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem65)
#print axioms case3PortKey0_8_1

theorem case3PortValue0_8_2 : case3RowOk ((0,⟨1,0,3,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry66 case3PortBLookup66 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_8_0_batch).1).2).1))
#print axioms case3PortValue0_8_2

theorem case3PortKey0_8_2 : decide (((0,⟨1,0,3,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem66)
#print axioms case3PortKey0_8_2

theorem case3PortValue0_8_3 : case3RowOk ((0,⟨1,0,3,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry67 case3PortBLookup67 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_8_0_batch).1).2).2))
#print axioms case3PortValue0_8_3

theorem case3PortKey0_8_3 : decide (((0,⟨1,0,3,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem67)
#print axioms case3PortKey0_8_3

theorem case3PortValue0_8_4 : case3RowOk ((0,⟨1,0,3,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry68 case3PortBLookup68 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_8_0_batch).2).1).1))
#print axioms case3PortValue0_8_4

theorem case3PortKey0_8_4 : decide (((0,⟨1,0,3,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem68)
#print axioms case3PortKey0_8_4

theorem case3PortValue0_8_5 : case3RowOk ((0,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_8_0_batch).2).1).2))
#print axioms case3PortValue0_8_5

theorem case3PortKey0_8_5 : decide (((0,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey0_8_5

theorem case3PortValue0_8_6 : case3RowOk ((0,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_8_0_batch).2).2).1))
#print axioms case3PortValue0_8_6

theorem case3PortKey0_8_6 : decide (((0,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey0_8_6

theorem case3PortValue0_8_7 : case3RowOk ((0,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_8_0_batch).2).2).2))
#print axioms case3PortValue0_8_7

theorem case3PortKey0_8_7 : decide (((0,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey0_8_7

theorem case3PortValues0Part8 : case3R0Part8.all case3RowOk = true := by
  simp only [case3R0Part8, List.all_cons, List.all_nil, Bool.true_and, case3PortValue0_8_0, case3PortValue0_8_1, case3PortValue0_8_2, case3PortValue0_8_3, case3PortValue0_8_4, case3PortValue0_8_5, case3PortValue0_8_6, case3PortValue0_8_7]
#print axioms case3PortValues0Part8

theorem case3PortKeys0Part8 : case3R0Part8.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R0Part8, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey0_8_0, case3PortKey0_8_1, case3PortKey0_8_2, case3PortKey0_8_3, case3PortKey0_8_4, case3PortKey0_8_5, case3PortKey0_8_6, case3PortKey0_8_7, True.intro⟩
#print axioms case3PortKeys0Part8

private theorem case3PortValue0_9_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry72.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry73.2)) && ((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry74.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry75.2))) && (((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry76.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry77.2)) && ((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry78.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry79.2)))) = true := by decide +kernel

theorem case3PortValue0_9_0 : case3RowOk ((0,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry72 case3PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_9_0_batch).1).1).1))
#print axioms case3PortValue0_9_0

theorem case3PortKey0_9_0 : decide (((0,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey0_9_0

theorem case3PortValue0_9_1 : case3RowOk ((0,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry73 case3PortBLookup73 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_9_0_batch).1).1).2))
#print axioms case3PortValue0_9_1

theorem case3PortKey0_9_1 : decide (((0,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey0_9_1

theorem case3PortValue0_9_2 : case3RowOk ((0,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry74 case3PortBLookup74 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_9_0_batch).1).2).1))
#print axioms case3PortValue0_9_2

theorem case3PortKey0_9_2 : decide (((0,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey0_9_2

theorem case3PortValue0_9_3 : case3RowOk ((0,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_9_0_batch).1).2).2))
#print axioms case3PortValue0_9_3

theorem case3PortKey0_9_3 : decide (((0,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey0_9_3

theorem case3PortValue0_9_4 : case3RowOk ((0,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry76 case3PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_9_0_batch).2).1).1))
#print axioms case3PortValue0_9_4

theorem case3PortKey0_9_4 : decide (((0,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey0_9_4

theorem case3PortValue0_9_5 : case3RowOk ((0,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry77 case3PortBLookup77 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_9_0_batch).2).1).2))
#print axioms case3PortValue0_9_5

theorem case3PortKey0_9_5 : decide (((0,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey0_9_5

theorem case3PortValue0_9_6 : case3RowOk ((0,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry78 case3PortBLookup78 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_9_0_batch).2).2).1))
#print axioms case3PortValue0_9_6

theorem case3PortKey0_9_6 : decide (((0,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey0_9_6

theorem case3PortValue0_9_7 : case3RowOk ((0,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry79 case3PortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue0_9_0_batch).2).2).2))
#print axioms case3PortValue0_9_7

theorem case3PortKey0_9_7 : decide (((0,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey0_9_7

theorem case3PortValues0Part9 : case3R0Part9.all case3RowOk = true := by
  simp only [case3R0Part9, List.all_cons, List.all_nil, Bool.true_and, case3PortValue0_9_0, case3PortValue0_9_1, case3PortValue0_9_2, case3PortValue0_9_3, case3PortValue0_9_4, case3PortValue0_9_5, case3PortValue0_9_6, case3PortValue0_9_7]
#print axioms case3PortValues0Part9

theorem case3PortKeys0Part9 : case3R0Part9.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R0Part9, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey0_9_0, case3PortKey0_9_1, case3PortKey0_9_2, case3PortKey0_9_3, case3PortKey0_9_4, case3PortKey0_9_5, case3PortKey0_9_6, case3PortKey0_9_7, True.intro⟩
#print axioms case3PortKeys0Part9

private theorem case3PortValue0_10_0_batch :
    ((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry80.2) && ((sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry81.2) && (sparseRow (case3LookupBlock case3BlockCache 0) case3BEntry82.2))) = true := by decide +kernel

theorem case3PortValue0_10_0 : case3RowOk ((0,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry80 case3PortBLookup80 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue0_10_0_batch).1))
#print axioms case3PortValue0_10_0

theorem case3PortKey0_10_0 : decide (((0,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey0_10_0

theorem case3PortValue0_10_1 : case3RowOk ((0,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry81 case3PortBLookup81 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue0_10_0_batch).2).1))
#print axioms case3PortValue0_10_1

theorem case3PortKey0_10_1 : decide (((0,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem81)
#print axioms case3PortKey0_10_1

theorem case3PortValue0_10_2 : case3RowOk ((0,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 0 case3BEntry82 case3PortBLookup82 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue0_10_0_batch).2).2))
#print axioms case3PortValue0_10_2

theorem case3PortKey0_10_2 : decide (((0,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem82)
#print axioms case3PortKey0_10_2

theorem case3PortValues0Part10 : case3R0Part10.all case3RowOk = true := by
  simp only [case3R0Part10, List.all_cons, List.all_nil, Bool.true_and, case3PortValue0_10_0, case3PortValue0_10_1, case3PortValue0_10_2]
#print axioms case3PortValues0Part10

theorem case3PortKeys0Part10 : case3R0Part10.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R0Part10, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey0_10_0, case3PortKey0_10_1, case3PortKey0_10_2, True.intro⟩
#print axioms case3PortKeys0Part10

theorem case3PortValues0 : case3R0.all case3RowOk = true := by
  simp only [case3R0, List.all_append, Bool.true_and, case3PortValues0Part0, case3PortValues0Part1, case3PortValues0Part2, case3PortValues0Part3, case3PortValues0Part4, case3PortValues0Part5, case3PortValues0Part6, case3PortValues0Part7, case3PortValues0Part8, case3PortValues0Part9, case3PortValues0Part10]
#print axioms case3PortValues0

theorem case3PortKeys0 : case3R0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R0, List.all_append, Bool.true_and, case3PortKeys0Part0, case3PortKeys0Part1, case3PortKeys0Part2, case3PortKeys0Part3, case3PortKeys0Part4, case3PortKeys0Part5, case3PortKeys0Part6, case3PortKeys0Part7, case3PortKeys0Part8, case3PortKeys0Part9, case3PortKeys0Part10]
#print axioms case3PortKeys0

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue1_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry0.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry1.2)) && ((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry2.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry3.2))) && (((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry4.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry5.2)) && ((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry6.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry7.2)))) = true := by decide +kernel

theorem case3PortValue1_0_0 : case3RowOk ((1,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_0_0_batch).1).1).1))
#print axioms case3PortValue1_0_0

theorem case3PortKey1_0_0 : decide (((1,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey1_0_0

theorem case3PortValue1_0_1 : case3RowOk ((1,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry1 case3PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_0_0_batch).1).1).2))
#print axioms case3PortValue1_0_1

theorem case3PortKey1_0_1 : decide (((1,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey1_0_1

theorem case3PortValue1_0_2 : case3RowOk ((1,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry2 case3PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_0_0_batch).1).2).1))
#print axioms case3PortValue1_0_2

theorem case3PortKey1_0_2 : decide (((1,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey1_0_2

theorem case3PortValue1_0_3 : case3RowOk ((1,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry3 case3PortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_0_0_batch).1).2).2))
#print axioms case3PortValue1_0_3

theorem case3PortKey1_0_3 : decide (((1,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey1_0_3

theorem case3PortValue1_0_4 : case3RowOk ((1,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry4 case3PortBLookup4 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_0_0_batch).2).1).1))
#print axioms case3PortValue1_0_4

theorem case3PortKey1_0_4 : decide (((1,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem4)
#print axioms case3PortKey1_0_4

theorem case3PortValue1_0_5 : case3RowOk ((1,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry5 case3PortBLookup5 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_0_0_batch).2).1).2))
#print axioms case3PortValue1_0_5

theorem case3PortKey1_0_5 : decide (((1,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem5)
#print axioms case3PortKey1_0_5

theorem case3PortValue1_0_6 : case3RowOk ((1,⟨1,0,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry6 case3PortBLookup6 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_0_0_batch).2).2).1))
#print axioms case3PortValue1_0_6

theorem case3PortKey1_0_6 : decide (((1,⟨1,0,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem6)
#print axioms case3PortKey1_0_6

theorem case3PortValue1_0_7 : case3RowOk ((1,⟨1,0,1,1,7,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry7 case3PortBLookup7 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_0_0_batch).2).2).2))
#print axioms case3PortValue1_0_7

theorem case3PortKey1_0_7 : decide (((1,⟨1,0,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem7)
#print axioms case3PortKey1_0_7

theorem case3PortValues1Part0 : case3R1Part0.all case3RowOk = true := by
  simp only [case3R1Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue1_0_0, case3PortValue1_0_1, case3PortValue1_0_2, case3PortValue1_0_3, case3PortValue1_0_4, case3PortValue1_0_5, case3PortValue1_0_6, case3PortValue1_0_7]
#print axioms case3PortValues1Part0

theorem case3PortKeys1Part0 : case3R1Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R1Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey1_0_0, case3PortKey1_0_1, case3PortKey1_0_2, case3PortKey1_0_3, case3PortKey1_0_4, case3PortKey1_0_5, case3PortKey1_0_6, case3PortKey1_0_7, True.intro⟩
#print axioms case3PortKeys1Part0

private theorem case3PortValue1_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry8.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry11.2)) && ((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry12.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry13.2))) && (((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry14.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry15.2)) && ((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry16.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry17.2)))) = true := by decide +kernel

theorem case3PortValue1_1_0 : case3RowOk ((1,⟨1,0,1,1,8,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry8 case3PortBLookup8 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_1_0_batch).1).1).1))
#print axioms case3PortValue1_1_0

theorem case3PortKey1_1_0 : decide (((1,⟨1,0,1,1,8,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem8)
#print axioms case3PortKey1_1_0

theorem case3PortValue1_1_1 : case3RowOk ((1,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry11 case3PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_1_0_batch).1).1).2))
#print axioms case3PortValue1_1_1

theorem case3PortKey1_1_1 : decide (((1,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey1_1_1

theorem case3PortValue1_1_2 : case3RowOk ((1,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry12 case3PortBLookup12 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_1_0_batch).1).2).1))
#print axioms case3PortValue1_1_2

theorem case3PortKey1_1_2 : decide (((1,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey1_1_2

theorem case3PortValue1_1_3 : case3RowOk ((1,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry13 case3PortBLookup13 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_1_0_batch).1).2).2))
#print axioms case3PortValue1_1_3

theorem case3PortKey1_1_3 : decide (((1,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem13)
#print axioms case3PortKey1_1_3

theorem case3PortValue1_1_4 : case3RowOk ((1,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry14 case3PortBLookup14 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_1_0_batch).2).1).1))
#print axioms case3PortValue1_1_4

theorem case3PortKey1_1_4 : decide (((1,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem14)
#print axioms case3PortKey1_1_4

theorem case3PortValue1_1_5 : case3RowOk ((1,⟨1,0,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry15 case3PortBLookup15 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_1_0_batch).2).1).2))
#print axioms case3PortValue1_1_5

theorem case3PortKey1_1_5 : decide (((1,⟨1,0,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem15)
#print axioms case3PortKey1_1_5

theorem case3PortValue1_1_6 : case3RowOk ((1,⟨1,0,1,1,5,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry16 case3PortBLookup16 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_1_0_batch).2).2).1))
#print axioms case3PortValue1_1_6

theorem case3PortKey1_1_6 : decide (((1,⟨1,0,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem16)
#print axioms case3PortKey1_1_6

theorem case3PortValue1_1_7 : case3RowOk ((1,⟨1,0,1,1,6,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry17 case3PortBLookup17 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_1_0_batch).2).2).2))
#print axioms case3PortValue1_1_7

theorem case3PortKey1_1_7 : decide (((1,⟨1,0,1,1,6,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem17)
#print axioms case3PortKey1_1_7

theorem case3PortValues1Part1 : case3R1Part1.all case3RowOk = true := by
  simp only [case3R1Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue1_1_0, case3PortValue1_1_1, case3PortValue1_1_2, case3PortValue1_1_3, case3PortValue1_1_4, case3PortValue1_1_5, case3PortValue1_1_6, case3PortValue1_1_7]
#print axioms case3PortValues1Part1

theorem case3PortKeys1Part1 : case3R1Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R1Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey1_1_0, case3PortKey1_1_1, case3PortKey1_1_2, case3PortKey1_1_3, case3PortKey1_1_4, case3PortKey1_1_5, case3PortKey1_1_6, case3PortKey1_1_7, True.intro⟩
#print axioms case3PortKeys1Part1

private theorem case3PortValue1_2_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry20.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry21.2)) && ((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry22.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry23.2))) && (((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry24.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry27.2)) && ((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry28.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry29.2)))) = true := by decide +kernel

theorem case3PortValue1_2_0 : case3RowOk ((1,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry20 case3PortBLookup20 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_2_0_batch).1).1).1))
#print axioms case3PortValue1_2_0

theorem case3PortKey1_2_0 : decide (((1,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem20)
#print axioms case3PortKey1_2_0

theorem case3PortValue1_2_1 : case3RowOk ((1,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry21 case3PortBLookup21 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_2_0_batch).1).1).2))
#print axioms case3PortValue1_2_1

theorem case3PortKey1_2_1 : decide (((1,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem21)
#print axioms case3PortKey1_2_1

theorem case3PortValue1_2_2 : case3RowOk ((1,⟨1,0,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry22 case3PortBLookup22 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_2_0_batch).1).2).1))
#print axioms case3PortValue1_2_2

theorem case3PortKey1_2_2 : decide (((1,⟨1,0,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem22)
#print axioms case3PortKey1_2_2

theorem case3PortValue1_2_3 : case3RowOk ((1,⟨1,0,1,1,3,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry23 case3PortBLookup23 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_2_0_batch).1).2).2))
#print axioms case3PortValue1_2_3

theorem case3PortKey1_2_3 : decide (((1,⟨1,0,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem23)
#print axioms case3PortKey1_2_3

theorem case3PortValue1_2_4 : case3RowOk ((1,⟨1,0,1,1,4,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry24 case3PortBLookup24 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_2_0_batch).2).1).1))
#print axioms case3PortValue1_2_4

theorem case3PortKey1_2_4 : decide (((1,⟨1,0,1,1,4,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem24)
#print axioms case3PortKey1_2_4

theorem case3PortValue1_2_5 : case3RowOk ((1,⟨1,0,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry27 case3PortBLookup27 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_2_0_batch).2).1).2))
#print axioms case3PortValue1_2_5

theorem case3PortKey1_2_5 : decide (((1,⟨1,0,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem27)
#print axioms case3PortKey1_2_5

theorem case3PortValue1_2_6 : case3RowOk ((1,⟨1,0,1,1,1,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry28 case3PortBLookup28 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_2_0_batch).2).2).1))
#print axioms case3PortValue1_2_6

theorem case3PortKey1_2_6 : decide (((1,⟨1,0,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem28)
#print axioms case3PortKey1_2_6

theorem case3PortValue1_2_7 : case3RowOk ((1,⟨1,0,1,1,2,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry29 case3PortBLookup29 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_2_0_batch).2).2).2))
#print axioms case3PortValue1_2_7

theorem case3PortKey1_2_7 : decide (((1,⟨1,0,1,1,2,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem29)
#print axioms case3PortKey1_2_7

theorem case3PortValues1Part2 : case3R1Part2.all case3RowOk = true := by
  simp only [case3R1Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue1_2_0, case3PortValue1_2_1, case3PortValue1_2_2, case3PortValue1_2_3, case3PortValue1_2_4, case3PortValue1_2_5, case3PortValue1_2_6, case3PortValue1_2_7]
#print axioms case3PortValues1Part2

theorem case3PortKeys1Part2 : case3R1Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R1Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey1_2_0, case3PortKey1_2_1, case3PortKey1_2_2, case3PortKey1_2_3, case3PortKey1_2_4, case3PortKey1_2_5, case3PortKey1_2_6, case3PortKey1_2_7, True.intro⟩
#print axioms case3PortKeys1Part2

private theorem case3PortValue1_3_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry32.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry36.2)) && ((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry37.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry49.2))) && (((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry50.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry51.2)) && ((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry52.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry53.2)))) = true := by decide +kernel

theorem case3PortValue1_3_0 : case3RowOk ((1,⟨1,0,1,1,0,4⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry32 case3PortBLookup32 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_3_0_batch).1).1).1))
#print axioms case3PortValue1_3_0

theorem case3PortKey1_3_0 : decide (((1,⟨1,0,1,1,0,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem32)
#print axioms case3PortKey1_3_0

theorem case3PortValue1_3_1 : case3RowOk ((1,⟨1,0,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry36 case3PortBLookup36 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_3_0_batch).1).1).2))
#print axioms case3PortValue1_3_1

theorem case3PortKey1_3_1 : decide (((1,⟨1,0,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem36)
#print axioms case3PortKey1_3_1

theorem case3PortValue1_3_2 : case3RowOk ((1,⟨1,0,1,2,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry37 case3PortBLookup37 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_3_0_batch).1).2).1))
#print axioms case3PortValue1_3_2

theorem case3PortKey1_3_2 : decide (((1,⟨1,0,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem37)
#print axioms case3PortKey1_3_2

theorem case3PortValue1_3_3 : case3RowOk ((1,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry49 case3PortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_3_0_batch).1).2).2))
#print axioms case3PortValue1_3_3

theorem case3PortKey1_3_3 : decide (((1,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem49)
#print axioms case3PortKey1_3_3

theorem case3PortValue1_3_4 : case3RowOk ((1,⟨1,0,2,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry50 case3PortBLookup50 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_3_0_batch).2).1).1))
#print axioms case3PortValue1_3_4

theorem case3PortKey1_3_4 : decide (((1,⟨1,0,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem50)
#print axioms case3PortKey1_3_4

theorem case3PortValue1_3_5 : case3RowOk ((1,⟨1,0,2,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry51 case3PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_3_0_batch).2).1).2))
#print axioms case3PortValue1_3_5

theorem case3PortKey1_3_5 : decide (((1,⟨1,0,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem51)
#print axioms case3PortKey1_3_5

theorem case3PortValue1_3_6 : case3RowOk ((1,⟨1,0,2,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry52 case3PortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_3_0_batch).2).2).1))
#print axioms case3PortValue1_3_6

theorem case3PortKey1_3_6 : decide (((1,⟨1,0,2,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem52)
#print axioms case3PortKey1_3_6

theorem case3PortValue1_3_7 : case3RowOk ((1,⟨1,0,2,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry53 case3PortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_3_0_batch).2).2).2))
#print axioms case3PortValue1_3_7

theorem case3PortKey1_3_7 : decide (((1,⟨1,0,2,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem53)
#print axioms case3PortKey1_3_7

theorem case3PortValues1Part3 : case3R1Part3.all case3RowOk = true := by
  simp only [case3R1Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue1_3_0, case3PortValue1_3_1, case3PortValue1_3_2, case3PortValue1_3_3, case3PortValue1_3_4, case3PortValue1_3_5, case3PortValue1_3_6, case3PortValue1_3_7]
#print axioms case3PortValues1Part3

theorem case3PortKeys1Part3 : case3R1Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R1Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey1_3_0, case3PortKey1_3_1, case3PortKey1_3_2, case3PortKey1_3_3, case3PortKey1_3_4, case3PortKey1_3_5, case3PortKey1_3_6, case3PortKey1_3_7, True.intro⟩
#print axioms case3PortKeys1Part3

private theorem case3PortValue1_4_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry56.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry57.2)) && ((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry58.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry61.2))) && (((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry65.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry69.2)) && ((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry70.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry71.2)))) = true := by decide +kernel

theorem case3PortValue1_4_0 : case3RowOk ((1,⟨1,0,2,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry56 case3PortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_4_0_batch).1).1).1))
#print axioms case3PortValue1_4_0

theorem case3PortKey1_4_0 : decide (((1,⟨1,0,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem56)
#print axioms case3PortKey1_4_0

theorem case3PortValue1_4_1 : case3RowOk ((1,⟨1,0,2,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry57 case3PortBLookup57 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_4_0_batch).1).1).2))
#print axioms case3PortValue1_4_1

theorem case3PortKey1_4_1 : decide (((1,⟨1,0,2,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem57)
#print axioms case3PortKey1_4_1

theorem case3PortValue1_4_2 : case3RowOk ((1,⟨1,0,2,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry58 case3PortBLookup58 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_4_0_batch).1).2).1))
#print axioms case3PortValue1_4_2

theorem case3PortKey1_4_2 : decide (((1,⟨1,0,2,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem58)
#print axioms case3PortKey1_4_2

theorem case3PortValue1_4_3 : case3RowOk ((1,⟨1,0,2,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry61 case3PortBLookup61 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_4_0_batch).1).2).2))
#print axioms case3PortValue1_4_3

theorem case3PortKey1_4_3 : decide (((1,⟨1,0,2,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem61)
#print axioms case3PortKey1_4_3

theorem case3PortValue1_4_4 : case3RowOk ((1,⟨1,0,3,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry65 case3PortBLookup65 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_4_0_batch).2).1).1))
#print axioms case3PortValue1_4_4

theorem case3PortKey1_4_4 : decide (((1,⟨1,0,3,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem65)
#print axioms case3PortKey1_4_4

theorem case3PortValue1_4_5 : case3RowOk ((1,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_4_0_batch).2).1).2))
#print axioms case3PortValue1_4_5

theorem case3PortKey1_4_5 : decide (((1,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey1_4_5

theorem case3PortValue1_4_6 : case3RowOk ((1,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_4_0_batch).2).2).1))
#print axioms case3PortValue1_4_6

theorem case3PortKey1_4_6 : decide (((1,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey1_4_6

theorem case3PortValue1_4_7 : case3RowOk ((1,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_4_0_batch).2).2).2))
#print axioms case3PortValue1_4_7

theorem case3PortKey1_4_7 : decide (((1,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey1_4_7

theorem case3PortValues1Part4 : case3R1Part4.all case3RowOk = true := by
  simp only [case3R1Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue1_4_0, case3PortValue1_4_1, case3PortValue1_4_2, case3PortValue1_4_3, case3PortValue1_4_4, case3PortValue1_4_5, case3PortValue1_4_6, case3PortValue1_4_7]
#print axioms case3PortValues1Part4

theorem case3PortKeys1Part4 : case3R1Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R1Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey1_4_0, case3PortKey1_4_1, case3PortKey1_4_2, case3PortKey1_4_3, case3PortKey1_4_4, case3PortKey1_4_5, case3PortKey1_4_6, case3PortKey1_4_7, True.intro⟩
#print axioms case3PortKeys1Part4

private theorem case3PortValue1_5_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry72.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry73.2)) && ((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry74.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry83.2))) && (((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry75.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry76.2)) && ((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry77.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry78.2)))) = true := by decide +kernel

theorem case3PortValue1_5_0 : case3RowOk ((1,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry72 case3PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_5_0_batch).1).1).1))
#print axioms case3PortValue1_5_0

theorem case3PortKey1_5_0 : decide (((1,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey1_5_0

theorem case3PortValue1_5_1 : case3RowOk ((1,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry73 case3PortBLookup73 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_5_0_batch).1).1).2))
#print axioms case3PortValue1_5_1

theorem case3PortKey1_5_1 : decide (((1,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey1_5_1

theorem case3PortValue1_5_2 : case3RowOk ((1,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry74 case3PortBLookup74 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_5_0_batch).1).2).1))
#print axioms case3PortValue1_5_2

theorem case3PortKey1_5_2 : decide (((1,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey1_5_2

theorem case3PortValue1_5_3 : case3RowOk ((1,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry83 case3PortBLookup83 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_5_0_batch).1).2).2))
#print axioms case3PortValue1_5_3

theorem case3PortKey1_5_3 : decide (((1,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem83)
#print axioms case3PortKey1_5_3

theorem case3PortValue1_5_4 : case3RowOk ((1,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_5_0_batch).2).1).1))
#print axioms case3PortValue1_5_4

theorem case3PortKey1_5_4 : decide (((1,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey1_5_4

theorem case3PortValue1_5_5 : case3RowOk ((1,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry76 case3PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_5_0_batch).2).1).2))
#print axioms case3PortValue1_5_5

theorem case3PortKey1_5_5 : decide (((1,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey1_5_5

theorem case3PortValue1_5_6 : case3RowOk ((1,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry77 case3PortBLookup77 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_5_0_batch).2).2).1))
#print axioms case3PortValue1_5_6

theorem case3PortKey1_5_6 : decide (((1,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey1_5_6

theorem case3PortValue1_5_7 : case3RowOk ((1,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry78 case3PortBLookup78 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_5_0_batch).2).2).2))
#print axioms case3PortValue1_5_7

theorem case3PortKey1_5_7 : decide (((1,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey1_5_7

theorem case3PortValues1Part5 : case3R1Part5.all case3RowOk = true := by
  simp only [case3R1Part5, List.all_cons, List.all_nil, Bool.true_and, case3PortValue1_5_0, case3PortValue1_5_1, case3PortValue1_5_2, case3PortValue1_5_3, case3PortValue1_5_4, case3PortValue1_5_5, case3PortValue1_5_6, case3PortValue1_5_7]
#print axioms case3PortValues1Part5

theorem case3PortKeys1Part5 : case3R1Part5.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R1Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey1_5_0, case3PortKey1_5_1, case3PortKey1_5_2, case3PortKey1_5_3, case3PortKey1_5_4, case3PortKey1_5_5, case3PortKey1_5_6, case3PortKey1_5_7, True.intro⟩
#print axioms case3PortKeys1Part5

private theorem case3PortValue1_6_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry84.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry79.2)) && ((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry80.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry85.2))) && (((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry86.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry81.2)) && ((sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry82.2) && (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry87.2)))) = true := by decide +kernel

theorem case3PortValue1_6_0 : case3RowOk ((1,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry84 case3PortBLookup84 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_6_0_batch).1).1).1))
#print axioms case3PortValue1_6_0

theorem case3PortKey1_6_0 : decide (((1,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem84)
#print axioms case3PortKey1_6_0

theorem case3PortValue1_6_1 : case3RowOk ((1,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry79 case3PortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_6_0_batch).1).1).2))
#print axioms case3PortValue1_6_1

theorem case3PortKey1_6_1 : decide (((1,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey1_6_1

theorem case3PortValue1_6_2 : case3RowOk ((1,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry80 case3PortBLookup80 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_6_0_batch).1).2).1))
#print axioms case3PortValue1_6_2

theorem case3PortKey1_6_2 : decide (((1,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey1_6_2

theorem case3PortValue1_6_3 : case3RowOk ((1,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry85 case3PortBLookup85 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_6_0_batch).1).2).2))
#print axioms case3PortValue1_6_3

theorem case3PortKey1_6_3 : decide (((1,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem85)
#print axioms case3PortKey1_6_3

theorem case3PortValue1_6_4 : case3RowOk ((1,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry86 case3PortBLookup86 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_6_0_batch).2).1).1))
#print axioms case3PortValue1_6_4

theorem case3PortKey1_6_4 : decide (((1,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem86)
#print axioms case3PortKey1_6_4

theorem case3PortValue1_6_5 : case3RowOk ((1,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry81 case3PortBLookup81 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_6_0_batch).2).1).2))
#print axioms case3PortValue1_6_5

theorem case3PortKey1_6_5 : decide (((1,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem81)
#print axioms case3PortKey1_6_5

theorem case3PortValue1_6_6 : case3RowOk ((1,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry82 case3PortBLookup82 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_6_0_batch).2).2).1))
#print axioms case3PortValue1_6_6

theorem case3PortKey1_6_6 : decide (((1,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem82)
#print axioms case3PortKey1_6_6

theorem case3PortValue1_6_7 : case3RowOk ((1,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry87 case3PortBLookup87 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue1_6_0_batch).2).2).2))
#print axioms case3PortValue1_6_7

theorem case3PortKey1_6_7 : decide (((1,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem87)
#print axioms case3PortKey1_6_7

theorem case3PortValues1Part6 : case3R1Part6.all case3RowOk = true := by
  simp only [case3R1Part6, List.all_cons, List.all_nil, Bool.true_and, case3PortValue1_6_0, case3PortValue1_6_1, case3PortValue1_6_2, case3PortValue1_6_3, case3PortValue1_6_4, case3PortValue1_6_5, case3PortValue1_6_6, case3PortValue1_6_7]
#print axioms case3PortValues1Part6

theorem case3PortKeys1Part6 : case3R1Part6.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R1Part6, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey1_6_0, case3PortKey1_6_1, case3PortKey1_6_2, case3PortKey1_6_3, case3PortKey1_6_4, case3PortKey1_6_5, case3PortKey1_6_6, case3PortKey1_6_7, True.intro⟩
#print axioms case3PortKeys1Part6

private theorem case3PortValue1_7_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 1) case3BEntry88.2) = true := by decide +kernel

theorem case3PortValue1_7_0 : case3RowOk ((1,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 1 case3BEntry88 case3PortBLookup88 (decide_eq_true (sparseRow_zero case3PortValue1_7_0_batch))
#print axioms case3PortValue1_7_0

theorem case3PortKey1_7_0 : decide (((1,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem88)
#print axioms case3PortKey1_7_0

theorem case3PortValues1Part7 : case3R1Part7.all case3RowOk = true := by
  simp only [case3R1Part7, List.all_cons, List.all_nil, Bool.true_and, case3PortValue1_7_0]
#print axioms case3PortValues1Part7

theorem case3PortKeys1Part7 : case3R1Part7.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R1Part7, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey1_7_0, True.intro⟩
#print axioms case3PortKeys1Part7

theorem case3PortValues1 : case3R1.all case3RowOk = true := by
  simp only [case3R1, List.all_append, Bool.true_and, case3PortValues1Part0, case3PortValues1Part1, case3PortValues1Part2, case3PortValues1Part3, case3PortValues1Part4, case3PortValues1Part5, case3PortValues1Part6, case3PortValues1Part7]
#print axioms case3PortValues1

theorem case3PortKeys1 : case3R1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R1, List.all_append, Bool.true_and, case3PortKeys1Part0, case3PortKeys1Part1, case3PortKeys1Part2, case3PortKeys1Part3, case3PortKeys1Part4, case3PortKeys1Part5, case3PortKeys1Part6, case3PortKeys1Part7]
#print axioms case3PortKeys1

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue2_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry0.2) && (sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry1.2)) && ((sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry2.2) && (sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry3.2))) && (((sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry4.2) && (sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry5.2)) && ((sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry6.2) && (sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry11.2)))) = true := by decide +kernel

theorem case3PortValue2_0_0 : case3RowOk ((2,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_0_0_batch).1).1).1))
#print axioms case3PortValue2_0_0

theorem case3PortKey2_0_0 : decide (((2,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey2_0_0

theorem case3PortValue2_0_1 : case3RowOk ((2,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry1 case3PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_0_0_batch).1).1).2))
#print axioms case3PortValue2_0_1

theorem case3PortKey2_0_1 : decide (((2,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey2_0_1

theorem case3PortValue2_0_2 : case3RowOk ((2,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry2 case3PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_0_0_batch).1).2).1))
#print axioms case3PortValue2_0_2

theorem case3PortKey2_0_2 : decide (((2,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey2_0_2

theorem case3PortValue2_0_3 : case3RowOk ((2,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry3 case3PortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_0_0_batch).1).2).2))
#print axioms case3PortValue2_0_3

theorem case3PortKey2_0_3 : decide (((2,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey2_0_3

theorem case3PortValue2_0_4 : case3RowOk ((2,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry4 case3PortBLookup4 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_0_0_batch).2).1).1))
#print axioms case3PortValue2_0_4

theorem case3PortKey2_0_4 : decide (((2,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem4)
#print axioms case3PortKey2_0_4

theorem case3PortValue2_0_5 : case3RowOk ((2,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry5 case3PortBLookup5 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_0_0_batch).2).1).2))
#print axioms case3PortValue2_0_5

theorem case3PortKey2_0_5 : decide (((2,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem5)
#print axioms case3PortKey2_0_5

theorem case3PortValue2_0_6 : case3RowOk ((2,⟨1,0,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry6 case3PortBLookup6 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_0_0_batch).2).2).1))
#print axioms case3PortValue2_0_6

theorem case3PortKey2_0_6 : decide (((2,⟨1,0,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem6)
#print axioms case3PortKey2_0_6

theorem case3PortValue2_0_7 : case3RowOk ((2,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry11 case3PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_0_0_batch).2).2).2))
#print axioms case3PortValue2_0_7

theorem case3PortKey2_0_7 : decide (((2,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey2_0_7

theorem case3PortValues2Part0 : case3R2Part0.all case3RowOk = true := by
  simp only [case3R2Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue2_0_0, case3PortValue2_0_1, case3PortValue2_0_2, case3PortValue2_0_3, case3PortValue2_0_4, case3PortValue2_0_5, case3PortValue2_0_6, case3PortValue2_0_7]
#print axioms case3PortValues2Part0

theorem case3PortKeys2Part0 : case3R2Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R2Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey2_0_0, case3PortKey2_0_1, case3PortKey2_0_2, case3PortKey2_0_3, case3PortKey2_0_4, case3PortKey2_0_5, case3PortKey2_0_6, case3PortKey2_0_7, True.intro⟩
#print axioms case3PortKeys2Part0

private theorem case3PortValue2_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry12.2) && (sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry13.2)) && ((sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry14.2) && (sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry15.2))) && (((sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry20.2) && (sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry21.2)) && ((sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry22.2) && (sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry27.2)))) = true := by decide +kernel

theorem case3PortValue2_1_0 : case3RowOk ((2,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry12 case3PortBLookup12 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_1_0_batch).1).1).1))
#print axioms case3PortValue2_1_0

theorem case3PortKey2_1_0 : decide (((2,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey2_1_0

theorem case3PortValue2_1_1 : case3RowOk ((2,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry13 case3PortBLookup13 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_1_0_batch).1).1).2))
#print axioms case3PortValue2_1_1

theorem case3PortKey2_1_1 : decide (((2,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem13)
#print axioms case3PortKey2_1_1

theorem case3PortValue2_1_2 : case3RowOk ((2,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry14 case3PortBLookup14 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_1_0_batch).1).2).1))
#print axioms case3PortValue2_1_2

theorem case3PortKey2_1_2 : decide (((2,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem14)
#print axioms case3PortKey2_1_2

theorem case3PortValue2_1_3 : case3RowOk ((2,⟨1,0,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry15 case3PortBLookup15 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_1_0_batch).1).2).2))
#print axioms case3PortValue2_1_3

theorem case3PortKey2_1_3 : decide (((2,⟨1,0,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem15)
#print axioms case3PortKey2_1_3

theorem case3PortValue2_1_4 : case3RowOk ((2,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry20 case3PortBLookup20 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_1_0_batch).2).1).1))
#print axioms case3PortValue2_1_4

theorem case3PortKey2_1_4 : decide (((2,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem20)
#print axioms case3PortKey2_1_4

theorem case3PortValue2_1_5 : case3RowOk ((2,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry21 case3PortBLookup21 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_1_0_batch).2).1).2))
#print axioms case3PortValue2_1_5

theorem case3PortKey2_1_5 : decide (((2,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem21)
#print axioms case3PortKey2_1_5

theorem case3PortValue2_1_6 : case3RowOk ((2,⟨1,0,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry22 case3PortBLookup22 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_1_0_batch).2).2).1))
#print axioms case3PortValue2_1_6

theorem case3PortKey2_1_6 : decide (((2,⟨1,0,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem22)
#print axioms case3PortKey2_1_6

theorem case3PortValue2_1_7 : case3RowOk ((2,⟨1,0,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry27 case3PortBLookup27 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_1_0_batch).2).2).2))
#print axioms case3PortValue2_1_7

theorem case3PortKey2_1_7 : decide (((2,⟨1,0,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem27)
#print axioms case3PortKey2_1_7

theorem case3PortValues2Part1 : case3R2Part1.all case3RowOk = true := by
  simp only [case3R2Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue2_1_0, case3PortValue2_1_1, case3PortValue2_1_2, case3PortValue2_1_3, case3PortValue2_1_4, case3PortValue2_1_5, case3PortValue2_1_6, case3PortValue2_1_7]
#print axioms case3PortValues2Part1

theorem case3PortKeys2Part1 : case3R2Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R2Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey2_1_0, case3PortKey2_1_1, case3PortKey2_1_2, case3PortKey2_1_3, case3PortKey2_1_4, case3PortKey2_1_5, case3PortKey2_1_6, case3PortKey2_1_7, True.intro⟩
#print axioms case3PortKeys2Part1

private theorem case3PortValue2_2_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry49.2) && (sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry50.2)) && ((sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry51.2) && (sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry56.2))) && (((sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry69.2) && (sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry70.2)) && ((sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry71.2) && (sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry72.2)))) = true := by decide +kernel

theorem case3PortValue2_2_0 : case3RowOk ((2,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry49 case3PortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_2_0_batch).1).1).1))
#print axioms case3PortValue2_2_0

theorem case3PortKey2_2_0 : decide (((2,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem49)
#print axioms case3PortKey2_2_0

theorem case3PortValue2_2_1 : case3RowOk ((2,⟨1,0,2,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry50 case3PortBLookup50 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_2_0_batch).1).1).2))
#print axioms case3PortValue2_2_1

theorem case3PortKey2_2_1 : decide (((2,⟨1,0,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem50)
#print axioms case3PortKey2_2_1

theorem case3PortValue2_2_2 : case3RowOk ((2,⟨1,0,2,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry51 case3PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_2_0_batch).1).2).1))
#print axioms case3PortValue2_2_2

theorem case3PortKey2_2_2 : decide (((2,⟨1,0,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem51)
#print axioms case3PortKey2_2_2

theorem case3PortValue2_2_3 : case3RowOk ((2,⟨1,0,2,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry56 case3PortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_2_0_batch).1).2).2))
#print axioms case3PortValue2_2_3

theorem case3PortKey2_2_3 : decide (((2,⟨1,0,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem56)
#print axioms case3PortKey2_2_3

theorem case3PortValue2_2_4 : case3RowOk ((2,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_2_0_batch).2).1).1))
#print axioms case3PortValue2_2_4

theorem case3PortKey2_2_4 : decide (((2,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey2_2_4

theorem case3PortValue2_2_5 : case3RowOk ((2,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_2_0_batch).2).1).2))
#print axioms case3PortValue2_2_5

theorem case3PortKey2_2_5 : decide (((2,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey2_2_5

theorem case3PortValue2_2_6 : case3RowOk ((2,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_2_0_batch).2).2).1))
#print axioms case3PortValue2_2_6

theorem case3PortKey2_2_6 : decide (((2,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey2_2_6

theorem case3PortValue2_2_7 : case3RowOk ((2,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry72 case3PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_2_0_batch).2).2).2))
#print axioms case3PortValue2_2_7

theorem case3PortKey2_2_7 : decide (((2,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey2_2_7

theorem case3PortValues2Part2 : case3R2Part2.all case3RowOk = true := by
  simp only [case3R2Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue2_2_0, case3PortValue2_2_1, case3PortValue2_2_2, case3PortValue2_2_3, case3PortValue2_2_4, case3PortValue2_2_5, case3PortValue2_2_6, case3PortValue2_2_7]
#print axioms case3PortValues2Part2

theorem case3PortKeys2Part2 : case3R2Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R2Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey2_2_0, case3PortKey2_2_1, case3PortKey2_2_2, case3PortKey2_2_3, case3PortKey2_2_4, case3PortKey2_2_5, case3PortKey2_2_6, case3PortKey2_2_7, True.intro⟩
#print axioms case3PortKeys2Part2

private theorem case3PortValue2_3_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry73.2) && (sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry74.2)) && ((sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry83.2) && (sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry89.2))) && (((sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry75.2) && (sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry76.2)) && ((sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry77.2) && (sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry78.2)))) = true := by decide +kernel

theorem case3PortValue2_3_0 : case3RowOk ((2,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry73 case3PortBLookup73 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_3_0_batch).1).1).1))
#print axioms case3PortValue2_3_0

theorem case3PortKey2_3_0 : decide (((2,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey2_3_0

theorem case3PortValue2_3_1 : case3RowOk ((2,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry74 case3PortBLookup74 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_3_0_batch).1).1).2))
#print axioms case3PortValue2_3_1

theorem case3PortKey2_3_1 : decide (((2,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey2_3_1

theorem case3PortValue2_3_2 : case3RowOk ((2,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry83 case3PortBLookup83 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_3_0_batch).1).2).1))
#print axioms case3PortValue2_3_2

theorem case3PortKey2_3_2 : decide (((2,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem83)
#print axioms case3PortKey2_3_2

theorem case3PortValue2_3_3 : case3RowOk ((2,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry89 case3PortBLookup89 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_3_0_batch).1).2).2))
#print axioms case3PortValue2_3_3

theorem case3PortKey2_3_3 : decide (((2,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem89)
#print axioms case3PortKey2_3_3

theorem case3PortValue2_3_4 : case3RowOk ((2,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_3_0_batch).2).1).1))
#print axioms case3PortValue2_3_4

theorem case3PortKey2_3_4 : decide (((2,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey2_3_4

theorem case3PortValue2_3_5 : case3RowOk ((2,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry76 case3PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_3_0_batch).2).1).2))
#print axioms case3PortValue2_3_5

theorem case3PortKey2_3_5 : decide (((2,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey2_3_5

theorem case3PortValue2_3_6 : case3RowOk ((2,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry77 case3PortBLookup77 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_3_0_batch).2).2).1))
#print axioms case3PortValue2_3_6

theorem case3PortKey2_3_6 : decide (((2,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey2_3_6

theorem case3PortValue2_3_7 : case3RowOk ((2,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry78 case3PortBLookup78 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_3_0_batch).2).2).2))
#print axioms case3PortValue2_3_7

theorem case3PortKey2_3_7 : decide (((2,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey2_3_7

theorem case3PortValues2Part3 : case3R2Part3.all case3RowOk = true := by
  simp only [case3R2Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue2_3_0, case3PortValue2_3_1, case3PortValue2_3_2, case3PortValue2_3_3, case3PortValue2_3_4, case3PortValue2_3_5, case3PortValue2_3_6, case3PortValue2_3_7]
#print axioms case3PortValues2Part3

theorem case3PortKeys2Part3 : case3R2Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R2Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey2_3_0, case3PortKey2_3_1, case3PortKey2_3_2, case3PortKey2_3_3, case3PortKey2_3_4, case3PortKey2_3_5, case3PortKey2_3_6, case3PortKey2_3_7, True.intro⟩
#print axioms case3PortKeys2Part3

private theorem case3PortValue2_4_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry84.2) && (sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry90.2)) && ((sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry79.2) && (sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry80.2))) && (((sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry85.2) && (sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry91.2)) && ((sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry86.2) && (sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry92.2)))) = true := by decide +kernel

theorem case3PortValue2_4_0 : case3RowOk ((2,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry84 case3PortBLookup84 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_4_0_batch).1).1).1))
#print axioms case3PortValue2_4_0

theorem case3PortKey2_4_0 : decide (((2,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem84)
#print axioms case3PortKey2_4_0

theorem case3PortValue2_4_1 : case3RowOk ((2,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry90 case3PortBLookup90 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_4_0_batch).1).1).2))
#print axioms case3PortValue2_4_1

theorem case3PortKey2_4_1 : decide (((2,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem90)
#print axioms case3PortKey2_4_1

theorem case3PortValue2_4_2 : case3RowOk ((2,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry79 case3PortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_4_0_batch).1).2).1))
#print axioms case3PortValue2_4_2

theorem case3PortKey2_4_2 : decide (((2,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey2_4_2

theorem case3PortValue2_4_3 : case3RowOk ((2,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry80 case3PortBLookup80 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_4_0_batch).1).2).2))
#print axioms case3PortValue2_4_3

theorem case3PortKey2_4_3 : decide (((2,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey2_4_3

theorem case3PortValue2_4_4 : case3RowOk ((2,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry85 case3PortBLookup85 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_4_0_batch).2).1).1))
#print axioms case3PortValue2_4_4

theorem case3PortKey2_4_4 : decide (((2,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem85)
#print axioms case3PortKey2_4_4

theorem case3PortValue2_4_5 : case3RowOk ((2,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry91 case3PortBLookup91 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_4_0_batch).2).1).2))
#print axioms case3PortValue2_4_5

theorem case3PortKey2_4_5 : decide (((2,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem91)
#print axioms case3PortKey2_4_5

theorem case3PortValue2_4_6 : case3RowOk ((2,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry86 case3PortBLookup86 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_4_0_batch).2).2).1))
#print axioms case3PortValue2_4_6

theorem case3PortKey2_4_6 : decide (((2,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem86)
#print axioms case3PortKey2_4_6

theorem case3PortValue2_4_7 : case3RowOk ((2,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry92 case3PortBLookup92 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_4_0_batch).2).2).2))
#print axioms case3PortValue2_4_7

theorem case3PortKey2_4_7 : decide (((2,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem92)
#print axioms case3PortKey2_4_7

theorem case3PortValues2Part4 : case3R2Part4.all case3RowOk = true := by
  simp only [case3R2Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue2_4_0, case3PortValue2_4_1, case3PortValue2_4_2, case3PortValue2_4_3, case3PortValue2_4_4, case3PortValue2_4_5, case3PortValue2_4_6, case3PortValue2_4_7]
#print axioms case3PortValues2Part4

theorem case3PortKeys2Part4 : case3R2Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R2Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey2_4_0, case3PortKey2_4_1, case3PortKey2_4_2, case3PortKey2_4_3, case3PortKey2_4_4, case3PortKey2_4_5, case3PortKey2_4_6, case3PortKey2_4_7, True.intro⟩
#print axioms case3PortKeys2Part4

private theorem case3PortValue2_5_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry81.2) && ((sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry82.2) && (sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry87.2))) && ((sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry93.2) && ((sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry88.2) && (sparseRow (case3LookupBlock case3BlockCache 2) case3BEntry94.2)))) = true := by decide +kernel

theorem case3PortValue2_5_0 : case3RowOk ((2,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry81 case3PortBLookup81 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue2_5_0_batch).1).1))
#print axioms case3PortValue2_5_0

theorem case3PortKey2_5_0 : decide (((2,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem81)
#print axioms case3PortKey2_5_0

theorem case3PortValue2_5_1 : case3RowOk ((2,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry82 case3PortBLookup82 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_5_0_batch).1).2).1))
#print axioms case3PortValue2_5_1

theorem case3PortKey2_5_1 : decide (((2,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem82)
#print axioms case3PortKey2_5_1

theorem case3PortValue2_5_2 : case3RowOk ((2,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry87 case3PortBLookup87 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_5_0_batch).1).2).2))
#print axioms case3PortValue2_5_2

theorem case3PortKey2_5_2 : decide (((2,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem87)
#print axioms case3PortKey2_5_2

theorem case3PortValue2_5_3 : case3RowOk ((2,⟨1,1,2,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry93 case3PortBLookup93 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue2_5_0_batch).2).1))
#print axioms case3PortValue2_5_3

theorem case3PortKey2_5_3 : decide (((2,⟨1,1,2,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem93)
#print axioms case3PortKey2_5_3

theorem case3PortValue2_5_4 : case3RowOk ((2,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry88 case3PortBLookup88 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_5_0_batch).2).2).1))
#print axioms case3PortValue2_5_4

theorem case3PortKey2_5_4 : decide (((2,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem88)
#print axioms case3PortKey2_5_4

theorem case3PortValue2_5_5 : case3RowOk ((2,⟨1,1,2,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 2 case3BEntry94 case3PortBLookup94 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue2_5_0_batch).2).2).2))
#print axioms case3PortValue2_5_5

theorem case3PortKey2_5_5 : decide (((2,⟨1,1,2,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem94)
#print axioms case3PortKey2_5_5

theorem case3PortValues2Part5 : case3R2Part5.all case3RowOk = true := by
  simp only [case3R2Part5, List.all_cons, List.all_nil, Bool.true_and, case3PortValue2_5_0, case3PortValue2_5_1, case3PortValue2_5_2, case3PortValue2_5_3, case3PortValue2_5_4, case3PortValue2_5_5]
#print axioms case3PortValues2Part5

theorem case3PortKeys2Part5 : case3R2Part5.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R2Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey2_5_0, case3PortKey2_5_1, case3PortKey2_5_2, case3PortKey2_5_3, case3PortKey2_5_4, case3PortKey2_5_5, True.intro⟩
#print axioms case3PortKeys2Part5

theorem case3PortValues2 : case3R2.all case3RowOk = true := by
  simp only [case3R2, List.all_append, Bool.true_and, case3PortValues2Part0, case3PortValues2Part1, case3PortValues2Part2, case3PortValues2Part3, case3PortValues2Part4, case3PortValues2Part5]
#print axioms case3PortValues2

theorem case3PortKeys2 : case3R2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R2, List.all_append, Bool.true_and, case3PortKeys2Part0, case3PortKeys2Part1, case3PortKeys2Part2, case3PortKeys2Part3, case3PortKeys2Part4, case3PortKeys2Part5]
#print axioms case3PortKeys2

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue3_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry0.2) && (sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry1.2)) && ((sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry2.2) && (sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry3.2))) && (((sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry4.2) && (sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry11.2)) && ((sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry12.2) && (sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry13.2)))) = true := by decide +kernel

theorem case3PortValue3_0_0 : case3RowOk ((3,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_0_0_batch).1).1).1))
#print axioms case3PortValue3_0_0

theorem case3PortKey3_0_0 : decide (((3,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey3_0_0

theorem case3PortValue3_0_1 : case3RowOk ((3,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry1 case3PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_0_0_batch).1).1).2))
#print axioms case3PortValue3_0_1

theorem case3PortKey3_0_1 : decide (((3,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey3_0_1

theorem case3PortValue3_0_2 : case3RowOk ((3,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry2 case3PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_0_0_batch).1).2).1))
#print axioms case3PortValue3_0_2

theorem case3PortKey3_0_2 : decide (((3,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey3_0_2

theorem case3PortValue3_0_3 : case3RowOk ((3,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry3 case3PortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_0_0_batch).1).2).2))
#print axioms case3PortValue3_0_3

theorem case3PortKey3_0_3 : decide (((3,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey3_0_3

theorem case3PortValue3_0_4 : case3RowOk ((3,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry4 case3PortBLookup4 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_0_0_batch).2).1).1))
#print axioms case3PortValue3_0_4

theorem case3PortKey3_0_4 : decide (((3,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem4)
#print axioms case3PortKey3_0_4

theorem case3PortValue3_0_5 : case3RowOk ((3,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry11 case3PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_0_0_batch).2).1).2))
#print axioms case3PortValue3_0_5

theorem case3PortKey3_0_5 : decide (((3,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey3_0_5

theorem case3PortValue3_0_6 : case3RowOk ((3,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry12 case3PortBLookup12 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_0_0_batch).2).2).1))
#print axioms case3PortValue3_0_6

theorem case3PortKey3_0_6 : decide (((3,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey3_0_6

theorem case3PortValue3_0_7 : case3RowOk ((3,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry13 case3PortBLookup13 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_0_0_batch).2).2).2))
#print axioms case3PortValue3_0_7

theorem case3PortKey3_0_7 : decide (((3,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem13)
#print axioms case3PortKey3_0_7

theorem case3PortValues3Part0 : case3R3Part0.all case3RowOk = true := by
  simp only [case3R3Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue3_0_0, case3PortValue3_0_1, case3PortValue3_0_2, case3PortValue3_0_3, case3PortValue3_0_4, case3PortValue3_0_5, case3PortValue3_0_6, case3PortValue3_0_7]
#print axioms case3PortValues3Part0

theorem case3PortKeys3Part0 : case3R3Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R3Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey3_0_0, case3PortKey3_0_1, case3PortKey3_0_2, case3PortKey3_0_3, case3PortKey3_0_4, case3PortKey3_0_5, case3PortKey3_0_6, case3PortKey3_0_7, True.intro⟩
#print axioms case3PortKeys3Part0

private theorem case3PortValue3_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry20.2) && (sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry49.2)) && ((sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry69.2) && (sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry70.2))) && (((sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry71.2) && (sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry72.2)) && ((sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry73.2) && (sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry74.2)))) = true := by decide +kernel

theorem case3PortValue3_1_0 : case3RowOk ((3,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry20 case3PortBLookup20 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_1_0_batch).1).1).1))
#print axioms case3PortValue3_1_0

theorem case3PortKey3_1_0 : decide (((3,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem20)
#print axioms case3PortKey3_1_0

theorem case3PortValue3_1_1 : case3RowOk ((3,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry49 case3PortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_1_0_batch).1).1).2))
#print axioms case3PortValue3_1_1

theorem case3PortKey3_1_1 : decide (((3,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem49)
#print axioms case3PortKey3_1_1

theorem case3PortValue3_1_2 : case3RowOk ((3,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_1_0_batch).1).2).1))
#print axioms case3PortValue3_1_2

theorem case3PortKey3_1_2 : decide (((3,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey3_1_2

theorem case3PortValue3_1_3 : case3RowOk ((3,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_1_0_batch).1).2).2))
#print axioms case3PortValue3_1_3

theorem case3PortKey3_1_3 : decide (((3,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey3_1_3

theorem case3PortValue3_1_4 : case3RowOk ((3,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_1_0_batch).2).1).1))
#print axioms case3PortValue3_1_4

theorem case3PortKey3_1_4 : decide (((3,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey3_1_4

theorem case3PortValue3_1_5 : case3RowOk ((3,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry72 case3PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_1_0_batch).2).1).2))
#print axioms case3PortValue3_1_5

theorem case3PortKey3_1_5 : decide (((3,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey3_1_5

theorem case3PortValue3_1_6 : case3RowOk ((3,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry73 case3PortBLookup73 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_1_0_batch).2).2).1))
#print axioms case3PortValue3_1_6

theorem case3PortKey3_1_6 : decide (((3,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey3_1_6

theorem case3PortValue3_1_7 : case3RowOk ((3,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry74 case3PortBLookup74 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_1_0_batch).2).2).2))
#print axioms case3PortValue3_1_7

theorem case3PortKey3_1_7 : decide (((3,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey3_1_7

theorem case3PortValues3Part1 : case3R3Part1.all case3RowOk = true := by
  simp only [case3R3Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue3_1_0, case3PortValue3_1_1, case3PortValue3_1_2, case3PortValue3_1_3, case3PortValue3_1_4, case3PortValue3_1_5, case3PortValue3_1_6, case3PortValue3_1_7]
#print axioms case3PortValues3Part1

theorem case3PortKeys3Part1 : case3R3Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R3Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey3_1_0, case3PortKey3_1_1, case3PortKey3_1_2, case3PortKey3_1_3, case3PortKey3_1_4, case3PortKey3_1_5, case3PortKey3_1_6, case3PortKey3_1_7, True.intro⟩
#print axioms case3PortKeys3Part1

private theorem case3PortValue3_2_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry83.2) && (sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry89.2)) && ((sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry95.2) && (sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry75.2))) && (((sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry76.2) && (sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry77.2)) && ((sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry78.2) && (sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry84.2)))) = true := by decide +kernel

theorem case3PortValue3_2_0 : case3RowOk ((3,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry83 case3PortBLookup83 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_2_0_batch).1).1).1))
#print axioms case3PortValue3_2_0

theorem case3PortKey3_2_0 : decide (((3,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem83)
#print axioms case3PortKey3_2_0

theorem case3PortValue3_2_1 : case3RowOk ((3,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry89 case3PortBLookup89 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_2_0_batch).1).1).2))
#print axioms case3PortValue3_2_1

theorem case3PortKey3_2_1 : decide (((3,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem89)
#print axioms case3PortKey3_2_1

theorem case3PortValue3_2_2 : case3RowOk ((3,⟨1,1,1,1,8,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry95 case3PortBLookup95 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_2_0_batch).1).2).1))
#print axioms case3PortValue3_2_2

theorem case3PortKey3_2_2 : decide (((3,⟨1,1,1,1,8,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem95)
#print axioms case3PortKey3_2_2

theorem case3PortValue3_2_3 : case3RowOk ((3,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_2_0_batch).1).2).2))
#print axioms case3PortValue3_2_3

theorem case3PortKey3_2_3 : decide (((3,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey3_2_3

theorem case3PortValue3_2_4 : case3RowOk ((3,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry76 case3PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_2_0_batch).2).1).1))
#print axioms case3PortValue3_2_4

theorem case3PortKey3_2_4 : decide (((3,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey3_2_4

theorem case3PortValue3_2_5 : case3RowOk ((3,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry77 case3PortBLookup77 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_2_0_batch).2).1).2))
#print axioms case3PortValue3_2_5

theorem case3PortKey3_2_5 : decide (((3,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey3_2_5

theorem case3PortValue3_2_6 : case3RowOk ((3,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry78 case3PortBLookup78 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_2_0_batch).2).2).1))
#print axioms case3PortValue3_2_6

theorem case3PortKey3_2_6 : decide (((3,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey3_2_6

theorem case3PortValue3_2_7 : case3RowOk ((3,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry84 case3PortBLookup84 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_2_0_batch).2).2).2))
#print axioms case3PortValue3_2_7

theorem case3PortKey3_2_7 : decide (((3,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem84)
#print axioms case3PortKey3_2_7

theorem case3PortValues3Part2 : case3R3Part2.all case3RowOk = true := by
  simp only [case3R3Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue3_2_0, case3PortValue3_2_1, case3PortValue3_2_2, case3PortValue3_2_3, case3PortValue3_2_4, case3PortValue3_2_5, case3PortValue3_2_6, case3PortValue3_2_7]
#print axioms case3PortValues3Part2

theorem case3PortKeys3Part2 : case3R3Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R3Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey3_2_0, case3PortKey3_2_1, case3PortKey3_2_2, case3PortKey3_2_3, case3PortKey3_2_4, case3PortKey3_2_5, case3PortKey3_2_6, case3PortKey3_2_7, True.intro⟩
#print axioms case3PortKeys3Part2

private theorem case3PortValue3_3_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry90.2) && (sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry96.2)) && ((sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry79.2) && (sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry80.2))) && (((sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry85.2) && (sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry91.2)) && ((sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry97.2) && (sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry86.2)))) = true := by decide +kernel

theorem case3PortValue3_3_0 : case3RowOk ((3,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry90 case3PortBLookup90 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_3_0_batch).1).1).1))
#print axioms case3PortValue3_3_0

theorem case3PortKey3_3_0 : decide (((3,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem90)
#print axioms case3PortKey3_3_0

theorem case3PortValue3_3_1 : case3RowOk ((3,⟨1,1,1,1,6,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry96 case3PortBLookup96 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_3_0_batch).1).1).2))
#print axioms case3PortValue3_3_1

theorem case3PortKey3_3_1 : decide (((3,⟨1,1,1,1,6,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem96)
#print axioms case3PortKey3_3_1

theorem case3PortValue3_3_2 : case3RowOk ((3,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry79 case3PortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_3_0_batch).1).2).1))
#print axioms case3PortValue3_3_2

theorem case3PortKey3_3_2 : decide (((3,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey3_3_2

theorem case3PortValue3_3_3 : case3RowOk ((3,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry80 case3PortBLookup80 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_3_0_batch).1).2).2))
#print axioms case3PortValue3_3_3

theorem case3PortKey3_3_3 : decide (((3,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey3_3_3

theorem case3PortValue3_3_4 : case3RowOk ((3,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry85 case3PortBLookup85 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_3_0_batch).2).1).1))
#print axioms case3PortValue3_3_4

theorem case3PortKey3_3_4 : decide (((3,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem85)
#print axioms case3PortKey3_3_4

theorem case3PortValue3_3_5 : case3RowOk ((3,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry91 case3PortBLookup91 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_3_0_batch).2).1).2))
#print axioms case3PortValue3_3_5

theorem case3PortKey3_3_5 : decide (((3,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem91)
#print axioms case3PortKey3_3_5

theorem case3PortValue3_3_6 : case3RowOk ((3,⟨1,1,1,1,4,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry97 case3PortBLookup97 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_3_0_batch).2).2).1))
#print axioms case3PortValue3_3_6

theorem case3PortKey3_3_6 : decide (((3,⟨1,1,1,1,4,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem97)
#print axioms case3PortKey3_3_6

theorem case3PortValue3_3_7 : case3RowOk ((3,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry86 case3PortBLookup86 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_3_0_batch).2).2).2))
#print axioms case3PortValue3_3_7

theorem case3PortKey3_3_7 : decide (((3,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem86)
#print axioms case3PortKey3_3_7

theorem case3PortValues3Part3 : case3R3Part3.all case3RowOk = true := by
  simp only [case3R3Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue3_3_0, case3PortValue3_3_1, case3PortValue3_3_2, case3PortValue3_3_3, case3PortValue3_3_4, case3PortValue3_3_5, case3PortValue3_3_6, case3PortValue3_3_7]
#print axioms case3PortValues3Part3

theorem case3PortKeys3Part3 : case3R3Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R3Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey3_3_0, case3PortKey3_3_1, case3PortKey3_3_2, case3PortKey3_3_3, case3PortKey3_3_4, case3PortKey3_3_5, case3PortKey3_3_6, case3PortKey3_3_7, True.intro⟩
#print axioms case3PortKeys3Part3

private theorem case3PortValue3_4_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry92.2) && (sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry98.2)) && ((sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry99.2) && (sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry100.2))) && (((sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry101.2) && (sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry81.2)) && ((sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry82.2) && (sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry87.2)))) = true := by decide +kernel

theorem case3PortValue3_4_0 : case3RowOk ((3,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry92 case3PortBLookup92 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_4_0_batch).1).1).1))
#print axioms case3PortValue3_4_0

theorem case3PortKey3_4_0 : decide (((3,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem92)
#print axioms case3PortKey3_4_0

theorem case3PortValue3_4_1 : case3RowOk ((3,⟨1,1,1,1,2,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry98 case3PortBLookup98 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_4_0_batch).1).1).2))
#print axioms case3PortValue3_4_1

theorem case3PortKey3_4_1 : decide (((3,⟨1,1,1,1,2,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem98)
#print axioms case3PortKey3_4_1

theorem case3PortValue3_4_2 : case3RowOk ((3,⟨1,1,1,1,0,4⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry99 case3PortBLookup99 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_4_0_batch).1).2).1))
#print axioms case3PortValue3_4_2

theorem case3PortKey3_4_2 : decide (((3,⟨1,1,1,1,0,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem99)
#print axioms case3PortKey3_4_2

theorem case3PortValue3_4_3 : case3RowOk ((3,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry100 case3PortBLookup100 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_4_0_batch).1).2).2))
#print axioms case3PortValue3_4_3

theorem case3PortKey3_4_3 : decide (((3,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem100)
#print axioms case3PortKey3_4_3

theorem case3PortValue3_4_4 : case3RowOk ((3,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry101 case3PortBLookup101 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_4_0_batch).2).1).1))
#print axioms case3PortValue3_4_4

theorem case3PortKey3_4_4 : decide (((3,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem101)
#print axioms case3PortKey3_4_4

theorem case3PortValue3_4_5 : case3RowOk ((3,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry81 case3PortBLookup81 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_4_0_batch).2).1).2))
#print axioms case3PortValue3_4_5

theorem case3PortKey3_4_5 : decide (((3,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem81)
#print axioms case3PortKey3_4_5

theorem case3PortValue3_4_6 : case3RowOk ((3,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry82 case3PortBLookup82 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_4_0_batch).2).2).1))
#print axioms case3PortValue3_4_6

theorem case3PortKey3_4_6 : decide (((3,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem82)
#print axioms case3PortKey3_4_6

theorem case3PortValue3_4_7 : case3RowOk ((3,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry87 case3PortBLookup87 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_4_0_batch).2).2).2))
#print axioms case3PortValue3_4_7

theorem case3PortKey3_4_7 : decide (((3,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem87)
#print axioms case3PortKey3_4_7

theorem case3PortValues3Part4 : case3R3Part4.all case3RowOk = true := by
  simp only [case3R3Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue3_4_0, case3PortValue3_4_1, case3PortValue3_4_2, case3PortValue3_4_3, case3PortValue3_4_4, case3PortValue3_4_5, case3PortValue3_4_6, case3PortValue3_4_7]
#print axioms case3PortValues3Part4

theorem case3PortKeys3Part4 : case3R3Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R3Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey3_4_0, case3PortKey3_4_1, case3PortKey3_4_2, case3PortKey3_4_3, case3PortKey3_4_4, case3PortKey3_4_5, case3PortKey3_4_6, case3PortKey3_4_7, True.intro⟩
#print axioms case3PortKeys3Part4

private theorem case3PortValue3_5_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry93.2) && ((sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry102.2) && (sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry88.2))) && (((sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry94.2) && (sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry103.2)) && ((sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry104.2) && (sparseRow (case3LookupBlock case3BlockCache 3) case3BEntry105.2)))) = true := by decide +kernel

theorem case3PortValue3_5_0 : case3RowOk ((3,⟨1,1,2,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry93 case3PortBLookup93 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue3_5_0_batch).1).1))
#print axioms case3PortValue3_5_0

theorem case3PortKey3_5_0 : decide (((3,⟨1,1,2,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem93)
#print axioms case3PortKey3_5_0

theorem case3PortValue3_5_1 : case3RowOk ((3,⟨1,1,2,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry102 case3PortBLookup102 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_5_0_batch).1).2).1))
#print axioms case3PortValue3_5_1

theorem case3PortKey3_5_1 : decide (((3,⟨1,1,2,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem102)
#print axioms case3PortKey3_5_1

theorem case3PortValue3_5_2 : case3RowOk ((3,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry88 case3PortBLookup88 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_5_0_batch).1).2).2))
#print axioms case3PortValue3_5_2

theorem case3PortKey3_5_2 : decide (((3,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem88)
#print axioms case3PortKey3_5_2

theorem case3PortValue3_5_3 : case3RowOk ((3,⟨1,1,2,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry94 case3PortBLookup94 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_5_0_batch).2).1).1))
#print axioms case3PortValue3_5_3

theorem case3PortKey3_5_3 : decide (((3,⟨1,1,2,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem94)
#print axioms case3PortKey3_5_3

theorem case3PortValue3_5_4 : case3RowOk ((3,⟨1,1,2,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry103 case3PortBLookup103 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_5_0_batch).2).1).2))
#print axioms case3PortValue3_5_4

theorem case3PortKey3_5_4 : decide (((3,⟨1,1,2,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem103)
#print axioms case3PortKey3_5_4

theorem case3PortValue3_5_5 : case3RowOk ((3,⟨1,1,2,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry104 case3PortBLookup104 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_5_0_batch).2).2).1))
#print axioms case3PortValue3_5_5

theorem case3PortKey3_5_5 : decide (((3,⟨1,1,2,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem104)
#print axioms case3PortKey3_5_5

theorem case3PortValue3_5_6 : case3RowOk ((3,⟨1,1,3,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 3 case3BEntry105 case3PortBLookup105 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue3_5_0_batch).2).2).2))
#print axioms case3PortValue3_5_6

theorem case3PortKey3_5_6 : decide (((3,⟨1,1,3,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem105)
#print axioms case3PortKey3_5_6

theorem case3PortValues3Part5 : case3R3Part5.all case3RowOk = true := by
  simp only [case3R3Part5, List.all_cons, List.all_nil, Bool.true_and, case3PortValue3_5_0, case3PortValue3_5_1, case3PortValue3_5_2, case3PortValue3_5_3, case3PortValue3_5_4, case3PortValue3_5_5, case3PortValue3_5_6]
#print axioms case3PortValues3Part5

theorem case3PortKeys3Part5 : case3R3Part5.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R3Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey3_5_0, case3PortKey3_5_1, case3PortKey3_5_2, case3PortKey3_5_3, case3PortKey3_5_4, case3PortKey3_5_5, case3PortKey3_5_6, True.intro⟩
#print axioms case3PortKeys3Part5

theorem case3PortValues3 : case3R3.all case3RowOk = true := by
  simp only [case3R3, List.all_append, Bool.true_and, case3PortValues3Part0, case3PortValues3Part1, case3PortValues3Part2, case3PortValues3Part3, case3PortValues3Part4, case3PortValues3Part5]
#print axioms case3PortValues3

theorem case3PortKeys3 : case3R3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R3, List.all_append, Bool.true_and, case3PortKeys3Part0, case3PortKeys3Part1, case3PortKeys3Part2, case3PortKeys3Part3, case3PortKeys3Part4, case3PortKeys3Part5]
#print axioms case3PortKeys3

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue4_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry0.2) && (sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry1.2)) && ((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry2.2) && (sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry11.2))) && (((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry69.2) && (sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry70.2)) && ((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry71.2) && (sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry72.2)))) = true := by decide +kernel

theorem case3PortValue4_0_0 : case3RowOk ((4,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_0_0_batch).1).1).1))
#print axioms case3PortValue4_0_0

theorem case3PortKey4_0_0 : decide (((4,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey4_0_0

theorem case3PortValue4_0_1 : case3RowOk ((4,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry1 case3PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_0_0_batch).1).1).2))
#print axioms case3PortValue4_0_1

theorem case3PortKey4_0_1 : decide (((4,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey4_0_1

theorem case3PortValue4_0_2 : case3RowOk ((4,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry2 case3PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_0_0_batch).1).2).1))
#print axioms case3PortValue4_0_2

theorem case3PortKey4_0_2 : decide (((4,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey4_0_2

theorem case3PortValue4_0_3 : case3RowOk ((4,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry11 case3PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_0_0_batch).1).2).2))
#print axioms case3PortValue4_0_3

theorem case3PortKey4_0_3 : decide (((4,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey4_0_3

theorem case3PortValue4_0_4 : case3RowOk ((4,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_0_0_batch).2).1).1))
#print axioms case3PortValue4_0_4

theorem case3PortKey4_0_4 : decide (((4,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey4_0_4

theorem case3PortValue4_0_5 : case3RowOk ((4,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_0_0_batch).2).1).2))
#print axioms case3PortValue4_0_5

theorem case3PortKey4_0_5 : decide (((4,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey4_0_5

theorem case3PortValue4_0_6 : case3RowOk ((4,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_0_0_batch).2).2).1))
#print axioms case3PortValue4_0_6

theorem case3PortKey4_0_6 : decide (((4,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey4_0_6

theorem case3PortValue4_0_7 : case3RowOk ((4,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry72 case3PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_0_0_batch).2).2).2))
#print axioms case3PortValue4_0_7

theorem case3PortKey4_0_7 : decide (((4,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey4_0_7

theorem case3PortValues4Part0 : case3R4Part0.all case3RowOk = true := by
  simp only [case3R4Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue4_0_0, case3PortValue4_0_1, case3PortValue4_0_2, case3PortValue4_0_3, case3PortValue4_0_4, case3PortValue4_0_5, case3PortValue4_0_6, case3PortValue4_0_7]
#print axioms case3PortValues4Part0

theorem case3PortKeys4Part0 : case3R4Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R4Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey4_0_0, case3PortKey4_0_1, case3PortKey4_0_2, case3PortKey4_0_3, case3PortKey4_0_4, case3PortKey4_0_5, case3PortKey4_0_6, case3PortKey4_0_7, True.intro⟩
#print axioms case3PortKeys4Part0

private theorem case3PortValue4_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry73.2) && (sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry74.2)) && ((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry83.2) && (sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry89.2))) && (((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry95.2) && (sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry106.2)) && ((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry75.2) && (sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry76.2)))) = true := by decide +kernel

theorem case3PortValue4_1_0 : case3RowOk ((4,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry73 case3PortBLookup73 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_1_0_batch).1).1).1))
#print axioms case3PortValue4_1_0

theorem case3PortKey4_1_0 : decide (((4,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey4_1_0

theorem case3PortValue4_1_1 : case3RowOk ((4,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry74 case3PortBLookup74 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_1_0_batch).1).1).2))
#print axioms case3PortValue4_1_1

theorem case3PortKey4_1_1 : decide (((4,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey4_1_1

theorem case3PortValue4_1_2 : case3RowOk ((4,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry83 case3PortBLookup83 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_1_0_batch).1).2).1))
#print axioms case3PortValue4_1_2

theorem case3PortKey4_1_2 : decide (((4,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem83)
#print axioms case3PortKey4_1_2

theorem case3PortValue4_1_3 : case3RowOk ((4,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry89 case3PortBLookup89 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_1_0_batch).1).2).2))
#print axioms case3PortValue4_1_3

theorem case3PortKey4_1_3 : decide (((4,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem89)
#print axioms case3PortKey4_1_3

theorem case3PortValue4_1_4 : case3RowOk ((4,⟨1,1,1,1,8,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry95 case3PortBLookup95 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_1_0_batch).2).1).1))
#print axioms case3PortValue4_1_4

theorem case3PortKey4_1_4 : decide (((4,⟨1,1,1,1,8,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem95)
#print axioms case3PortKey4_1_4

theorem case3PortValue4_1_5 : case3RowOk ((4,⟨1,1,1,1,9,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry106 case3PortBLookup106 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_1_0_batch).2).1).2))
#print axioms case3PortValue4_1_5

theorem case3PortKey4_1_5 : decide (((4,⟨1,1,1,1,9,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem106)
#print axioms case3PortKey4_1_5

theorem case3PortValue4_1_6 : case3RowOk ((4,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_1_0_batch).2).2).1))
#print axioms case3PortValue4_1_6

theorem case3PortKey4_1_6 : decide (((4,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey4_1_6

theorem case3PortValue4_1_7 : case3RowOk ((4,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry76 case3PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_1_0_batch).2).2).2))
#print axioms case3PortValue4_1_7

theorem case3PortKey4_1_7 : decide (((4,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey4_1_7

theorem case3PortValues4Part1 : case3R4Part1.all case3RowOk = true := by
  simp only [case3R4Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue4_1_0, case3PortValue4_1_1, case3PortValue4_1_2, case3PortValue4_1_3, case3PortValue4_1_4, case3PortValue4_1_5, case3PortValue4_1_6, case3PortValue4_1_7]
#print axioms case3PortValues4Part1

theorem case3PortKeys4Part1 : case3R4Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R4Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey4_1_0, case3PortKey4_1_1, case3PortKey4_1_2, case3PortKey4_1_3, case3PortKey4_1_4, case3PortKey4_1_5, case3PortKey4_1_6, case3PortKey4_1_7, True.intro⟩
#print axioms case3PortKeys4Part1

private theorem case3PortValue4_2_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry77.2) && (sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry78.2)) && ((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry84.2) && (sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry90.2))) && (((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry96.2) && (sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry107.2)) && ((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry79.2) && (sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry80.2)))) = true := by decide +kernel

theorem case3PortValue4_2_0 : case3RowOk ((4,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry77 case3PortBLookup77 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_2_0_batch).1).1).1))
#print axioms case3PortValue4_2_0

theorem case3PortKey4_2_0 : decide (((4,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey4_2_0

theorem case3PortValue4_2_1 : case3RowOk ((4,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry78 case3PortBLookup78 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_2_0_batch).1).1).2))
#print axioms case3PortValue4_2_1

theorem case3PortKey4_2_1 : decide (((4,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey4_2_1

theorem case3PortValue4_2_2 : case3RowOk ((4,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry84 case3PortBLookup84 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_2_0_batch).1).2).1))
#print axioms case3PortValue4_2_2

theorem case3PortKey4_2_2 : decide (((4,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem84)
#print axioms case3PortKey4_2_2

theorem case3PortValue4_2_3 : case3RowOk ((4,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry90 case3PortBLookup90 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_2_0_batch).1).2).2))
#print axioms case3PortValue4_2_3

theorem case3PortKey4_2_3 : decide (((4,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem90)
#print axioms case3PortKey4_2_3

theorem case3PortValue4_2_4 : case3RowOk ((4,⟨1,1,1,1,6,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry96 case3PortBLookup96 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_2_0_batch).2).1).1))
#print axioms case3PortValue4_2_4

theorem case3PortKey4_2_4 : decide (((4,⟨1,1,1,1,6,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem96)
#print axioms case3PortKey4_2_4

theorem case3PortValue4_2_5 : case3RowOk ((4,⟨1,1,1,1,7,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry107 case3PortBLookup107 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_2_0_batch).2).1).2))
#print axioms case3PortValue4_2_5

theorem case3PortKey4_2_5 : decide (((4,⟨1,1,1,1,7,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem107)
#print axioms case3PortKey4_2_5

theorem case3PortValue4_2_6 : case3RowOk ((4,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry79 case3PortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_2_0_batch).2).2).1))
#print axioms case3PortValue4_2_6

theorem case3PortKey4_2_6 : decide (((4,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey4_2_6

theorem case3PortValue4_2_7 : case3RowOk ((4,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry80 case3PortBLookup80 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_2_0_batch).2).2).2))
#print axioms case3PortValue4_2_7

theorem case3PortKey4_2_7 : decide (((4,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey4_2_7

theorem case3PortValues4Part2 : case3R4Part2.all case3RowOk = true := by
  simp only [case3R4Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue4_2_0, case3PortValue4_2_1, case3PortValue4_2_2, case3PortValue4_2_3, case3PortValue4_2_4, case3PortValue4_2_5, case3PortValue4_2_6, case3PortValue4_2_7]
#print axioms case3PortValues4Part2

theorem case3PortKeys4Part2 : case3R4Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R4Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey4_2_0, case3PortKey4_2_1, case3PortKey4_2_2, case3PortKey4_2_3, case3PortKey4_2_4, case3PortKey4_2_5, case3PortKey4_2_6, case3PortKey4_2_7, True.intro⟩
#print axioms case3PortKeys4Part2

private theorem case3PortValue4_3_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry85.2) && (sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry91.2)) && ((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry97.2) && (sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry108.2))) && (((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry86.2) && (sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry92.2)) && ((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry98.2) && (sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry109.2)))) = true := by decide +kernel

theorem case3PortValue4_3_0 : case3RowOk ((4,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry85 case3PortBLookup85 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_3_0_batch).1).1).1))
#print axioms case3PortValue4_3_0

theorem case3PortKey4_3_0 : decide (((4,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem85)
#print axioms case3PortKey4_3_0

theorem case3PortValue4_3_1 : case3RowOk ((4,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry91 case3PortBLookup91 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_3_0_batch).1).1).2))
#print axioms case3PortValue4_3_1

theorem case3PortKey4_3_1 : decide (((4,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem91)
#print axioms case3PortKey4_3_1

theorem case3PortValue4_3_2 : case3RowOk ((4,⟨1,1,1,1,4,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry97 case3PortBLookup97 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_3_0_batch).1).2).1))
#print axioms case3PortValue4_3_2

theorem case3PortKey4_3_2 : decide (((4,⟨1,1,1,1,4,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem97)
#print axioms case3PortKey4_3_2

theorem case3PortValue4_3_3 : case3RowOk ((4,⟨1,1,1,1,5,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry108 case3PortBLookup108 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_3_0_batch).1).2).2))
#print axioms case3PortValue4_3_3

theorem case3PortKey4_3_3 : decide (((4,⟨1,1,1,1,5,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem108)
#print axioms case3PortKey4_3_3

theorem case3PortValue4_3_4 : case3RowOk ((4,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry86 case3PortBLookup86 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_3_0_batch).2).1).1))
#print axioms case3PortValue4_3_4

theorem case3PortKey4_3_4 : decide (((4,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem86)
#print axioms case3PortKey4_3_4

theorem case3PortValue4_3_5 : case3RowOk ((4,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry92 case3PortBLookup92 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_3_0_batch).2).1).2))
#print axioms case3PortValue4_3_5

theorem case3PortKey4_3_5 : decide (((4,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem92)
#print axioms case3PortKey4_3_5

theorem case3PortValue4_3_6 : case3RowOk ((4,⟨1,1,1,1,2,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry98 case3PortBLookup98 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_3_0_batch).2).2).1))
#print axioms case3PortValue4_3_6

theorem case3PortKey4_3_6 : decide (((4,⟨1,1,1,1,2,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem98)
#print axioms case3PortKey4_3_6

theorem case3PortValue4_3_7 : case3RowOk ((4,⟨1,1,1,1,3,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry109 case3PortBLookup109 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_3_0_batch).2).2).2))
#print axioms case3PortValue4_3_7

theorem case3PortKey4_3_7 : decide (((4,⟨1,1,1,1,3,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem109)
#print axioms case3PortKey4_3_7

theorem case3PortValues4Part3 : case3R4Part3.all case3RowOk = true := by
  simp only [case3R4Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue4_3_0, case3PortValue4_3_1, case3PortValue4_3_2, case3PortValue4_3_3, case3PortValue4_3_4, case3PortValue4_3_5, case3PortValue4_3_6, case3PortValue4_3_7]
#print axioms case3PortValues4Part3

theorem case3PortKeys4Part3 : case3R4Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R4Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey4_3_0, case3PortKey4_3_1, case3PortKey4_3_2, case3PortKey4_3_3, case3PortKey4_3_4, case3PortKey4_3_5, case3PortKey4_3_6, case3PortKey4_3_7, True.intro⟩
#print axioms case3PortKeys4Part3

private theorem case3PortValue4_4_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry99.2) && (sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry110.2)) && ((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry100.2) && (sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry101.2))) && (((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry111.2) && (sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry112.2)) && ((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry113.2) && (sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry114.2)))) = true := by decide +kernel

theorem case3PortValue4_4_0 : case3RowOk ((4,⟨1,1,1,1,0,4⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry99 case3PortBLookup99 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_4_0_batch).1).1).1))
#print axioms case3PortValue4_4_0

theorem case3PortKey4_4_0 : decide (((4,⟨1,1,1,1,0,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem99)
#print axioms case3PortKey4_4_0

theorem case3PortValue4_4_1 : case3RowOk ((4,⟨1,1,1,1,1,4⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry110 case3PortBLookup110 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_4_0_batch).1).1).2))
#print axioms case3PortValue4_4_1

theorem case3PortKey4_4_1 : decide (((4,⟨1,1,1,1,1,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem110)
#print axioms case3PortKey4_4_1

theorem case3PortValue4_4_2 : case3RowOk ((4,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry100 case3PortBLookup100 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_4_0_batch).1).2).1))
#print axioms case3PortValue4_4_2

theorem case3PortKey4_4_2 : decide (((4,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem100)
#print axioms case3PortKey4_4_2

theorem case3PortValue4_4_3 : case3RowOk ((4,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry101 case3PortBLookup101 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_4_0_batch).1).2).2))
#print axioms case3PortValue4_4_3

theorem case3PortKey4_4_3 : decide (((4,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem101)
#print axioms case3PortKey4_4_3

theorem case3PortValue4_4_4 : case3RowOk ((4,⟨1,1,1,2,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry111 case3PortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_4_0_batch).2).1).1))
#print axioms case3PortValue4_4_4

theorem case3PortKey4_4_4 : decide (((4,⟨1,1,1,2,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem111)
#print axioms case3PortKey4_4_4

theorem case3PortValue4_4_5 : case3RowOk ((4,⟨1,1,1,2,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry112 case3PortBLookup112 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_4_0_batch).2).1).2))
#print axioms case3PortValue4_4_5

theorem case3PortKey4_4_5 : decide (((4,⟨1,1,1,2,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem112)
#print axioms case3PortKey4_4_5

theorem case3PortValue4_4_6 : case3RowOk ((4,⟨1,1,1,2,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry113 case3PortBLookup113 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_4_0_batch).2).2).1))
#print axioms case3PortValue4_4_6

theorem case3PortKey4_4_6 : decide (((4,⟨1,1,1,2,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem113)
#print axioms case3PortKey4_4_6

theorem case3PortValue4_4_7 : case3RowOk ((4,⟨1,1,1,2,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry114 case3PortBLookup114 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_4_0_batch).2).2).2))
#print axioms case3PortValue4_4_7

theorem case3PortKey4_4_7 : decide (((4,⟨1,1,1,2,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem114)
#print axioms case3PortKey4_4_7

theorem case3PortValues4Part4 : case3R4Part4.all case3RowOk = true := by
  simp only [case3R4Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue4_4_0, case3PortValue4_4_1, case3PortValue4_4_2, case3PortValue4_4_3, case3PortValue4_4_4, case3PortValue4_4_5, case3PortValue4_4_6, case3PortValue4_4_7]
#print axioms case3PortValues4Part4

theorem case3PortKeys4Part4 : case3R4Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R4Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey4_4_0, case3PortKey4_4_1, case3PortKey4_4_2, case3PortKey4_4_3, case3PortKey4_4_4, case3PortKey4_4_5, case3PortKey4_4_6, case3PortKey4_4_7, True.intro⟩
#print axioms case3PortKeys4Part4

private theorem case3PortValue4_5_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry81.2) && (sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry82.2)) && ((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry87.2) && (sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry93.2))) && (((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry102.2) && (sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry115.2)) && ((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry88.2) && (sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry94.2)))) = true := by decide +kernel

theorem case3PortValue4_5_0 : case3RowOk ((4,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry81 case3PortBLookup81 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_5_0_batch).1).1).1))
#print axioms case3PortValue4_5_0

theorem case3PortKey4_5_0 : decide (((4,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem81)
#print axioms case3PortKey4_5_0

theorem case3PortValue4_5_1 : case3RowOk ((4,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry82 case3PortBLookup82 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_5_0_batch).1).1).2))
#print axioms case3PortValue4_5_1

theorem case3PortKey4_5_1 : decide (((4,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem82)
#print axioms case3PortKey4_5_1

theorem case3PortValue4_5_2 : case3RowOk ((4,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry87 case3PortBLookup87 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_5_0_batch).1).2).1))
#print axioms case3PortValue4_5_2

theorem case3PortKey4_5_2 : decide (((4,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem87)
#print axioms case3PortKey4_5_2

theorem case3PortValue4_5_3 : case3RowOk ((4,⟨1,1,2,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry93 case3PortBLookup93 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_5_0_batch).1).2).2))
#print axioms case3PortValue4_5_3

theorem case3PortKey4_5_3 : decide (((4,⟨1,1,2,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem93)
#print axioms case3PortKey4_5_3

theorem case3PortValue4_5_4 : case3RowOk ((4,⟨1,1,2,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry102 case3PortBLookup102 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_5_0_batch).2).1).1))
#print axioms case3PortValue4_5_4

theorem case3PortKey4_5_4 : decide (((4,⟨1,1,2,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem102)
#print axioms case3PortKey4_5_4

theorem case3PortValue4_5_5 : case3RowOk ((4,⟨1,1,2,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry115 case3PortBLookup115 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_5_0_batch).2).1).2))
#print axioms case3PortValue4_5_5

theorem case3PortKey4_5_5 : decide (((4,⟨1,1,2,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem115)
#print axioms case3PortKey4_5_5

theorem case3PortValue4_5_6 : case3RowOk ((4,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry88 case3PortBLookup88 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_5_0_batch).2).2).1))
#print axioms case3PortValue4_5_6

theorem case3PortKey4_5_6 : decide (((4,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem88)
#print axioms case3PortKey4_5_6

theorem case3PortValue4_5_7 : case3RowOk ((4,⟨1,1,2,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry94 case3PortBLookup94 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_5_0_batch).2).2).2))
#print axioms case3PortValue4_5_7

theorem case3PortKey4_5_7 : decide (((4,⟨1,1,2,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem94)
#print axioms case3PortKey4_5_7

theorem case3PortValues4Part5 : case3R4Part5.all case3RowOk = true := by
  simp only [case3R4Part5, List.all_cons, List.all_nil, Bool.true_and, case3PortValue4_5_0, case3PortValue4_5_1, case3PortValue4_5_2, case3PortValue4_5_3, case3PortValue4_5_4, case3PortValue4_5_5, case3PortValue4_5_6, case3PortValue4_5_7]
#print axioms case3PortValues4Part5

theorem case3PortKeys4Part5 : case3R4Part5.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R4Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey4_5_0, case3PortKey4_5_1, case3PortKey4_5_2, case3PortKey4_5_3, case3PortKey4_5_4, case3PortKey4_5_5, case3PortKey4_5_6, case3PortKey4_5_7, True.intro⟩
#print axioms case3PortKeys4Part5

private theorem case3PortValue4_6_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry103.2) && ((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry116.2) && (sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry104.2))) && ((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry117.2) && ((sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry105.2) && (sparseRow (case3LookupBlock case3BlockCache 4) case3BEntry118.2)))) = true := by decide +kernel

theorem case3PortValue4_6_0 : case3RowOk ((4,⟨1,1,2,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry103 case3PortBLookup103 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue4_6_0_batch).1).1))
#print axioms case3PortValue4_6_0

theorem case3PortKey4_6_0 : decide (((4,⟨1,1,2,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem103)
#print axioms case3PortKey4_6_0

theorem case3PortValue4_6_1 : case3RowOk ((4,⟨1,1,2,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry116 case3PortBLookup116 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_6_0_batch).1).2).1))
#print axioms case3PortValue4_6_1

theorem case3PortKey4_6_1 : decide (((4,⟨1,1,2,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem116)
#print axioms case3PortKey4_6_1

theorem case3PortValue4_6_2 : case3RowOk ((4,⟨1,1,2,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry104 case3PortBLookup104 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_6_0_batch).1).2).2))
#print axioms case3PortValue4_6_2

theorem case3PortKey4_6_2 : decide (((4,⟨1,1,2,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem104)
#print axioms case3PortKey4_6_2

theorem case3PortValue4_6_3 : case3RowOk ((4,⟨1,1,2,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry117 case3PortBLookup117 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue4_6_0_batch).2).1))
#print axioms case3PortValue4_6_3

theorem case3PortKey4_6_3 : decide (((4,⟨1,1,2,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem117)
#print axioms case3PortKey4_6_3

theorem case3PortValue4_6_4 : case3RowOk ((4,⟨1,1,3,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry105 case3PortBLookup105 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_6_0_batch).2).2).1))
#print axioms case3PortValue4_6_4

theorem case3PortKey4_6_4 : decide (((4,⟨1,1,3,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem105)
#print axioms case3PortKey4_6_4

theorem case3PortValue4_6_5 : case3RowOk ((4,⟨1,1,3,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 4 case3BEntry118 case3PortBLookup118 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue4_6_0_batch).2).2).2))
#print axioms case3PortValue4_6_5

theorem case3PortKey4_6_5 : decide (((4,⟨1,1,3,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem118)
#print axioms case3PortKey4_6_5

theorem case3PortValues4Part6 : case3R4Part6.all case3RowOk = true := by
  simp only [case3R4Part6, List.all_cons, List.all_nil, Bool.true_and, case3PortValue4_6_0, case3PortValue4_6_1, case3PortValue4_6_2, case3PortValue4_6_3, case3PortValue4_6_4, case3PortValue4_6_5]
#print axioms case3PortValues4Part6

theorem case3PortKeys4Part6 : case3R4Part6.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R4Part6, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey4_6_0, case3PortKey4_6_1, case3PortKey4_6_2, case3PortKey4_6_3, case3PortKey4_6_4, case3PortKey4_6_5, True.intro⟩
#print axioms case3PortKeys4Part6

theorem case3PortValues4 : case3R4.all case3RowOk = true := by
  simp only [case3R4, List.all_append, Bool.true_and, case3PortValues4Part0, case3PortValues4Part1, case3PortValues4Part2, case3PortValues4Part3, case3PortValues4Part4, case3PortValues4Part5, case3PortValues4Part6]
#print axioms case3PortValues4

theorem case3PortKeys4 : case3R4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R4, List.all_append, Bool.true_and, case3PortKeys4Part0, case3PortKeys4Part1, case3PortKeys4Part2, case3PortKeys4Part3, case3PortKeys4Part4, case3PortKeys4Part5, case3PortKeys4Part6]
#print axioms case3PortKeys4

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue5_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry0.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry69.2)) && ((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry70.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry71.2))) && (((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry72.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry73.2)) && ((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry74.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry83.2)))) = true := by decide +kernel

theorem case3PortValue5_0_0 : case3RowOk ((5,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_0_0_batch).1).1).1))
#print axioms case3PortValue5_0_0

theorem case3PortKey5_0_0 : decide (((5,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey5_0_0

theorem case3PortValue5_0_1 : case3RowOk ((5,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_0_0_batch).1).1).2))
#print axioms case3PortValue5_0_1

theorem case3PortKey5_0_1 : decide (((5,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey5_0_1

theorem case3PortValue5_0_2 : case3RowOk ((5,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_0_0_batch).1).2).1))
#print axioms case3PortValue5_0_2

theorem case3PortKey5_0_2 : decide (((5,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey5_0_2

theorem case3PortValue5_0_3 : case3RowOk ((5,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_0_0_batch).1).2).2))
#print axioms case3PortValue5_0_3

theorem case3PortKey5_0_3 : decide (((5,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey5_0_3

theorem case3PortValue5_0_4 : case3RowOk ((5,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry72 case3PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_0_0_batch).2).1).1))
#print axioms case3PortValue5_0_4

theorem case3PortKey5_0_4 : decide (((5,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey5_0_4

theorem case3PortValue5_0_5 : case3RowOk ((5,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry73 case3PortBLookup73 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_0_0_batch).2).1).2))
#print axioms case3PortValue5_0_5

theorem case3PortKey5_0_5 : decide (((5,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey5_0_5

theorem case3PortValue5_0_6 : case3RowOk ((5,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry74 case3PortBLookup74 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_0_0_batch).2).2).1))
#print axioms case3PortValue5_0_6

theorem case3PortKey5_0_6 : decide (((5,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey5_0_6

theorem case3PortValue5_0_7 : case3RowOk ((5,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry83 case3PortBLookup83 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_0_0_batch).2).2).2))
#print axioms case3PortValue5_0_7

theorem case3PortKey5_0_7 : decide (((5,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem83)
#print axioms case3PortKey5_0_7

theorem case3PortValues5Part0 : case3R5Part0.all case3RowOk = true := by
  simp only [case3R5Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue5_0_0, case3PortValue5_0_1, case3PortValue5_0_2, case3PortValue5_0_3, case3PortValue5_0_4, case3PortValue5_0_5, case3PortValue5_0_6, case3PortValue5_0_7]
#print axioms case3PortValues5Part0

theorem case3PortKeys5Part0 : case3R5Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey5_0_0, case3PortKey5_0_1, case3PortKey5_0_2, case3PortKey5_0_3, case3PortKey5_0_4, case3PortKey5_0_5, case3PortKey5_0_6, case3PortKey5_0_7, True.intro⟩
#print axioms case3PortKeys5Part0

private theorem case3PortValue5_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry89.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry95.2)) && ((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry106.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry119.2))) && (((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry75.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry76.2)) && ((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry77.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry78.2)))) = true := by decide +kernel

theorem case3PortValue5_1_0 : case3RowOk ((5,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry89 case3PortBLookup89 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_1_0_batch).1).1).1))
#print axioms case3PortValue5_1_0

theorem case3PortKey5_1_0 : decide (((5,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem89)
#print axioms case3PortKey5_1_0

theorem case3PortValue5_1_1 : case3RowOk ((5,⟨1,1,1,1,8,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry95 case3PortBLookup95 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_1_0_batch).1).1).2))
#print axioms case3PortValue5_1_1

theorem case3PortKey5_1_1 : decide (((5,⟨1,1,1,1,8,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem95)
#print axioms case3PortKey5_1_1

theorem case3PortValue5_1_2 : case3RowOk ((5,⟨1,1,1,1,9,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry106 case3PortBLookup106 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_1_0_batch).1).2).1))
#print axioms case3PortValue5_1_2

theorem case3PortKey5_1_2 : decide (((5,⟨1,1,1,1,9,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem106)
#print axioms case3PortKey5_1_2

theorem case3PortValue5_1_3 : case3RowOk ((5,⟨1,1,1,1,10,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry119 case3PortBLookup119 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_1_0_batch).1).2).2))
#print axioms case3PortValue5_1_3

theorem case3PortKey5_1_3 : decide (((5,⟨1,1,1,1,10,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem119)
#print axioms case3PortKey5_1_3

theorem case3PortValue5_1_4 : case3RowOk ((5,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_1_0_batch).2).1).1))
#print axioms case3PortValue5_1_4

theorem case3PortKey5_1_4 : decide (((5,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey5_1_4

theorem case3PortValue5_1_5 : case3RowOk ((5,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry76 case3PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_1_0_batch).2).1).2))
#print axioms case3PortValue5_1_5

theorem case3PortKey5_1_5 : decide (((5,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey5_1_5

theorem case3PortValue5_1_6 : case3RowOk ((5,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry77 case3PortBLookup77 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_1_0_batch).2).2).1))
#print axioms case3PortValue5_1_6

theorem case3PortKey5_1_6 : decide (((5,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey5_1_6

theorem case3PortValue5_1_7 : case3RowOk ((5,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry78 case3PortBLookup78 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_1_0_batch).2).2).2))
#print axioms case3PortValue5_1_7

theorem case3PortKey5_1_7 : decide (((5,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey5_1_7

theorem case3PortValues5Part1 : case3R5Part1.all case3RowOk = true := by
  simp only [case3R5Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue5_1_0, case3PortValue5_1_1, case3PortValue5_1_2, case3PortValue5_1_3, case3PortValue5_1_4, case3PortValue5_1_5, case3PortValue5_1_6, case3PortValue5_1_7]
#print axioms case3PortValues5Part1

theorem case3PortKeys5Part1 : case3R5Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey5_1_0, case3PortKey5_1_1, case3PortKey5_1_2, case3PortKey5_1_3, case3PortKey5_1_4, case3PortKey5_1_5, case3PortKey5_1_6, case3PortKey5_1_7, True.intro⟩
#print axioms case3PortKeys5Part1

private theorem case3PortValue5_2_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry84.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry90.2)) && ((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry96.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry107.2))) && (((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry120.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry79.2)) && ((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry80.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry85.2)))) = true := by decide +kernel

theorem case3PortValue5_2_0 : case3RowOk ((5,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry84 case3PortBLookup84 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_2_0_batch).1).1).1))
#print axioms case3PortValue5_2_0

theorem case3PortKey5_2_0 : decide (((5,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem84)
#print axioms case3PortKey5_2_0

theorem case3PortValue5_2_1 : case3RowOk ((5,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry90 case3PortBLookup90 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_2_0_batch).1).1).2))
#print axioms case3PortValue5_2_1

theorem case3PortKey5_2_1 : decide (((5,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem90)
#print axioms case3PortKey5_2_1

theorem case3PortValue5_2_2 : case3RowOk ((5,⟨1,1,1,1,6,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry96 case3PortBLookup96 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_2_0_batch).1).2).1))
#print axioms case3PortValue5_2_2

theorem case3PortKey5_2_2 : decide (((5,⟨1,1,1,1,6,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem96)
#print axioms case3PortKey5_2_2

theorem case3PortValue5_2_3 : case3RowOk ((5,⟨1,1,1,1,7,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry107 case3PortBLookup107 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_2_0_batch).1).2).2))
#print axioms case3PortValue5_2_3

theorem case3PortKey5_2_3 : decide (((5,⟨1,1,1,1,7,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem107)
#print axioms case3PortKey5_2_3

theorem case3PortValue5_2_4 : case3RowOk ((5,⟨1,1,1,1,8,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry120 case3PortBLookup120 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_2_0_batch).2).1).1))
#print axioms case3PortValue5_2_4

theorem case3PortKey5_2_4 : decide (((5,⟨1,1,1,1,8,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem120)
#print axioms case3PortKey5_2_4

theorem case3PortValue5_2_5 : case3RowOk ((5,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry79 case3PortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_2_0_batch).2).1).2))
#print axioms case3PortValue5_2_5

theorem case3PortKey5_2_5 : decide (((5,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey5_2_5

theorem case3PortValue5_2_6 : case3RowOk ((5,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry80 case3PortBLookup80 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_2_0_batch).2).2).1))
#print axioms case3PortValue5_2_6

theorem case3PortKey5_2_6 : decide (((5,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey5_2_6

theorem case3PortValue5_2_7 : case3RowOk ((5,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry85 case3PortBLookup85 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_2_0_batch).2).2).2))
#print axioms case3PortValue5_2_7

theorem case3PortKey5_2_7 : decide (((5,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem85)
#print axioms case3PortKey5_2_7

theorem case3PortValues5Part2 : case3R5Part2.all case3RowOk = true := by
  simp only [case3R5Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue5_2_0, case3PortValue5_2_1, case3PortValue5_2_2, case3PortValue5_2_3, case3PortValue5_2_4, case3PortValue5_2_5, case3PortValue5_2_6, case3PortValue5_2_7]
#print axioms case3PortValues5Part2

theorem case3PortKeys5Part2 : case3R5Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey5_2_0, case3PortKey5_2_1, case3PortKey5_2_2, case3PortKey5_2_3, case3PortKey5_2_4, case3PortKey5_2_5, case3PortKey5_2_6, case3PortKey5_2_7, True.intro⟩
#print axioms case3PortKeys5Part2

private theorem case3PortValue5_3_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry91.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry97.2)) && ((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry108.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry121.2))) && (((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry86.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry92.2)) && ((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry98.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry109.2)))) = true := by decide +kernel

theorem case3PortValue5_3_0 : case3RowOk ((5,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry91 case3PortBLookup91 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_3_0_batch).1).1).1))
#print axioms case3PortValue5_3_0

theorem case3PortKey5_3_0 : decide (((5,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem91)
#print axioms case3PortKey5_3_0

theorem case3PortValue5_3_1 : case3RowOk ((5,⟨1,1,1,1,4,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry97 case3PortBLookup97 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_3_0_batch).1).1).2))
#print axioms case3PortValue5_3_1

theorem case3PortKey5_3_1 : decide (((5,⟨1,1,1,1,4,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem97)
#print axioms case3PortKey5_3_1

theorem case3PortValue5_3_2 : case3RowOk ((5,⟨1,1,1,1,5,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry108 case3PortBLookup108 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_3_0_batch).1).2).1))
#print axioms case3PortValue5_3_2

theorem case3PortKey5_3_2 : decide (((5,⟨1,1,1,1,5,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem108)
#print axioms case3PortKey5_3_2

theorem case3PortValue5_3_3 : case3RowOk ((5,⟨1,1,1,1,6,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry121 case3PortBLookup121 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_3_0_batch).1).2).2))
#print axioms case3PortValue5_3_3

theorem case3PortKey5_3_3 : decide (((5,⟨1,1,1,1,6,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem121)
#print axioms case3PortKey5_3_3

theorem case3PortValue5_3_4 : case3RowOk ((5,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry86 case3PortBLookup86 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_3_0_batch).2).1).1))
#print axioms case3PortValue5_3_4

theorem case3PortKey5_3_4 : decide (((5,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem86)
#print axioms case3PortKey5_3_4

theorem case3PortValue5_3_5 : case3RowOk ((5,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry92 case3PortBLookup92 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_3_0_batch).2).1).2))
#print axioms case3PortValue5_3_5

theorem case3PortKey5_3_5 : decide (((5,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem92)
#print axioms case3PortKey5_3_5

theorem case3PortValue5_3_6 : case3RowOk ((5,⟨1,1,1,1,2,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry98 case3PortBLookup98 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_3_0_batch).2).2).1))
#print axioms case3PortValue5_3_6

theorem case3PortKey5_3_6 : decide (((5,⟨1,1,1,1,2,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem98)
#print axioms case3PortKey5_3_6

theorem case3PortValue5_3_7 : case3RowOk ((5,⟨1,1,1,1,3,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry109 case3PortBLookup109 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_3_0_batch).2).2).2))
#print axioms case3PortValue5_3_7

theorem case3PortKey5_3_7 : decide (((5,⟨1,1,1,1,3,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem109)
#print axioms case3PortKey5_3_7

theorem case3PortValues5Part3 : case3R5Part3.all case3RowOk = true := by
  simp only [case3R5Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue5_3_0, case3PortValue5_3_1, case3PortValue5_3_2, case3PortValue5_3_3, case3PortValue5_3_4, case3PortValue5_3_5, case3PortValue5_3_6, case3PortValue5_3_7]
#print axioms case3PortValues5Part3

theorem case3PortKeys5Part3 : case3R5Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey5_3_0, case3PortKey5_3_1, case3PortKey5_3_2, case3PortKey5_3_3, case3PortKey5_3_4, case3PortKey5_3_5, case3PortKey5_3_6, case3PortKey5_3_7, True.intro⟩
#print axioms case3PortKeys5Part3

private theorem case3PortValue5_4_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry122.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry99.2)) && ((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry110.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry123.2))) && (((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry124.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry100.2)) && ((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry101.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry111.2)))) = true := by decide +kernel

theorem case3PortValue5_4_0 : case3RowOk ((5,⟨1,1,1,1,4,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry122 case3PortBLookup122 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_4_0_batch).1).1).1))
#print axioms case3PortValue5_4_0

theorem case3PortKey5_4_0 : decide (((5,⟨1,1,1,1,4,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem122)
#print axioms case3PortKey5_4_0

theorem case3PortValue5_4_1 : case3RowOk ((5,⟨1,1,1,1,0,4⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry99 case3PortBLookup99 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_4_0_batch).1).1).2))
#print axioms case3PortValue5_4_1

theorem case3PortKey5_4_1 : decide (((5,⟨1,1,1,1,0,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem99)
#print axioms case3PortKey5_4_1

theorem case3PortValue5_4_2 : case3RowOk ((5,⟨1,1,1,1,1,4⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry110 case3PortBLookup110 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_4_0_batch).1).2).1))
#print axioms case3PortValue5_4_2

theorem case3PortKey5_4_2 : decide (((5,⟨1,1,1,1,1,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem110)
#print axioms case3PortKey5_4_2

theorem case3PortValue5_4_3 : case3RowOk ((5,⟨1,1,1,1,2,4⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry123 case3PortBLookup123 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_4_0_batch).1).2).2))
#print axioms case3PortValue5_4_3

theorem case3PortKey5_4_3 : decide (((5,⟨1,1,1,1,2,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem123)
#print axioms case3PortKey5_4_3

theorem case3PortValue5_4_4 : case3RowOk ((5,⟨1,1,1,1,0,5⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry124 case3PortBLookup124 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_4_0_batch).2).1).1))
#print axioms case3PortValue5_4_4

theorem case3PortKey5_4_4 : decide (((5,⟨1,1,1,1,0,5⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem124)
#print axioms case3PortKey5_4_4

theorem case3PortValue5_4_5 : case3RowOk ((5,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry100 case3PortBLookup100 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_4_0_batch).2).1).2))
#print axioms case3PortValue5_4_5

theorem case3PortKey5_4_5 : decide (((5,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem100)
#print axioms case3PortKey5_4_5

theorem case3PortValue5_4_6 : case3RowOk ((5,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry101 case3PortBLookup101 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_4_0_batch).2).2).1))
#print axioms case3PortValue5_4_6

theorem case3PortKey5_4_6 : decide (((5,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem101)
#print axioms case3PortKey5_4_6

theorem case3PortValue5_4_7 : case3RowOk ((5,⟨1,1,1,2,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry111 case3PortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_4_0_batch).2).2).2))
#print axioms case3PortValue5_4_7

theorem case3PortKey5_4_7 : decide (((5,⟨1,1,1,2,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem111)
#print axioms case3PortKey5_4_7

theorem case3PortValues5Part4 : case3R5Part4.all case3RowOk = true := by
  simp only [case3R5Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue5_4_0, case3PortValue5_4_1, case3PortValue5_4_2, case3PortValue5_4_3, case3PortValue5_4_4, case3PortValue5_4_5, case3PortValue5_4_6, case3PortValue5_4_7]
#print axioms case3PortValues5Part4

theorem case3PortKeys5Part4 : case3R5Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey5_4_0, case3PortKey5_4_1, case3PortKey5_4_2, case3PortKey5_4_3, case3PortKey5_4_4, case3PortKey5_4_5, case3PortKey5_4_6, case3PortKey5_4_7, True.intro⟩
#print axioms case3PortKeys5Part4

private theorem case3PortValue5_5_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry112.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry125.2)) && ((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry126.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry113.2))) && (((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry114.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry127.2)) && ((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry128.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry129.2)))) = true := by decide +kernel

theorem case3PortValue5_5_0 : case3RowOk ((5,⟨1,1,1,2,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry112 case3PortBLookup112 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_5_0_batch).1).1).1))
#print axioms case3PortValue5_5_0

theorem case3PortKey5_5_0 : decide (((5,⟨1,1,1,2,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem112)
#print axioms case3PortKey5_5_0

theorem case3PortValue5_5_1 : case3RowOk ((5,⟨1,1,1,2,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry125 case3PortBLookup125 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_5_0_batch).1).1).2))
#print axioms case3PortValue5_5_1

theorem case3PortKey5_5_1 : decide (((5,⟨1,1,1,2,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem125)
#print axioms case3PortKey5_5_1

theorem case3PortValue5_5_2 : case3RowOk ((5,⟨1,1,1,2,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry126 case3PortBLookup126 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_5_0_batch).1).2).1))
#print axioms case3PortValue5_5_2

theorem case3PortKey5_5_2 : decide (((5,⟨1,1,1,2,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem126)
#print axioms case3PortKey5_5_2

theorem case3PortValue5_5_3 : case3RowOk ((5,⟨1,1,1,2,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry113 case3PortBLookup113 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_5_0_batch).1).2).2))
#print axioms case3PortValue5_5_3

theorem case3PortKey5_5_3 : decide (((5,⟨1,1,1,2,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem113)
#print axioms case3PortKey5_5_3

theorem case3PortValue5_5_4 : case3RowOk ((5,⟨1,1,1,2,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry114 case3PortBLookup114 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_5_0_batch).2).1).1))
#print axioms case3PortValue5_5_4

theorem case3PortKey5_5_4 : decide (((5,⟨1,1,1,2,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem114)
#print axioms case3PortKey5_5_4

theorem case3PortValue5_5_5 : case3RowOk ((5,⟨1,1,1,2,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry127 case3PortBLookup127 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_5_0_batch).2).1).2))
#print axioms case3PortValue5_5_5

theorem case3PortKey5_5_5 : decide (((5,⟨1,1,1,2,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem127)
#print axioms case3PortKey5_5_5

theorem case3PortValue5_5_6 : case3RowOk ((5,⟨1,1,1,2,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry128 case3PortBLookup128 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_5_0_batch).2).2).1))
#print axioms case3PortValue5_5_6

theorem case3PortKey5_5_6 : decide (((5,⟨1,1,1,2,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem128)
#print axioms case3PortKey5_5_6

theorem case3PortValue5_5_7 : case3RowOk ((5,⟨1,1,1,2,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry129 case3PortBLookup129 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_5_0_batch).2).2).2))
#print axioms case3PortValue5_5_7

theorem case3PortKey5_5_7 : decide (((5,⟨1,1,1,2,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem129)
#print axioms case3PortKey5_5_7

theorem case3PortValues5Part5 : case3R5Part5.all case3RowOk = true := by
  simp only [case3R5Part5, List.all_cons, List.all_nil, Bool.true_and, case3PortValue5_5_0, case3PortValue5_5_1, case3PortValue5_5_2, case3PortValue5_5_3, case3PortValue5_5_4, case3PortValue5_5_5, case3PortValue5_5_6, case3PortValue5_5_7]
#print axioms case3PortValues5Part5

theorem case3PortKeys5Part5 : case3R5Part5.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey5_5_0, case3PortKey5_5_1, case3PortKey5_5_2, case3PortKey5_5_3, case3PortKey5_5_4, case3PortKey5_5_5, case3PortKey5_5_6, case3PortKey5_5_7, True.intro⟩
#print axioms case3PortKeys5Part5

private theorem case3PortValue5_6_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry130.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry131.2)) && ((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry81.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry82.2))) && (((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry87.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry93.2)) && ((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry102.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry115.2)))) = true := by decide +kernel

theorem case3PortValue5_6_0 : case3RowOk ((5,⟨1,1,1,2,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry130 case3PortBLookup130 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_6_0_batch).1).1).1))
#print axioms case3PortValue5_6_0

theorem case3PortKey5_6_0 : decide (((5,⟨1,1,1,2,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem130)
#print axioms case3PortKey5_6_0

theorem case3PortValue5_6_1 : case3RowOk ((5,⟨1,1,1,3,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry131 case3PortBLookup131 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_6_0_batch).1).1).2))
#print axioms case3PortValue5_6_1

theorem case3PortKey5_6_1 : decide (((5,⟨1,1,1,3,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem131)
#print axioms case3PortKey5_6_1

theorem case3PortValue5_6_2 : case3RowOk ((5,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry81 case3PortBLookup81 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_6_0_batch).1).2).1))
#print axioms case3PortValue5_6_2

theorem case3PortKey5_6_2 : decide (((5,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem81)
#print axioms case3PortKey5_6_2

theorem case3PortValue5_6_3 : case3RowOk ((5,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry82 case3PortBLookup82 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_6_0_batch).1).2).2))
#print axioms case3PortValue5_6_3

theorem case3PortKey5_6_3 : decide (((5,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem82)
#print axioms case3PortKey5_6_3

theorem case3PortValue5_6_4 : case3RowOk ((5,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry87 case3PortBLookup87 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_6_0_batch).2).1).1))
#print axioms case3PortValue5_6_4

theorem case3PortKey5_6_4 : decide (((5,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem87)
#print axioms case3PortKey5_6_4

theorem case3PortValue5_6_5 : case3RowOk ((5,⟨1,1,2,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry93 case3PortBLookup93 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_6_0_batch).2).1).2))
#print axioms case3PortValue5_6_5

theorem case3PortKey5_6_5 : decide (((5,⟨1,1,2,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem93)
#print axioms case3PortKey5_6_5

theorem case3PortValue5_6_6 : case3RowOk ((5,⟨1,1,2,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry102 case3PortBLookup102 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_6_0_batch).2).2).1))
#print axioms case3PortValue5_6_6

theorem case3PortKey5_6_6 : decide (((5,⟨1,1,2,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem102)
#print axioms case3PortKey5_6_6

theorem case3PortValue5_6_7 : case3RowOk ((5,⟨1,1,2,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry115 case3PortBLookup115 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_6_0_batch).2).2).2))
#print axioms case3PortValue5_6_7

theorem case3PortKey5_6_7 : decide (((5,⟨1,1,2,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem115)
#print axioms case3PortKey5_6_7

theorem case3PortValues5Part6 : case3R5Part6.all case3RowOk = true := by
  simp only [case3R5Part6, List.all_cons, List.all_nil, Bool.true_and, case3PortValue5_6_0, case3PortValue5_6_1, case3PortValue5_6_2, case3PortValue5_6_3, case3PortValue5_6_4, case3PortValue5_6_5, case3PortValue5_6_6, case3PortValue5_6_7]
#print axioms case3PortValues5Part6

theorem case3PortKeys5Part6 : case3R5Part6.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5Part6, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey5_6_0, case3PortKey5_6_1, case3PortKey5_6_2, case3PortKey5_6_3, case3PortKey5_6_4, case3PortKey5_6_5, case3PortKey5_6_6, case3PortKey5_6_7, True.intro⟩
#print axioms case3PortKeys5Part6

private theorem case3PortValue5_7_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry132.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry88.2)) && ((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry94.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry103.2))) && (((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry116.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry133.2)) && ((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry104.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry117.2)))) = true := by decide +kernel

theorem case3PortValue5_7_0 : case3RowOk ((5,⟨1,1,2,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry132 case3PortBLookup132 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_7_0_batch).1).1).1))
#print axioms case3PortValue5_7_0

theorem case3PortKey5_7_0 : decide (((5,⟨1,1,2,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem132)
#print axioms case3PortKey5_7_0

theorem case3PortValue5_7_1 : case3RowOk ((5,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry88 case3PortBLookup88 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_7_0_batch).1).1).2))
#print axioms case3PortValue5_7_1

theorem case3PortKey5_7_1 : decide (((5,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem88)
#print axioms case3PortKey5_7_1

theorem case3PortValue5_7_2 : case3RowOk ((5,⟨1,1,2,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry94 case3PortBLookup94 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_7_0_batch).1).2).1))
#print axioms case3PortValue5_7_2

theorem case3PortKey5_7_2 : decide (((5,⟨1,1,2,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem94)
#print axioms case3PortKey5_7_2

theorem case3PortValue5_7_3 : case3RowOk ((5,⟨1,1,2,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry103 case3PortBLookup103 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_7_0_batch).1).2).2))
#print axioms case3PortValue5_7_3

theorem case3PortKey5_7_3 : decide (((5,⟨1,1,2,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem103)
#print axioms case3PortKey5_7_3

theorem case3PortValue5_7_4 : case3RowOk ((5,⟨1,1,2,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry116 case3PortBLookup116 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_7_0_batch).2).1).1))
#print axioms case3PortValue5_7_4

theorem case3PortKey5_7_4 : decide (((5,⟨1,1,2,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem116)
#print axioms case3PortKey5_7_4

theorem case3PortValue5_7_5 : case3RowOk ((5,⟨1,1,2,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry133 case3PortBLookup133 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_7_0_batch).2).1).2))
#print axioms case3PortValue5_7_5

theorem case3PortKey5_7_5 : decide (((5,⟨1,1,2,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem133)
#print axioms case3PortKey5_7_5

theorem case3PortValue5_7_6 : case3RowOk ((5,⟨1,1,2,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry104 case3PortBLookup104 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_7_0_batch).2).2).1))
#print axioms case3PortValue5_7_6

theorem case3PortKey5_7_6 : decide (((5,⟨1,1,2,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem104)
#print axioms case3PortKey5_7_6

theorem case3PortValue5_7_7 : case3RowOk ((5,⟨1,1,2,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry117 case3PortBLookup117 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_7_0_batch).2).2).2))
#print axioms case3PortValue5_7_7

theorem case3PortKey5_7_7 : decide (((5,⟨1,1,2,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem117)
#print axioms case3PortKey5_7_7

theorem case3PortValues5Part7 : case3R5Part7.all case3RowOk = true := by
  simp only [case3R5Part7, List.all_cons, List.all_nil, Bool.true_and, case3PortValue5_7_0, case3PortValue5_7_1, case3PortValue5_7_2, case3PortValue5_7_3, case3PortValue5_7_4, case3PortValue5_7_5, case3PortValue5_7_6, case3PortValue5_7_7]
#print axioms case3PortValues5Part7

theorem case3PortKeys5Part7 : case3R5Part7.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5Part7, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey5_7_0, case3PortKey5_7_1, case3PortKey5_7_2, case3PortKey5_7_3, case3PortKey5_7_4, case3PortKey5_7_5, case3PortKey5_7_6, case3PortKey5_7_7, True.intro⟩
#print axioms case3PortKeys5Part7

private theorem case3PortValue5_8_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry134.2) && ((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry135.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry105.2))) && ((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry118.2) && ((sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry136.2) && (sparseRow (case3LookupBlock case3BlockCache 5) case3BEntry137.2)))) = true := by decide +kernel

theorem case3PortValue5_8_0 : case3RowOk ((5,⟨1,1,2,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry134 case3PortBLookup134 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue5_8_0_batch).1).1))
#print axioms case3PortValue5_8_0

theorem case3PortKey5_8_0 : decide (((5,⟨1,1,2,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem134)
#print axioms case3PortKey5_8_0

theorem case3PortValue5_8_1 : case3RowOk ((5,⟨1,1,2,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry135 case3PortBLookup135 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_8_0_batch).1).2).1))
#print axioms case3PortValue5_8_1

theorem case3PortKey5_8_1 : decide (((5,⟨1,1,2,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem135)
#print axioms case3PortKey5_8_1

theorem case3PortValue5_8_2 : case3RowOk ((5,⟨1,1,3,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry105 case3PortBLookup105 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_8_0_batch).1).2).2))
#print axioms case3PortValue5_8_2

theorem case3PortKey5_8_2 : decide (((5,⟨1,1,3,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem105)
#print axioms case3PortKey5_8_2

theorem case3PortValue5_8_3 : case3RowOk ((5,⟨1,1,3,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry118 case3PortBLookup118 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue5_8_0_batch).2).1))
#print axioms case3PortValue5_8_3

theorem case3PortKey5_8_3 : decide (((5,⟨1,1,3,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem118)
#print axioms case3PortKey5_8_3

theorem case3PortValue5_8_4 : case3RowOk ((5,⟨1,1,3,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry136 case3PortBLookup136 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_8_0_batch).2).2).1))
#print axioms case3PortValue5_8_4

theorem case3PortKey5_8_4 : decide (((5,⟨1,1,3,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem136)
#print axioms case3PortKey5_8_4

theorem case3PortValue5_8_5 : case3RowOk ((5,⟨1,1,3,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 5 case3BEntry137 case3PortBLookup137 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue5_8_0_batch).2).2).2))
#print axioms case3PortValue5_8_5

theorem case3PortKey5_8_5 : decide (((5,⟨1,1,3,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem137)
#print axioms case3PortKey5_8_5

theorem case3PortValues5Part8 : case3R5Part8.all case3RowOk = true := by
  simp only [case3R5Part8, List.all_cons, List.all_nil, Bool.true_and, case3PortValue5_8_0, case3PortValue5_8_1, case3PortValue5_8_2, case3PortValue5_8_3, case3PortValue5_8_4, case3PortValue5_8_5]
#print axioms case3PortValues5Part8

theorem case3PortKeys5Part8 : case3R5Part8.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5Part8, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey5_8_0, case3PortKey5_8_1, case3PortKey5_8_2, case3PortKey5_8_3, case3PortKey5_8_4, case3PortKey5_8_5, True.intro⟩
#print axioms case3PortKeys5Part8

theorem case3PortValues5 : case3R5.all case3RowOk = true := by
  simp only [case3R5, List.all_append, Bool.true_and, case3PortValues5Part0, case3PortValues5Part1, case3PortValues5Part2, case3PortValues5Part3, case3PortValues5Part4, case3PortValues5Part5, case3PortValues5Part6, case3PortValues5Part7, case3PortValues5Part8]
#print axioms case3PortValues5

theorem case3PortKeys5 : case3R5.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R5, List.all_append, Bool.true_and, case3PortKeys5Part0, case3PortKeys5Part1, case3PortKeys5Part2, case3PortKeys5Part3, case3PortKeys5Part4, case3PortKeys5Part5, case3PortKeys5Part6, case3PortKeys5Part7, case3PortKeys5Part8]
#print axioms case3PortKeys5

end Conjectures.Erdos.P931.FourThree
