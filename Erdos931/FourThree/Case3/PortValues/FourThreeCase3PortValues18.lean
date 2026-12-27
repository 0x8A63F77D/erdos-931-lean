module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue18_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry0.2) && (sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry1.2)) && ((sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry2.2) && (sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry3.2))) && (((sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry4.2) && (sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry5.2)) && ((sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry6.2) && (sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry7.2)))) = true := by decide +kernel

theorem case3PortValue18_0_0 : case3RowOk ((18,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue18_0_0_batch).1).1).1))
#print axioms case3PortValue18_0_0

theorem case3PortKey18_0_0 : decide (((18,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey18_0_0

theorem case3PortValue18_0_1 : case3RowOk ((18,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry1 case3PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue18_0_0_batch).1).1).2))
#print axioms case3PortValue18_0_1

theorem case3PortKey18_0_1 : decide (((18,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey18_0_1

theorem case3PortValue18_0_2 : case3RowOk ((18,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry2 case3PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue18_0_0_batch).1).2).1))
#print axioms case3PortValue18_0_2

theorem case3PortKey18_0_2 : decide (((18,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey18_0_2

theorem case3PortValue18_0_3 : case3RowOk ((18,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry3 case3PortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue18_0_0_batch).1).2).2))
#print axioms case3PortValue18_0_3

theorem case3PortKey18_0_3 : decide (((18,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey18_0_3

theorem case3PortValue18_0_4 : case3RowOk ((18,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry4 case3PortBLookup4 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue18_0_0_batch).2).1).1))
#print axioms case3PortValue18_0_4

theorem case3PortKey18_0_4 : decide (((18,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem4)
#print axioms case3PortKey18_0_4

theorem case3PortValue18_0_5 : case3RowOk ((18,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry5 case3PortBLookup5 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue18_0_0_batch).2).1).2))
#print axioms case3PortValue18_0_5

theorem case3PortKey18_0_5 : decide (((18,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem5)
#print axioms case3PortKey18_0_5

theorem case3PortValue18_0_6 : case3RowOk ((18,⟨1,0,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry6 case3PortBLookup6 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue18_0_0_batch).2).2).1))
#print axioms case3PortValue18_0_6

theorem case3PortKey18_0_6 : decide (((18,⟨1,0,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem6)
#print axioms case3PortKey18_0_6

theorem case3PortValue18_0_7 : case3RowOk ((18,⟨1,0,1,1,7,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry7 case3PortBLookup7 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue18_0_0_batch).2).2).2))
#print axioms case3PortValue18_0_7

theorem case3PortKey18_0_7 : decide (((18,⟨1,0,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem7)
#print axioms case3PortKey18_0_7

theorem case3PortValues18Part0 : case3R18Part0.all case3RowOk = true := by
  simp only [case3R18Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue18_0_0, case3PortValue18_0_1, case3PortValue18_0_2, case3PortValue18_0_3, case3PortValue18_0_4, case3PortValue18_0_5, case3PortValue18_0_6, case3PortValue18_0_7]
#print axioms case3PortValues18Part0

theorem case3PortKeys18Part0 : case3R18Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R18Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey18_0_0, case3PortKey18_0_1, case3PortKey18_0_2, case3PortKey18_0_3, case3PortKey18_0_4, case3PortKey18_0_5, case3PortKey18_0_6, case3PortKey18_0_7, True.intro⟩
#print axioms case3PortKeys18Part0

private theorem case3PortValue18_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry11.2) && (sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry12.2)) && ((sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry13.2) && (sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry14.2))) && (((sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry15.2) && (sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry16.2)) && ((sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry20.2) && (sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry21.2)))) = true := by decide +kernel

theorem case3PortValue18_1_0 : case3RowOk ((18,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry11 case3PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue18_1_0_batch).1).1).1))
#print axioms case3PortValue18_1_0

theorem case3PortKey18_1_0 : decide (((18,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey18_1_0

theorem case3PortValue18_1_1 : case3RowOk ((18,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry12 case3PortBLookup12 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue18_1_0_batch).1).1).2))
#print axioms case3PortValue18_1_1

theorem case3PortKey18_1_1 : decide (((18,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey18_1_1

theorem case3PortValue18_1_2 : case3RowOk ((18,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry13 case3PortBLookup13 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue18_1_0_batch).1).2).1))
#print axioms case3PortValue18_1_2

theorem case3PortKey18_1_2 : decide (((18,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem13)
#print axioms case3PortKey18_1_2

theorem case3PortValue18_1_3 : case3RowOk ((18,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry14 case3PortBLookup14 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue18_1_0_batch).1).2).2))
#print axioms case3PortValue18_1_3

theorem case3PortKey18_1_3 : decide (((18,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem14)
#print axioms case3PortKey18_1_3

theorem case3PortValue18_1_4 : case3RowOk ((18,⟨1,0,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry15 case3PortBLookup15 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue18_1_0_batch).2).1).1))
#print axioms case3PortValue18_1_4

theorem case3PortKey18_1_4 : decide (((18,⟨1,0,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem15)
#print axioms case3PortKey18_1_4

theorem case3PortValue18_1_5 : case3RowOk ((18,⟨1,0,1,1,5,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry16 case3PortBLookup16 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue18_1_0_batch).2).1).2))
#print axioms case3PortValue18_1_5

theorem case3PortKey18_1_5 : decide (((18,⟨1,0,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem16)
#print axioms case3PortKey18_1_5

theorem case3PortValue18_1_6 : case3RowOk ((18,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry20 case3PortBLookup20 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue18_1_0_batch).2).2).1))
#print axioms case3PortValue18_1_6

theorem case3PortKey18_1_6 : decide (((18,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem20)
#print axioms case3PortKey18_1_6

theorem case3PortValue18_1_7 : case3RowOk ((18,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry21 case3PortBLookup21 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue18_1_0_batch).2).2).2))
#print axioms case3PortValue18_1_7

theorem case3PortKey18_1_7 : decide (((18,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem21)
#print axioms case3PortKey18_1_7

theorem case3PortValues18Part1 : case3R18Part1.all case3RowOk = true := by
  simp only [case3R18Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue18_1_0, case3PortValue18_1_1, case3PortValue18_1_2, case3PortValue18_1_3, case3PortValue18_1_4, case3PortValue18_1_5, case3PortValue18_1_6, case3PortValue18_1_7]
#print axioms case3PortValues18Part1

theorem case3PortKeys18Part1 : case3R18Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R18Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey18_1_0, case3PortKey18_1_1, case3PortKey18_1_2, case3PortKey18_1_3, case3PortKey18_1_4, case3PortKey18_1_5, case3PortKey18_1_6, case3PortKey18_1_7, True.intro⟩
#print axioms case3PortKeys18Part1

private theorem case3PortValue18_2_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry22.2) && (sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry23.2)) && ((sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry27.2) && (sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry28.2))) && (((sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry36.2) && (sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry37.2)) && ((sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry38.2) && (sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry42.2)))) = true := by decide +kernel

theorem case3PortValue18_2_0 : case3RowOk ((18,⟨1,0,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry22 case3PortBLookup22 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue18_2_0_batch).1).1).1))
#print axioms case3PortValue18_2_0

theorem case3PortKey18_2_0 : decide (((18,⟨1,0,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem22)
#print axioms case3PortKey18_2_0

theorem case3PortValue18_2_1 : case3RowOk ((18,⟨1,0,1,1,3,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry23 case3PortBLookup23 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue18_2_0_batch).1).1).2))
#print axioms case3PortValue18_2_1

theorem case3PortKey18_2_1 : decide (((18,⟨1,0,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem23)
#print axioms case3PortKey18_2_1

theorem case3PortValue18_2_2 : case3RowOk ((18,⟨1,0,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry27 case3PortBLookup27 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue18_2_0_batch).1).2).1))
#print axioms case3PortValue18_2_2

theorem case3PortKey18_2_2 : decide (((18,⟨1,0,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem27)
#print axioms case3PortKey18_2_2

theorem case3PortValue18_2_3 : case3RowOk ((18,⟨1,0,1,1,1,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry28 case3PortBLookup28 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue18_2_0_batch).1).2).2))
#print axioms case3PortValue18_2_3

theorem case3PortKey18_2_3 : decide (((18,⟨1,0,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem28)
#print axioms case3PortKey18_2_3

theorem case3PortValue18_2_4 : case3RowOk ((18,⟨1,0,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry36 case3PortBLookup36 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue18_2_0_batch).2).1).1))
#print axioms case3PortValue18_2_4

theorem case3PortKey18_2_4 : decide (((18,⟨1,0,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem36)
#print axioms case3PortKey18_2_4

theorem case3PortValue18_2_5 : case3RowOk ((18,⟨1,0,1,2,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry37 case3PortBLookup37 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue18_2_0_batch).2).1).2))
#print axioms case3PortValue18_2_5

theorem case3PortKey18_2_5 : decide (((18,⟨1,0,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem37)
#print axioms case3PortKey18_2_5

theorem case3PortValue18_2_6 : case3RowOk ((18,⟨1,0,1,2,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry38 case3PortBLookup38 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue18_2_0_batch).2).2).1))
#print axioms case3PortValue18_2_6

theorem case3PortKey18_2_6 : decide (((18,⟨1,0,1,2,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem38)
#print axioms case3PortKey18_2_6

theorem case3PortValue18_2_7 : case3RowOk ((18,⟨1,0,1,2,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry42 case3PortBLookup42 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue18_2_0_batch).2).2).2))
#print axioms case3PortValue18_2_7

theorem case3PortKey18_2_7 : decide (((18,⟨1,0,1,2,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem42)
#print axioms case3PortKey18_2_7

theorem case3PortValues18Part2 : case3R18Part2.all case3RowOk = true := by
  simp only [case3R18Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue18_2_0, case3PortValue18_2_1, case3PortValue18_2_2, case3PortValue18_2_3, case3PortValue18_2_4, case3PortValue18_2_5, case3PortValue18_2_6, case3PortValue18_2_7]
#print axioms case3PortValues18Part2

theorem case3PortKeys18Part2 : case3R18Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R18Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey18_2_0, case3PortKey18_2_1, case3PortKey18_2_2, case3PortKey18_2_3, case3PortKey18_2_4, case3PortKey18_2_5, case3PortKey18_2_6, case3PortKey18_2_7, True.intro⟩
#print axioms case3PortKeys18Part2

private theorem case3PortValue18_3_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry49.2) && (sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry69.2)) && ((sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry70.2) && ((sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry71.2) && (sparseRow (case3LookupBlock case3BlockCache 18) case3BEntry75.2)))) = true := by decide +kernel

theorem case3PortValue18_3_0 : case3RowOk ((18,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry49 case3PortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue18_3_0_batch).1).1))
#print axioms case3PortValue18_3_0

theorem case3PortKey18_3_0 : decide (((18,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem49)
#print axioms case3PortKey18_3_0

theorem case3PortValue18_3_1 : case3RowOk ((18,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue18_3_0_batch).1).2))
#print axioms case3PortValue18_3_1

theorem case3PortKey18_3_1 : decide (((18,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey18_3_1

theorem case3PortValue18_3_2 : case3RowOk ((18,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue18_3_0_batch).2).1))
#print axioms case3PortValue18_3_2

theorem case3PortKey18_3_2 : decide (((18,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey18_3_2

theorem case3PortValue18_3_3 : case3RowOk ((18,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue18_3_0_batch).2).2).1))
#print axioms case3PortValue18_3_3

theorem case3PortKey18_3_3 : decide (((18,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey18_3_3

theorem case3PortValue18_3_4 : case3RowOk ((18,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 18 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue18_3_0_batch).2).2).2))
#print axioms case3PortValue18_3_4

theorem case3PortKey18_3_4 : decide (((18,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey18_3_4

theorem case3PortValues18Part3 : case3R18Part3.all case3RowOk = true := by
  simp only [case3R18Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue18_3_0, case3PortValue18_3_1, case3PortValue18_3_2, case3PortValue18_3_3, case3PortValue18_3_4]
#print axioms case3PortValues18Part3

theorem case3PortKeys18Part3 : case3R18Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R18Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey18_3_0, case3PortKey18_3_1, case3PortKey18_3_2, case3PortKey18_3_3, case3PortKey18_3_4, True.intro⟩
#print axioms case3PortKeys18Part3

theorem case3PortValues18 : case3R18.all case3RowOk = true := by
  simp only [case3R18, List.all_append, Bool.true_and, case3PortValues18Part0, case3PortValues18Part1, case3PortValues18Part2, case3PortValues18Part3]
#print axioms case3PortValues18

theorem case3PortKeys18 : case3R18.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R18, List.all_append, Bool.true_and, case3PortKeys18Part0, case3PortKeys18Part1, case3PortKeys18Part2, case3PortKeys18Part3]
#print axioms case3PortKeys18

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue19_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 19) case3BEntry0.2) && (sparseRow (case3LookupBlock case3BlockCache 19) case3BEntry1.2)) && ((sparseRow (case3LookupBlock case3BlockCache 19) case3BEntry2.2) && (sparseRow (case3LookupBlock case3BlockCache 19) case3BEntry3.2))) && (((sparseRow (case3LookupBlock case3BlockCache 19) case3BEntry4.2) && (sparseRow (case3LookupBlock case3BlockCache 19) case3BEntry5.2)) && ((sparseRow (case3LookupBlock case3BlockCache 19) case3BEntry11.2) && (sparseRow (case3LookupBlock case3BlockCache 19) case3BEntry12.2)))) = true := by decide +kernel

theorem case3PortValue19_0_0 : case3RowOk ((19,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 19 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue19_0_0_batch).1).1).1))
#print axioms case3PortValue19_0_0

theorem case3PortKey19_0_0 : decide (((19,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey19_0_0

theorem case3PortValue19_0_1 : case3RowOk ((19,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 19 case3BEntry1 case3PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue19_0_0_batch).1).1).2))
#print axioms case3PortValue19_0_1

theorem case3PortKey19_0_1 : decide (((19,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey19_0_1

theorem case3PortValue19_0_2 : case3RowOk ((19,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 19 case3BEntry2 case3PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue19_0_0_batch).1).2).1))
#print axioms case3PortValue19_0_2

theorem case3PortKey19_0_2 : decide (((19,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey19_0_2

theorem case3PortValue19_0_3 : case3RowOk ((19,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 19 case3BEntry3 case3PortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue19_0_0_batch).1).2).2))
#print axioms case3PortValue19_0_3

theorem case3PortKey19_0_3 : decide (((19,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey19_0_3

theorem case3PortValue19_0_4 : case3RowOk ((19,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 19 case3BEntry4 case3PortBLookup4 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue19_0_0_batch).2).1).1))
#print axioms case3PortValue19_0_4

theorem case3PortKey19_0_4 : decide (((19,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem4)
#print axioms case3PortKey19_0_4

theorem case3PortValue19_0_5 : case3RowOk ((19,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 19 case3BEntry5 case3PortBLookup5 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue19_0_0_batch).2).1).2))
#print axioms case3PortValue19_0_5

theorem case3PortKey19_0_5 : decide (((19,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem5)
#print axioms case3PortKey19_0_5

theorem case3PortValue19_0_6 : case3RowOk ((19,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 19 case3BEntry11 case3PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue19_0_0_batch).2).2).1))
#print axioms case3PortValue19_0_6

theorem case3PortKey19_0_6 : decide (((19,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey19_0_6

theorem case3PortValue19_0_7 : case3RowOk ((19,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 19 case3BEntry12 case3PortBLookup12 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue19_0_0_batch).2).2).2))
#print axioms case3PortValue19_0_7

theorem case3PortKey19_0_7 : decide (((19,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey19_0_7

theorem case3PortValues19Part0 : case3R19Part0.all case3RowOk = true := by
  simp only [case3R19Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue19_0_0, case3PortValue19_0_1, case3PortValue19_0_2, case3PortValue19_0_3, case3PortValue19_0_4, case3PortValue19_0_5, case3PortValue19_0_6, case3PortValue19_0_7]
#print axioms case3PortValues19Part0

theorem case3PortKeys19Part0 : case3R19Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R19Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey19_0_0, case3PortKey19_0_1, case3PortKey19_0_2, case3PortKey19_0_3, case3PortKey19_0_4, case3PortKey19_0_5, case3PortKey19_0_6, case3PortKey19_0_7, True.intro⟩
#print axioms case3PortKeys19Part0

private theorem case3PortValue19_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 19) case3BEntry13.2) && (sparseRow (case3LookupBlock case3BlockCache 19) case3BEntry14.2)) && ((sparseRow (case3LookupBlock case3BlockCache 19) case3BEntry20.2) && (sparseRow (case3LookupBlock case3BlockCache 19) case3BEntry21.2))) && (((sparseRow (case3LookupBlock case3BlockCache 19) case3BEntry69.2) && (sparseRow (case3LookupBlock case3BlockCache 19) case3BEntry70.2)) && ((sparseRow (case3LookupBlock case3BlockCache 19) case3BEntry71.2) && (sparseRow (case3LookupBlock case3BlockCache 19) case3BEntry72.2)))) = true := by decide +kernel

theorem case3PortValue19_1_0 : case3RowOk ((19,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 19 case3BEntry13 case3PortBLookup13 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue19_1_0_batch).1).1).1))
#print axioms case3PortValue19_1_0

theorem case3PortKey19_1_0 : decide (((19,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem13)
#print axioms case3PortKey19_1_0

theorem case3PortValue19_1_1 : case3RowOk ((19,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 19 case3BEntry14 case3PortBLookup14 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue19_1_0_batch).1).1).2))
#print axioms case3PortValue19_1_1

theorem case3PortKey19_1_1 : decide (((19,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem14)
#print axioms case3PortKey19_1_1

theorem case3PortValue19_1_2 : case3RowOk ((19,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 19 case3BEntry20 case3PortBLookup20 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue19_1_0_batch).1).2).1))
#print axioms case3PortValue19_1_2

theorem case3PortKey19_1_2 : decide (((19,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem20)
#print axioms case3PortKey19_1_2

theorem case3PortValue19_1_3 : case3RowOk ((19,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 19 case3BEntry21 case3PortBLookup21 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue19_1_0_batch).1).2).2))
#print axioms case3PortValue19_1_3

theorem case3PortKey19_1_3 : decide (((19,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem21)
#print axioms case3PortKey19_1_3

theorem case3PortValue19_1_4 : case3RowOk ((19,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 19 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue19_1_0_batch).2).1).1))
#print axioms case3PortValue19_1_4

theorem case3PortKey19_1_4 : decide (((19,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey19_1_4

theorem case3PortValue19_1_5 : case3RowOk ((19,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 19 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue19_1_0_batch).2).1).2))
#print axioms case3PortValue19_1_5

theorem case3PortKey19_1_5 : decide (((19,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey19_1_5

theorem case3PortValue19_1_6 : case3RowOk ((19,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 19 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue19_1_0_batch).2).2).1))
#print axioms case3PortValue19_1_6

theorem case3PortKey19_1_6 : decide (((19,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey19_1_6

theorem case3PortValue19_1_7 : case3RowOk ((19,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 19 case3BEntry72 case3PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue19_1_0_batch).2).2).2))
#print axioms case3PortValue19_1_7

theorem case3PortKey19_1_7 : decide (((19,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey19_1_7

theorem case3PortValues19Part1 : case3R19Part1.all case3RowOk = true := by
  simp only [case3R19Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue19_1_0, case3PortValue19_1_1, case3PortValue19_1_2, case3PortValue19_1_3, case3PortValue19_1_4, case3PortValue19_1_5, case3PortValue19_1_6, case3PortValue19_1_7]
#print axioms case3PortValues19Part1

theorem case3PortKeys19Part1 : case3R19Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R19Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey19_1_0, case3PortKey19_1_1, case3PortKey19_1_2, case3PortKey19_1_3, case3PortKey19_1_4, case3PortKey19_1_5, case3PortKey19_1_6, case3PortKey19_1_7, True.intro⟩
#print axioms case3PortKeys19Part1

private theorem case3PortValue19_2_0_batch :
    ((sparseRow (case3LookupBlock case3BlockCache 19) case3BEntry75.2) && (sparseRow (case3LookupBlock case3BlockCache 19) case3BEntry76.2)) = true := by decide +kernel

theorem case3PortValue19_2_0 : case3RowOk ((19,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 19 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue19_2_0_batch).1))
#print axioms case3PortValue19_2_0

theorem case3PortKey19_2_0 : decide (((19,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey19_2_0

theorem case3PortValue19_2_1 : case3RowOk ((19,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 19 case3BEntry76 case3PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue19_2_0_batch).2))
#print axioms case3PortValue19_2_1

theorem case3PortKey19_2_1 : decide (((19,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey19_2_1

theorem case3PortValues19Part2 : case3R19Part2.all case3RowOk = true := by
  simp only [case3R19Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue19_2_0, case3PortValue19_2_1]
#print axioms case3PortValues19Part2

theorem case3PortKeys19Part2 : case3R19Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R19Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey19_2_0, case3PortKey19_2_1, True.intro⟩
#print axioms case3PortKeys19Part2

theorem case3PortValues19 : case3R19.all case3RowOk = true := by
  simp only [case3R19, List.all_append, Bool.true_and, case3PortValues19Part0, case3PortValues19Part1, case3PortValues19Part2]
#print axioms case3PortValues19

theorem case3PortKeys19 : case3R19.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R19, List.all_append, Bool.true_and, case3PortKeys19Part0, case3PortKeys19Part1, case3PortKeys19Part2]
#print axioms case3PortKeys19

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue20_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 20) case3BEntry0.2) && (sparseRow (case3LookupBlock case3BlockCache 20) case3BEntry1.2)) && ((sparseRow (case3LookupBlock case3BlockCache 20) case3BEntry2.2) && (sparseRow (case3LookupBlock case3BlockCache 20) case3BEntry3.2))) && (((sparseRow (case3LookupBlock case3BlockCache 20) case3BEntry11.2) && (sparseRow (case3LookupBlock case3BlockCache 20) case3BEntry12.2)) && ((sparseRow (case3LookupBlock case3BlockCache 20) case3BEntry69.2) && (sparseRow (case3LookupBlock case3BlockCache 20) case3BEntry70.2)))) = true := by decide +kernel

theorem case3PortValue20_0_0 : case3RowOk ((20,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 20 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue20_0_0_batch).1).1).1))
#print axioms case3PortValue20_0_0

theorem case3PortKey20_0_0 : decide (((20,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey20_0_0

theorem case3PortValue20_0_1 : case3RowOk ((20,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 20 case3BEntry1 case3PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue20_0_0_batch).1).1).2))
#print axioms case3PortValue20_0_1

theorem case3PortKey20_0_1 : decide (((20,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey20_0_1

theorem case3PortValue20_0_2 : case3RowOk ((20,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 20 case3BEntry2 case3PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue20_0_0_batch).1).2).1))
#print axioms case3PortValue20_0_2

theorem case3PortKey20_0_2 : decide (((20,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey20_0_2

theorem case3PortValue20_0_3 : case3RowOk ((20,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 20 case3BEntry3 case3PortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue20_0_0_batch).1).2).2))
#print axioms case3PortValue20_0_3

theorem case3PortKey20_0_3 : decide (((20,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey20_0_3

theorem case3PortValue20_0_4 : case3RowOk ((20,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 20 case3BEntry11 case3PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue20_0_0_batch).2).1).1))
#print axioms case3PortValue20_0_4

theorem case3PortKey20_0_4 : decide (((20,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey20_0_4

theorem case3PortValue20_0_5 : case3RowOk ((20,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 20 case3BEntry12 case3PortBLookup12 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue20_0_0_batch).2).1).2))
#print axioms case3PortValue20_0_5

theorem case3PortKey20_0_5 : decide (((20,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey20_0_5

theorem case3PortValue20_0_6 : case3RowOk ((20,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 20 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue20_0_0_batch).2).2).1))
#print axioms case3PortValue20_0_6

theorem case3PortKey20_0_6 : decide (((20,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey20_0_6

theorem case3PortValue20_0_7 : case3RowOk ((20,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 20 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue20_0_0_batch).2).2).2))
#print axioms case3PortValue20_0_7

theorem case3PortKey20_0_7 : decide (((20,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey20_0_7

theorem case3PortValues20Part0 : case3R20Part0.all case3RowOk = true := by
  simp only [case3R20Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue20_0_0, case3PortValue20_0_1, case3PortValue20_0_2, case3PortValue20_0_3, case3PortValue20_0_4, case3PortValue20_0_5, case3PortValue20_0_6, case3PortValue20_0_7]
#print axioms case3PortValues20Part0

theorem case3PortKeys20Part0 : case3R20Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R20Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey20_0_0, case3PortKey20_0_1, case3PortKey20_0_2, case3PortKey20_0_3, case3PortKey20_0_4, case3PortKey20_0_5, case3PortKey20_0_6, case3PortKey20_0_7, True.intro⟩
#print axioms case3PortKeys20Part0

private theorem case3PortValue20_1_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 20) case3BEntry71.2) && ((sparseRow (case3LookupBlock case3BlockCache 20) case3BEntry72.2) && (sparseRow (case3LookupBlock case3BlockCache 20) case3BEntry73.2))) && (((sparseRow (case3LookupBlock case3BlockCache 20) case3BEntry75.2) && (sparseRow (case3LookupBlock case3BlockCache 20) case3BEntry76.2)) && ((sparseRow (case3LookupBlock case3BlockCache 20) case3BEntry77.2) && (sparseRow (case3LookupBlock case3BlockCache 20) case3BEntry79.2)))) = true := by decide +kernel

theorem case3PortValue20_1_0 : case3RowOk ((20,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 20 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue20_1_0_batch).1).1))
#print axioms case3PortValue20_1_0

theorem case3PortKey20_1_0 : decide (((20,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey20_1_0

theorem case3PortValue20_1_1 : case3RowOk ((20,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 20 case3BEntry72 case3PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue20_1_0_batch).1).2).1))
#print axioms case3PortValue20_1_1

theorem case3PortKey20_1_1 : decide (((20,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey20_1_1

theorem case3PortValue20_1_2 : case3RowOk ((20,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 20 case3BEntry73 case3PortBLookup73 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue20_1_0_batch).1).2).2))
#print axioms case3PortValue20_1_2

theorem case3PortKey20_1_2 : decide (((20,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey20_1_2

theorem case3PortValue20_1_3 : case3RowOk ((20,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 20 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue20_1_0_batch).2).1).1))
#print axioms case3PortValue20_1_3

theorem case3PortKey20_1_3 : decide (((20,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey20_1_3

theorem case3PortValue20_1_4 : case3RowOk ((20,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 20 case3BEntry76 case3PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue20_1_0_batch).2).1).2))
#print axioms case3PortValue20_1_4

theorem case3PortKey20_1_4 : decide (((20,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey20_1_4

theorem case3PortValue20_1_5 : case3RowOk ((20,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 20 case3BEntry77 case3PortBLookup77 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue20_1_0_batch).2).2).1))
#print axioms case3PortValue20_1_5

theorem case3PortKey20_1_5 : decide (((20,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey20_1_5

theorem case3PortValue20_1_6 : case3RowOk ((20,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 20 case3BEntry79 case3PortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue20_1_0_batch).2).2).2))
#print axioms case3PortValue20_1_6

theorem case3PortKey20_1_6 : decide (((20,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey20_1_6

theorem case3PortValues20Part1 : case3R20Part1.all case3RowOk = true := by
  simp only [case3R20Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue20_1_0, case3PortValue20_1_1, case3PortValue20_1_2, case3PortValue20_1_3, case3PortValue20_1_4, case3PortValue20_1_5, case3PortValue20_1_6]
#print axioms case3PortValues20Part1

theorem case3PortKeys20Part1 : case3R20Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R20Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey20_1_0, case3PortKey20_1_1, case3PortKey20_1_2, case3PortKey20_1_3, case3PortKey20_1_4, case3PortKey20_1_5, case3PortKey20_1_6, True.intro⟩
#print axioms case3PortKeys20Part1

theorem case3PortValues20 : case3R20.all case3RowOk = true := by
  simp only [case3R20, List.all_append, Bool.true_and, case3PortValues20Part0, case3PortValues20Part1]
#print axioms case3PortValues20

theorem case3PortKeys20 : case3R20.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R20, List.all_append, Bool.true_and, case3PortKeys20Part0, case3PortKeys20Part1]
#print axioms case3PortKeys20

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue21_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 21) case3BEntry0.2) && (sparseRow (case3LookupBlock case3BlockCache 21) case3BEntry1.2)) && ((sparseRow (case3LookupBlock case3BlockCache 21) case3BEntry69.2) && (sparseRow (case3LookupBlock case3BlockCache 21) case3BEntry70.2))) && (((sparseRow (case3LookupBlock case3BlockCache 21) case3BEntry71.2) && (sparseRow (case3LookupBlock case3BlockCache 21) case3BEntry72.2)) && ((sparseRow (case3LookupBlock case3BlockCache 21) case3BEntry73.2) && (sparseRow (case3LookupBlock case3BlockCache 21) case3BEntry74.2)))) = true := by decide +kernel

theorem case3PortValue21_0_0 : case3RowOk ((21,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 21 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue21_0_0_batch).1).1).1))
#print axioms case3PortValue21_0_0

theorem case3PortKey21_0_0 : decide (((21,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey21_0_0

theorem case3PortValue21_0_1 : case3RowOk ((21,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 21 case3BEntry1 case3PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue21_0_0_batch).1).1).2))
#print axioms case3PortValue21_0_1

theorem case3PortKey21_0_1 : decide (((21,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey21_0_1

theorem case3PortValue21_0_2 : case3RowOk ((21,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 21 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue21_0_0_batch).1).2).1))
#print axioms case3PortValue21_0_2

theorem case3PortKey21_0_2 : decide (((21,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey21_0_2

theorem case3PortValue21_0_3 : case3RowOk ((21,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 21 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue21_0_0_batch).1).2).2))
#print axioms case3PortValue21_0_3

theorem case3PortKey21_0_3 : decide (((21,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey21_0_3

theorem case3PortValue21_0_4 : case3RowOk ((21,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 21 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue21_0_0_batch).2).1).1))
#print axioms case3PortValue21_0_4

theorem case3PortKey21_0_4 : decide (((21,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey21_0_4

theorem case3PortValue21_0_5 : case3RowOk ((21,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 21 case3BEntry72 case3PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue21_0_0_batch).2).1).2))
#print axioms case3PortValue21_0_5

theorem case3PortKey21_0_5 : decide (((21,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey21_0_5

theorem case3PortValue21_0_6 : case3RowOk ((21,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 21 case3BEntry73 case3PortBLookup73 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue21_0_0_batch).2).2).1))
#print axioms case3PortValue21_0_6

theorem case3PortKey21_0_6 : decide (((21,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey21_0_6

theorem case3PortValue21_0_7 : case3RowOk ((21,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 21 case3BEntry74 case3PortBLookup74 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue21_0_0_batch).2).2).2))
#print axioms case3PortValue21_0_7

theorem case3PortKey21_0_7 : decide (((21,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey21_0_7

theorem case3PortValues21Part0 : case3R21Part0.all case3RowOk = true := by
  simp only [case3R21Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue21_0_0, case3PortValue21_0_1, case3PortValue21_0_2, case3PortValue21_0_3, case3PortValue21_0_4, case3PortValue21_0_5, case3PortValue21_0_6, case3PortValue21_0_7]
#print axioms case3PortValues21Part0

theorem case3PortKeys21Part0 : case3R21Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R21Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey21_0_0, case3PortKey21_0_1, case3PortKey21_0_2, case3PortKey21_0_3, case3PortKey21_0_4, case3PortKey21_0_5, case3PortKey21_0_6, case3PortKey21_0_7, True.intro⟩
#print axioms case3PortKeys21Part0

private theorem case3PortValue21_1_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 21) case3BEntry75.2) && ((sparseRow (case3LookupBlock case3BlockCache 21) case3BEntry76.2) && (sparseRow (case3LookupBlock case3BlockCache 21) case3BEntry77.2))) && ((sparseRow (case3LookupBlock case3BlockCache 21) case3BEntry78.2) && ((sparseRow (case3LookupBlock case3BlockCache 21) case3BEntry79.2) && (sparseRow (case3LookupBlock case3BlockCache 21) case3BEntry80.2)))) = true := by decide +kernel

theorem case3PortValue21_1_0 : case3RowOk ((21,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 21 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue21_1_0_batch).1).1))
#print axioms case3PortValue21_1_0

theorem case3PortKey21_1_0 : decide (((21,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey21_1_0

theorem case3PortValue21_1_1 : case3RowOk ((21,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 21 case3BEntry76 case3PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue21_1_0_batch).1).2).1))
#print axioms case3PortValue21_1_1

theorem case3PortKey21_1_1 : decide (((21,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey21_1_1

theorem case3PortValue21_1_2 : case3RowOk ((21,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 21 case3BEntry77 case3PortBLookup77 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue21_1_0_batch).1).2).2))
#print axioms case3PortValue21_1_2

theorem case3PortKey21_1_2 : decide (((21,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey21_1_2

theorem case3PortValue21_1_3 : case3RowOk ((21,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 21 case3BEntry78 case3PortBLookup78 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue21_1_0_batch).2).1))
#print axioms case3PortValue21_1_3

theorem case3PortKey21_1_3 : decide (((21,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey21_1_3

theorem case3PortValue21_1_4 : case3RowOk ((21,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 21 case3BEntry79 case3PortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue21_1_0_batch).2).2).1))
#print axioms case3PortValue21_1_4

theorem case3PortKey21_1_4 : decide (((21,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey21_1_4

theorem case3PortValue21_1_5 : case3RowOk ((21,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 21 case3BEntry80 case3PortBLookup80 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue21_1_0_batch).2).2).2))
#print axioms case3PortValue21_1_5

theorem case3PortKey21_1_5 : decide (((21,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey21_1_5

theorem case3PortValues21Part1 : case3R21Part1.all case3RowOk = true := by
  simp only [case3R21Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue21_1_0, case3PortValue21_1_1, case3PortValue21_1_2, case3PortValue21_1_3, case3PortValue21_1_4, case3PortValue21_1_5]
#print axioms case3PortValues21Part1

theorem case3PortKeys21Part1 : case3R21Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R21Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey21_1_0, case3PortKey21_1_1, case3PortKey21_1_2, case3PortKey21_1_3, case3PortKey21_1_4, case3PortKey21_1_5, True.intro⟩
#print axioms case3PortKeys21Part1

theorem case3PortValues21 : case3R21.all case3RowOk = true := by
  simp only [case3R21, List.all_append, Bool.true_and, case3PortValues21Part0, case3PortValues21Part1]
#print axioms case3PortValues21

theorem case3PortKeys21 : case3R21.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R21, List.all_append, Bool.true_and, case3PortKeys21Part0, case3PortKeys21Part1]
#print axioms case3PortKeys21

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue22_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 22) case3BEntry69.2) && (sparseRow (case3LookupBlock case3BlockCache 22) case3BEntry70.2)) && ((sparseRow (case3LookupBlock case3BlockCache 22) case3BEntry71.2) && (sparseRow (case3LookupBlock case3BlockCache 22) case3BEntry72.2))) && (((sparseRow (case3LookupBlock case3BlockCache 22) case3BEntry73.2) && (sparseRow (case3LookupBlock case3BlockCache 22) case3BEntry74.2)) && ((sparseRow (case3LookupBlock case3BlockCache 22) case3BEntry83.2) && (sparseRow (case3LookupBlock case3BlockCache 22) case3BEntry75.2)))) = true := by decide +kernel

theorem case3PortValue22_0_0 : case3RowOk ((22,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 22 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue22_0_0_batch).1).1).1))
#print axioms case3PortValue22_0_0

theorem case3PortKey22_0_0 : decide (((22,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey22_0_0

theorem case3PortValue22_0_1 : case3RowOk ((22,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 22 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue22_0_0_batch).1).1).2))
#print axioms case3PortValue22_0_1

theorem case3PortKey22_0_1 : decide (((22,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey22_0_1

theorem case3PortValue22_0_2 : case3RowOk ((22,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 22 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue22_0_0_batch).1).2).1))
#print axioms case3PortValue22_0_2

theorem case3PortKey22_0_2 : decide (((22,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey22_0_2

theorem case3PortValue22_0_3 : case3RowOk ((22,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 22 case3BEntry72 case3PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue22_0_0_batch).1).2).2))
#print axioms case3PortValue22_0_3

theorem case3PortKey22_0_3 : decide (((22,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey22_0_3

theorem case3PortValue22_0_4 : case3RowOk ((22,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 22 case3BEntry73 case3PortBLookup73 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue22_0_0_batch).2).1).1))
#print axioms case3PortValue22_0_4

theorem case3PortKey22_0_4 : decide (((22,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey22_0_4

theorem case3PortValue22_0_5 : case3RowOk ((22,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 22 case3BEntry74 case3PortBLookup74 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue22_0_0_batch).2).1).2))
#print axioms case3PortValue22_0_5

theorem case3PortKey22_0_5 : decide (((22,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey22_0_5

theorem case3PortValue22_0_6 : case3RowOk ((22,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 22 case3BEntry83 case3PortBLookup83 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue22_0_0_batch).2).2).1))
#print axioms case3PortValue22_0_6

theorem case3PortKey22_0_6 : decide (((22,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem83)
#print axioms case3PortKey22_0_6

theorem case3PortValue22_0_7 : case3RowOk ((22,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 22 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue22_0_0_batch).2).2).2))
#print axioms case3PortValue22_0_7

theorem case3PortKey22_0_7 : decide (((22,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey22_0_7

theorem case3PortValues22Part0 : case3R22Part0.all case3RowOk = true := by
  simp only [case3R22Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue22_0_0, case3PortValue22_0_1, case3PortValue22_0_2, case3PortValue22_0_3, case3PortValue22_0_4, case3PortValue22_0_5, case3PortValue22_0_6, case3PortValue22_0_7]
#print axioms case3PortValues22Part0

theorem case3PortKeys22Part0 : case3R22Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R22Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey22_0_0, case3PortKey22_0_1, case3PortKey22_0_2, case3PortKey22_0_3, case3PortKey22_0_4, case3PortKey22_0_5, case3PortKey22_0_6, case3PortKey22_0_7, True.intro⟩
#print axioms case3PortKeys22Part0

private theorem case3PortValue22_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 22) case3BEntry76.2) && (sparseRow (case3LookupBlock case3BlockCache 22) case3BEntry77.2)) && ((sparseRow (case3LookupBlock case3BlockCache 22) case3BEntry78.2) && (sparseRow (case3LookupBlock case3BlockCache 22) case3BEntry84.2))) && (((sparseRow (case3LookupBlock case3BlockCache 22) case3BEntry79.2) && (sparseRow (case3LookupBlock case3BlockCache 22) case3BEntry80.2)) && ((sparseRow (case3LookupBlock case3BlockCache 22) case3BEntry85.2) && (sparseRow (case3LookupBlock case3BlockCache 22) case3BEntry86.2)))) = true := by decide +kernel

theorem case3PortValue22_1_0 : case3RowOk ((22,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 22 case3BEntry76 case3PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue22_1_0_batch).1).1).1))
#print axioms case3PortValue22_1_0

theorem case3PortKey22_1_0 : decide (((22,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey22_1_0

theorem case3PortValue22_1_1 : case3RowOk ((22,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 22 case3BEntry77 case3PortBLookup77 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue22_1_0_batch).1).1).2))
#print axioms case3PortValue22_1_1

theorem case3PortKey22_1_1 : decide (((22,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey22_1_1

theorem case3PortValue22_1_2 : case3RowOk ((22,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 22 case3BEntry78 case3PortBLookup78 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue22_1_0_batch).1).2).1))
#print axioms case3PortValue22_1_2

theorem case3PortKey22_1_2 : decide (((22,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey22_1_2

theorem case3PortValue22_1_3 : case3RowOk ((22,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 22 case3BEntry84 case3PortBLookup84 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue22_1_0_batch).1).2).2))
#print axioms case3PortValue22_1_3

theorem case3PortKey22_1_3 : decide (((22,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem84)
#print axioms case3PortKey22_1_3

theorem case3PortValue22_1_4 : case3RowOk ((22,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 22 case3BEntry79 case3PortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue22_1_0_batch).2).1).1))
#print axioms case3PortValue22_1_4

theorem case3PortKey22_1_4 : decide (((22,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey22_1_4

theorem case3PortValue22_1_5 : case3RowOk ((22,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 22 case3BEntry80 case3PortBLookup80 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue22_1_0_batch).2).1).2))
#print axioms case3PortValue22_1_5

theorem case3PortKey22_1_5 : decide (((22,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey22_1_5

theorem case3PortValue22_1_6 : case3RowOk ((22,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 22 case3BEntry85 case3PortBLookup85 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue22_1_0_batch).2).2).1))
#print axioms case3PortValue22_1_6

theorem case3PortKey22_1_6 : decide (((22,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem85)
#print axioms case3PortKey22_1_6

theorem case3PortValue22_1_7 : case3RowOk ((22,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 22 case3BEntry86 case3PortBLookup86 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue22_1_0_batch).2).2).2))
#print axioms case3PortValue22_1_7

theorem case3PortKey22_1_7 : decide (((22,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem86)
#print axioms case3PortKey22_1_7

theorem case3PortValues22Part1 : case3R22Part1.all case3RowOk = true := by
  simp only [case3R22Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue22_1_0, case3PortValue22_1_1, case3PortValue22_1_2, case3PortValue22_1_3, case3PortValue22_1_4, case3PortValue22_1_5, case3PortValue22_1_6, case3PortValue22_1_7]
#print axioms case3PortValues22Part1

theorem case3PortKeys22Part1 : case3R22Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R22Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey22_1_0, case3PortKey22_1_1, case3PortKey22_1_2, case3PortKey22_1_3, case3PortKey22_1_4, case3PortKey22_1_5, case3PortKey22_1_6, case3PortKey22_1_7, True.intro⟩
#print axioms case3PortKeys22Part1

private theorem case3PortValue22_2_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 22) case3BEntry100.2) = true := by decide +kernel

theorem case3PortValue22_2_0 : case3RowOk ((22,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 22 case3BEntry100 case3PortBLookup100 (decide_eq_true (sparseRow_zero case3PortValue22_2_0_batch))
#print axioms case3PortValue22_2_0

theorem case3PortKey22_2_0 : decide (((22,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem100)
#print axioms case3PortKey22_2_0

theorem case3PortValues22Part2 : case3R22Part2.all case3RowOk = true := by
  simp only [case3R22Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue22_2_0]
#print axioms case3PortValues22Part2

theorem case3PortKeys22Part2 : case3R22Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R22Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey22_2_0, True.intro⟩
#print axioms case3PortKeys22Part2

theorem case3PortValues22 : case3R22.all case3RowOk = true := by
  simp only [case3R22, List.all_append, Bool.true_and, case3PortValues22Part0, case3PortValues22Part1, case3PortValues22Part2]
#print axioms case3PortValues22

theorem case3PortKeys22 : case3R22.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R22, List.all_append, Bool.true_and, case3PortKeys22Part0, case3PortKeys22Part1, case3PortKeys22Part2]
#print axioms case3PortKeys22

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue23_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 23) case3BEntry69.2) && (sparseRow (case3LookupBlock case3BlockCache 23) case3BEntry70.2)) && ((sparseRow (case3LookupBlock case3BlockCache 23) case3BEntry71.2) && (sparseRow (case3LookupBlock case3BlockCache 23) case3BEntry72.2))) && (((sparseRow (case3LookupBlock case3BlockCache 23) case3BEntry73.2) && (sparseRow (case3LookupBlock case3BlockCache 23) case3BEntry74.2)) && ((sparseRow (case3LookupBlock case3BlockCache 23) case3BEntry83.2) && (sparseRow (case3LookupBlock case3BlockCache 23) case3BEntry89.2)))) = true := by decide +kernel

theorem case3PortValue23_0_0 : case3RowOk ((23,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 23 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue23_0_0_batch).1).1).1))
#print axioms case3PortValue23_0_0

theorem case3PortKey23_0_0 : decide (((23,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey23_0_0

theorem case3PortValue23_0_1 : case3RowOk ((23,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 23 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue23_0_0_batch).1).1).2))
#print axioms case3PortValue23_0_1

theorem case3PortKey23_0_1 : decide (((23,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey23_0_1

theorem case3PortValue23_0_2 : case3RowOk ((23,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 23 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue23_0_0_batch).1).2).1))
#print axioms case3PortValue23_0_2

theorem case3PortKey23_0_2 : decide (((23,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey23_0_2

theorem case3PortValue23_0_3 : case3RowOk ((23,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 23 case3BEntry72 case3PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue23_0_0_batch).1).2).2))
#print axioms case3PortValue23_0_3

theorem case3PortKey23_0_3 : decide (((23,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey23_0_3

theorem case3PortValue23_0_4 : case3RowOk ((23,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 23 case3BEntry73 case3PortBLookup73 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue23_0_0_batch).2).1).1))
#print axioms case3PortValue23_0_4

theorem case3PortKey23_0_4 : decide (((23,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey23_0_4

theorem case3PortValue23_0_5 : case3RowOk ((23,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 23 case3BEntry74 case3PortBLookup74 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue23_0_0_batch).2).1).2))
#print axioms case3PortValue23_0_5

theorem case3PortKey23_0_5 : decide (((23,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey23_0_5

theorem case3PortValue23_0_6 : case3RowOk ((23,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 23 case3BEntry83 case3PortBLookup83 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue23_0_0_batch).2).2).1))
#print axioms case3PortValue23_0_6

theorem case3PortKey23_0_6 : decide (((23,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem83)
#print axioms case3PortKey23_0_6

theorem case3PortValue23_0_7 : case3RowOk ((23,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 23 case3BEntry89 case3PortBLookup89 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue23_0_0_batch).2).2).2))
#print axioms case3PortValue23_0_7

theorem case3PortKey23_0_7 : decide (((23,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem89)
#print axioms case3PortKey23_0_7

theorem case3PortValues23Part0 : case3R23Part0.all case3RowOk = true := by
  simp only [case3R23Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue23_0_0, case3PortValue23_0_1, case3PortValue23_0_2, case3PortValue23_0_3, case3PortValue23_0_4, case3PortValue23_0_5, case3PortValue23_0_6, case3PortValue23_0_7]
#print axioms case3PortValues23Part0

theorem case3PortKeys23Part0 : case3R23Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R23Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey23_0_0, case3PortKey23_0_1, case3PortKey23_0_2, case3PortKey23_0_3, case3PortKey23_0_4, case3PortKey23_0_5, case3PortKey23_0_6, case3PortKey23_0_7, True.intro⟩
#print axioms case3PortKeys23Part0

private theorem case3PortValue23_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 23) case3BEntry75.2) && (sparseRow (case3LookupBlock case3BlockCache 23) case3BEntry76.2)) && ((sparseRow (case3LookupBlock case3BlockCache 23) case3BEntry77.2) && (sparseRow (case3LookupBlock case3BlockCache 23) case3BEntry78.2))) && (((sparseRow (case3LookupBlock case3BlockCache 23) case3BEntry84.2) && (sparseRow (case3LookupBlock case3BlockCache 23) case3BEntry90.2)) && ((sparseRow (case3LookupBlock case3BlockCache 23) case3BEntry79.2) && (sparseRow (case3LookupBlock case3BlockCache 23) case3BEntry80.2)))) = true := by decide +kernel

theorem case3PortValue23_1_0 : case3RowOk ((23,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 23 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue23_1_0_batch).1).1).1))
#print axioms case3PortValue23_1_0

theorem case3PortKey23_1_0 : decide (((23,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey23_1_0

theorem case3PortValue23_1_1 : case3RowOk ((23,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 23 case3BEntry76 case3PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue23_1_0_batch).1).1).2))
#print axioms case3PortValue23_1_1

theorem case3PortKey23_1_1 : decide (((23,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey23_1_1

theorem case3PortValue23_1_2 : case3RowOk ((23,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 23 case3BEntry77 case3PortBLookup77 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue23_1_0_batch).1).2).1))
#print axioms case3PortValue23_1_2

theorem case3PortKey23_1_2 : decide (((23,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey23_1_2

theorem case3PortValue23_1_3 : case3RowOk ((23,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 23 case3BEntry78 case3PortBLookup78 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue23_1_0_batch).1).2).2))
#print axioms case3PortValue23_1_3

theorem case3PortKey23_1_3 : decide (((23,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey23_1_3

theorem case3PortValue23_1_4 : case3RowOk ((23,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 23 case3BEntry84 case3PortBLookup84 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue23_1_0_batch).2).1).1))
#print axioms case3PortValue23_1_4

theorem case3PortKey23_1_4 : decide (((23,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem84)
#print axioms case3PortKey23_1_4

theorem case3PortValue23_1_5 : case3RowOk ((23,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 23 case3BEntry90 case3PortBLookup90 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue23_1_0_batch).2).1).2))
#print axioms case3PortValue23_1_5

theorem case3PortKey23_1_5 : decide (((23,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem90)
#print axioms case3PortKey23_1_5

theorem case3PortValue23_1_6 : case3RowOk ((23,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 23 case3BEntry79 case3PortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue23_1_0_batch).2).2).1))
#print axioms case3PortValue23_1_6

theorem case3PortKey23_1_6 : decide (((23,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey23_1_6

theorem case3PortValue23_1_7 : case3RowOk ((23,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 23 case3BEntry80 case3PortBLookup80 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue23_1_0_batch).2).2).2))
#print axioms case3PortValue23_1_7

theorem case3PortKey23_1_7 : decide (((23,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey23_1_7

theorem case3PortValues23Part1 : case3R23Part1.all case3RowOk = true := by
  simp only [case3R23Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue23_1_0, case3PortValue23_1_1, case3PortValue23_1_2, case3PortValue23_1_3, case3PortValue23_1_4, case3PortValue23_1_5, case3PortValue23_1_6, case3PortValue23_1_7]
#print axioms case3PortValues23Part1

theorem case3PortKeys23Part1 : case3R23Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R23Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey23_1_0, case3PortKey23_1_1, case3PortKey23_1_2, case3PortKey23_1_3, case3PortKey23_1_4, case3PortKey23_1_5, case3PortKey23_1_6, case3PortKey23_1_7, True.intro⟩
#print axioms case3PortKeys23Part1

private theorem case3PortValue23_2_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 23) case3BEntry85.2) && (sparseRow (case3LookupBlock case3BlockCache 23) case3BEntry91.2)) && ((sparseRow (case3LookupBlock case3BlockCache 23) case3BEntry86.2) && (sparseRow (case3LookupBlock case3BlockCache 23) case3BEntry92.2))) && (((sparseRow (case3LookupBlock case3BlockCache 23) case3BEntry100.2) && (sparseRow (case3LookupBlock case3BlockCache 23) case3BEntry101.2)) && ((sparseRow (case3LookupBlock case3BlockCache 23) case3BEntry111.2) && (sparseRow (case3LookupBlock case3BlockCache 23) case3BEntry113.2)))) = true := by decide +kernel

theorem case3PortValue23_2_0 : case3RowOk ((23,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 23 case3BEntry85 case3PortBLookup85 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue23_2_0_batch).1).1).1))
#print axioms case3PortValue23_2_0

theorem case3PortKey23_2_0 : decide (((23,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem85)
#print axioms case3PortKey23_2_0

theorem case3PortValue23_2_1 : case3RowOk ((23,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 23 case3BEntry91 case3PortBLookup91 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue23_2_0_batch).1).1).2))
#print axioms case3PortValue23_2_1

theorem case3PortKey23_2_1 : decide (((23,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem91)
#print axioms case3PortKey23_2_1

theorem case3PortValue23_2_2 : case3RowOk ((23,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 23 case3BEntry86 case3PortBLookup86 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue23_2_0_batch).1).2).1))
#print axioms case3PortValue23_2_2

theorem case3PortKey23_2_2 : decide (((23,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem86)
#print axioms case3PortKey23_2_2

theorem case3PortValue23_2_3 : case3RowOk ((23,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 23 case3BEntry92 case3PortBLookup92 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue23_2_0_batch).1).2).2))
#print axioms case3PortValue23_2_3

theorem case3PortKey23_2_3 : decide (((23,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem92)
#print axioms case3PortKey23_2_3

theorem case3PortValue23_2_4 : case3RowOk ((23,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 23 case3BEntry100 case3PortBLookup100 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue23_2_0_batch).2).1).1))
#print axioms case3PortValue23_2_4

theorem case3PortKey23_2_4 : decide (((23,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem100)
#print axioms case3PortKey23_2_4

theorem case3PortValue23_2_5 : case3RowOk ((23,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 23 case3BEntry101 case3PortBLookup101 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue23_2_0_batch).2).1).2))
#print axioms case3PortValue23_2_5

theorem case3PortKey23_2_5 : decide (((23,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem101)
#print axioms case3PortKey23_2_5

theorem case3PortValue23_2_6 : case3RowOk ((23,⟨1,1,1,2,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 23 case3BEntry111 case3PortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue23_2_0_batch).2).2).1))
#print axioms case3PortValue23_2_6

theorem case3PortKey23_2_6 : decide (((23,⟨1,1,1,2,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem111)
#print axioms case3PortKey23_2_6

theorem case3PortValue23_2_7 : case3RowOk ((23,⟨1,1,1,2,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 23 case3BEntry113 case3PortBLookup113 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue23_2_0_batch).2).2).2))
#print axioms case3PortValue23_2_7

theorem case3PortKey23_2_7 : decide (((23,⟨1,1,1,2,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem113)
#print axioms case3PortKey23_2_7

theorem case3PortValues23Part2 : case3R23Part2.all case3RowOk = true := by
  simp only [case3R23Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue23_2_0, case3PortValue23_2_1, case3PortValue23_2_2, case3PortValue23_2_3, case3PortValue23_2_4, case3PortValue23_2_5, case3PortValue23_2_6, case3PortValue23_2_7]
#print axioms case3PortValues23Part2

theorem case3PortKeys23Part2 : case3R23Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R23Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey23_2_0, case3PortKey23_2_1, case3PortKey23_2_2, case3PortKey23_2_3, case3PortKey23_2_4, case3PortKey23_2_5, case3PortKey23_2_6, case3PortKey23_2_7, True.intro⟩
#print axioms case3PortKeys23Part2

private theorem case3PortValue23_3_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 23) case3BEntry81.2) = true := by decide +kernel

theorem case3PortValue23_3_0 : case3RowOk ((23,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 23 case3BEntry81 case3PortBLookup81 (decide_eq_true (sparseRow_zero case3PortValue23_3_0_batch))
#print axioms case3PortValue23_3_0

theorem case3PortKey23_3_0 : decide (((23,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem81)
#print axioms case3PortKey23_3_0

theorem case3PortValues23Part3 : case3R23Part3.all case3RowOk = true := by
  simp only [case3R23Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue23_3_0]
#print axioms case3PortValues23Part3

theorem case3PortKeys23Part3 : case3R23Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R23Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey23_3_0, True.intro⟩
#print axioms case3PortKeys23Part3

theorem case3PortValues23 : case3R23.all case3RowOk = true := by
  simp only [case3R23, List.all_append, Bool.true_and, case3PortValues23Part0, case3PortValues23Part1, case3PortValues23Part2, case3PortValues23Part3]
#print axioms case3PortValues23

theorem case3PortKeys23 : case3R23.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R23, List.all_append, Bool.true_and, case3PortKeys23Part0, case3PortKeys23Part1, case3PortKeys23Part2, case3PortKeys23Part3]
#print axioms case3PortKeys23

end Conjectures.Erdos.P931.FourThree
