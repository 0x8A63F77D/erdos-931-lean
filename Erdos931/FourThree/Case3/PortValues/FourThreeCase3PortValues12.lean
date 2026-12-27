module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue12_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry0.2) && (sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry1.2)) && ((sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry2.2) && (sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry3.2))) && (((sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry4.2) && (sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry5.2)) && ((sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry6.2) && (sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry7.2)))) = true := by decide +kernel

theorem case3PortValue12_0_0 : case3RowOk ((12,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_0_0_batch).1).1).1))
#print axioms case3PortValue12_0_0

theorem case3PortKey12_0_0 : decide (((12,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey12_0_0

theorem case3PortValue12_0_1 : case3RowOk ((12,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry1 case3PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_0_0_batch).1).1).2))
#print axioms case3PortValue12_0_1

theorem case3PortKey12_0_1 : decide (((12,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey12_0_1

theorem case3PortValue12_0_2 : case3RowOk ((12,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry2 case3PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_0_0_batch).1).2).1))
#print axioms case3PortValue12_0_2

theorem case3PortKey12_0_2 : decide (((12,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey12_0_2

theorem case3PortValue12_0_3 : case3RowOk ((12,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry3 case3PortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_0_0_batch).1).2).2))
#print axioms case3PortValue12_0_3

theorem case3PortKey12_0_3 : decide (((12,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey12_0_3

theorem case3PortValue12_0_4 : case3RowOk ((12,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry4 case3PortBLookup4 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_0_0_batch).2).1).1))
#print axioms case3PortValue12_0_4

theorem case3PortKey12_0_4 : decide (((12,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem4)
#print axioms case3PortKey12_0_4

theorem case3PortValue12_0_5 : case3RowOk ((12,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry5 case3PortBLookup5 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_0_0_batch).2).1).2))
#print axioms case3PortValue12_0_5

theorem case3PortKey12_0_5 : decide (((12,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem5)
#print axioms case3PortKey12_0_5

theorem case3PortValue12_0_6 : case3RowOk ((12,⟨1,0,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry6 case3PortBLookup6 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_0_0_batch).2).2).1))
#print axioms case3PortValue12_0_6

theorem case3PortKey12_0_6 : decide (((12,⟨1,0,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem6)
#print axioms case3PortKey12_0_6

theorem case3PortValue12_0_7 : case3RowOk ((12,⟨1,0,1,1,7,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry7 case3PortBLookup7 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_0_0_batch).2).2).2))
#print axioms case3PortValue12_0_7

theorem case3PortKey12_0_7 : decide (((12,⟨1,0,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem7)
#print axioms case3PortKey12_0_7

theorem case3PortValues12Part0 : case3R12Part0.all case3RowOk = true := by
  simp only [case3R12Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue12_0_0, case3PortValue12_0_1, case3PortValue12_0_2, case3PortValue12_0_3, case3PortValue12_0_4, case3PortValue12_0_5, case3PortValue12_0_6, case3PortValue12_0_7]
#print axioms case3PortValues12Part0

theorem case3PortKeys12Part0 : case3R12Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R12Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey12_0_0, case3PortKey12_0_1, case3PortKey12_0_2, case3PortKey12_0_3, case3PortKey12_0_4, case3PortKey12_0_5, case3PortKey12_0_6, case3PortKey12_0_7, True.intro⟩
#print axioms case3PortKeys12Part0

private theorem case3PortValue12_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry8.2) && (sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry11.2)) && ((sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry12.2) && (sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry13.2))) && (((sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry14.2) && (sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry15.2)) && ((sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry16.2) && (sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry17.2)))) = true := by decide +kernel

theorem case3PortValue12_1_0 : case3RowOk ((12,⟨1,0,1,1,8,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry8 case3PortBLookup8 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_1_0_batch).1).1).1))
#print axioms case3PortValue12_1_0

theorem case3PortKey12_1_0 : decide (((12,⟨1,0,1,1,8,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem8)
#print axioms case3PortKey12_1_0

theorem case3PortValue12_1_1 : case3RowOk ((12,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry11 case3PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_1_0_batch).1).1).2))
#print axioms case3PortValue12_1_1

theorem case3PortKey12_1_1 : decide (((12,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey12_1_1

theorem case3PortValue12_1_2 : case3RowOk ((12,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry12 case3PortBLookup12 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_1_0_batch).1).2).1))
#print axioms case3PortValue12_1_2

theorem case3PortKey12_1_2 : decide (((12,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey12_1_2

theorem case3PortValue12_1_3 : case3RowOk ((12,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry13 case3PortBLookup13 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_1_0_batch).1).2).2))
#print axioms case3PortValue12_1_3

theorem case3PortKey12_1_3 : decide (((12,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem13)
#print axioms case3PortKey12_1_3

theorem case3PortValue12_1_4 : case3RowOk ((12,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry14 case3PortBLookup14 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_1_0_batch).2).1).1))
#print axioms case3PortValue12_1_4

theorem case3PortKey12_1_4 : decide (((12,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem14)
#print axioms case3PortKey12_1_4

theorem case3PortValue12_1_5 : case3RowOk ((12,⟨1,0,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry15 case3PortBLookup15 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_1_0_batch).2).1).2))
#print axioms case3PortValue12_1_5

theorem case3PortKey12_1_5 : decide (((12,⟨1,0,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem15)
#print axioms case3PortKey12_1_5

theorem case3PortValue12_1_6 : case3RowOk ((12,⟨1,0,1,1,5,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry16 case3PortBLookup16 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_1_0_batch).2).2).1))
#print axioms case3PortValue12_1_6

theorem case3PortKey12_1_6 : decide (((12,⟨1,0,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem16)
#print axioms case3PortKey12_1_6

theorem case3PortValue12_1_7 : case3RowOk ((12,⟨1,0,1,1,6,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry17 case3PortBLookup17 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_1_0_batch).2).2).2))
#print axioms case3PortValue12_1_7

theorem case3PortKey12_1_7 : decide (((12,⟨1,0,1,1,6,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem17)
#print axioms case3PortKey12_1_7

theorem case3PortValues12Part1 : case3R12Part1.all case3RowOk = true := by
  simp only [case3R12Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue12_1_0, case3PortValue12_1_1, case3PortValue12_1_2, case3PortValue12_1_3, case3PortValue12_1_4, case3PortValue12_1_5, case3PortValue12_1_6, case3PortValue12_1_7]
#print axioms case3PortValues12Part1

theorem case3PortKeys12Part1 : case3R12Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R12Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey12_1_0, case3PortKey12_1_1, case3PortKey12_1_2, case3PortKey12_1_3, case3PortKey12_1_4, case3PortKey12_1_5, case3PortKey12_1_6, case3PortKey12_1_7, True.intro⟩
#print axioms case3PortKeys12Part1

private theorem case3PortValue12_2_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry20.2) && (sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry21.2)) && ((sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry22.2) && (sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry23.2))) && (((sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry24.2) && (sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry27.2)) && ((sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry28.2) && (sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry29.2)))) = true := by decide +kernel

theorem case3PortValue12_2_0 : case3RowOk ((12,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry20 case3PortBLookup20 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_2_0_batch).1).1).1))
#print axioms case3PortValue12_2_0

theorem case3PortKey12_2_0 : decide (((12,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem20)
#print axioms case3PortKey12_2_0

theorem case3PortValue12_2_1 : case3RowOk ((12,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry21 case3PortBLookup21 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_2_0_batch).1).1).2))
#print axioms case3PortValue12_2_1

theorem case3PortKey12_2_1 : decide (((12,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem21)
#print axioms case3PortKey12_2_1

theorem case3PortValue12_2_2 : case3RowOk ((12,⟨1,0,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry22 case3PortBLookup22 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_2_0_batch).1).2).1))
#print axioms case3PortValue12_2_2

theorem case3PortKey12_2_2 : decide (((12,⟨1,0,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem22)
#print axioms case3PortKey12_2_2

theorem case3PortValue12_2_3 : case3RowOk ((12,⟨1,0,1,1,3,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry23 case3PortBLookup23 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_2_0_batch).1).2).2))
#print axioms case3PortValue12_2_3

theorem case3PortKey12_2_3 : decide (((12,⟨1,0,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem23)
#print axioms case3PortKey12_2_3

theorem case3PortValue12_2_4 : case3RowOk ((12,⟨1,0,1,1,4,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry24 case3PortBLookup24 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_2_0_batch).2).1).1))
#print axioms case3PortValue12_2_4

theorem case3PortKey12_2_4 : decide (((12,⟨1,0,1,1,4,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem24)
#print axioms case3PortKey12_2_4

theorem case3PortValue12_2_5 : case3RowOk ((12,⟨1,0,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry27 case3PortBLookup27 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_2_0_batch).2).1).2))
#print axioms case3PortValue12_2_5

theorem case3PortKey12_2_5 : decide (((12,⟨1,0,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem27)
#print axioms case3PortKey12_2_5

theorem case3PortValue12_2_6 : case3RowOk ((12,⟨1,0,1,1,1,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry28 case3PortBLookup28 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_2_0_batch).2).2).1))
#print axioms case3PortValue12_2_6

theorem case3PortKey12_2_6 : decide (((12,⟨1,0,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem28)
#print axioms case3PortKey12_2_6

theorem case3PortValue12_2_7 : case3RowOk ((12,⟨1,0,1,1,2,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry29 case3PortBLookup29 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_2_0_batch).2).2).2))
#print axioms case3PortValue12_2_7

theorem case3PortKey12_2_7 : decide (((12,⟨1,0,1,1,2,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem29)
#print axioms case3PortKey12_2_7

theorem case3PortValues12Part2 : case3R12Part2.all case3RowOk = true := by
  simp only [case3R12Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue12_2_0, case3PortValue12_2_1, case3PortValue12_2_2, case3PortValue12_2_3, case3PortValue12_2_4, case3PortValue12_2_5, case3PortValue12_2_6, case3PortValue12_2_7]
#print axioms case3PortValues12Part2

theorem case3PortKeys12Part2 : case3R12Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R12Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey12_2_0, case3PortKey12_2_1, case3PortKey12_2_2, case3PortKey12_2_3, case3PortKey12_2_4, case3PortKey12_2_5, case3PortKey12_2_6, case3PortKey12_2_7, True.intro⟩
#print axioms case3PortKeys12Part2

private theorem case3PortValue12_3_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry32.2) && (sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry36.2)) && ((sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry37.2) && (sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry38.2))) && (((sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry39.2) && (sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry42.2)) && ((sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry43.2) && (sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry49.2)))) = true := by decide +kernel

theorem case3PortValue12_3_0 : case3RowOk ((12,⟨1,0,1,1,0,4⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry32 case3PortBLookup32 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_3_0_batch).1).1).1))
#print axioms case3PortValue12_3_0

theorem case3PortKey12_3_0 : decide (((12,⟨1,0,1,1,0,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem32)
#print axioms case3PortKey12_3_0

theorem case3PortValue12_3_1 : case3RowOk ((12,⟨1,0,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry36 case3PortBLookup36 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_3_0_batch).1).1).2))
#print axioms case3PortValue12_3_1

theorem case3PortKey12_3_1 : decide (((12,⟨1,0,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem36)
#print axioms case3PortKey12_3_1

theorem case3PortValue12_3_2 : case3RowOk ((12,⟨1,0,1,2,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry37 case3PortBLookup37 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_3_0_batch).1).2).1))
#print axioms case3PortValue12_3_2

theorem case3PortKey12_3_2 : decide (((12,⟨1,0,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem37)
#print axioms case3PortKey12_3_2

theorem case3PortValue12_3_3 : case3RowOk ((12,⟨1,0,1,2,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry38 case3PortBLookup38 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_3_0_batch).1).2).2))
#print axioms case3PortValue12_3_3

theorem case3PortKey12_3_3 : decide (((12,⟨1,0,1,2,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem38)
#print axioms case3PortKey12_3_3

theorem case3PortValue12_3_4 : case3RowOk ((12,⟨1,0,1,2,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry39 case3PortBLookup39 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_3_0_batch).2).1).1))
#print axioms case3PortValue12_3_4

theorem case3PortKey12_3_4 : decide (((12,⟨1,0,1,2,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem39)
#print axioms case3PortKey12_3_4

theorem case3PortValue12_3_5 : case3RowOk ((12,⟨1,0,1,2,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry42 case3PortBLookup42 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_3_0_batch).2).1).2))
#print axioms case3PortValue12_3_5

theorem case3PortKey12_3_5 : decide (((12,⟨1,0,1,2,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem42)
#print axioms case3PortKey12_3_5

theorem case3PortValue12_3_6 : case3RowOk ((12,⟨1,0,1,2,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry43 case3PortBLookup43 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_3_0_batch).2).2).1))
#print axioms case3PortValue12_3_6

theorem case3PortKey12_3_6 : decide (((12,⟨1,0,1,2,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem43)
#print axioms case3PortKey12_3_6

theorem case3PortValue12_3_7 : case3RowOk ((12,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry49 case3PortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_3_0_batch).2).2).2))
#print axioms case3PortValue12_3_7

theorem case3PortKey12_3_7 : decide (((12,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem49)
#print axioms case3PortKey12_3_7

theorem case3PortValues12Part3 : case3R12Part3.all case3RowOk = true := by
  simp only [case3R12Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue12_3_0, case3PortValue12_3_1, case3PortValue12_3_2, case3PortValue12_3_3, case3PortValue12_3_4, case3PortValue12_3_5, case3PortValue12_3_6, case3PortValue12_3_7]
#print axioms case3PortValues12Part3

theorem case3PortKeys12Part3 : case3R12Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R12Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey12_3_0, case3PortKey12_3_1, case3PortKey12_3_2, case3PortKey12_3_3, case3PortKey12_3_4, case3PortKey12_3_5, case3PortKey12_3_6, case3PortKey12_3_7, True.intro⟩
#print axioms case3PortKeys12Part3

private theorem case3PortValue12_4_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry50.2) && (sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry51.2)) && ((sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry56.2) && (sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry69.2))) && (((sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry70.2) && (sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry71.2)) && ((sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry72.2) && (sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry75.2)))) = true := by decide +kernel

theorem case3PortValue12_4_0 : case3RowOk ((12,⟨1,0,2,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry50 case3PortBLookup50 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_4_0_batch).1).1).1))
#print axioms case3PortValue12_4_0

theorem case3PortKey12_4_0 : decide (((12,⟨1,0,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem50)
#print axioms case3PortKey12_4_0

theorem case3PortValue12_4_1 : case3RowOk ((12,⟨1,0,2,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry51 case3PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_4_0_batch).1).1).2))
#print axioms case3PortValue12_4_1

theorem case3PortKey12_4_1 : decide (((12,⟨1,0,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem51)
#print axioms case3PortKey12_4_1

theorem case3PortValue12_4_2 : case3RowOk ((12,⟨1,0,2,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry56 case3PortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_4_0_batch).1).2).1))
#print axioms case3PortValue12_4_2

theorem case3PortKey12_4_2 : decide (((12,⟨1,0,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem56)
#print axioms case3PortKey12_4_2

theorem case3PortValue12_4_3 : case3RowOk ((12,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_4_0_batch).1).2).2))
#print axioms case3PortValue12_4_3

theorem case3PortKey12_4_3 : decide (((12,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey12_4_3

theorem case3PortValue12_4_4 : case3RowOk ((12,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_4_0_batch).2).1).1))
#print axioms case3PortValue12_4_4

theorem case3PortKey12_4_4 : decide (((12,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey12_4_4

theorem case3PortValue12_4_5 : case3RowOk ((12,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_4_0_batch).2).1).2))
#print axioms case3PortValue12_4_5

theorem case3PortKey12_4_5 : decide (((12,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey12_4_5

theorem case3PortValue12_4_6 : case3RowOk ((12,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry72 case3PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_4_0_batch).2).2).1))
#print axioms case3PortValue12_4_6

theorem case3PortKey12_4_6 : decide (((12,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey12_4_6

theorem case3PortValue12_4_7 : case3RowOk ((12,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue12_4_0_batch).2).2).2))
#print axioms case3PortValue12_4_7

theorem case3PortKey12_4_7 : decide (((12,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey12_4_7

theorem case3PortValues12Part4 : case3R12Part4.all case3RowOk = true := by
  simp only [case3R12Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue12_4_0, case3PortValue12_4_1, case3PortValue12_4_2, case3PortValue12_4_3, case3PortValue12_4_4, case3PortValue12_4_5, case3PortValue12_4_6, case3PortValue12_4_7]
#print axioms case3PortValues12Part4

theorem case3PortKeys12Part4 : case3R12Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R12Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey12_4_0, case3PortKey12_4_1, case3PortKey12_4_2, case3PortKey12_4_3, case3PortKey12_4_4, case3PortKey12_4_5, case3PortKey12_4_6, case3PortKey12_4_7, True.intro⟩
#print axioms case3PortKeys12Part4

private theorem case3PortValue12_5_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 12) case3BEntry76.2) = true := by decide +kernel

theorem case3PortValue12_5_0 : case3RowOk ((12,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 12 case3BEntry76 case3PortBLookup76 (decide_eq_true (sparseRow_zero case3PortValue12_5_0_batch))
#print axioms case3PortValue12_5_0

theorem case3PortKey12_5_0 : decide (((12,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey12_5_0

theorem case3PortValues12Part5 : case3R12Part5.all case3RowOk = true := by
  simp only [case3R12Part5, List.all_cons, List.all_nil, Bool.true_and, case3PortValue12_5_0]
#print axioms case3PortValues12Part5

theorem case3PortKeys12Part5 : case3R12Part5.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R12Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey12_5_0, True.intro⟩
#print axioms case3PortKeys12Part5

theorem case3PortValues12 : case3R12.all case3RowOk = true := by
  simp only [case3R12, List.all_append, Bool.true_and, case3PortValues12Part0, case3PortValues12Part1, case3PortValues12Part2, case3PortValues12Part3, case3PortValues12Part4, case3PortValues12Part5]
#print axioms case3PortValues12

theorem case3PortKeys12 : case3R12.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R12, List.all_append, Bool.true_and, case3PortKeys12Part0, case3PortKeys12Part1, case3PortKeys12Part2, case3PortKeys12Part3, case3PortKeys12Part4, case3PortKeys12Part5]
#print axioms case3PortKeys12

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue13_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 13) case3BEntry0.2) && (sparseRow (case3LookupBlock case3BlockCache 13) case3BEntry1.2)) && ((sparseRow (case3LookupBlock case3BlockCache 13) case3BEntry2.2) && (sparseRow (case3LookupBlock case3BlockCache 13) case3BEntry3.2))) && (((sparseRow (case3LookupBlock case3BlockCache 13) case3BEntry4.2) && (sparseRow (case3LookupBlock case3BlockCache 13) case3BEntry5.2)) && ((sparseRow (case3LookupBlock case3BlockCache 13) case3BEntry6.2) && (sparseRow (case3LookupBlock case3BlockCache 13) case3BEntry11.2)))) = true := by decide +kernel

theorem case3PortValue13_0_0 : case3RowOk ((13,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 13 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue13_0_0_batch).1).1).1))
#print axioms case3PortValue13_0_0

theorem case3PortKey13_0_0 : decide (((13,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey13_0_0

theorem case3PortValue13_0_1 : case3RowOk ((13,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 13 case3BEntry1 case3PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue13_0_0_batch).1).1).2))
#print axioms case3PortValue13_0_1

theorem case3PortKey13_0_1 : decide (((13,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey13_0_1

theorem case3PortValue13_0_2 : case3RowOk ((13,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 13 case3BEntry2 case3PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue13_0_0_batch).1).2).1))
#print axioms case3PortValue13_0_2

theorem case3PortKey13_0_2 : decide (((13,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey13_0_2

theorem case3PortValue13_0_3 : case3RowOk ((13,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 13 case3BEntry3 case3PortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue13_0_0_batch).1).2).2))
#print axioms case3PortValue13_0_3

theorem case3PortKey13_0_3 : decide (((13,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey13_0_3

theorem case3PortValue13_0_4 : case3RowOk ((13,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 13 case3BEntry4 case3PortBLookup4 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue13_0_0_batch).2).1).1))
#print axioms case3PortValue13_0_4

theorem case3PortKey13_0_4 : decide (((13,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem4)
#print axioms case3PortKey13_0_4

theorem case3PortValue13_0_5 : case3RowOk ((13,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 13 case3BEntry5 case3PortBLookup5 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue13_0_0_batch).2).1).2))
#print axioms case3PortValue13_0_5

theorem case3PortKey13_0_5 : decide (((13,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem5)
#print axioms case3PortKey13_0_5

theorem case3PortValue13_0_6 : case3RowOk ((13,⟨1,0,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 13 case3BEntry6 case3PortBLookup6 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue13_0_0_batch).2).2).1))
#print axioms case3PortValue13_0_6

theorem case3PortKey13_0_6 : decide (((13,⟨1,0,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem6)
#print axioms case3PortKey13_0_6

theorem case3PortValue13_0_7 : case3RowOk ((13,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 13 case3BEntry11 case3PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue13_0_0_batch).2).2).2))
#print axioms case3PortValue13_0_7

theorem case3PortKey13_0_7 : decide (((13,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey13_0_7

theorem case3PortValues13Part0 : case3R13Part0.all case3RowOk = true := by
  simp only [case3R13Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue13_0_0, case3PortValue13_0_1, case3PortValue13_0_2, case3PortValue13_0_3, case3PortValue13_0_4, case3PortValue13_0_5, case3PortValue13_0_6, case3PortValue13_0_7]
#print axioms case3PortValues13Part0

theorem case3PortKeys13Part0 : case3R13Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R13Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey13_0_0, case3PortKey13_0_1, case3PortKey13_0_2, case3PortKey13_0_3, case3PortKey13_0_4, case3PortKey13_0_5, case3PortKey13_0_6, case3PortKey13_0_7, True.intro⟩
#print axioms case3PortKeys13Part0

private theorem case3PortValue13_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 13) case3BEntry12.2) && (sparseRow (case3LookupBlock case3BlockCache 13) case3BEntry13.2)) && ((sparseRow (case3LookupBlock case3BlockCache 13) case3BEntry14.2) && (sparseRow (case3LookupBlock case3BlockCache 13) case3BEntry15.2))) && (((sparseRow (case3LookupBlock case3BlockCache 13) case3BEntry20.2) && (sparseRow (case3LookupBlock case3BlockCache 13) case3BEntry21.2)) && ((sparseRow (case3LookupBlock case3BlockCache 13) case3BEntry22.2) && (sparseRow (case3LookupBlock case3BlockCache 13) case3BEntry27.2)))) = true := by decide +kernel

theorem case3PortValue13_1_0 : case3RowOk ((13,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 13 case3BEntry12 case3PortBLookup12 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue13_1_0_batch).1).1).1))
#print axioms case3PortValue13_1_0

theorem case3PortKey13_1_0 : decide (((13,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey13_1_0

theorem case3PortValue13_1_1 : case3RowOk ((13,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 13 case3BEntry13 case3PortBLookup13 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue13_1_0_batch).1).1).2))
#print axioms case3PortValue13_1_1

theorem case3PortKey13_1_1 : decide (((13,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem13)
#print axioms case3PortKey13_1_1

theorem case3PortValue13_1_2 : case3RowOk ((13,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 13 case3BEntry14 case3PortBLookup14 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue13_1_0_batch).1).2).1))
#print axioms case3PortValue13_1_2

theorem case3PortKey13_1_2 : decide (((13,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem14)
#print axioms case3PortKey13_1_2

theorem case3PortValue13_1_3 : case3RowOk ((13,⟨1,0,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 13 case3BEntry15 case3PortBLookup15 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue13_1_0_batch).1).2).2))
#print axioms case3PortValue13_1_3

theorem case3PortKey13_1_3 : decide (((13,⟨1,0,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem15)
#print axioms case3PortKey13_1_3

theorem case3PortValue13_1_4 : case3RowOk ((13,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 13 case3BEntry20 case3PortBLookup20 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue13_1_0_batch).2).1).1))
#print axioms case3PortValue13_1_4

theorem case3PortKey13_1_4 : decide (((13,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem20)
#print axioms case3PortKey13_1_4

theorem case3PortValue13_1_5 : case3RowOk ((13,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 13 case3BEntry21 case3PortBLookup21 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue13_1_0_batch).2).1).2))
#print axioms case3PortValue13_1_5

theorem case3PortKey13_1_5 : decide (((13,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem21)
#print axioms case3PortKey13_1_5

theorem case3PortValue13_1_6 : case3RowOk ((13,⟨1,0,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 13 case3BEntry22 case3PortBLookup22 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue13_1_0_batch).2).2).1))
#print axioms case3PortValue13_1_6

theorem case3PortKey13_1_6 : decide (((13,⟨1,0,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem22)
#print axioms case3PortKey13_1_6

theorem case3PortValue13_1_7 : case3RowOk ((13,⟨1,0,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 13 case3BEntry27 case3PortBLookup27 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue13_1_0_batch).2).2).2))
#print axioms case3PortValue13_1_7

theorem case3PortKey13_1_7 : decide (((13,⟨1,0,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem27)
#print axioms case3PortKey13_1_7

theorem case3PortValues13Part1 : case3R13Part1.all case3RowOk = true := by
  simp only [case3R13Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue13_1_0, case3PortValue13_1_1, case3PortValue13_1_2, case3PortValue13_1_3, case3PortValue13_1_4, case3PortValue13_1_5, case3PortValue13_1_6, case3PortValue13_1_7]
#print axioms case3PortValues13Part1

theorem case3PortKeys13Part1 : case3R13Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R13Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey13_1_0, case3PortKey13_1_1, case3PortKey13_1_2, case3PortKey13_1_3, case3PortKey13_1_4, case3PortKey13_1_5, case3PortKey13_1_6, case3PortKey13_1_7, True.intro⟩
#print axioms case3PortKeys13Part1

private theorem case3PortValue13_2_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 13) case3BEntry49.2) && (sparseRow (case3LookupBlock case3BlockCache 13) case3BEntry69.2)) && ((sparseRow (case3LookupBlock case3BlockCache 13) case3BEntry70.2) && (sparseRow (case3LookupBlock case3BlockCache 13) case3BEntry71.2))) && (((sparseRow (case3LookupBlock case3BlockCache 13) case3BEntry72.2) && (sparseRow (case3LookupBlock case3BlockCache 13) case3BEntry73.2)) && ((sparseRow (case3LookupBlock case3BlockCache 13) case3BEntry75.2) && (sparseRow (case3LookupBlock case3BlockCache 13) case3BEntry76.2)))) = true := by decide +kernel

theorem case3PortValue13_2_0 : case3RowOk ((13,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 13 case3BEntry49 case3PortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue13_2_0_batch).1).1).1))
#print axioms case3PortValue13_2_0

theorem case3PortKey13_2_0 : decide (((13,⟨1,0,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem49)
#print axioms case3PortKey13_2_0

theorem case3PortValue13_2_1 : case3RowOk ((13,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 13 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue13_2_0_batch).1).1).2))
#print axioms case3PortValue13_2_1

theorem case3PortKey13_2_1 : decide (((13,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey13_2_1

theorem case3PortValue13_2_2 : case3RowOk ((13,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 13 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue13_2_0_batch).1).2).1))
#print axioms case3PortValue13_2_2

theorem case3PortKey13_2_2 : decide (((13,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey13_2_2

theorem case3PortValue13_2_3 : case3RowOk ((13,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 13 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue13_2_0_batch).1).2).2))
#print axioms case3PortValue13_2_3

theorem case3PortKey13_2_3 : decide (((13,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey13_2_3

theorem case3PortValue13_2_4 : case3RowOk ((13,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 13 case3BEntry72 case3PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue13_2_0_batch).2).1).1))
#print axioms case3PortValue13_2_4

theorem case3PortKey13_2_4 : decide (((13,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey13_2_4

theorem case3PortValue13_2_5 : case3RowOk ((13,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 13 case3BEntry73 case3PortBLookup73 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue13_2_0_batch).2).1).2))
#print axioms case3PortValue13_2_5

theorem case3PortKey13_2_5 : decide (((13,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey13_2_5

theorem case3PortValue13_2_6 : case3RowOk ((13,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 13 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue13_2_0_batch).2).2).1))
#print axioms case3PortValue13_2_6

theorem case3PortKey13_2_6 : decide (((13,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey13_2_6

theorem case3PortValue13_2_7 : case3RowOk ((13,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 13 case3BEntry76 case3PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue13_2_0_batch).2).2).2))
#print axioms case3PortValue13_2_7

theorem case3PortKey13_2_7 : decide (((13,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey13_2_7

theorem case3PortValues13Part2 : case3R13Part2.all case3RowOk = true := by
  simp only [case3R13Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue13_2_0, case3PortValue13_2_1, case3PortValue13_2_2, case3PortValue13_2_3, case3PortValue13_2_4, case3PortValue13_2_5, case3PortValue13_2_6, case3PortValue13_2_7]
#print axioms case3PortValues13Part2

theorem case3PortKeys13Part2 : case3R13Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R13Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey13_2_0, case3PortKey13_2_1, case3PortKey13_2_2, case3PortKey13_2_3, case3PortKey13_2_4, case3PortKey13_2_5, case3PortKey13_2_6, case3PortKey13_2_7, True.intro⟩
#print axioms case3PortKeys13Part2

private theorem case3PortValue13_3_0_batch :
    ((sparseRow (case3LookupBlock case3BlockCache 13) case3BEntry77.2) && (sparseRow (case3LookupBlock case3BlockCache 13) case3BEntry79.2)) = true := by decide +kernel

theorem case3PortValue13_3_0 : case3RowOk ((13,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 13 case3BEntry77 case3PortBLookup77 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue13_3_0_batch).1))
#print axioms case3PortValue13_3_0

theorem case3PortKey13_3_0 : decide (((13,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey13_3_0

theorem case3PortValue13_3_1 : case3RowOk ((13,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 13 case3BEntry79 case3PortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue13_3_0_batch).2))
#print axioms case3PortValue13_3_1

theorem case3PortKey13_3_1 : decide (((13,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey13_3_1

theorem case3PortValues13Part3 : case3R13Part3.all case3RowOk = true := by
  simp only [case3R13Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue13_3_0, case3PortValue13_3_1]
#print axioms case3PortValues13Part3

theorem case3PortKeys13Part3 : case3R13Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R13Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey13_3_0, case3PortKey13_3_1, True.intro⟩
#print axioms case3PortKeys13Part3

theorem case3PortValues13 : case3R13.all case3RowOk = true := by
  simp only [case3R13, List.all_append, Bool.true_and, case3PortValues13Part0, case3PortValues13Part1, case3PortValues13Part2, case3PortValues13Part3]
#print axioms case3PortValues13

theorem case3PortKeys13 : case3R13.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R13, List.all_append, Bool.true_and, case3PortKeys13Part0, case3PortKeys13Part1, case3PortKeys13Part2, case3PortKeys13Part3]
#print axioms case3PortKeys13

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue14_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 14) case3BEntry0.2) && (sparseRow (case3LookupBlock case3BlockCache 14) case3BEntry1.2)) && ((sparseRow (case3LookupBlock case3BlockCache 14) case3BEntry2.2) && (sparseRow (case3LookupBlock case3BlockCache 14) case3BEntry3.2))) && (((sparseRow (case3LookupBlock case3BlockCache 14) case3BEntry4.2) && (sparseRow (case3LookupBlock case3BlockCache 14) case3BEntry11.2)) && ((sparseRow (case3LookupBlock case3BlockCache 14) case3BEntry12.2) && (sparseRow (case3LookupBlock case3BlockCache 14) case3BEntry13.2)))) = true := by decide +kernel

theorem case3PortValue14_0_0 : case3RowOk ((14,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 14 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue14_0_0_batch).1).1).1))
#print axioms case3PortValue14_0_0

theorem case3PortKey14_0_0 : decide (((14,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey14_0_0

theorem case3PortValue14_0_1 : case3RowOk ((14,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 14 case3BEntry1 case3PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue14_0_0_batch).1).1).2))
#print axioms case3PortValue14_0_1

theorem case3PortKey14_0_1 : decide (((14,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey14_0_1

theorem case3PortValue14_0_2 : case3RowOk ((14,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 14 case3BEntry2 case3PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue14_0_0_batch).1).2).1))
#print axioms case3PortValue14_0_2

theorem case3PortKey14_0_2 : decide (((14,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey14_0_2

theorem case3PortValue14_0_3 : case3RowOk ((14,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 14 case3BEntry3 case3PortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue14_0_0_batch).1).2).2))
#print axioms case3PortValue14_0_3

theorem case3PortKey14_0_3 : decide (((14,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey14_0_3

theorem case3PortValue14_0_4 : case3RowOk ((14,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 14 case3BEntry4 case3PortBLookup4 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue14_0_0_batch).2).1).1))
#print axioms case3PortValue14_0_4

theorem case3PortKey14_0_4 : decide (((14,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem4)
#print axioms case3PortKey14_0_4

theorem case3PortValue14_0_5 : case3RowOk ((14,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 14 case3BEntry11 case3PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue14_0_0_batch).2).1).2))
#print axioms case3PortValue14_0_5

theorem case3PortKey14_0_5 : decide (((14,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey14_0_5

theorem case3PortValue14_0_6 : case3RowOk ((14,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 14 case3BEntry12 case3PortBLookup12 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue14_0_0_batch).2).2).1))
#print axioms case3PortValue14_0_6

theorem case3PortKey14_0_6 : decide (((14,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey14_0_6

theorem case3PortValue14_0_7 : case3RowOk ((14,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 14 case3BEntry13 case3PortBLookup13 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue14_0_0_batch).2).2).2))
#print axioms case3PortValue14_0_7

theorem case3PortKey14_0_7 : decide (((14,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem13)
#print axioms case3PortKey14_0_7

theorem case3PortValues14Part0 : case3R14Part0.all case3RowOk = true := by
  simp only [case3R14Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue14_0_0, case3PortValue14_0_1, case3PortValue14_0_2, case3PortValue14_0_3, case3PortValue14_0_4, case3PortValue14_0_5, case3PortValue14_0_6, case3PortValue14_0_7]
#print axioms case3PortValues14Part0

theorem case3PortKeys14Part0 : case3R14Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R14Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey14_0_0, case3PortKey14_0_1, case3PortKey14_0_2, case3PortKey14_0_3, case3PortKey14_0_4, case3PortKey14_0_5, case3PortKey14_0_6, case3PortKey14_0_7, True.intro⟩
#print axioms case3PortKeys14Part0

private theorem case3PortValue14_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 14) case3BEntry20.2) && (sparseRow (case3LookupBlock case3BlockCache 14) case3BEntry69.2)) && ((sparseRow (case3LookupBlock case3BlockCache 14) case3BEntry70.2) && (sparseRow (case3LookupBlock case3BlockCache 14) case3BEntry71.2))) && (((sparseRow (case3LookupBlock case3BlockCache 14) case3BEntry72.2) && (sparseRow (case3LookupBlock case3BlockCache 14) case3BEntry73.2)) && ((sparseRow (case3LookupBlock case3BlockCache 14) case3BEntry74.2) && (sparseRow (case3LookupBlock case3BlockCache 14) case3BEntry75.2)))) = true := by decide +kernel

theorem case3PortValue14_1_0 : case3RowOk ((14,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 14 case3BEntry20 case3PortBLookup20 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue14_1_0_batch).1).1).1))
#print axioms case3PortValue14_1_0

theorem case3PortKey14_1_0 : decide (((14,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem20)
#print axioms case3PortKey14_1_0

theorem case3PortValue14_1_1 : case3RowOk ((14,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 14 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue14_1_0_batch).1).1).2))
#print axioms case3PortValue14_1_1

theorem case3PortKey14_1_1 : decide (((14,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey14_1_1

theorem case3PortValue14_1_2 : case3RowOk ((14,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 14 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue14_1_0_batch).1).2).1))
#print axioms case3PortValue14_1_2

theorem case3PortKey14_1_2 : decide (((14,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey14_1_2

theorem case3PortValue14_1_3 : case3RowOk ((14,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 14 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue14_1_0_batch).1).2).2))
#print axioms case3PortValue14_1_3

theorem case3PortKey14_1_3 : decide (((14,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey14_1_3

theorem case3PortValue14_1_4 : case3RowOk ((14,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 14 case3BEntry72 case3PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue14_1_0_batch).2).1).1))
#print axioms case3PortValue14_1_4

theorem case3PortKey14_1_4 : decide (((14,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey14_1_4

theorem case3PortValue14_1_5 : case3RowOk ((14,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 14 case3BEntry73 case3PortBLookup73 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue14_1_0_batch).2).1).2))
#print axioms case3PortValue14_1_5

theorem case3PortKey14_1_5 : decide (((14,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey14_1_5

theorem case3PortValue14_1_6 : case3RowOk ((14,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 14 case3BEntry74 case3PortBLookup74 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue14_1_0_batch).2).2).1))
#print axioms case3PortValue14_1_6

theorem case3PortKey14_1_6 : decide (((14,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey14_1_6

theorem case3PortValue14_1_7 : case3RowOk ((14,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 14 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue14_1_0_batch).2).2).2))
#print axioms case3PortValue14_1_7

theorem case3PortKey14_1_7 : decide (((14,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey14_1_7

theorem case3PortValues14Part1 : case3R14Part1.all case3RowOk = true := by
  simp only [case3R14Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue14_1_0, case3PortValue14_1_1, case3PortValue14_1_2, case3PortValue14_1_3, case3PortValue14_1_4, case3PortValue14_1_5, case3PortValue14_1_6, case3PortValue14_1_7]
#print axioms case3PortValues14Part1

theorem case3PortKeys14Part1 : case3R14Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R14Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey14_1_0, case3PortKey14_1_1, case3PortKey14_1_2, case3PortKey14_1_3, case3PortKey14_1_4, case3PortKey14_1_5, case3PortKey14_1_6, case3PortKey14_1_7, True.intro⟩
#print axioms case3PortKeys14Part1

private theorem case3PortValue14_2_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 14) case3BEntry76.2) && (sparseRow (case3LookupBlock case3BlockCache 14) case3BEntry77.2)) && ((sparseRow (case3LookupBlock case3BlockCache 14) case3BEntry78.2) && ((sparseRow (case3LookupBlock case3BlockCache 14) case3BEntry79.2) && (sparseRow (case3LookupBlock case3BlockCache 14) case3BEntry80.2)))) = true := by decide +kernel

theorem case3PortValue14_2_0 : case3RowOk ((14,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 14 case3BEntry76 case3PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue14_2_0_batch).1).1))
#print axioms case3PortValue14_2_0

theorem case3PortKey14_2_0 : decide (((14,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey14_2_0

theorem case3PortValue14_2_1 : case3RowOk ((14,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 14 case3BEntry77 case3PortBLookup77 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue14_2_0_batch).1).2))
#print axioms case3PortValue14_2_1

theorem case3PortKey14_2_1 : decide (((14,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey14_2_1

theorem case3PortValue14_2_2 : case3RowOk ((14,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 14 case3BEntry78 case3PortBLookup78 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue14_2_0_batch).2).1))
#print axioms case3PortValue14_2_2

theorem case3PortKey14_2_2 : decide (((14,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey14_2_2

theorem case3PortValue14_2_3 : case3RowOk ((14,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 14 case3BEntry79 case3PortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue14_2_0_batch).2).2).1))
#print axioms case3PortValue14_2_3

theorem case3PortKey14_2_3 : decide (((14,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey14_2_3

theorem case3PortValue14_2_4 : case3RowOk ((14,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 14 case3BEntry80 case3PortBLookup80 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue14_2_0_batch).2).2).2))
#print axioms case3PortValue14_2_4

theorem case3PortKey14_2_4 : decide (((14,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey14_2_4

theorem case3PortValues14Part2 : case3R14Part2.all case3RowOk = true := by
  simp only [case3R14Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue14_2_0, case3PortValue14_2_1, case3PortValue14_2_2, case3PortValue14_2_3, case3PortValue14_2_4]
#print axioms case3PortValues14Part2

theorem case3PortKeys14Part2 : case3R14Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R14Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey14_2_0, case3PortKey14_2_1, case3PortKey14_2_2, case3PortKey14_2_3, case3PortKey14_2_4, True.intro⟩
#print axioms case3PortKeys14Part2

theorem case3PortValues14 : case3R14.all case3RowOk = true := by
  simp only [case3R14, List.all_append, Bool.true_and, case3PortValues14Part0, case3PortValues14Part1, case3PortValues14Part2]
#print axioms case3PortValues14

theorem case3PortKeys14 : case3R14.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R14, List.all_append, Bool.true_and, case3PortKeys14Part0, case3PortKeys14Part1, case3PortKeys14Part2]
#print axioms case3PortKeys14

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue15_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 15) case3BEntry0.2) && (sparseRow (case3LookupBlock case3BlockCache 15) case3BEntry1.2)) && ((sparseRow (case3LookupBlock case3BlockCache 15) case3BEntry2.2) && (sparseRow (case3LookupBlock case3BlockCache 15) case3BEntry11.2))) && (((sparseRow (case3LookupBlock case3BlockCache 15) case3BEntry69.2) && (sparseRow (case3LookupBlock case3BlockCache 15) case3BEntry70.2)) && ((sparseRow (case3LookupBlock case3BlockCache 15) case3BEntry71.2) && (sparseRow (case3LookupBlock case3BlockCache 15) case3BEntry72.2)))) = true := by decide +kernel

theorem case3PortValue15_0_0 : case3RowOk ((15,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 15 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue15_0_0_batch).1).1).1))
#print axioms case3PortValue15_0_0

theorem case3PortKey15_0_0 : decide (((15,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey15_0_0

theorem case3PortValue15_0_1 : case3RowOk ((15,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 15 case3BEntry1 case3PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue15_0_0_batch).1).1).2))
#print axioms case3PortValue15_0_1

theorem case3PortKey15_0_1 : decide (((15,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey15_0_1

theorem case3PortValue15_0_2 : case3RowOk ((15,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 15 case3BEntry2 case3PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue15_0_0_batch).1).2).1))
#print axioms case3PortValue15_0_2

theorem case3PortKey15_0_2 : decide (((15,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey15_0_2

theorem case3PortValue15_0_3 : case3RowOk ((15,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 15 case3BEntry11 case3PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue15_0_0_batch).1).2).2))
#print axioms case3PortValue15_0_3

theorem case3PortKey15_0_3 : decide (((15,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey15_0_3

theorem case3PortValue15_0_4 : case3RowOk ((15,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 15 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue15_0_0_batch).2).1).1))
#print axioms case3PortValue15_0_4

theorem case3PortKey15_0_4 : decide (((15,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey15_0_4

theorem case3PortValue15_0_5 : case3RowOk ((15,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 15 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue15_0_0_batch).2).1).2))
#print axioms case3PortValue15_0_5

theorem case3PortKey15_0_5 : decide (((15,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey15_0_5

theorem case3PortValue15_0_6 : case3RowOk ((15,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 15 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue15_0_0_batch).2).2).1))
#print axioms case3PortValue15_0_6

theorem case3PortKey15_0_6 : decide (((15,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey15_0_6

theorem case3PortValue15_0_7 : case3RowOk ((15,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 15 case3BEntry72 case3PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue15_0_0_batch).2).2).2))
#print axioms case3PortValue15_0_7

theorem case3PortKey15_0_7 : decide (((15,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey15_0_7

theorem case3PortValues15Part0 : case3R15Part0.all case3RowOk = true := by
  simp only [case3R15Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue15_0_0, case3PortValue15_0_1, case3PortValue15_0_2, case3PortValue15_0_3, case3PortValue15_0_4, case3PortValue15_0_5, case3PortValue15_0_6, case3PortValue15_0_7]
#print axioms case3PortValues15Part0

theorem case3PortKeys15Part0 : case3R15Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R15Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey15_0_0, case3PortKey15_0_1, case3PortKey15_0_2, case3PortKey15_0_3, case3PortKey15_0_4, case3PortKey15_0_5, case3PortKey15_0_6, case3PortKey15_0_7, True.intro⟩
#print axioms case3PortKeys15Part0

private theorem case3PortValue15_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 15) case3BEntry73.2) && (sparseRow (case3LookupBlock case3BlockCache 15) case3BEntry74.2)) && ((sparseRow (case3LookupBlock case3BlockCache 15) case3BEntry83.2) && (sparseRow (case3LookupBlock case3BlockCache 15) case3BEntry75.2))) && (((sparseRow (case3LookupBlock case3BlockCache 15) case3BEntry76.2) && (sparseRow (case3LookupBlock case3BlockCache 15) case3BEntry77.2)) && ((sparseRow (case3LookupBlock case3BlockCache 15) case3BEntry78.2) && (sparseRow (case3LookupBlock case3BlockCache 15) case3BEntry84.2)))) = true := by decide +kernel

theorem case3PortValue15_1_0 : case3RowOk ((15,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 15 case3BEntry73 case3PortBLookup73 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue15_1_0_batch).1).1).1))
#print axioms case3PortValue15_1_0

theorem case3PortKey15_1_0 : decide (((15,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey15_1_0

theorem case3PortValue15_1_1 : case3RowOk ((15,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 15 case3BEntry74 case3PortBLookup74 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue15_1_0_batch).1).1).2))
#print axioms case3PortValue15_1_1

theorem case3PortKey15_1_1 : decide (((15,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey15_1_1

theorem case3PortValue15_1_2 : case3RowOk ((15,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 15 case3BEntry83 case3PortBLookup83 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue15_1_0_batch).1).2).1))
#print axioms case3PortValue15_1_2

theorem case3PortKey15_1_2 : decide (((15,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem83)
#print axioms case3PortKey15_1_2

theorem case3PortValue15_1_3 : case3RowOk ((15,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 15 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue15_1_0_batch).1).2).2))
#print axioms case3PortValue15_1_3

theorem case3PortKey15_1_3 : decide (((15,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey15_1_3

theorem case3PortValue15_1_4 : case3RowOk ((15,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 15 case3BEntry76 case3PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue15_1_0_batch).2).1).1))
#print axioms case3PortValue15_1_4

theorem case3PortKey15_1_4 : decide (((15,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey15_1_4

theorem case3PortValue15_1_5 : case3RowOk ((15,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 15 case3BEntry77 case3PortBLookup77 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue15_1_0_batch).2).1).2))
#print axioms case3PortValue15_1_5

theorem case3PortKey15_1_5 : decide (((15,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey15_1_5

theorem case3PortValue15_1_6 : case3RowOk ((15,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 15 case3BEntry78 case3PortBLookup78 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue15_1_0_batch).2).2).1))
#print axioms case3PortValue15_1_6

theorem case3PortKey15_1_6 : decide (((15,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey15_1_6

theorem case3PortValue15_1_7 : case3RowOk ((15,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 15 case3BEntry84 case3PortBLookup84 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue15_1_0_batch).2).2).2))
#print axioms case3PortValue15_1_7

theorem case3PortKey15_1_7 : decide (((15,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem84)
#print axioms case3PortKey15_1_7

theorem case3PortValues15Part1 : case3R15Part1.all case3RowOk = true := by
  simp only [case3R15Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue15_1_0, case3PortValue15_1_1, case3PortValue15_1_2, case3PortValue15_1_3, case3PortValue15_1_4, case3PortValue15_1_5, case3PortValue15_1_6, case3PortValue15_1_7]
#print axioms case3PortValues15Part1

theorem case3PortKeys15Part1 : case3R15Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R15Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey15_1_0, case3PortKey15_1_1, case3PortKey15_1_2, case3PortKey15_1_3, case3PortKey15_1_4, case3PortKey15_1_5, case3PortKey15_1_6, case3PortKey15_1_7, True.intro⟩
#print axioms case3PortKeys15Part1

private theorem case3PortValue15_2_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 15) case3BEntry79.2) && (sparseRow (case3LookupBlock case3BlockCache 15) case3BEntry80.2)) && ((sparseRow (case3LookupBlock case3BlockCache 15) case3BEntry85.2) && ((sparseRow (case3LookupBlock case3BlockCache 15) case3BEntry86.2) && (sparseRow (case3LookupBlock case3BlockCache 15) case3BEntry81.2)))) = true := by decide +kernel

theorem case3PortValue15_2_0 : case3RowOk ((15,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 15 case3BEntry79 case3PortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue15_2_0_batch).1).1))
#print axioms case3PortValue15_2_0

theorem case3PortKey15_2_0 : decide (((15,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey15_2_0

theorem case3PortValue15_2_1 : case3RowOk ((15,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 15 case3BEntry80 case3PortBLookup80 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue15_2_0_batch).1).2))
#print axioms case3PortValue15_2_1

theorem case3PortKey15_2_1 : decide (((15,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey15_2_1

theorem case3PortValue15_2_2 : case3RowOk ((15,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 15 case3BEntry85 case3PortBLookup85 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue15_2_0_batch).2).1))
#print axioms case3PortValue15_2_2

theorem case3PortKey15_2_2 : decide (((15,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem85)
#print axioms case3PortKey15_2_2

theorem case3PortValue15_2_3 : case3RowOk ((15,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 15 case3BEntry86 case3PortBLookup86 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue15_2_0_batch).2).2).1))
#print axioms case3PortValue15_2_3

theorem case3PortKey15_2_3 : decide (((15,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem86)
#print axioms case3PortKey15_2_3

theorem case3PortValue15_2_4 : case3RowOk ((15,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 15 case3BEntry81 case3PortBLookup81 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue15_2_0_batch).2).2).2))
#print axioms case3PortValue15_2_4

theorem case3PortKey15_2_4 : decide (((15,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem81)
#print axioms case3PortKey15_2_4

theorem case3PortValues15Part2 : case3R15Part2.all case3RowOk = true := by
  simp only [case3R15Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue15_2_0, case3PortValue15_2_1, case3PortValue15_2_2, case3PortValue15_2_3, case3PortValue15_2_4]
#print axioms case3PortValues15Part2

theorem case3PortKeys15Part2 : case3R15Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R15Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey15_2_0, case3PortKey15_2_1, case3PortKey15_2_2, case3PortKey15_2_3, case3PortKey15_2_4, True.intro⟩
#print axioms case3PortKeys15Part2

theorem case3PortValues15 : case3R15.all case3RowOk = true := by
  simp only [case3R15, List.all_append, Bool.true_and, case3PortValues15Part0, case3PortValues15Part1, case3PortValues15Part2]
#print axioms case3PortValues15

theorem case3PortKeys15 : case3R15.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R15, List.all_append, Bool.true_and, case3PortKeys15Part0, case3PortKeys15Part1, case3PortKeys15Part2]
#print axioms case3PortKeys15

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue16_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 16) case3BEntry0.2) && (sparseRow (case3LookupBlock case3BlockCache 16) case3BEntry69.2)) && ((sparseRow (case3LookupBlock case3BlockCache 16) case3BEntry70.2) && (sparseRow (case3LookupBlock case3BlockCache 16) case3BEntry71.2))) && (((sparseRow (case3LookupBlock case3BlockCache 16) case3BEntry72.2) && (sparseRow (case3LookupBlock case3BlockCache 16) case3BEntry73.2)) && ((sparseRow (case3LookupBlock case3BlockCache 16) case3BEntry74.2) && (sparseRow (case3LookupBlock case3BlockCache 16) case3BEntry83.2)))) = true := by decide +kernel

theorem case3PortValue16_0_0 : case3RowOk ((16,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 16 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue16_0_0_batch).1).1).1))
#print axioms case3PortValue16_0_0

theorem case3PortKey16_0_0 : decide (((16,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey16_0_0

theorem case3PortValue16_0_1 : case3RowOk ((16,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 16 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue16_0_0_batch).1).1).2))
#print axioms case3PortValue16_0_1

theorem case3PortKey16_0_1 : decide (((16,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey16_0_1

theorem case3PortValue16_0_2 : case3RowOk ((16,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 16 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue16_0_0_batch).1).2).1))
#print axioms case3PortValue16_0_2

theorem case3PortKey16_0_2 : decide (((16,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey16_0_2

theorem case3PortValue16_0_3 : case3RowOk ((16,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 16 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue16_0_0_batch).1).2).2))
#print axioms case3PortValue16_0_3

theorem case3PortKey16_0_3 : decide (((16,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey16_0_3

theorem case3PortValue16_0_4 : case3RowOk ((16,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 16 case3BEntry72 case3PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue16_0_0_batch).2).1).1))
#print axioms case3PortValue16_0_4

theorem case3PortKey16_0_4 : decide (((16,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey16_0_4

theorem case3PortValue16_0_5 : case3RowOk ((16,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 16 case3BEntry73 case3PortBLookup73 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue16_0_0_batch).2).1).2))
#print axioms case3PortValue16_0_5

theorem case3PortKey16_0_5 : decide (((16,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey16_0_5

theorem case3PortValue16_0_6 : case3RowOk ((16,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 16 case3BEntry74 case3PortBLookup74 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue16_0_0_batch).2).2).1))
#print axioms case3PortValue16_0_6

theorem case3PortKey16_0_6 : decide (((16,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey16_0_6

theorem case3PortValue16_0_7 : case3RowOk ((16,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 16 case3BEntry83 case3PortBLookup83 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue16_0_0_batch).2).2).2))
#print axioms case3PortValue16_0_7

theorem case3PortKey16_0_7 : decide (((16,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem83)
#print axioms case3PortKey16_0_7

theorem case3PortValues16Part0 : case3R16Part0.all case3RowOk = true := by
  simp only [case3R16Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue16_0_0, case3PortValue16_0_1, case3PortValue16_0_2, case3PortValue16_0_3, case3PortValue16_0_4, case3PortValue16_0_5, case3PortValue16_0_6, case3PortValue16_0_7]
#print axioms case3PortValues16Part0

theorem case3PortKeys16Part0 : case3R16Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R16Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey16_0_0, case3PortKey16_0_1, case3PortKey16_0_2, case3PortKey16_0_3, case3PortKey16_0_4, case3PortKey16_0_5, case3PortKey16_0_6, case3PortKey16_0_7, True.intro⟩
#print axioms case3PortKeys16Part0

private theorem case3PortValue16_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 16) case3BEntry89.2) && (sparseRow (case3LookupBlock case3BlockCache 16) case3BEntry75.2)) && ((sparseRow (case3LookupBlock case3BlockCache 16) case3BEntry76.2) && (sparseRow (case3LookupBlock case3BlockCache 16) case3BEntry77.2))) && (((sparseRow (case3LookupBlock case3BlockCache 16) case3BEntry78.2) && (sparseRow (case3LookupBlock case3BlockCache 16) case3BEntry84.2)) && ((sparseRow (case3LookupBlock case3BlockCache 16) case3BEntry90.2) && (sparseRow (case3LookupBlock case3BlockCache 16) case3BEntry79.2)))) = true := by decide +kernel

theorem case3PortValue16_1_0 : case3RowOk ((16,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 16 case3BEntry89 case3PortBLookup89 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue16_1_0_batch).1).1).1))
#print axioms case3PortValue16_1_0

theorem case3PortKey16_1_0 : decide (((16,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem89)
#print axioms case3PortKey16_1_0

theorem case3PortValue16_1_1 : case3RowOk ((16,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 16 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue16_1_0_batch).1).1).2))
#print axioms case3PortValue16_1_1

theorem case3PortKey16_1_1 : decide (((16,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey16_1_1

theorem case3PortValue16_1_2 : case3RowOk ((16,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 16 case3BEntry76 case3PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue16_1_0_batch).1).2).1))
#print axioms case3PortValue16_1_2

theorem case3PortKey16_1_2 : decide (((16,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey16_1_2

theorem case3PortValue16_1_3 : case3RowOk ((16,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 16 case3BEntry77 case3PortBLookup77 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue16_1_0_batch).1).2).2))
#print axioms case3PortValue16_1_3

theorem case3PortKey16_1_3 : decide (((16,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey16_1_3

theorem case3PortValue16_1_4 : case3RowOk ((16,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 16 case3BEntry78 case3PortBLookup78 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue16_1_0_batch).2).1).1))
#print axioms case3PortValue16_1_4

theorem case3PortKey16_1_4 : decide (((16,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey16_1_4

theorem case3PortValue16_1_5 : case3RowOk ((16,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 16 case3BEntry84 case3PortBLookup84 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue16_1_0_batch).2).1).2))
#print axioms case3PortValue16_1_5

theorem case3PortKey16_1_5 : decide (((16,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem84)
#print axioms case3PortKey16_1_5

theorem case3PortValue16_1_6 : case3RowOk ((16,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 16 case3BEntry90 case3PortBLookup90 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue16_1_0_batch).2).2).1))
#print axioms case3PortValue16_1_6

theorem case3PortKey16_1_6 : decide (((16,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem90)
#print axioms case3PortKey16_1_6

theorem case3PortValue16_1_7 : case3RowOk ((16,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 16 case3BEntry79 case3PortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue16_1_0_batch).2).2).2))
#print axioms case3PortValue16_1_7

theorem case3PortKey16_1_7 : decide (((16,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey16_1_7

theorem case3PortValues16Part1 : case3R16Part1.all case3RowOk = true := by
  simp only [case3R16Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue16_1_0, case3PortValue16_1_1, case3PortValue16_1_2, case3PortValue16_1_3, case3PortValue16_1_4, case3PortValue16_1_5, case3PortValue16_1_6, case3PortValue16_1_7]
#print axioms case3PortValues16Part1

theorem case3PortKeys16Part1 : case3R16Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R16Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey16_1_0, case3PortKey16_1_1, case3PortKey16_1_2, case3PortKey16_1_3, case3PortKey16_1_4, case3PortKey16_1_5, case3PortKey16_1_6, case3PortKey16_1_7, True.intro⟩
#print axioms case3PortKeys16Part1

private theorem case3PortValue16_2_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 16) case3BEntry80.2) && (sparseRow (case3LookupBlock case3BlockCache 16) case3BEntry85.2)) && ((sparseRow (case3LookupBlock case3BlockCache 16) case3BEntry91.2) && (sparseRow (case3LookupBlock case3BlockCache 16) case3BEntry86.2))) && (((sparseRow (case3LookupBlock case3BlockCache 16) case3BEntry92.2) && (sparseRow (case3LookupBlock case3BlockCache 16) case3BEntry100.2)) && ((sparseRow (case3LookupBlock case3BlockCache 16) case3BEntry101.2) && (sparseRow (case3LookupBlock case3BlockCache 16) case3BEntry81.2)))) = true := by decide +kernel

theorem case3PortValue16_2_0 : case3RowOk ((16,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 16 case3BEntry80 case3PortBLookup80 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue16_2_0_batch).1).1).1))
#print axioms case3PortValue16_2_0

theorem case3PortKey16_2_0 : decide (((16,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey16_2_0

theorem case3PortValue16_2_1 : case3RowOk ((16,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 16 case3BEntry85 case3PortBLookup85 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue16_2_0_batch).1).1).2))
#print axioms case3PortValue16_2_1

theorem case3PortKey16_2_1 : decide (((16,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem85)
#print axioms case3PortKey16_2_1

theorem case3PortValue16_2_2 : case3RowOk ((16,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 16 case3BEntry91 case3PortBLookup91 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue16_2_0_batch).1).2).1))
#print axioms case3PortValue16_2_2

theorem case3PortKey16_2_2 : decide (((16,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem91)
#print axioms case3PortKey16_2_2

theorem case3PortValue16_2_3 : case3RowOk ((16,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 16 case3BEntry86 case3PortBLookup86 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue16_2_0_batch).1).2).2))
#print axioms case3PortValue16_2_3

theorem case3PortKey16_2_3 : decide (((16,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem86)
#print axioms case3PortKey16_2_3

theorem case3PortValue16_2_4 : case3RowOk ((16,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 16 case3BEntry92 case3PortBLookup92 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue16_2_0_batch).2).1).1))
#print axioms case3PortValue16_2_4

theorem case3PortKey16_2_4 : decide (((16,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem92)
#print axioms case3PortKey16_2_4

theorem case3PortValue16_2_5 : case3RowOk ((16,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 16 case3BEntry100 case3PortBLookup100 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue16_2_0_batch).2).1).2))
#print axioms case3PortValue16_2_5

theorem case3PortKey16_2_5 : decide (((16,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem100)
#print axioms case3PortKey16_2_5

theorem case3PortValue16_2_6 : case3RowOk ((16,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 16 case3BEntry101 case3PortBLookup101 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue16_2_0_batch).2).2).1))
#print axioms case3PortValue16_2_6

theorem case3PortKey16_2_6 : decide (((16,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem101)
#print axioms case3PortKey16_2_6

theorem case3PortValue16_2_7 : case3RowOk ((16,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 16 case3BEntry81 case3PortBLookup81 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue16_2_0_batch).2).2).2))
#print axioms case3PortValue16_2_7

theorem case3PortKey16_2_7 : decide (((16,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem81)
#print axioms case3PortKey16_2_7

theorem case3PortValues16Part2 : case3R16Part2.all case3RowOk = true := by
  simp only [case3R16Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue16_2_0, case3PortValue16_2_1, case3PortValue16_2_2, case3PortValue16_2_3, case3PortValue16_2_4, case3PortValue16_2_5, case3PortValue16_2_6, case3PortValue16_2_7]
#print axioms case3PortValues16Part2

theorem case3PortKeys16Part2 : case3R16Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R16Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey16_2_0, case3PortKey16_2_1, case3PortKey16_2_2, case3PortKey16_2_3, case3PortKey16_2_4, case3PortKey16_2_5, case3PortKey16_2_6, case3PortKey16_2_7, True.intro⟩
#print axioms case3PortKeys16Part2

private theorem case3PortValue16_3_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 16) case3BEntry82.2) = true := by decide +kernel

theorem case3PortValue16_3_0 : case3RowOk ((16,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 16 case3BEntry82 case3PortBLookup82 (decide_eq_true (sparseRow_zero case3PortValue16_3_0_batch))
#print axioms case3PortValue16_3_0

theorem case3PortKey16_3_0 : decide (((16,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem82)
#print axioms case3PortKey16_3_0

theorem case3PortValues16Part3 : case3R16Part3.all case3RowOk = true := by
  simp only [case3R16Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue16_3_0]
#print axioms case3PortValues16Part3

theorem case3PortKeys16Part3 : case3R16Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R16Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey16_3_0, True.intro⟩
#print axioms case3PortKeys16Part3

theorem case3PortValues16 : case3R16.all case3RowOk = true := by
  simp only [case3R16, List.all_append, Bool.true_and, case3PortValues16Part0, case3PortValues16Part1, case3PortValues16Part2, case3PortValues16Part3]
#print axioms case3PortValues16

theorem case3PortKeys16 : case3R16.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R16, List.all_append, Bool.true_and, case3PortKeys16Part0, case3PortKeys16Part1, case3PortKeys16Part2, case3PortKeys16Part3]
#print axioms case3PortKeys16

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue17_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry69.2) && (sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry70.2)) && ((sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry71.2) && (sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry72.2))) && (((sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry73.2) && (sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry74.2)) && ((sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry83.2) && (sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry89.2)))) = true := by decide +kernel

theorem case3PortValue17_0_0 : case3RowOk ((17,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_0_0_batch).1).1).1))
#print axioms case3PortValue17_0_0

theorem case3PortKey17_0_0 : decide (((17,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey17_0_0

theorem case3PortValue17_0_1 : case3RowOk ((17,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_0_0_batch).1).1).2))
#print axioms case3PortValue17_0_1

theorem case3PortKey17_0_1 : decide (((17,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey17_0_1

theorem case3PortValue17_0_2 : case3RowOk ((17,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_0_0_batch).1).2).1))
#print axioms case3PortValue17_0_2

theorem case3PortKey17_0_2 : decide (((17,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey17_0_2

theorem case3PortValue17_0_3 : case3RowOk ((17,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry72 case3PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_0_0_batch).1).2).2))
#print axioms case3PortValue17_0_3

theorem case3PortKey17_0_3 : decide (((17,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey17_0_3

theorem case3PortValue17_0_4 : case3RowOk ((17,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry73 case3PortBLookup73 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_0_0_batch).2).1).1))
#print axioms case3PortValue17_0_4

theorem case3PortKey17_0_4 : decide (((17,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey17_0_4

theorem case3PortValue17_0_5 : case3RowOk ((17,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry74 case3PortBLookup74 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_0_0_batch).2).1).2))
#print axioms case3PortValue17_0_5

theorem case3PortKey17_0_5 : decide (((17,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey17_0_5

theorem case3PortValue17_0_6 : case3RowOk ((17,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry83 case3PortBLookup83 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_0_0_batch).2).2).1))
#print axioms case3PortValue17_0_6

theorem case3PortKey17_0_6 : decide (((17,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem83)
#print axioms case3PortKey17_0_6

theorem case3PortValue17_0_7 : case3RowOk ((17,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry89 case3PortBLookup89 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_0_0_batch).2).2).2))
#print axioms case3PortValue17_0_7

theorem case3PortKey17_0_7 : decide (((17,⟨1,1,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem89)
#print axioms case3PortKey17_0_7

theorem case3PortValues17Part0 : case3R17Part0.all case3RowOk = true := by
  simp only [case3R17Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue17_0_0, case3PortValue17_0_1, case3PortValue17_0_2, case3PortValue17_0_3, case3PortValue17_0_4, case3PortValue17_0_5, case3PortValue17_0_6, case3PortValue17_0_7]
#print axioms case3PortValues17Part0

theorem case3PortKeys17Part0 : case3R17Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R17Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey17_0_0, case3PortKey17_0_1, case3PortKey17_0_2, case3PortKey17_0_3, case3PortKey17_0_4, case3PortKey17_0_5, case3PortKey17_0_6, case3PortKey17_0_7, True.intro⟩
#print axioms case3PortKeys17Part0

private theorem case3PortValue17_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry95.2) && (sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry75.2)) && ((sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry76.2) && (sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry77.2))) && (((sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry78.2) && (sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry84.2)) && ((sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry90.2) && (sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry96.2)))) = true := by decide +kernel

theorem case3PortValue17_1_0 : case3RowOk ((17,⟨1,1,1,1,8,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry95 case3PortBLookup95 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_1_0_batch).1).1).1))
#print axioms case3PortValue17_1_0

theorem case3PortKey17_1_0 : decide (((17,⟨1,1,1,1,8,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem95)
#print axioms case3PortKey17_1_0

theorem case3PortValue17_1_1 : case3RowOk ((17,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_1_0_batch).1).1).2))
#print axioms case3PortValue17_1_1

theorem case3PortKey17_1_1 : decide (((17,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey17_1_1

theorem case3PortValue17_1_2 : case3RowOk ((17,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry76 case3PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_1_0_batch).1).2).1))
#print axioms case3PortValue17_1_2

theorem case3PortKey17_1_2 : decide (((17,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey17_1_2

theorem case3PortValue17_1_3 : case3RowOk ((17,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry77 case3PortBLookup77 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_1_0_batch).1).2).2))
#print axioms case3PortValue17_1_3

theorem case3PortKey17_1_3 : decide (((17,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey17_1_3

theorem case3PortValue17_1_4 : case3RowOk ((17,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry78 case3PortBLookup78 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_1_0_batch).2).1).1))
#print axioms case3PortValue17_1_4

theorem case3PortKey17_1_4 : decide (((17,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey17_1_4

theorem case3PortValue17_1_5 : case3RowOk ((17,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry84 case3PortBLookup84 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_1_0_batch).2).1).2))
#print axioms case3PortValue17_1_5

theorem case3PortKey17_1_5 : decide (((17,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem84)
#print axioms case3PortKey17_1_5

theorem case3PortValue17_1_6 : case3RowOk ((17,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry90 case3PortBLookup90 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_1_0_batch).2).2).1))
#print axioms case3PortValue17_1_6

theorem case3PortKey17_1_6 : decide (((17,⟨1,1,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem90)
#print axioms case3PortKey17_1_6

theorem case3PortValue17_1_7 : case3RowOk ((17,⟨1,1,1,1,6,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry96 case3PortBLookup96 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_1_0_batch).2).2).2))
#print axioms case3PortValue17_1_7

theorem case3PortKey17_1_7 : decide (((17,⟨1,1,1,1,6,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem96)
#print axioms case3PortKey17_1_7

theorem case3PortValues17Part1 : case3R17Part1.all case3RowOk = true := by
  simp only [case3R17Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue17_1_0, case3PortValue17_1_1, case3PortValue17_1_2, case3PortValue17_1_3, case3PortValue17_1_4, case3PortValue17_1_5, case3PortValue17_1_6, case3PortValue17_1_7]
#print axioms case3PortValues17Part1

theorem case3PortKeys17Part1 : case3R17Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R17Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey17_1_0, case3PortKey17_1_1, case3PortKey17_1_2, case3PortKey17_1_3, case3PortKey17_1_4, case3PortKey17_1_5, case3PortKey17_1_6, case3PortKey17_1_7, True.intro⟩
#print axioms case3PortKeys17Part1

private theorem case3PortValue17_2_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry79.2) && (sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry80.2)) && ((sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry85.2) && (sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry91.2))) && (((sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry97.2) && (sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry86.2)) && ((sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry92.2) && (sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry98.2)))) = true := by decide +kernel

theorem case3PortValue17_2_0 : case3RowOk ((17,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry79 case3PortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_2_0_batch).1).1).1))
#print axioms case3PortValue17_2_0

theorem case3PortKey17_2_0 : decide (((17,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey17_2_0

theorem case3PortValue17_2_1 : case3RowOk ((17,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry80 case3PortBLookup80 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_2_0_batch).1).1).2))
#print axioms case3PortValue17_2_1

theorem case3PortKey17_2_1 : decide (((17,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey17_2_1

theorem case3PortValue17_2_2 : case3RowOk ((17,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry85 case3PortBLookup85 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_2_0_batch).1).2).1))
#print axioms case3PortValue17_2_2

theorem case3PortKey17_2_2 : decide (((17,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem85)
#print axioms case3PortKey17_2_2

theorem case3PortValue17_2_3 : case3RowOk ((17,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry91 case3PortBLookup91 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_2_0_batch).1).2).2))
#print axioms case3PortValue17_2_3

theorem case3PortKey17_2_3 : decide (((17,⟨1,1,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem91)
#print axioms case3PortKey17_2_3

theorem case3PortValue17_2_4 : case3RowOk ((17,⟨1,1,1,1,4,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry97 case3PortBLookup97 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_2_0_batch).2).1).1))
#print axioms case3PortValue17_2_4

theorem case3PortKey17_2_4 : decide (((17,⟨1,1,1,1,4,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem97)
#print axioms case3PortKey17_2_4

theorem case3PortValue17_2_5 : case3RowOk ((17,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry86 case3PortBLookup86 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_2_0_batch).2).1).2))
#print axioms case3PortValue17_2_5

theorem case3PortKey17_2_5 : decide (((17,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem86)
#print axioms case3PortKey17_2_5

theorem case3PortValue17_2_6 : case3RowOk ((17,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry92 case3PortBLookup92 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_2_0_batch).2).2).1))
#print axioms case3PortValue17_2_6

theorem case3PortKey17_2_6 : decide (((17,⟨1,1,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem92)
#print axioms case3PortKey17_2_6

theorem case3PortValue17_2_7 : case3RowOk ((17,⟨1,1,1,1,2,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry98 case3PortBLookup98 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_2_0_batch).2).2).2))
#print axioms case3PortValue17_2_7

theorem case3PortKey17_2_7 : decide (((17,⟨1,1,1,1,2,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem98)
#print axioms case3PortKey17_2_7

theorem case3PortValues17Part2 : case3R17Part2.all case3RowOk = true := by
  simp only [case3R17Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue17_2_0, case3PortValue17_2_1, case3PortValue17_2_2, case3PortValue17_2_3, case3PortValue17_2_4, case3PortValue17_2_5, case3PortValue17_2_6, case3PortValue17_2_7]
#print axioms case3PortValues17Part2

theorem case3PortKeys17Part2 : case3R17Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R17Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey17_2_0, case3PortKey17_2_1, case3PortKey17_2_2, case3PortKey17_2_3, case3PortKey17_2_4, case3PortKey17_2_5, case3PortKey17_2_6, case3PortKey17_2_7, True.intro⟩
#print axioms case3PortKeys17Part2

private theorem case3PortValue17_3_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry99.2) && (sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry100.2)) && ((sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry101.2) && (sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry111.2))) && (((sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry112.2) && (sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry113.2)) && ((sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry114.2) && (sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry81.2)))) = true := by decide +kernel

theorem case3PortValue17_3_0 : case3RowOk ((17,⟨1,1,1,1,0,4⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry99 case3PortBLookup99 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_3_0_batch).1).1).1))
#print axioms case3PortValue17_3_0

theorem case3PortKey17_3_0 : decide (((17,⟨1,1,1,1,0,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem99)
#print axioms case3PortKey17_3_0

theorem case3PortValue17_3_1 : case3RowOk ((17,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry100 case3PortBLookup100 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_3_0_batch).1).1).2))
#print axioms case3PortValue17_3_1

theorem case3PortKey17_3_1 : decide (((17,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem100)
#print axioms case3PortKey17_3_1

theorem case3PortValue17_3_2 : case3RowOk ((17,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry101 case3PortBLookup101 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_3_0_batch).1).2).1))
#print axioms case3PortValue17_3_2

theorem case3PortKey17_3_2 : decide (((17,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem101)
#print axioms case3PortKey17_3_2

theorem case3PortValue17_3_3 : case3RowOk ((17,⟨1,1,1,2,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry111 case3PortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_3_0_batch).1).2).2))
#print axioms case3PortValue17_3_3

theorem case3PortKey17_3_3 : decide (((17,⟨1,1,1,2,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem111)
#print axioms case3PortKey17_3_3

theorem case3PortValue17_3_4 : case3RowOk ((17,⟨1,1,1,2,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry112 case3PortBLookup112 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_3_0_batch).2).1).1))
#print axioms case3PortValue17_3_4

theorem case3PortKey17_3_4 : decide (((17,⟨1,1,1,2,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem112)
#print axioms case3PortKey17_3_4

theorem case3PortValue17_3_5 : case3RowOk ((17,⟨1,1,1,2,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry113 case3PortBLookup113 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_3_0_batch).2).1).2))
#print axioms case3PortValue17_3_5

theorem case3PortKey17_3_5 : decide (((17,⟨1,1,1,2,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem113)
#print axioms case3PortKey17_3_5

theorem case3PortValue17_3_6 : case3RowOk ((17,⟨1,1,1,2,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry114 case3PortBLookup114 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_3_0_batch).2).2).1))
#print axioms case3PortValue17_3_6

theorem case3PortKey17_3_6 : decide (((17,⟨1,1,1,2,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem114)
#print axioms case3PortKey17_3_6

theorem case3PortValue17_3_7 : case3RowOk ((17,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry81 case3PortBLookup81 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue17_3_0_batch).2).2).2))
#print axioms case3PortValue17_3_7

theorem case3PortKey17_3_7 : decide (((17,⟨1,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem81)
#print axioms case3PortKey17_3_7

theorem case3PortValues17Part3 : case3R17Part3.all case3RowOk = true := by
  simp only [case3R17Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue17_3_0, case3PortValue17_3_1, case3PortValue17_3_2, case3PortValue17_3_3, case3PortValue17_3_4, case3PortValue17_3_5, case3PortValue17_3_6, case3PortValue17_3_7]
#print axioms case3PortValues17Part3

theorem case3PortKeys17Part3 : case3R17Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R17Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey17_3_0, case3PortKey17_3_1, case3PortKey17_3_2, case3PortKey17_3_3, case3PortKey17_3_4, case3PortKey17_3_5, case3PortKey17_3_6, case3PortKey17_3_7, True.intro⟩
#print axioms case3PortKeys17Part3

private theorem case3PortValue17_4_0_batch :
    ((sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry82.2) && ((sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry87.2) && (sparseRow (case3LookupBlock case3BlockCache 17) case3BEntry88.2))) = true := by decide +kernel

theorem case3PortValue17_4_0 : case3RowOk ((17,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry82 case3PortBLookup82 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue17_4_0_batch).1))
#print axioms case3PortValue17_4_0

theorem case3PortKey17_4_0 : decide (((17,⟨1,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem82)
#print axioms case3PortKey17_4_0

theorem case3PortValue17_4_1 : case3RowOk ((17,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry87 case3PortBLookup87 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue17_4_0_batch).2).1))
#print axioms case3PortValue17_4_1

theorem case3PortKey17_4_1 : decide (((17,⟨1,1,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem87)
#print axioms case3PortKey17_4_1

theorem case3PortValue17_4_2 : case3RowOk ((17,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 17 case3BEntry88 case3PortBLookup88 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue17_4_0_batch).2).2))
#print axioms case3PortValue17_4_2

theorem case3PortKey17_4_2 : decide (((17,⟨1,1,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem88)
#print axioms case3PortKey17_4_2

theorem case3PortValues17Part4 : case3R17Part4.all case3RowOk = true := by
  simp only [case3R17Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue17_4_0, case3PortValue17_4_1, case3PortValue17_4_2]
#print axioms case3PortValues17Part4

theorem case3PortKeys17Part4 : case3R17Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R17Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey17_4_0, case3PortKey17_4_1, case3PortKey17_4_2, True.intro⟩
#print axioms case3PortKeys17Part4

theorem case3PortValues17 : case3R17.all case3RowOk = true := by
  simp only [case3R17, List.all_append, Bool.true_and, case3PortValues17Part0, case3PortValues17Part1, case3PortValues17Part2, case3PortValues17Part3, case3PortValues17Part4]
#print axioms case3PortValues17

theorem case3PortKeys17 : case3R17.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R17, List.all_append, Bool.true_and, case3PortKeys17Part0, case3PortKeys17Part1, case3PortKeys17Part2, case3PortKeys17Part3, case3PortKeys17Part4]
#print axioms case3PortKeys17

end Conjectures.Erdos.P931.FourThree
