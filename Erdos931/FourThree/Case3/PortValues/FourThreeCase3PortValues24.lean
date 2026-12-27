module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue24_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 24) case3BEntry0.2) && (sparseRow (case3LookupBlock case3BlockCache 24) case3BEntry1.2)) && ((sparseRow (case3LookupBlock case3BlockCache 24) case3BEntry2.2) && (sparseRow (case3LookupBlock case3BlockCache 24) case3BEntry3.2))) && (((sparseRow (case3LookupBlock case3BlockCache 24) case3BEntry4.2) && (sparseRow (case3LookupBlock case3BlockCache 24) case3BEntry5.2)) && ((sparseRow (case3LookupBlock case3BlockCache 24) case3BEntry6.2) && (sparseRow (case3LookupBlock case3BlockCache 24) case3BEntry11.2)))) = true := by decide +kernel

theorem case3PortValue24_0_0 : case3RowOk ((24,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 24 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue24_0_0_batch).1).1).1))
#print axioms case3PortValue24_0_0

theorem case3PortKey24_0_0 : decide (((24,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey24_0_0

theorem case3PortValue24_0_1 : case3RowOk ((24,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 24 case3BEntry1 case3PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue24_0_0_batch).1).1).2))
#print axioms case3PortValue24_0_1

theorem case3PortKey24_0_1 : decide (((24,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey24_0_1

theorem case3PortValue24_0_2 : case3RowOk ((24,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 24 case3BEntry2 case3PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue24_0_0_batch).1).2).1))
#print axioms case3PortValue24_0_2

theorem case3PortKey24_0_2 : decide (((24,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey24_0_2

theorem case3PortValue24_0_3 : case3RowOk ((24,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 24 case3BEntry3 case3PortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue24_0_0_batch).1).2).2))
#print axioms case3PortValue24_0_3

theorem case3PortKey24_0_3 : decide (((24,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey24_0_3

theorem case3PortValue24_0_4 : case3RowOk ((24,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 24 case3BEntry4 case3PortBLookup4 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue24_0_0_batch).2).1).1))
#print axioms case3PortValue24_0_4

theorem case3PortKey24_0_4 : decide (((24,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem4)
#print axioms case3PortKey24_0_4

theorem case3PortValue24_0_5 : case3RowOk ((24,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 24 case3BEntry5 case3PortBLookup5 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue24_0_0_batch).2).1).2))
#print axioms case3PortValue24_0_5

theorem case3PortKey24_0_5 : decide (((24,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem5)
#print axioms case3PortKey24_0_5

theorem case3PortValue24_0_6 : case3RowOk ((24,⟨1,0,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 24 case3BEntry6 case3PortBLookup6 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue24_0_0_batch).2).2).1))
#print axioms case3PortValue24_0_6

theorem case3PortKey24_0_6 : decide (((24,⟨1,0,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem6)
#print axioms case3PortKey24_0_6

theorem case3PortValue24_0_7 : case3RowOk ((24,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 24 case3BEntry11 case3PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue24_0_0_batch).2).2).2))
#print axioms case3PortValue24_0_7

theorem case3PortKey24_0_7 : decide (((24,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey24_0_7

theorem case3PortValues24Part0 : case3R24Part0.all case3RowOk = true := by
  simp only [case3R24Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue24_0_0, case3PortValue24_0_1, case3PortValue24_0_2, case3PortValue24_0_3, case3PortValue24_0_4, case3PortValue24_0_5, case3PortValue24_0_6, case3PortValue24_0_7]
#print axioms case3PortValues24Part0

theorem case3PortKeys24Part0 : case3R24Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R24Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey24_0_0, case3PortKey24_0_1, case3PortKey24_0_2, case3PortKey24_0_3, case3PortKey24_0_4, case3PortKey24_0_5, case3PortKey24_0_6, case3PortKey24_0_7, True.intro⟩
#print axioms case3PortKeys24Part0

private theorem case3PortValue24_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 24) case3BEntry12.2) && (sparseRow (case3LookupBlock case3BlockCache 24) case3BEntry13.2)) && ((sparseRow (case3LookupBlock case3BlockCache 24) case3BEntry14.2) && (sparseRow (case3LookupBlock case3BlockCache 24) case3BEntry15.2))) && (((sparseRow (case3LookupBlock case3BlockCache 24) case3BEntry20.2) && (sparseRow (case3LookupBlock case3BlockCache 24) case3BEntry21.2)) && ((sparseRow (case3LookupBlock case3BlockCache 24) case3BEntry22.2) && (sparseRow (case3LookupBlock case3BlockCache 24) case3BEntry27.2)))) = true := by decide +kernel

theorem case3PortValue24_1_0 : case3RowOk ((24,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 24 case3BEntry12 case3PortBLookup12 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue24_1_0_batch).1).1).1))
#print axioms case3PortValue24_1_0

theorem case3PortKey24_1_0 : decide (((24,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey24_1_0

theorem case3PortValue24_1_1 : case3RowOk ((24,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 24 case3BEntry13 case3PortBLookup13 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue24_1_0_batch).1).1).2))
#print axioms case3PortValue24_1_1

theorem case3PortKey24_1_1 : decide (((24,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem13)
#print axioms case3PortKey24_1_1

theorem case3PortValue24_1_2 : case3RowOk ((24,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 24 case3BEntry14 case3PortBLookup14 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue24_1_0_batch).1).2).1))
#print axioms case3PortValue24_1_2

theorem case3PortKey24_1_2 : decide (((24,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem14)
#print axioms case3PortKey24_1_2

theorem case3PortValue24_1_3 : case3RowOk ((24,⟨1,0,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 24 case3BEntry15 case3PortBLookup15 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue24_1_0_batch).1).2).2))
#print axioms case3PortValue24_1_3

theorem case3PortKey24_1_3 : decide (((24,⟨1,0,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem15)
#print axioms case3PortKey24_1_3

theorem case3PortValue24_1_4 : case3RowOk ((24,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 24 case3BEntry20 case3PortBLookup20 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue24_1_0_batch).2).1).1))
#print axioms case3PortValue24_1_4

theorem case3PortKey24_1_4 : decide (((24,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem20)
#print axioms case3PortKey24_1_4

theorem case3PortValue24_1_5 : case3RowOk ((24,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 24 case3BEntry21 case3PortBLookup21 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue24_1_0_batch).2).1).2))
#print axioms case3PortValue24_1_5

theorem case3PortKey24_1_5 : decide (((24,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem21)
#print axioms case3PortKey24_1_5

theorem case3PortValue24_1_6 : case3RowOk ((24,⟨1,0,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 24 case3BEntry22 case3PortBLookup22 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue24_1_0_batch).2).2).1))
#print axioms case3PortValue24_1_6

theorem case3PortKey24_1_6 : decide (((24,⟨1,0,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem22)
#print axioms case3PortKey24_1_6

theorem case3PortValue24_1_7 : case3RowOk ((24,⟨1,0,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 24 case3BEntry27 case3PortBLookup27 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue24_1_0_batch).2).2).2))
#print axioms case3PortValue24_1_7

theorem case3PortKey24_1_7 : decide (((24,⟨1,0,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem27)
#print axioms case3PortKey24_1_7

theorem case3PortValues24Part1 : case3R24Part1.all case3RowOk = true := by
  simp only [case3R24Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue24_1_0, case3PortValue24_1_1, case3PortValue24_1_2, case3PortValue24_1_3, case3PortValue24_1_4, case3PortValue24_1_5, case3PortValue24_1_6, case3PortValue24_1_7]
#print axioms case3PortValues24Part1

theorem case3PortKeys24Part1 : case3R24Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R24Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey24_1_0, case3PortKey24_1_1, case3PortKey24_1_2, case3PortKey24_1_3, case3PortKey24_1_4, case3PortKey24_1_5, case3PortKey24_1_6, case3PortKey24_1_7, True.intro⟩
#print axioms case3PortKeys24Part1

private theorem case3PortValue24_2_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 24) case3BEntry36.2) && (sparseRow (case3LookupBlock case3BlockCache 24) case3BEntry37.2)) && ((sparseRow (case3LookupBlock case3BlockCache 24) case3BEntry69.2) && (sparseRow (case3LookupBlock case3BlockCache 24) case3BEntry70.2))) = true := by decide +kernel

theorem case3PortValue24_2_0 : case3RowOk ((24,⟨1,0,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 24 case3BEntry36 case3PortBLookup36 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue24_2_0_batch).1).1))
#print axioms case3PortValue24_2_0

theorem case3PortKey24_2_0 : decide (((24,⟨1,0,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem36)
#print axioms case3PortKey24_2_0

theorem case3PortValue24_2_1 : case3RowOk ((24,⟨1,0,1,2,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 24 case3BEntry37 case3PortBLookup37 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue24_2_0_batch).1).2))
#print axioms case3PortValue24_2_1

theorem case3PortKey24_2_1 : decide (((24,⟨1,0,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem37)
#print axioms case3PortKey24_2_1

theorem case3PortValue24_2_2 : case3RowOk ((24,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 24 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue24_2_0_batch).2).1))
#print axioms case3PortValue24_2_2

theorem case3PortKey24_2_2 : decide (((24,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey24_2_2

theorem case3PortValue24_2_3 : case3RowOk ((24,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 24 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue24_2_0_batch).2).2))
#print axioms case3PortValue24_2_3

theorem case3PortKey24_2_3 : decide (((24,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey24_2_3

theorem case3PortValues24Part2 : case3R24Part2.all case3RowOk = true := by
  simp only [case3R24Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue24_2_0, case3PortValue24_2_1, case3PortValue24_2_2, case3PortValue24_2_3]
#print axioms case3PortValues24Part2

theorem case3PortKeys24Part2 : case3R24Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R24Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey24_2_0, case3PortKey24_2_1, case3PortKey24_2_2, case3PortKey24_2_3, True.intro⟩
#print axioms case3PortKeys24Part2

theorem case3PortValues24 : case3R24.all case3RowOk = true := by
  simp only [case3R24, List.all_append, Bool.true_and, case3PortValues24Part0, case3PortValues24Part1, case3PortValues24Part2]
#print axioms case3PortValues24

theorem case3PortKeys24 : case3R24.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R24, List.all_append, Bool.true_and, case3PortKeys24Part0, case3PortKeys24Part1, case3PortKeys24Part2]
#print axioms case3PortKeys24

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue25_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 25) case3BEntry0.2) && (sparseRow (case3LookupBlock case3BlockCache 25) case3BEntry1.2)) && ((sparseRow (case3LookupBlock case3BlockCache 25) case3BEntry2.2) && (sparseRow (case3LookupBlock case3BlockCache 25) case3BEntry3.2))) && (((sparseRow (case3LookupBlock case3BlockCache 25) case3BEntry4.2) && (sparseRow (case3LookupBlock case3BlockCache 25) case3BEntry11.2)) && ((sparseRow (case3LookupBlock case3BlockCache 25) case3BEntry12.2) && (sparseRow (case3LookupBlock case3BlockCache 25) case3BEntry13.2)))) = true := by decide +kernel

theorem case3PortValue25_0_0 : case3RowOk ((25,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 25 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue25_0_0_batch).1).1).1))
#print axioms case3PortValue25_0_0

theorem case3PortKey25_0_0 : decide (((25,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey25_0_0

theorem case3PortValue25_0_1 : case3RowOk ((25,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 25 case3BEntry1 case3PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue25_0_0_batch).1).1).2))
#print axioms case3PortValue25_0_1

theorem case3PortKey25_0_1 : decide (((25,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey25_0_1

theorem case3PortValue25_0_2 : case3RowOk ((25,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 25 case3BEntry2 case3PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue25_0_0_batch).1).2).1))
#print axioms case3PortValue25_0_2

theorem case3PortKey25_0_2 : decide (((25,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey25_0_2

theorem case3PortValue25_0_3 : case3RowOk ((25,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 25 case3BEntry3 case3PortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue25_0_0_batch).1).2).2))
#print axioms case3PortValue25_0_3

theorem case3PortKey25_0_3 : decide (((25,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey25_0_3

theorem case3PortValue25_0_4 : case3RowOk ((25,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 25 case3BEntry4 case3PortBLookup4 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue25_0_0_batch).2).1).1))
#print axioms case3PortValue25_0_4

theorem case3PortKey25_0_4 : decide (((25,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem4)
#print axioms case3PortKey25_0_4

theorem case3PortValue25_0_5 : case3RowOk ((25,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 25 case3BEntry11 case3PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue25_0_0_batch).2).1).2))
#print axioms case3PortValue25_0_5

theorem case3PortKey25_0_5 : decide (((25,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey25_0_5

theorem case3PortValue25_0_6 : case3RowOk ((25,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 25 case3BEntry12 case3PortBLookup12 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue25_0_0_batch).2).2).1))
#print axioms case3PortValue25_0_6

theorem case3PortKey25_0_6 : decide (((25,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey25_0_6

theorem case3PortValue25_0_7 : case3RowOk ((25,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 25 case3BEntry13 case3PortBLookup13 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue25_0_0_batch).2).2).2))
#print axioms case3PortValue25_0_7

theorem case3PortKey25_0_7 : decide (((25,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem13)
#print axioms case3PortKey25_0_7

theorem case3PortValues25Part0 : case3R25Part0.all case3RowOk = true := by
  simp only [case3R25Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue25_0_0, case3PortValue25_0_1, case3PortValue25_0_2, case3PortValue25_0_3, case3PortValue25_0_4, case3PortValue25_0_5, case3PortValue25_0_6, case3PortValue25_0_7]
#print axioms case3PortValues25Part0

theorem case3PortKeys25Part0 : case3R25Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R25Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey25_0_0, case3PortKey25_0_1, case3PortKey25_0_2, case3PortKey25_0_3, case3PortKey25_0_4, case3PortKey25_0_5, case3PortKey25_0_6, case3PortKey25_0_7, True.intro⟩
#print axioms case3PortKeys25Part0

private theorem case3PortValue25_1_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 25) case3BEntry20.2) && (sparseRow (case3LookupBlock case3BlockCache 25) case3BEntry69.2)) && ((sparseRow (case3LookupBlock case3BlockCache 25) case3BEntry70.2) && ((sparseRow (case3LookupBlock case3BlockCache 25) case3BEntry71.2) && (sparseRow (case3LookupBlock case3BlockCache 25) case3BEntry75.2)))) = true := by decide +kernel

theorem case3PortValue25_1_0 : case3RowOk ((25,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 25 case3BEntry20 case3PortBLookup20 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue25_1_0_batch).1).1))
#print axioms case3PortValue25_1_0

theorem case3PortKey25_1_0 : decide (((25,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem20)
#print axioms case3PortKey25_1_0

theorem case3PortValue25_1_1 : case3RowOk ((25,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 25 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue25_1_0_batch).1).2))
#print axioms case3PortValue25_1_1

theorem case3PortKey25_1_1 : decide (((25,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey25_1_1

theorem case3PortValue25_1_2 : case3RowOk ((25,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 25 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue25_1_0_batch).2).1))
#print axioms case3PortValue25_1_2

theorem case3PortKey25_1_2 : decide (((25,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey25_1_2

theorem case3PortValue25_1_3 : case3RowOk ((25,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 25 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue25_1_0_batch).2).2).1))
#print axioms case3PortValue25_1_3

theorem case3PortKey25_1_3 : decide (((25,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey25_1_3

theorem case3PortValue25_1_4 : case3RowOk ((25,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 25 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue25_1_0_batch).2).2).2))
#print axioms case3PortValue25_1_4

theorem case3PortKey25_1_4 : decide (((25,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey25_1_4

theorem case3PortValues25Part1 : case3R25Part1.all case3RowOk = true := by
  simp only [case3R25Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue25_1_0, case3PortValue25_1_1, case3PortValue25_1_2, case3PortValue25_1_3, case3PortValue25_1_4]
#print axioms case3PortValues25Part1

theorem case3PortKeys25Part1 : case3R25Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R25Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey25_1_0, case3PortKey25_1_1, case3PortKey25_1_2, case3PortKey25_1_3, case3PortKey25_1_4, True.intro⟩
#print axioms case3PortKeys25Part1

theorem case3PortValues25 : case3R25.all case3RowOk = true := by
  simp only [case3R25, List.all_append, Bool.true_and, case3PortValues25Part0, case3PortValues25Part1]
#print axioms case3PortValues25

theorem case3PortKeys25 : case3R25.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R25, List.all_append, Bool.true_and, case3PortKeys25Part0, case3PortKeys25Part1]
#print axioms case3PortKeys25

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue26_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 26) case3BEntry0.2) && (sparseRow (case3LookupBlock case3BlockCache 26) case3BEntry1.2)) && ((sparseRow (case3LookupBlock case3BlockCache 26) case3BEntry2.2) && (sparseRow (case3LookupBlock case3BlockCache 26) case3BEntry11.2))) && (((sparseRow (case3LookupBlock case3BlockCache 26) case3BEntry69.2) && (sparseRow (case3LookupBlock case3BlockCache 26) case3BEntry70.2)) && ((sparseRow (case3LookupBlock case3BlockCache 26) case3BEntry71.2) && (sparseRow (case3LookupBlock case3BlockCache 26) case3BEntry72.2)))) = true := by decide +kernel

theorem case3PortValue26_0_0 : case3RowOk ((26,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 26 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue26_0_0_batch).1).1).1))
#print axioms case3PortValue26_0_0

theorem case3PortKey26_0_0 : decide (((26,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey26_0_0

theorem case3PortValue26_0_1 : case3RowOk ((26,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 26 case3BEntry1 case3PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue26_0_0_batch).1).1).2))
#print axioms case3PortValue26_0_1

theorem case3PortKey26_0_1 : decide (((26,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey26_0_1

theorem case3PortValue26_0_2 : case3RowOk ((26,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 26 case3BEntry2 case3PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue26_0_0_batch).1).2).1))
#print axioms case3PortValue26_0_2

theorem case3PortKey26_0_2 : decide (((26,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey26_0_2

theorem case3PortValue26_0_3 : case3RowOk ((26,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 26 case3BEntry11 case3PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue26_0_0_batch).1).2).2))
#print axioms case3PortValue26_0_3

theorem case3PortKey26_0_3 : decide (((26,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey26_0_3

theorem case3PortValue26_0_4 : case3RowOk ((26,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 26 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue26_0_0_batch).2).1).1))
#print axioms case3PortValue26_0_4

theorem case3PortKey26_0_4 : decide (((26,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey26_0_4

theorem case3PortValue26_0_5 : case3RowOk ((26,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 26 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue26_0_0_batch).2).1).2))
#print axioms case3PortValue26_0_5

theorem case3PortKey26_0_5 : decide (((26,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey26_0_5

theorem case3PortValue26_0_6 : case3RowOk ((26,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 26 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue26_0_0_batch).2).2).1))
#print axioms case3PortValue26_0_6

theorem case3PortKey26_0_6 : decide (((26,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey26_0_6

theorem case3PortValue26_0_7 : case3RowOk ((26,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 26 case3BEntry72 case3PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue26_0_0_batch).2).2).2))
#print axioms case3PortValue26_0_7

theorem case3PortKey26_0_7 : decide (((26,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey26_0_7

theorem case3PortValues26Part0 : case3R26Part0.all case3RowOk = true := by
  simp only [case3R26Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue26_0_0, case3PortValue26_0_1, case3PortValue26_0_2, case3PortValue26_0_3, case3PortValue26_0_4, case3PortValue26_0_5, case3PortValue26_0_6, case3PortValue26_0_7]
#print axioms case3PortValues26Part0

theorem case3PortKeys26Part0 : case3R26Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R26Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey26_0_0, case3PortKey26_0_1, case3PortKey26_0_2, case3PortKey26_0_3, case3PortKey26_0_4, case3PortKey26_0_5, case3PortKey26_0_6, case3PortKey26_0_7, True.intro⟩
#print axioms case3PortKeys26Part0

private theorem case3PortValue26_1_0_batch :
    ((sparseRow (case3LookupBlock case3BlockCache 26) case3BEntry75.2) && (sparseRow (case3LookupBlock case3BlockCache 26) case3BEntry76.2)) = true := by decide +kernel

theorem case3PortValue26_1_0 : case3RowOk ((26,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 26 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue26_1_0_batch).1))
#print axioms case3PortValue26_1_0

theorem case3PortKey26_1_0 : decide (((26,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey26_1_0

theorem case3PortValue26_1_1 : case3RowOk ((26,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 26 case3BEntry76 case3PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue26_1_0_batch).2))
#print axioms case3PortValue26_1_1

theorem case3PortKey26_1_1 : decide (((26,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey26_1_1

theorem case3PortValues26Part1 : case3R26Part1.all case3RowOk = true := by
  simp only [case3R26Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue26_1_0, case3PortValue26_1_1]
#print axioms case3PortValues26Part1

theorem case3PortKeys26Part1 : case3R26Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R26Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey26_1_0, case3PortKey26_1_1, True.intro⟩
#print axioms case3PortKeys26Part1

theorem case3PortValues26 : case3R26.all case3RowOk = true := by
  simp only [case3R26, List.all_append, Bool.true_and, case3PortValues26Part0, case3PortValues26Part1]
#print axioms case3PortValues26

theorem case3PortKeys26 : case3R26.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R26, List.all_append, Bool.true_and, case3PortKeys26Part0, case3PortKeys26Part1]
#print axioms case3PortKeys26

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue27_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 27) case3BEntry0.2) && (sparseRow (case3LookupBlock case3BlockCache 27) case3BEntry69.2)) && ((sparseRow (case3LookupBlock case3BlockCache 27) case3BEntry70.2) && (sparseRow (case3LookupBlock case3BlockCache 27) case3BEntry71.2))) && (((sparseRow (case3LookupBlock case3BlockCache 27) case3BEntry72.2) && (sparseRow (case3LookupBlock case3BlockCache 27) case3BEntry73.2)) && ((sparseRow (case3LookupBlock case3BlockCache 27) case3BEntry75.2) && (sparseRow (case3LookupBlock case3BlockCache 27) case3BEntry76.2)))) = true := by decide +kernel

theorem case3PortValue27_0_0 : case3RowOk ((27,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 27 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue27_0_0_batch).1).1).1))
#print axioms case3PortValue27_0_0

theorem case3PortKey27_0_0 : decide (((27,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey27_0_0

theorem case3PortValue27_0_1 : case3RowOk ((27,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 27 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue27_0_0_batch).1).1).2))
#print axioms case3PortValue27_0_1

theorem case3PortKey27_0_1 : decide (((27,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey27_0_1

theorem case3PortValue27_0_2 : case3RowOk ((27,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 27 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue27_0_0_batch).1).2).1))
#print axioms case3PortValue27_0_2

theorem case3PortKey27_0_2 : decide (((27,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey27_0_2

theorem case3PortValue27_0_3 : case3RowOk ((27,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 27 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue27_0_0_batch).1).2).2))
#print axioms case3PortValue27_0_3

theorem case3PortKey27_0_3 : decide (((27,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey27_0_3

theorem case3PortValue27_0_4 : case3RowOk ((27,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 27 case3BEntry72 case3PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue27_0_0_batch).2).1).1))
#print axioms case3PortValue27_0_4

theorem case3PortKey27_0_4 : decide (((27,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey27_0_4

theorem case3PortValue27_0_5 : case3RowOk ((27,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 27 case3BEntry73 case3PortBLookup73 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue27_0_0_batch).2).1).2))
#print axioms case3PortValue27_0_5

theorem case3PortKey27_0_5 : decide (((27,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey27_0_5

theorem case3PortValue27_0_6 : case3RowOk ((27,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 27 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue27_0_0_batch).2).2).1))
#print axioms case3PortValue27_0_6

theorem case3PortKey27_0_6 : decide (((27,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey27_0_6

theorem case3PortValue27_0_7 : case3RowOk ((27,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 27 case3BEntry76 case3PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue27_0_0_batch).2).2).2))
#print axioms case3PortValue27_0_7

theorem case3PortKey27_0_7 : decide (((27,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey27_0_7

theorem case3PortValues27Part0 : case3R27Part0.all case3RowOk = true := by
  simp only [case3R27Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue27_0_0, case3PortValue27_0_1, case3PortValue27_0_2, case3PortValue27_0_3, case3PortValue27_0_4, case3PortValue27_0_5, case3PortValue27_0_6, case3PortValue27_0_7]
#print axioms case3PortValues27Part0

theorem case3PortKeys27Part0 : case3R27Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R27Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey27_0_0, case3PortKey27_0_1, case3PortKey27_0_2, case3PortKey27_0_3, case3PortKey27_0_4, case3PortKey27_0_5, case3PortKey27_0_6, case3PortKey27_0_7, True.intro⟩
#print axioms case3PortKeys27Part0

private theorem case3PortValue27_1_0_batch :
    ((sparseRow (case3LookupBlock case3BlockCache 27) case3BEntry77.2) && (sparseRow (case3LookupBlock case3BlockCache 27) case3BEntry79.2)) = true := by decide +kernel

theorem case3PortValue27_1_0 : case3RowOk ((27,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 27 case3BEntry77 case3PortBLookup77 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue27_1_0_batch).1))
#print axioms case3PortValue27_1_0

theorem case3PortKey27_1_0 : decide (((27,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey27_1_0

theorem case3PortValue27_1_1 : case3RowOk ((27,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 27 case3BEntry79 case3PortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue27_1_0_batch).2))
#print axioms case3PortValue27_1_1

theorem case3PortKey27_1_1 : decide (((27,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey27_1_1

theorem case3PortValues27Part1 : case3R27Part1.all case3RowOk = true := by
  simp only [case3R27Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue27_1_0, case3PortValue27_1_1]
#print axioms case3PortValues27Part1

theorem case3PortKeys27Part1 : case3R27Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R27Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey27_1_0, case3PortKey27_1_1, True.intro⟩
#print axioms case3PortKeys27Part1

theorem case3PortValues27 : case3R27.all case3RowOk = true := by
  simp only [case3R27, List.all_append, Bool.true_and, case3PortValues27Part0, case3PortValues27Part1]
#print axioms case3PortValues27

theorem case3PortKeys27 : case3R27.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R27, List.all_append, Bool.true_and, case3PortKeys27Part0, case3PortKeys27Part1]
#print axioms case3PortKeys27

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue28_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 28) case3BEntry69.2) && (sparseRow (case3LookupBlock case3BlockCache 28) case3BEntry70.2)) && ((sparseRow (case3LookupBlock case3BlockCache 28) case3BEntry71.2) && (sparseRow (case3LookupBlock case3BlockCache 28) case3BEntry72.2))) && (((sparseRow (case3LookupBlock case3BlockCache 28) case3BEntry73.2) && (sparseRow (case3LookupBlock case3BlockCache 28) case3BEntry74.2)) && ((sparseRow (case3LookupBlock case3BlockCache 28) case3BEntry75.2) && (sparseRow (case3LookupBlock case3BlockCache 28) case3BEntry76.2)))) = true := by decide +kernel

theorem case3PortValue28_0_0 : case3RowOk ((28,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 28 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue28_0_0_batch).1).1).1))
#print axioms case3PortValue28_0_0

theorem case3PortKey28_0_0 : decide (((28,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey28_0_0

theorem case3PortValue28_0_1 : case3RowOk ((28,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 28 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue28_0_0_batch).1).1).2))
#print axioms case3PortValue28_0_1

theorem case3PortKey28_0_1 : decide (((28,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey28_0_1

theorem case3PortValue28_0_2 : case3RowOk ((28,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 28 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue28_0_0_batch).1).2).1))
#print axioms case3PortValue28_0_2

theorem case3PortKey28_0_2 : decide (((28,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey28_0_2

theorem case3PortValue28_0_3 : case3RowOk ((28,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 28 case3BEntry72 case3PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue28_0_0_batch).1).2).2))
#print axioms case3PortValue28_0_3

theorem case3PortKey28_0_3 : decide (((28,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey28_0_3

theorem case3PortValue28_0_4 : case3RowOk ((28,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 28 case3BEntry73 case3PortBLookup73 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue28_0_0_batch).2).1).1))
#print axioms case3PortValue28_0_4

theorem case3PortKey28_0_4 : decide (((28,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey28_0_4

theorem case3PortValue28_0_5 : case3RowOk ((28,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 28 case3BEntry74 case3PortBLookup74 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue28_0_0_batch).2).1).2))
#print axioms case3PortValue28_0_5

theorem case3PortKey28_0_5 : decide (((28,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey28_0_5

theorem case3PortValue28_0_6 : case3RowOk ((28,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 28 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue28_0_0_batch).2).2).1))
#print axioms case3PortValue28_0_6

theorem case3PortKey28_0_6 : decide (((28,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey28_0_6

theorem case3PortValue28_0_7 : case3RowOk ((28,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 28 case3BEntry76 case3PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue28_0_0_batch).2).2).2))
#print axioms case3PortValue28_0_7

theorem case3PortKey28_0_7 : decide (((28,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey28_0_7

theorem case3PortValues28Part0 : case3R28Part0.all case3RowOk = true := by
  simp only [case3R28Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue28_0_0, case3PortValue28_0_1, case3PortValue28_0_2, case3PortValue28_0_3, case3PortValue28_0_4, case3PortValue28_0_5, case3PortValue28_0_6, case3PortValue28_0_7]
#print axioms case3PortValues28Part0

theorem case3PortKeys28Part0 : case3R28Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R28Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey28_0_0, case3PortKey28_0_1, case3PortKey28_0_2, case3PortKey28_0_3, case3PortKey28_0_4, case3PortKey28_0_5, case3PortKey28_0_6, case3PortKey28_0_7, True.intro⟩
#print axioms case3PortKeys28Part0

private theorem case3PortValue28_1_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 28) case3BEntry77.2) && (sparseRow (case3LookupBlock case3BlockCache 28) case3BEntry78.2)) && ((sparseRow (case3LookupBlock case3BlockCache 28) case3BEntry79.2) && (sparseRow (case3LookupBlock case3BlockCache 28) case3BEntry80.2))) = true := by decide +kernel

theorem case3PortValue28_1_0 : case3RowOk ((28,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 28 case3BEntry77 case3PortBLookup77 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue28_1_0_batch).1).1))
#print axioms case3PortValue28_1_0

theorem case3PortKey28_1_0 : decide (((28,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey28_1_0

theorem case3PortValue28_1_1 : case3RowOk ((28,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 28 case3BEntry78 case3PortBLookup78 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue28_1_0_batch).1).2))
#print axioms case3PortValue28_1_1

theorem case3PortKey28_1_1 : decide (((28,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey28_1_1

theorem case3PortValue28_1_2 : case3RowOk ((28,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 28 case3BEntry79 case3PortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue28_1_0_batch).2).1))
#print axioms case3PortValue28_1_2

theorem case3PortKey28_1_2 : decide (((28,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey28_1_2

theorem case3PortValue28_1_3 : case3RowOk ((28,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 28 case3BEntry80 case3PortBLookup80 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue28_1_0_batch).2).2))
#print axioms case3PortValue28_1_3

theorem case3PortKey28_1_3 : decide (((28,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey28_1_3

theorem case3PortValues28Part1 : case3R28Part1.all case3RowOk = true := by
  simp only [case3R28Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue28_1_0, case3PortValue28_1_1, case3PortValue28_1_2, case3PortValue28_1_3]
#print axioms case3PortValues28Part1

theorem case3PortKeys28Part1 : case3R28Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R28Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey28_1_0, case3PortKey28_1_1, case3PortKey28_1_2, case3PortKey28_1_3, True.intro⟩
#print axioms case3PortKeys28Part1

theorem case3PortValues28 : case3R28.all case3RowOk = true := by
  simp only [case3R28, List.all_append, Bool.true_and, case3PortValues28Part0, case3PortValues28Part1]
#print axioms case3PortValues28

theorem case3PortKeys28 : case3R28.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R28, List.all_append, Bool.true_and, case3PortKeys28Part0, case3PortKeys28Part1]
#print axioms case3PortKeys28

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue29_0_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 29) case3BEntry69.2) && (sparseRow (case3LookupBlock case3BlockCache 29) case3BEntry70.2)) && ((sparseRow (case3LookupBlock case3BlockCache 29) case3BEntry71.2) && (sparseRow (case3LookupBlock case3BlockCache 29) case3BEntry72.2))) && (((sparseRow (case3LookupBlock case3BlockCache 29) case3BEntry73.2) && (sparseRow (case3LookupBlock case3BlockCache 29) case3BEntry74.2)) && ((sparseRow (case3LookupBlock case3BlockCache 29) case3BEntry83.2) && (sparseRow (case3LookupBlock case3BlockCache 29) case3BEntry75.2)))) = true := by decide +kernel

theorem case3PortValue29_0_0 : case3RowOk ((29,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 29 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue29_0_0_batch).1).1).1))
#print axioms case3PortValue29_0_0

theorem case3PortKey29_0_0 : decide (((29,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey29_0_0

theorem case3PortValue29_0_1 : case3RowOk ((29,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 29 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue29_0_0_batch).1).1).2))
#print axioms case3PortValue29_0_1

theorem case3PortKey29_0_1 : decide (((29,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey29_0_1

theorem case3PortValue29_0_2 : case3RowOk ((29,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 29 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue29_0_0_batch).1).2).1))
#print axioms case3PortValue29_0_2

theorem case3PortKey29_0_2 : decide (((29,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey29_0_2

theorem case3PortValue29_0_3 : case3RowOk ((29,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 29 case3BEntry72 case3PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue29_0_0_batch).1).2).2))
#print axioms case3PortValue29_0_3

theorem case3PortKey29_0_3 : decide (((29,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey29_0_3

theorem case3PortValue29_0_4 : case3RowOk ((29,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 29 case3BEntry73 case3PortBLookup73 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue29_0_0_batch).2).1).1))
#print axioms case3PortValue29_0_4

theorem case3PortKey29_0_4 : decide (((29,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey29_0_4

theorem case3PortValue29_0_5 : case3RowOk ((29,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 29 case3BEntry74 case3PortBLookup74 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue29_0_0_batch).2).1).2))
#print axioms case3PortValue29_0_5

theorem case3PortKey29_0_5 : decide (((29,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey29_0_5

theorem case3PortValue29_0_6 : case3RowOk ((29,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 29 case3BEntry83 case3PortBLookup83 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue29_0_0_batch).2).2).1))
#print axioms case3PortValue29_0_6

theorem case3PortKey29_0_6 : decide (((29,⟨1,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem83)
#print axioms case3PortKey29_0_6

theorem case3PortValue29_0_7 : case3RowOk ((29,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 29 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue29_0_0_batch).2).2).2))
#print axioms case3PortValue29_0_7

theorem case3PortKey29_0_7 : decide (((29,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey29_0_7

theorem case3PortValues29Part0 : case3R29Part0.all case3RowOk = true := by
  simp only [case3R29Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue29_0_0, case3PortValue29_0_1, case3PortValue29_0_2, case3PortValue29_0_3, case3PortValue29_0_4, case3PortValue29_0_5, case3PortValue29_0_6, case3PortValue29_0_7]
#print axioms case3PortValues29Part0

theorem case3PortKeys29Part0 : case3R29Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R29Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey29_0_0, case3PortKey29_0_1, case3PortKey29_0_2, case3PortKey29_0_3, case3PortKey29_0_4, case3PortKey29_0_5, case3PortKey29_0_6, case3PortKey29_0_7, True.intro⟩
#print axioms case3PortKeys29Part0

private theorem case3PortValue29_1_0_batch :
    ((((sparseRow (case3LookupBlock case3BlockCache 29) case3BEntry76.2) && (sparseRow (case3LookupBlock case3BlockCache 29) case3BEntry77.2)) && ((sparseRow (case3LookupBlock case3BlockCache 29) case3BEntry78.2) && (sparseRow (case3LookupBlock case3BlockCache 29) case3BEntry84.2))) && (((sparseRow (case3LookupBlock case3BlockCache 29) case3BEntry79.2) && (sparseRow (case3LookupBlock case3BlockCache 29) case3BEntry80.2)) && ((sparseRow (case3LookupBlock case3BlockCache 29) case3BEntry85.2) && (sparseRow (case3LookupBlock case3BlockCache 29) case3BEntry86.2)))) = true := by decide +kernel

theorem case3PortValue29_1_0 : case3RowOk ((29,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 29 case3BEntry76 case3PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue29_1_0_batch).1).1).1))
#print axioms case3PortValue29_1_0

theorem case3PortKey29_1_0 : decide (((29,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey29_1_0

theorem case3PortValue29_1_1 : case3RowOk ((29,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 29 case3BEntry77 case3PortBLookup77 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue29_1_0_batch).1).1).2))
#print axioms case3PortValue29_1_1

theorem case3PortKey29_1_1 : decide (((29,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey29_1_1

theorem case3PortValue29_1_2 : case3RowOk ((29,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 29 case3BEntry78 case3PortBLookup78 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue29_1_0_batch).1).2).1))
#print axioms case3PortValue29_1_2

theorem case3PortKey29_1_2 : decide (((29,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey29_1_2

theorem case3PortValue29_1_3 : case3RowOk ((29,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 29 case3BEntry84 case3PortBLookup84 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue29_1_0_batch).1).2).2))
#print axioms case3PortValue29_1_3

theorem case3PortKey29_1_3 : decide (((29,⟨1,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem84)
#print axioms case3PortKey29_1_3

theorem case3PortValue29_1_4 : case3RowOk ((29,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 29 case3BEntry79 case3PortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue29_1_0_batch).2).1).1))
#print axioms case3PortValue29_1_4

theorem case3PortKey29_1_4 : decide (((29,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey29_1_4

theorem case3PortValue29_1_5 : case3RowOk ((29,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 29 case3BEntry80 case3PortBLookup80 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue29_1_0_batch).2).1).2))
#print axioms case3PortValue29_1_5

theorem case3PortKey29_1_5 : decide (((29,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey29_1_5

theorem case3PortValue29_1_6 : case3RowOk ((29,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 29 case3BEntry85 case3PortBLookup85 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue29_1_0_batch).2).2).1))
#print axioms case3PortValue29_1_6

theorem case3PortKey29_1_6 : decide (((29,⟨1,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem85)
#print axioms case3PortKey29_1_6

theorem case3PortValue29_1_7 : case3RowOk ((29,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 29 case3BEntry86 case3PortBLookup86 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue29_1_0_batch).2).2).2))
#print axioms case3PortValue29_1_7

theorem case3PortKey29_1_7 : decide (((29,⟨1,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem86)
#print axioms case3PortKey29_1_7

theorem case3PortValues29Part1 : case3R29Part1.all case3RowOk = true := by
  simp only [case3R29Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue29_1_0, case3PortValue29_1_1, case3PortValue29_1_2, case3PortValue29_1_3, case3PortValue29_1_4, case3PortValue29_1_5, case3PortValue29_1_6, case3PortValue29_1_7]
#print axioms case3PortValues29Part1

theorem case3PortKeys29Part1 : case3R29Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R29Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey29_1_0, case3PortKey29_1_1, case3PortKey29_1_2, case3PortKey29_1_3, case3PortKey29_1_4, case3PortKey29_1_5, case3PortKey29_1_6, case3PortKey29_1_7, True.intro⟩
#print axioms case3PortKeys29Part1

private theorem case3PortValue29_2_0_batch :
    ((sparseRow (case3LookupBlock case3BlockCache 29) case3BEntry100.2) && (sparseRow (case3LookupBlock case3BlockCache 29) case3BEntry101.2)) = true := by decide +kernel

theorem case3PortValue29_2_0 : case3RowOk ((29,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 29 case3BEntry100 case3PortBLookup100 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue29_2_0_batch).1))
#print axioms case3PortValue29_2_0

theorem case3PortKey29_2_0 : decide (((29,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem100)
#print axioms case3PortKey29_2_0

theorem case3PortValue29_2_1 : case3RowOk ((29,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 29 case3BEntry101 case3PortBLookup101 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue29_2_0_batch).2))
#print axioms case3PortValue29_2_1

theorem case3PortKey29_2_1 : decide (((29,⟨1,1,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem101)
#print axioms case3PortKey29_2_1

theorem case3PortValues29Part2 : case3R29Part2.all case3RowOk = true := by
  simp only [case3R29Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue29_2_0, case3PortValue29_2_1]
#print axioms case3PortValues29Part2

theorem case3PortKeys29Part2 : case3R29Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R29Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey29_2_0, case3PortKey29_2_1, True.intro⟩
#print axioms case3PortKeys29Part2

theorem case3PortValues29 : case3R29.all case3RowOk = true := by
  simp only [case3R29, List.all_append, Bool.true_and, case3PortValues29Part0, case3PortValues29Part1, case3PortValues29Part2]
#print axioms case3PortValues29

theorem case3PortKeys29 : case3R29.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R29, List.all_append, Bool.true_and, case3PortKeys29Part0, case3PortKeys29Part1, case3PortKeys29Part2]
#print axioms case3PortKeys29

end Conjectures.Erdos.P931.FourThree
