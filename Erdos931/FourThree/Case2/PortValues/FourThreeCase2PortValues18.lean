module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue18_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 18) case2BEntry51.2) && (sparseRow (case2LookupBlock case2BlockCache 18) case2BEntry52.2)) && ((sparseRow (case2LookupBlock case2BlockCache 18) case2BEntry53.2) && (sparseRow (case2LookupBlock case2BlockCache 18) case2BEntry55.2))) && (((sparseRow (case2LookupBlock case2BlockCache 18) case2BEntry58.2) && (sparseRow (case2LookupBlock case2BlockCache 18) case2BEntry54.2)) && ((sparseRow (case2LookupBlock case2BlockCache 18) case2BEntry56.2) && (sparseRow (case2LookupBlock case2BlockCache 18) case2BEntry59.2)))) = true := by decide +kernel

theorem case2PortValue18_0_0 : case2RowOk ((18,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 18 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue18_0_0_batch).1).1).1))
#print axioms case2PortValue18_0_0

theorem case2PortKey18_0_0 : decide (((18,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey18_0_0

theorem case2PortValue18_0_1 : case2RowOk ((18,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 18 case2BEntry52 case2PortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue18_0_0_batch).1).1).2))
#print axioms case2PortValue18_0_1

theorem case2PortKey18_0_1 : decide (((18,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey18_0_1

theorem case2PortValue18_0_2 : case2RowOk ((18,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 18 case2BEntry53 case2PortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue18_0_0_batch).1).2).1))
#print axioms case2PortValue18_0_2

theorem case2PortKey18_0_2 : decide (((18,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey18_0_2

theorem case2PortValue18_0_3 : case2RowOk ((18,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 18 case2BEntry55 case2PortBLookup55 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue18_0_0_batch).1).2).2))
#print axioms case2PortValue18_0_3

theorem case2PortKey18_0_3 : decide (((18,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem55)
#print axioms case2PortKey18_0_3

theorem case2PortValue18_0_4 : case2RowOk ((18,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 18 case2BEntry58 case2PortBLookup58 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue18_0_0_batch).2).1).1))
#print axioms case2PortValue18_0_4

theorem case2PortKey18_0_4 : decide (((18,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem58)
#print axioms case2PortKey18_0_4

theorem case2PortValue18_0_5 : case2RowOk ((18,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 18 case2BEntry54 case2PortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue18_0_0_batch).2).1).2))
#print axioms case2PortValue18_0_5

theorem case2PortKey18_0_5 : decide (((18,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey18_0_5

theorem case2PortValue18_0_6 : case2RowOk ((18,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 18 case2BEntry56 case2PortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue18_0_0_batch).2).2).1))
#print axioms case2PortValue18_0_6

theorem case2PortKey18_0_6 : decide (((18,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem56)
#print axioms case2PortKey18_0_6

theorem case2PortValue18_0_7 : case2RowOk ((18,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 18 case2BEntry59 case2PortBLookup59 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue18_0_0_batch).2).2).2))
#print axioms case2PortValue18_0_7

theorem case2PortKey18_0_7 : decide (((18,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem59)
#print axioms case2PortKey18_0_7

theorem case2PortValues18Part0 : case2R18Part0.all case2RowOk = true := by
  simp only [case2R18Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue18_0_0, case2PortValue18_0_1, case2PortValue18_0_2, case2PortValue18_0_3, case2PortValue18_0_4, case2PortValue18_0_5, case2PortValue18_0_6, case2PortValue18_0_7]
#print axioms case2PortValues18Part0

theorem case2PortKeys18Part0 : case2R18Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R18Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey18_0_0, case2PortKey18_0_1, case2PortKey18_0_2, case2PortKey18_0_3, case2PortKey18_0_4, case2PortKey18_0_5, case2PortKey18_0_6, case2PortKey18_0_7, True.intro⟩
#print axioms case2PortKeys18Part0

private theorem case2PortValue18_1_0_batch :
    (sparseRow (case2LookupBlock case2BlockCache 18) case2BEntry60.2) = true := by decide +kernel

theorem case2PortValue18_1_0 : case2RowOk ((18,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 18 case2BEntry60 case2PortBLookup60 (decide_eq_true (sparseRow_zero case2PortValue18_1_0_batch))
#print axioms case2PortValue18_1_0

theorem case2PortKey18_1_0 : decide (((18,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem60)
#print axioms case2PortKey18_1_0

theorem case2PortValues18Part1 : case2R18Part1.all case2RowOk = true := by
  simp only [case2R18Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue18_1_0]
#print axioms case2PortValues18Part1

theorem case2PortKeys18Part1 : case2R18Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R18Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey18_1_0, True.intro⟩
#print axioms case2PortKeys18Part1

theorem case2PortValues18 : case2R18.all case2RowOk = true := by
  simp only [case2R18, List.all_append, Bool.true_and, case2PortValues18Part0, case2PortValues18Part1]
#print axioms case2PortValues18

theorem case2PortKeys18 : case2R18.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R18, List.all_append, Bool.true_and, case2PortKeys18Part0, case2PortKeys18Part1]
#print axioms case2PortKeys18

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue19_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 19) case2BEntry51.2) && (sparseRow (case2LookupBlock case2BlockCache 19) case2BEntry52.2)) && ((sparseRow (case2LookupBlock case2BlockCache 19) case2BEntry53.2) && (sparseRow (case2LookupBlock case2BlockCache 19) case2BEntry55.2))) && (((sparseRow (case2LookupBlock case2BlockCache 19) case2BEntry58.2) && (sparseRow (case2LookupBlock case2BlockCache 19) case2BEntry62.2)) && ((sparseRow (case2LookupBlock case2BlockCache 19) case2BEntry54.2) && (sparseRow (case2LookupBlock case2BlockCache 19) case2BEntry56.2)))) = true := by decide +kernel

theorem case2PortValue19_0_0 : case2RowOk ((19,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 19 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue19_0_0_batch).1).1).1))
#print axioms case2PortValue19_0_0

theorem case2PortKey19_0_0 : decide (((19,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey19_0_0

theorem case2PortValue19_0_1 : case2RowOk ((19,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 19 case2BEntry52 case2PortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue19_0_0_batch).1).1).2))
#print axioms case2PortValue19_0_1

theorem case2PortKey19_0_1 : decide (((19,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey19_0_1

theorem case2PortValue19_0_2 : case2RowOk ((19,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 19 case2BEntry53 case2PortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue19_0_0_batch).1).2).1))
#print axioms case2PortValue19_0_2

theorem case2PortKey19_0_2 : decide (((19,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey19_0_2

theorem case2PortValue19_0_3 : case2RowOk ((19,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 19 case2BEntry55 case2PortBLookup55 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue19_0_0_batch).1).2).2))
#print axioms case2PortValue19_0_3

theorem case2PortKey19_0_3 : decide (((19,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem55)
#print axioms case2PortKey19_0_3

theorem case2PortValue19_0_4 : case2RowOk ((19,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 19 case2BEntry58 case2PortBLookup58 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue19_0_0_batch).2).1).1))
#print axioms case2PortValue19_0_4

theorem case2PortKey19_0_4 : decide (((19,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem58)
#print axioms case2PortKey19_0_4

theorem case2PortValue19_0_5 : case2RowOk ((19,⟨1,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 19 case2BEntry62 case2PortBLookup62 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue19_0_0_batch).2).1).2))
#print axioms case2PortValue19_0_5

theorem case2PortKey19_0_5 : decide (((19,⟨1,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem62)
#print axioms case2PortKey19_0_5

theorem case2PortValue19_0_6 : case2RowOk ((19,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 19 case2BEntry54 case2PortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue19_0_0_batch).2).2).1))
#print axioms case2PortValue19_0_6

theorem case2PortKey19_0_6 : decide (((19,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey19_0_6

theorem case2PortValue19_0_7 : case2RowOk ((19,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 19 case2BEntry56 case2PortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue19_0_0_batch).2).2).2))
#print axioms case2PortValue19_0_7

theorem case2PortKey19_0_7 : decide (((19,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem56)
#print axioms case2PortKey19_0_7

theorem case2PortValues19Part0 : case2R19Part0.all case2RowOk = true := by
  simp only [case2R19Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue19_0_0, case2PortValue19_0_1, case2PortValue19_0_2, case2PortValue19_0_3, case2PortValue19_0_4, case2PortValue19_0_5, case2PortValue19_0_6, case2PortValue19_0_7]
#print axioms case2PortValues19Part0

theorem case2PortKeys19Part0 : case2R19Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R19Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey19_0_0, case2PortKey19_0_1, case2PortKey19_0_2, case2PortKey19_0_3, case2PortKey19_0_4, case2PortKey19_0_5, case2PortKey19_0_6, case2PortKey19_0_7, True.intro⟩
#print axioms case2PortKeys19Part0

private theorem case2PortValue19_1_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 19) case2BEntry59.2) && ((sparseRow (case2LookupBlock case2BlockCache 19) case2BEntry63.2) && (sparseRow (case2LookupBlock case2BlockCache 19) case2BEntry60.2))) && ((sparseRow (case2LookupBlock case2BlockCache 19) case2BEntry64.2) && ((sparseRow (case2LookupBlock case2BlockCache 19) case2BEntry71.2) && (sparseRow (case2LookupBlock case2BlockCache 19) case2BEntry57.2)))) = true := by decide +kernel

theorem case2PortValue19_1_0 : case2RowOk ((19,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 19 case2BEntry59 case2PortBLookup59 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue19_1_0_batch).1).1))
#print axioms case2PortValue19_1_0

theorem case2PortKey19_1_0 : decide (((19,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem59)
#print axioms case2PortKey19_1_0

theorem case2PortValue19_1_1 : case2RowOk ((19,⟨1,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 19 case2BEntry63 case2PortBLookup63 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue19_1_0_batch).1).2).1))
#print axioms case2PortValue19_1_1

theorem case2PortKey19_1_1 : decide (((19,⟨1,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem63)
#print axioms case2PortKey19_1_1

theorem case2PortValue19_1_2 : case2RowOk ((19,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 19 case2BEntry60 case2PortBLookup60 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue19_1_0_batch).1).2).2))
#print axioms case2PortValue19_1_2

theorem case2PortKey19_1_2 : decide (((19,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem60)
#print axioms case2PortKey19_1_2

theorem case2PortValue19_1_3 : case2RowOk ((19,⟨1,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 19 case2BEntry64 case2PortBLookup64 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue19_1_0_batch).2).1))
#print axioms case2PortValue19_1_3

theorem case2PortKey19_1_3 : decide (((19,⟨1,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem64)
#print axioms case2PortKey19_1_3

theorem case2PortValue19_1_4 : case2RowOk ((19,⟨1,1,1,2,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 19 case2BEntry71 case2PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue19_1_0_batch).2).2).1))
#print axioms case2PortValue19_1_4

theorem case2PortKey19_1_4 : decide (((19,⟨1,1,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem71)
#print axioms case2PortKey19_1_4

theorem case2PortValue19_1_5 : case2RowOk ((19,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 19 case2BEntry57 case2PortBLookup57 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue19_1_0_batch).2).2).2))
#print axioms case2PortValue19_1_5

theorem case2PortKey19_1_5 : decide (((19,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem57)
#print axioms case2PortKey19_1_5

theorem case2PortValues19Part1 : case2R19Part1.all case2RowOk = true := by
  simp only [case2R19Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue19_1_0, case2PortValue19_1_1, case2PortValue19_1_2, case2PortValue19_1_3, case2PortValue19_1_4, case2PortValue19_1_5]
#print axioms case2PortValues19Part1

theorem case2PortKeys19Part1 : case2R19Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R19Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey19_1_0, case2PortKey19_1_1, case2PortKey19_1_2, case2PortKey19_1_3, case2PortKey19_1_4, case2PortKey19_1_5, True.intro⟩
#print axioms case2PortKeys19Part1

theorem case2PortValues19 : case2R19.all case2RowOk = true := by
  simp only [case2R19, List.all_append, Bool.true_and, case2PortValues19Part0, case2PortValues19Part1]
#print axioms case2PortValues19

theorem case2PortKeys19 : case2R19.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R19, List.all_append, Bool.true_and, case2PortKeys19Part0, case2PortKeys19Part1]
#print axioms case2PortKeys19

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue20_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 20) case2BEntry51.2) && (sparseRow (case2LookupBlock case2BlockCache 20) case2BEntry52.2)) && ((sparseRow (case2LookupBlock case2BlockCache 20) case2BEntry53.2) && (sparseRow (case2LookupBlock case2BlockCache 20) case2BEntry55.2))) && (((sparseRow (case2LookupBlock case2BlockCache 20) case2BEntry58.2) && (sparseRow (case2LookupBlock case2BlockCache 20) case2BEntry62.2)) && ((sparseRow (case2LookupBlock case2BlockCache 20) case2BEntry67.2) && (sparseRow (case2LookupBlock case2BlockCache 20) case2BEntry54.2)))) = true := by decide +kernel

theorem case2PortValue20_0_0 : case2RowOk ((20,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 20 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue20_0_0_batch).1).1).1))
#print axioms case2PortValue20_0_0

theorem case2PortKey20_0_0 : decide (((20,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey20_0_0

theorem case2PortValue20_0_1 : case2RowOk ((20,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 20 case2BEntry52 case2PortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue20_0_0_batch).1).1).2))
#print axioms case2PortValue20_0_1

theorem case2PortKey20_0_1 : decide (((20,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey20_0_1

theorem case2PortValue20_0_2 : case2RowOk ((20,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 20 case2BEntry53 case2PortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue20_0_0_batch).1).2).1))
#print axioms case2PortValue20_0_2

theorem case2PortKey20_0_2 : decide (((20,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey20_0_2

theorem case2PortValue20_0_3 : case2RowOk ((20,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 20 case2BEntry55 case2PortBLookup55 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue20_0_0_batch).1).2).2))
#print axioms case2PortValue20_0_3

theorem case2PortKey20_0_3 : decide (((20,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem55)
#print axioms case2PortKey20_0_3

theorem case2PortValue20_0_4 : case2RowOk ((20,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 20 case2BEntry58 case2PortBLookup58 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue20_0_0_batch).2).1).1))
#print axioms case2PortValue20_0_4

theorem case2PortKey20_0_4 : decide (((20,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem58)
#print axioms case2PortKey20_0_4

theorem case2PortValue20_0_5 : case2RowOk ((20,⟨1,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 20 case2BEntry62 case2PortBLookup62 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue20_0_0_batch).2).1).2))
#print axioms case2PortValue20_0_5

theorem case2PortKey20_0_5 : decide (((20,⟨1,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem62)
#print axioms case2PortKey20_0_5

theorem case2PortValue20_0_6 : case2RowOk ((20,⟨1,1,1,1,6,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 20 case2BEntry67 case2PortBLookup67 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue20_0_0_batch).2).2).1))
#print axioms case2PortValue20_0_6

theorem case2PortKey20_0_6 : decide (((20,⟨1,1,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem67)
#print axioms case2PortKey20_0_6

theorem case2PortValue20_0_7 : case2RowOk ((20,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 20 case2BEntry54 case2PortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue20_0_0_batch).2).2).2))
#print axioms case2PortValue20_0_7

theorem case2PortKey20_0_7 : decide (((20,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey20_0_7

theorem case2PortValues20Part0 : case2R20Part0.all case2RowOk = true := by
  simp only [case2R20Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue20_0_0, case2PortValue20_0_1, case2PortValue20_0_2, case2PortValue20_0_3, case2PortValue20_0_4, case2PortValue20_0_5, case2PortValue20_0_6, case2PortValue20_0_7]
#print axioms case2PortValues20Part0

theorem case2PortKeys20Part0 : case2R20Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R20Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey20_0_0, case2PortKey20_0_1, case2PortKey20_0_2, case2PortKey20_0_3, case2PortKey20_0_4, case2PortKey20_0_5, case2PortKey20_0_6, case2PortKey20_0_7, True.intro⟩
#print axioms case2PortKeys20Part0

private theorem case2PortValue20_1_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 20) case2BEntry56.2) && (sparseRow (case2LookupBlock case2BlockCache 20) case2BEntry59.2)) && ((sparseRow (case2LookupBlock case2BlockCache 20) case2BEntry63.2) && (sparseRow (case2LookupBlock case2BlockCache 20) case2BEntry68.2))) && (((sparseRow (case2LookupBlock case2BlockCache 20) case2BEntry60.2) && (sparseRow (case2LookupBlock case2BlockCache 20) case2BEntry64.2)) && ((sparseRow (case2LookupBlock case2BlockCache 20) case2BEntry69.2) && (sparseRow (case2LookupBlock case2BlockCache 20) case2BEntry70.2)))) = true := by decide +kernel

theorem case2PortValue20_1_0 : case2RowOk ((20,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 20 case2BEntry56 case2PortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue20_1_0_batch).1).1).1))
#print axioms case2PortValue20_1_0

theorem case2PortKey20_1_0 : decide (((20,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem56)
#print axioms case2PortKey20_1_0

theorem case2PortValue20_1_1 : case2RowOk ((20,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 20 case2BEntry59 case2PortBLookup59 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue20_1_0_batch).1).1).2))
#print axioms case2PortValue20_1_1

theorem case2PortKey20_1_1 : decide (((20,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem59)
#print axioms case2PortKey20_1_1

theorem case2PortValue20_1_2 : case2RowOk ((20,⟨1,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 20 case2BEntry63 case2PortBLookup63 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue20_1_0_batch).1).2).1))
#print axioms case2PortValue20_1_2

theorem case2PortKey20_1_2 : decide (((20,⟨1,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem63)
#print axioms case2PortKey20_1_2

theorem case2PortValue20_1_3 : case2RowOk ((20,⟨1,1,1,1,4,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 20 case2BEntry68 case2PortBLookup68 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue20_1_0_batch).1).2).2))
#print axioms case2PortValue20_1_3

theorem case2PortKey20_1_3 : decide (((20,⟨1,1,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem68)
#print axioms case2PortKey20_1_3

theorem case2PortValue20_1_4 : case2RowOk ((20,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 20 case2BEntry60 case2PortBLookup60 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue20_1_0_batch).2).1).1))
#print axioms case2PortValue20_1_4

theorem case2PortKey20_1_4 : decide (((20,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem60)
#print axioms case2PortKey20_1_4

theorem case2PortValue20_1_5 : case2RowOk ((20,⟨1,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 20 case2BEntry64 case2PortBLookup64 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue20_1_0_batch).2).1).2))
#print axioms case2PortValue20_1_5

theorem case2PortKey20_1_5 : decide (((20,⟨1,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem64)
#print axioms case2PortKey20_1_5

theorem case2PortValue20_1_6 : case2RowOk ((20,⟨1,1,1,1,2,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 20 case2BEntry69 case2PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue20_1_0_batch).2).2).1))
#print axioms case2PortValue20_1_6

theorem case2PortKey20_1_6 : decide (((20,⟨1,1,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem69)
#print axioms case2PortKey20_1_6

theorem case2PortValue20_1_7 : case2RowOk ((20,⟨1,1,1,1,0,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 20 case2BEntry70 case2PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue20_1_0_batch).2).2).2))
#print axioms case2PortValue20_1_7

theorem case2PortKey20_1_7 : decide (((20,⟨1,1,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem70)
#print axioms case2PortKey20_1_7

theorem case2PortValues20Part1 : case2R20Part1.all case2RowOk = true := by
  simp only [case2R20Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue20_1_0, case2PortValue20_1_1, case2PortValue20_1_2, case2PortValue20_1_3, case2PortValue20_1_4, case2PortValue20_1_5, case2PortValue20_1_6, case2PortValue20_1_7]
#print axioms case2PortValues20Part1

theorem case2PortKeys20Part1 : case2R20Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R20Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey20_1_0, case2PortKey20_1_1, case2PortKey20_1_2, case2PortKey20_1_3, case2PortKey20_1_4, case2PortKey20_1_5, case2PortKey20_1_6, case2PortKey20_1_7, True.intro⟩
#print axioms case2PortKeys20Part1

private theorem case2PortValue20_2_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 20) case2BEntry71.2) && ((sparseRow (case2LookupBlock case2BlockCache 20) case2BEntry79.2) && (sparseRow (case2LookupBlock case2BlockCache 20) case2BEntry80.2))) && ((sparseRow (case2LookupBlock case2BlockCache 20) case2BEntry81.2) && ((sparseRow (case2LookupBlock case2BlockCache 20) case2BEntry57.2) && (sparseRow (case2LookupBlock case2BlockCache 20) case2BEntry61.2)))) = true := by decide +kernel

theorem case2PortValue20_2_0 : case2RowOk ((20,⟨1,1,1,2,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 20 case2BEntry71 case2PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue20_2_0_batch).1).1))
#print axioms case2PortValue20_2_0

theorem case2PortKey20_2_0 : decide (((20,⟨1,1,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem71)
#print axioms case2PortKey20_2_0

theorem case2PortValue20_2_1 : case2RowOk ((20,⟨1,1,1,2,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 20 case2BEntry79 case2PortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue20_2_0_batch).1).2).1))
#print axioms case2PortValue20_2_1

theorem case2PortKey20_2_1 : decide (((20,⟨1,1,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem79)
#print axioms case2PortKey20_2_1

theorem case2PortValue20_2_2 : case2RowOk ((20,⟨1,1,1,2,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 20 case2BEntry80 case2PortBLookup80 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue20_2_0_batch).1).2).2))
#print axioms case2PortValue20_2_2

theorem case2PortKey20_2_2 : decide (((20,⟨1,1,1,2,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem80)
#print axioms case2PortKey20_2_2

theorem case2PortValue20_2_3 : case2RowOk ((20,⟨1,1,1,2,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 20 case2BEntry81 case2PortBLookup81 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue20_2_0_batch).2).1))
#print axioms case2PortValue20_2_3

theorem case2PortKey20_2_3 : decide (((20,⟨1,1,1,2,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem81)
#print axioms case2PortKey20_2_3

theorem case2PortValue20_2_4 : case2RowOk ((20,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 20 case2BEntry57 case2PortBLookup57 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue20_2_0_batch).2).2).1))
#print axioms case2PortValue20_2_4

theorem case2PortKey20_2_4 : decide (((20,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem57)
#print axioms case2PortKey20_2_4

theorem case2PortValue20_2_5 : case2RowOk ((20,⟨1,1,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 20 case2BEntry61 case2PortBLookup61 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue20_2_0_batch).2).2).2))
#print axioms case2PortValue20_2_5

theorem case2PortKey20_2_5 : decide (((20,⟨1,1,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem61)
#print axioms case2PortKey20_2_5

theorem case2PortValues20Part2 : case2R20Part2.all case2RowOk = true := by
  simp only [case2R20Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue20_2_0, case2PortValue20_2_1, case2PortValue20_2_2, case2PortValue20_2_3, case2PortValue20_2_4, case2PortValue20_2_5]
#print axioms case2PortValues20Part2

theorem case2PortKeys20Part2 : case2R20Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R20Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey20_2_0, case2PortKey20_2_1, case2PortKey20_2_2, case2PortKey20_2_3, case2PortKey20_2_4, case2PortKey20_2_5, True.intro⟩
#print axioms case2PortKeys20Part2

theorem case2PortValues20 : case2R20.all case2RowOk = true := by
  simp only [case2R20, List.all_append, Bool.true_and, case2PortValues20Part0, case2PortValues20Part1, case2PortValues20Part2]
#print axioms case2PortValues20

theorem case2PortKeys20 : case2R20.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R20, List.all_append, Bool.true_and, case2PortKeys20Part0, case2PortKeys20Part1, case2PortKeys20Part2]
#print axioms case2PortKeys20

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue21_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 21) case2BEntry0.2) && (sparseRow (case2LookupBlock case2BlockCache 21) case2BEntry1.2)) && ((sparseRow (case2LookupBlock case2BlockCache 21) case2BEntry2.2) && (sparseRow (case2LookupBlock case2BlockCache 21) case2BEntry3.2))) && (((sparseRow (case2LookupBlock case2BlockCache 21) case2BEntry4.2) && (sparseRow (case2LookupBlock case2BlockCache 21) case2BEntry5.2)) && ((sparseRow (case2LookupBlock case2BlockCache 21) case2BEntry9.2) && (sparseRow (case2LookupBlock case2BlockCache 21) case2BEntry10.2)))) = true := by decide +kernel

theorem case2PortValue21_0_0 : case2RowOk ((21,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 21 case2BEntry0 case2PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue21_0_0_batch).1).1).1))
#print axioms case2PortValue21_0_0

theorem case2PortKey21_0_0 : decide (((21,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey21_0_0

theorem case2PortValue21_0_1 : case2RowOk ((21,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 21 case2BEntry1 case2PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue21_0_0_batch).1).1).2))
#print axioms case2PortValue21_0_1

theorem case2PortKey21_0_1 : decide (((21,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey21_0_1

theorem case2PortValue21_0_2 : case2RowOk ((21,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 21 case2BEntry2 case2PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue21_0_0_batch).1).2).1))
#print axioms case2PortValue21_0_2

theorem case2PortKey21_0_2 : decide (((21,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem2)
#print axioms case2PortKey21_0_2

theorem case2PortValue21_0_3 : case2RowOk ((21,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 21 case2BEntry3 case2PortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue21_0_0_batch).1).2).2))
#print axioms case2PortValue21_0_3

theorem case2PortKey21_0_3 : decide (((21,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem3)
#print axioms case2PortKey21_0_3

theorem case2PortValue21_0_4 : case2RowOk ((21,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 21 case2BEntry4 case2PortBLookup4 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue21_0_0_batch).2).1).1))
#print axioms case2PortValue21_0_4

theorem case2PortKey21_0_4 : decide (((21,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem4)
#print axioms case2PortKey21_0_4

theorem case2PortValue21_0_5 : case2RowOk ((21,⟨1,0,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 21 case2BEntry5 case2PortBLookup5 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue21_0_0_batch).2).1).2))
#print axioms case2PortValue21_0_5

theorem case2PortKey21_0_5 : decide (((21,⟨1,0,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem5)
#print axioms case2PortKey21_0_5

theorem case2PortValue21_0_6 : case2RowOk ((21,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 21 case2BEntry9 case2PortBLookup9 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue21_0_0_batch).2).2).1))
#print axioms case2PortValue21_0_6

theorem case2PortKey21_0_6 : decide (((21,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem9)
#print axioms case2PortKey21_0_6

theorem case2PortValue21_0_7 : case2RowOk ((21,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 21 case2BEntry10 case2PortBLookup10 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue21_0_0_batch).2).2).2))
#print axioms case2PortValue21_0_7

theorem case2PortKey21_0_7 : decide (((21,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem10)
#print axioms case2PortKey21_0_7

theorem case2PortValues21Part0 : case2R21Part0.all case2RowOk = true := by
  simp only [case2R21Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue21_0_0, case2PortValue21_0_1, case2PortValue21_0_2, case2PortValue21_0_3, case2PortValue21_0_4, case2PortValue21_0_5, case2PortValue21_0_6, case2PortValue21_0_7]
#print axioms case2PortValues21Part0

theorem case2PortKeys21Part0 : case2R21Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R21Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey21_0_0, case2PortKey21_0_1, case2PortKey21_0_2, case2PortKey21_0_3, case2PortKey21_0_4, case2PortKey21_0_5, case2PortKey21_0_6, case2PortKey21_0_7, True.intro⟩
#print axioms case2PortKeys21Part0

private theorem case2PortValue21_1_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 21) case2BEntry11.2) && ((sparseRow (case2LookupBlock case2BlockCache 21) case2BEntry12.2) && (sparseRow (case2LookupBlock case2BlockCache 21) case2BEntry16.2))) && ((sparseRow (case2LookupBlock case2BlockCache 21) case2BEntry17.2) && ((sparseRow (case2LookupBlock case2BlockCache 21) case2BEntry25.2) && (sparseRow (case2LookupBlock case2BlockCache 21) case2BEntry26.2)))) = true := by decide +kernel

theorem case2PortValue21_1_0 : case2RowOk ((21,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 21 case2BEntry11 case2PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue21_1_0_batch).1).1))
#print axioms case2PortValue21_1_0

theorem case2PortKey21_1_0 : decide (((21,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem11)
#print axioms case2PortKey21_1_0

theorem case2PortValue21_1_1 : case2RowOk ((21,⟨1,0,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 21 case2BEntry12 case2PortBLookup12 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue21_1_0_batch).1).2).1))
#print axioms case2PortValue21_1_1

theorem case2PortKey21_1_1 : decide (((21,⟨1,0,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem12)
#print axioms case2PortKey21_1_1

theorem case2PortValue21_1_2 : case2RowOk ((21,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 21 case2BEntry16 case2PortBLookup16 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue21_1_0_batch).1).2).2))
#print axioms case2PortValue21_1_2

theorem case2PortKey21_1_2 : decide (((21,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem16)
#print axioms case2PortKey21_1_2

theorem case2PortValue21_1_3 : case2RowOk ((21,⟨1,0,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 21 case2BEntry17 case2PortBLookup17 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue21_1_0_batch).2).1))
#print axioms case2PortValue21_1_3

theorem case2PortKey21_1_3 : decide (((21,⟨1,0,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem17)
#print axioms case2PortKey21_1_3

theorem case2PortValue21_1_4 : case2RowOk ((21,⟨1,0,1,2,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 21 case2BEntry25 case2PortBLookup25 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue21_1_0_batch).2).2).1))
#print axioms case2PortValue21_1_4

theorem case2PortKey21_1_4 : decide (((21,⟨1,0,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem25)
#print axioms case2PortKey21_1_4

theorem case2PortValue21_1_5 : case2RowOk ((21,⟨1,0,1,2,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 21 case2BEntry26 case2PortBLookup26 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue21_1_0_batch).2).2).2))
#print axioms case2PortValue21_1_5

theorem case2PortKey21_1_5 : decide (((21,⟨1,0,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem26)
#print axioms case2PortKey21_1_5

theorem case2PortValues21Part1 : case2R21Part1.all case2RowOk = true := by
  simp only [case2R21Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue21_1_0, case2PortValue21_1_1, case2PortValue21_1_2, case2PortValue21_1_3, case2PortValue21_1_4, case2PortValue21_1_5]
#print axioms case2PortValues21Part1

theorem case2PortKeys21Part1 : case2R21Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R21Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey21_1_0, case2PortKey21_1_1, case2PortKey21_1_2, case2PortKey21_1_3, case2PortKey21_1_4, case2PortKey21_1_5, True.intro⟩
#print axioms case2PortKeys21Part1

theorem case2PortValues21 : case2R21.all case2RowOk = true := by
  simp only [case2R21, List.all_append, Bool.true_and, case2PortValues21Part0, case2PortValues21Part1]
#print axioms case2PortValues21

theorem case2PortKeys21 : case2R21.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R21, List.all_append, Bool.true_and, case2PortKeys21Part0, case2PortKeys21Part1]
#print axioms case2PortKeys21

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue22_0_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 22) case2BEntry0.2) && ((sparseRow (case2LookupBlock case2BlockCache 22) case2BEntry1.2) && (sparseRow (case2LookupBlock case2BlockCache 22) case2BEntry2.2))) && (((sparseRow (case2LookupBlock case2BlockCache 22) case2BEntry3.2) && (sparseRow (case2LookupBlock case2BlockCache 22) case2BEntry9.2)) && ((sparseRow (case2LookupBlock case2BlockCache 22) case2BEntry10.2) && (sparseRow (case2LookupBlock case2BlockCache 22) case2BEntry51.2)))) = true := by decide +kernel

theorem case2PortValue22_0_0 : case2RowOk ((22,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 22 case2BEntry0 case2PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue22_0_0_batch).1).1))
#print axioms case2PortValue22_0_0

theorem case2PortKey22_0_0 : decide (((22,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey22_0_0

theorem case2PortValue22_0_1 : case2RowOk ((22,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 22 case2BEntry1 case2PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue22_0_0_batch).1).2).1))
#print axioms case2PortValue22_0_1

theorem case2PortKey22_0_1 : decide (((22,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey22_0_1

theorem case2PortValue22_0_2 : case2RowOk ((22,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 22 case2BEntry2 case2PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue22_0_0_batch).1).2).2))
#print axioms case2PortValue22_0_2

theorem case2PortKey22_0_2 : decide (((22,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem2)
#print axioms case2PortKey22_0_2

theorem case2PortValue22_0_3 : case2RowOk ((22,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 22 case2BEntry3 case2PortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue22_0_0_batch).2).1).1))
#print axioms case2PortValue22_0_3

theorem case2PortKey22_0_3 : decide (((22,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem3)
#print axioms case2PortKey22_0_3

theorem case2PortValue22_0_4 : case2RowOk ((22,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 22 case2BEntry9 case2PortBLookup9 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue22_0_0_batch).2).1).2))
#print axioms case2PortValue22_0_4

theorem case2PortKey22_0_4 : decide (((22,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem9)
#print axioms case2PortKey22_0_4

theorem case2PortValue22_0_5 : case2RowOk ((22,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 22 case2BEntry10 case2PortBLookup10 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue22_0_0_batch).2).2).1))
#print axioms case2PortValue22_0_5

theorem case2PortKey22_0_5 : decide (((22,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem10)
#print axioms case2PortKey22_0_5

theorem case2PortValue22_0_6 : case2RowOk ((22,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 22 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue22_0_0_batch).2).2).2))
#print axioms case2PortValue22_0_6

theorem case2PortKey22_0_6 : decide (((22,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey22_0_6

theorem case2PortValues22Part0 : case2R22Part0.all case2RowOk = true := by
  simp only [case2R22Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue22_0_0, case2PortValue22_0_1, case2PortValue22_0_2, case2PortValue22_0_3, case2PortValue22_0_4, case2PortValue22_0_5, case2PortValue22_0_6]
#print axioms case2PortValues22Part0

theorem case2PortKeys22Part0 : case2R22Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R22Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey22_0_0, case2PortKey22_0_1, case2PortKey22_0_2, case2PortKey22_0_3, case2PortKey22_0_4, case2PortKey22_0_5, case2PortKey22_0_6, True.intro⟩
#print axioms case2PortKeys22Part0

theorem case2PortValues22 : case2R22.all case2RowOk = true := case2PortValues22Part0
#print axioms case2PortValues22

theorem case2PortKeys22 : case2R22.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys22Part0
#print axioms case2PortKeys22

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue23_0_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 23) case2BEntry0.2) && (sparseRow (case2LookupBlock case2BlockCache 23) case2BEntry1.2)) && ((sparseRow (case2LookupBlock case2BlockCache 23) case2BEntry51.2) && (sparseRow (case2LookupBlock case2BlockCache 23) case2BEntry52.2))) = true := by decide +kernel

theorem case2PortValue23_0_0 : case2RowOk ((23,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 23 case2BEntry0 case2PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue23_0_0_batch).1).1))
#print axioms case2PortValue23_0_0

theorem case2PortKey23_0_0 : decide (((23,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey23_0_0

theorem case2PortValue23_0_1 : case2RowOk ((23,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 23 case2BEntry1 case2PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue23_0_0_batch).1).2))
#print axioms case2PortValue23_0_1

theorem case2PortKey23_0_1 : decide (((23,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey23_0_1

theorem case2PortValue23_0_2 : case2RowOk ((23,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 23 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue23_0_0_batch).2).1))
#print axioms case2PortValue23_0_2

theorem case2PortKey23_0_2 : decide (((23,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey23_0_2

theorem case2PortValue23_0_3 : case2RowOk ((23,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 23 case2BEntry52 case2PortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue23_0_0_batch).2).2))
#print axioms case2PortValue23_0_3

theorem case2PortKey23_0_3 : decide (((23,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey23_0_3

theorem case2PortValues23Part0 : case2R23Part0.all case2RowOk = true := by
  simp only [case2R23Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue23_0_0, case2PortValue23_0_1, case2PortValue23_0_2, case2PortValue23_0_3]
#print axioms case2PortValues23Part0

theorem case2PortKeys23Part0 : case2R23Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R23Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey23_0_0, case2PortKey23_0_1, case2PortKey23_0_2, case2PortKey23_0_3, True.intro⟩
#print axioms case2PortKeys23Part0

theorem case2PortValues23 : case2R23.all case2RowOk = true := case2PortValues23Part0
#print axioms case2PortValues23

theorem case2PortKeys23 : case2R23.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys23Part0
#print axioms case2PortKeys23

end Conjectures.Erdos.P931.FourThree
