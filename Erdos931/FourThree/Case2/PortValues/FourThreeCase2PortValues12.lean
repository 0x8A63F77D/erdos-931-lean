module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue12_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 12) case2BEntry51.2) && (sparseRow (case2LookupBlock case2BlockCache 12) case2BEntry52.2)) && ((sparseRow (case2LookupBlock case2BlockCache 12) case2BEntry53.2) && (sparseRow (case2LookupBlock case2BlockCache 12) case2BEntry55.2))) && (((sparseRow (case2LookupBlock case2BlockCache 12) case2BEntry58.2) && (sparseRow (case2LookupBlock case2BlockCache 12) case2BEntry62.2)) && ((sparseRow (case2LookupBlock case2BlockCache 12) case2BEntry67.2) && (sparseRow (case2LookupBlock case2BlockCache 12) case2BEntry54.2)))) = true := by decide +kernel

theorem case2PortValue12_0_0 : case2RowOk ((12,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 12 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue12_0_0_batch).1).1).1))
#print axioms case2PortValue12_0_0

theorem case2PortKey12_0_0 : decide (((12,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey12_0_0

theorem case2PortValue12_0_1 : case2RowOk ((12,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 12 case2BEntry52 case2PortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue12_0_0_batch).1).1).2))
#print axioms case2PortValue12_0_1

theorem case2PortKey12_0_1 : decide (((12,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey12_0_1

theorem case2PortValue12_0_2 : case2RowOk ((12,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 12 case2BEntry53 case2PortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue12_0_0_batch).1).2).1))
#print axioms case2PortValue12_0_2

theorem case2PortKey12_0_2 : decide (((12,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey12_0_2

theorem case2PortValue12_0_3 : case2RowOk ((12,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 12 case2BEntry55 case2PortBLookup55 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue12_0_0_batch).1).2).2))
#print axioms case2PortValue12_0_3

theorem case2PortKey12_0_3 : decide (((12,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem55)
#print axioms case2PortKey12_0_3

theorem case2PortValue12_0_4 : case2RowOk ((12,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 12 case2BEntry58 case2PortBLookup58 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue12_0_0_batch).2).1).1))
#print axioms case2PortValue12_0_4

theorem case2PortKey12_0_4 : decide (((12,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem58)
#print axioms case2PortKey12_0_4

theorem case2PortValue12_0_5 : case2RowOk ((12,⟨1,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 12 case2BEntry62 case2PortBLookup62 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue12_0_0_batch).2).1).2))
#print axioms case2PortValue12_0_5

theorem case2PortKey12_0_5 : decide (((12,⟨1,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem62)
#print axioms case2PortKey12_0_5

theorem case2PortValue12_0_6 : case2RowOk ((12,⟨1,1,1,1,6,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 12 case2BEntry67 case2PortBLookup67 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue12_0_0_batch).2).2).1))
#print axioms case2PortValue12_0_6

theorem case2PortKey12_0_6 : decide (((12,⟨1,1,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem67)
#print axioms case2PortKey12_0_6

theorem case2PortValue12_0_7 : case2RowOk ((12,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 12 case2BEntry54 case2PortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue12_0_0_batch).2).2).2))
#print axioms case2PortValue12_0_7

theorem case2PortKey12_0_7 : decide (((12,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey12_0_7

theorem case2PortValues12Part0 : case2R12Part0.all case2RowOk = true := by
  simp only [case2R12Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue12_0_0, case2PortValue12_0_1, case2PortValue12_0_2, case2PortValue12_0_3, case2PortValue12_0_4, case2PortValue12_0_5, case2PortValue12_0_6, case2PortValue12_0_7]
#print axioms case2PortValues12Part0

theorem case2PortKeys12Part0 : case2R12Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R12Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey12_0_0, case2PortKey12_0_1, case2PortKey12_0_2, case2PortKey12_0_3, case2PortKey12_0_4, case2PortKey12_0_5, case2PortKey12_0_6, case2PortKey12_0_7, True.intro⟩
#print axioms case2PortKeys12Part0

private theorem case2PortValue12_1_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 12) case2BEntry56.2) && (sparseRow (case2LookupBlock case2BlockCache 12) case2BEntry59.2)) && ((sparseRow (case2LookupBlock case2BlockCache 12) case2BEntry63.2) && (sparseRow (case2LookupBlock case2BlockCache 12) case2BEntry68.2))) && (((sparseRow (case2LookupBlock case2BlockCache 12) case2BEntry60.2) && (sparseRow (case2LookupBlock case2BlockCache 12) case2BEntry64.2)) && ((sparseRow (case2LookupBlock case2BlockCache 12) case2BEntry69.2) && (sparseRow (case2LookupBlock case2BlockCache 12) case2BEntry70.2)))) = true := by decide +kernel

theorem case2PortValue12_1_0 : case2RowOk ((12,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 12 case2BEntry56 case2PortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue12_1_0_batch).1).1).1))
#print axioms case2PortValue12_1_0

theorem case2PortKey12_1_0 : decide (((12,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem56)
#print axioms case2PortKey12_1_0

theorem case2PortValue12_1_1 : case2RowOk ((12,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 12 case2BEntry59 case2PortBLookup59 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue12_1_0_batch).1).1).2))
#print axioms case2PortValue12_1_1

theorem case2PortKey12_1_1 : decide (((12,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem59)
#print axioms case2PortKey12_1_1

theorem case2PortValue12_1_2 : case2RowOk ((12,⟨1,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 12 case2BEntry63 case2PortBLookup63 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue12_1_0_batch).1).2).1))
#print axioms case2PortValue12_1_2

theorem case2PortKey12_1_2 : decide (((12,⟨1,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem63)
#print axioms case2PortKey12_1_2

theorem case2PortValue12_1_3 : case2RowOk ((12,⟨1,1,1,1,4,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 12 case2BEntry68 case2PortBLookup68 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue12_1_0_batch).1).2).2))
#print axioms case2PortValue12_1_3

theorem case2PortKey12_1_3 : decide (((12,⟨1,1,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem68)
#print axioms case2PortKey12_1_3

theorem case2PortValue12_1_4 : case2RowOk ((12,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 12 case2BEntry60 case2PortBLookup60 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue12_1_0_batch).2).1).1))
#print axioms case2PortValue12_1_4

theorem case2PortKey12_1_4 : decide (((12,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem60)
#print axioms case2PortKey12_1_4

theorem case2PortValue12_1_5 : case2RowOk ((12,⟨1,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 12 case2BEntry64 case2PortBLookup64 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue12_1_0_batch).2).1).2))
#print axioms case2PortValue12_1_5

theorem case2PortKey12_1_5 : decide (((12,⟨1,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem64)
#print axioms case2PortKey12_1_5

theorem case2PortValue12_1_6 : case2RowOk ((12,⟨1,1,1,1,2,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 12 case2BEntry69 case2PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue12_1_0_batch).2).2).1))
#print axioms case2PortValue12_1_6

theorem case2PortKey12_1_6 : decide (((12,⟨1,1,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem69)
#print axioms case2PortKey12_1_6

theorem case2PortValue12_1_7 : case2RowOk ((12,⟨1,1,1,1,0,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 12 case2BEntry70 case2PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue12_1_0_batch).2).2).2))
#print axioms case2PortValue12_1_7

theorem case2PortKey12_1_7 : decide (((12,⟨1,1,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem70)
#print axioms case2PortKey12_1_7

theorem case2PortValues12Part1 : case2R12Part1.all case2RowOk = true := by
  simp only [case2R12Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue12_1_0, case2PortValue12_1_1, case2PortValue12_1_2, case2PortValue12_1_3, case2PortValue12_1_4, case2PortValue12_1_5, case2PortValue12_1_6, case2PortValue12_1_7]
#print axioms case2PortValues12Part1

theorem case2PortKeys12Part1 : case2R12Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R12Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey12_1_0, case2PortKey12_1_1, case2PortKey12_1_2, case2PortKey12_1_3, case2PortKey12_1_4, case2PortKey12_1_5, case2PortKey12_1_6, case2PortKey12_1_7, True.intro⟩
#print axioms case2PortKeys12Part1

private theorem case2PortValue12_2_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 12) case2BEntry71.2) && ((sparseRow (case2LookupBlock case2BlockCache 12) case2BEntry79.2) && (sparseRow (case2LookupBlock case2BlockCache 12) case2BEntry57.2))) && ((sparseRow (case2LookupBlock case2BlockCache 12) case2BEntry61.2) && ((sparseRow (case2LookupBlock case2BlockCache 12) case2BEntry65.2) && (sparseRow (case2LookupBlock case2BlockCache 12) case2BEntry66.2)))) = true := by decide +kernel

theorem case2PortValue12_2_0 : case2RowOk ((12,⟨1,1,1,2,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 12 case2BEntry71 case2PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue12_2_0_batch).1).1))
#print axioms case2PortValue12_2_0

theorem case2PortKey12_2_0 : decide (((12,⟨1,1,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem71)
#print axioms case2PortKey12_2_0

theorem case2PortValue12_2_1 : case2RowOk ((12,⟨1,1,1,2,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 12 case2BEntry79 case2PortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue12_2_0_batch).1).2).1))
#print axioms case2PortValue12_2_1

theorem case2PortKey12_2_1 : decide (((12,⟨1,1,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem79)
#print axioms case2PortKey12_2_1

theorem case2PortValue12_2_2 : case2RowOk ((12,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 12 case2BEntry57 case2PortBLookup57 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue12_2_0_batch).1).2).2))
#print axioms case2PortValue12_2_2

theorem case2PortKey12_2_2 : decide (((12,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem57)
#print axioms case2PortKey12_2_2

theorem case2PortValue12_2_3 : case2RowOk ((12,⟨1,1,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 12 case2BEntry61 case2PortBLookup61 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue12_2_0_batch).2).1))
#print axioms case2PortValue12_2_3

theorem case2PortKey12_2_3 : decide (((12,⟨1,1,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem61)
#print axioms case2PortKey12_2_3

theorem case2PortValue12_2_4 : case2RowOk ((12,⟨1,1,2,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 12 case2BEntry65 case2PortBLookup65 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue12_2_0_batch).2).2).1))
#print axioms case2PortValue12_2_4

theorem case2PortKey12_2_4 : decide (((12,⟨1,1,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem65)
#print axioms case2PortKey12_2_4

theorem case2PortValue12_2_5 : case2RowOk ((12,⟨1,1,2,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 12 case2BEntry66 case2PortBLookup66 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue12_2_0_batch).2).2).2))
#print axioms case2PortValue12_2_5

theorem case2PortKey12_2_5 : decide (((12,⟨1,1,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem66)
#print axioms case2PortKey12_2_5

theorem case2PortValues12Part2 : case2R12Part2.all case2RowOk = true := by
  simp only [case2R12Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue12_2_0, case2PortValue12_2_1, case2PortValue12_2_2, case2PortValue12_2_3, case2PortValue12_2_4, case2PortValue12_2_5]
#print axioms case2PortValues12Part2

theorem case2PortKeys12Part2 : case2R12Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R12Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey12_2_0, case2PortKey12_2_1, case2PortKey12_2_2, case2PortKey12_2_3, case2PortKey12_2_4, case2PortKey12_2_5, True.intro⟩
#print axioms case2PortKeys12Part2

theorem case2PortValues12 : case2R12.all case2RowOk = true := by
  simp only [case2R12, List.all_append, Bool.true_and, case2PortValues12Part0, case2PortValues12Part1, case2PortValues12Part2]
#print axioms case2PortValues12

theorem case2PortKeys12 : case2R12.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R12, List.all_append, Bool.true_and, case2PortKeys12Part0, case2PortKeys12Part1, case2PortKeys12Part2]
#print axioms case2PortKeys12

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue13_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry51.2) && (sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry52.2)) && ((sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry53.2) && (sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry55.2))) && (((sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry58.2) && (sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry62.2)) && ((sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry67.2) && (sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry75.2)))) = true := by decide +kernel

theorem case2PortValue13_0_0 : case2RowOk ((13,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_0_0_batch).1).1).1))
#print axioms case2PortValue13_0_0

theorem case2PortKey13_0_0 : decide (((13,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey13_0_0

theorem case2PortValue13_0_1 : case2RowOk ((13,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry52 case2PortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_0_0_batch).1).1).2))
#print axioms case2PortValue13_0_1

theorem case2PortKey13_0_1 : decide (((13,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey13_0_1

theorem case2PortValue13_0_2 : case2RowOk ((13,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry53 case2PortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_0_0_batch).1).2).1))
#print axioms case2PortValue13_0_2

theorem case2PortKey13_0_2 : decide (((13,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey13_0_2

theorem case2PortValue13_0_3 : case2RowOk ((13,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry55 case2PortBLookup55 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_0_0_batch).1).2).2))
#print axioms case2PortValue13_0_3

theorem case2PortKey13_0_3 : decide (((13,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem55)
#print axioms case2PortKey13_0_3

theorem case2PortValue13_0_4 : case2RowOk ((13,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry58 case2PortBLookup58 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_0_0_batch).2).1).1))
#print axioms case2PortValue13_0_4

theorem case2PortKey13_0_4 : decide (((13,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem58)
#print axioms case2PortKey13_0_4

theorem case2PortValue13_0_5 : case2RowOk ((13,⟨1,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry62 case2PortBLookup62 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_0_0_batch).2).1).2))
#print axioms case2PortValue13_0_5

theorem case2PortKey13_0_5 : decide (((13,⟨1,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem62)
#print axioms case2PortKey13_0_5

theorem case2PortValue13_0_6 : case2RowOk ((13,⟨1,1,1,1,6,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry67 case2PortBLookup67 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_0_0_batch).2).2).1))
#print axioms case2PortValue13_0_6

theorem case2PortKey13_0_6 : decide (((13,⟨1,1,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem67)
#print axioms case2PortKey13_0_6

theorem case2PortValue13_0_7 : case2RowOk ((13,⟨1,1,1,1,7,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry75 case2PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_0_0_batch).2).2).2))
#print axioms case2PortValue13_0_7

theorem case2PortKey13_0_7 : decide (((13,⟨1,1,1,1,7,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem75)
#print axioms case2PortKey13_0_7

theorem case2PortValues13Part0 : case2R13Part0.all case2RowOk = true := by
  simp only [case2R13Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue13_0_0, case2PortValue13_0_1, case2PortValue13_0_2, case2PortValue13_0_3, case2PortValue13_0_4, case2PortValue13_0_5, case2PortValue13_0_6, case2PortValue13_0_7]
#print axioms case2PortValues13Part0

theorem case2PortKeys13Part0 : case2R13Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R13Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey13_0_0, case2PortKey13_0_1, case2PortKey13_0_2, case2PortKey13_0_3, case2PortKey13_0_4, case2PortKey13_0_5, case2PortKey13_0_6, case2PortKey13_0_7, True.intro⟩
#print axioms case2PortKeys13Part0

private theorem case2PortValue13_1_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry54.2) && (sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry56.2)) && ((sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry59.2) && (sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry63.2))) && (((sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry68.2) && (sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry76.2)) && ((sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry60.2) && (sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry64.2)))) = true := by decide +kernel

theorem case2PortValue13_1_0 : case2RowOk ((13,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry54 case2PortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_1_0_batch).1).1).1))
#print axioms case2PortValue13_1_0

theorem case2PortKey13_1_0 : decide (((13,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey13_1_0

theorem case2PortValue13_1_1 : case2RowOk ((13,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry56 case2PortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_1_0_batch).1).1).2))
#print axioms case2PortValue13_1_1

theorem case2PortKey13_1_1 : decide (((13,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem56)
#print axioms case2PortKey13_1_1

theorem case2PortValue13_1_2 : case2RowOk ((13,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry59 case2PortBLookup59 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_1_0_batch).1).2).1))
#print axioms case2PortValue13_1_2

theorem case2PortKey13_1_2 : decide (((13,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem59)
#print axioms case2PortKey13_1_2

theorem case2PortValue13_1_3 : case2RowOk ((13,⟨1,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry63 case2PortBLookup63 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_1_0_batch).1).2).2))
#print axioms case2PortValue13_1_3

theorem case2PortKey13_1_3 : decide (((13,⟨1,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem63)
#print axioms case2PortKey13_1_3

theorem case2PortValue13_1_4 : case2RowOk ((13,⟨1,1,1,1,4,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry68 case2PortBLookup68 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_1_0_batch).2).1).1))
#print axioms case2PortValue13_1_4

theorem case2PortKey13_1_4 : decide (((13,⟨1,1,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem68)
#print axioms case2PortKey13_1_4

theorem case2PortValue13_1_5 : case2RowOk ((13,⟨1,1,1,1,5,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry76 case2PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_1_0_batch).2).1).2))
#print axioms case2PortValue13_1_5

theorem case2PortKey13_1_5 : decide (((13,⟨1,1,1,1,5,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem76)
#print axioms case2PortKey13_1_5

theorem case2PortValue13_1_6 : case2RowOk ((13,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry60 case2PortBLookup60 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_1_0_batch).2).2).1))
#print axioms case2PortValue13_1_6

theorem case2PortKey13_1_6 : decide (((13,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem60)
#print axioms case2PortKey13_1_6

theorem case2PortValue13_1_7 : case2RowOk ((13,⟨1,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry64 case2PortBLookup64 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_1_0_batch).2).2).2))
#print axioms case2PortValue13_1_7

theorem case2PortKey13_1_7 : decide (((13,⟨1,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem64)
#print axioms case2PortKey13_1_7

theorem case2PortValues13Part1 : case2R13Part1.all case2RowOk = true := by
  simp only [case2R13Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue13_1_0, case2PortValue13_1_1, case2PortValue13_1_2, case2PortValue13_1_3, case2PortValue13_1_4, case2PortValue13_1_5, case2PortValue13_1_6, case2PortValue13_1_7]
#print axioms case2PortValues13Part1

theorem case2PortKeys13Part1 : case2R13Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R13Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey13_1_0, case2PortKey13_1_1, case2PortKey13_1_2, case2PortKey13_1_3, case2PortKey13_1_4, case2PortKey13_1_5, case2PortKey13_1_6, case2PortKey13_1_7, True.intro⟩
#print axioms case2PortKeys13Part1

private theorem case2PortValue13_2_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry69.2) && (sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry77.2)) && ((sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry70.2) && (sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry78.2))) && (((sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry71.2) && (sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry79.2)) && ((sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry80.2) && (sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry91.2)))) = true := by decide +kernel

theorem case2PortValue13_2_0 : case2RowOk ((13,⟨1,1,1,1,2,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry69 case2PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_2_0_batch).1).1).1))
#print axioms case2PortValue13_2_0

theorem case2PortKey13_2_0 : decide (((13,⟨1,1,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem69)
#print axioms case2PortKey13_2_0

theorem case2PortValue13_2_1 : case2RowOk ((13,⟨1,1,1,1,3,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry77 case2PortBLookup77 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_2_0_batch).1).1).2))
#print axioms case2PortValue13_2_1

theorem case2PortKey13_2_1 : decide (((13,⟨1,1,1,1,3,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem77)
#print axioms case2PortKey13_2_1

theorem case2PortValue13_2_2 : case2RowOk ((13,⟨1,1,1,1,0,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry70 case2PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_2_0_batch).1).2).1))
#print axioms case2PortValue13_2_2

theorem case2PortKey13_2_2 : decide (((13,⟨1,1,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem70)
#print axioms case2PortKey13_2_2

theorem case2PortValue13_2_3 : case2RowOk ((13,⟨1,1,1,1,1,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry78 case2PortBLookup78 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_2_0_batch).1).2).2))
#print axioms case2PortValue13_2_3

theorem case2PortKey13_2_3 : decide (((13,⟨1,1,1,1,1,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem78)
#print axioms case2PortKey13_2_3

theorem case2PortValue13_2_4 : case2RowOk ((13,⟨1,1,1,2,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry71 case2PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_2_0_batch).2).1).1))
#print axioms case2PortValue13_2_4

theorem case2PortKey13_2_4 : decide (((13,⟨1,1,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem71)
#print axioms case2PortKey13_2_4

theorem case2PortValue13_2_5 : case2RowOk ((13,⟨1,1,1,2,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry79 case2PortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_2_0_batch).2).1).2))
#print axioms case2PortValue13_2_5

theorem case2PortKey13_2_5 : decide (((13,⟨1,1,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem79)
#print axioms case2PortKey13_2_5

theorem case2PortValue13_2_6 : case2RowOk ((13,⟨1,1,1,2,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry80 case2PortBLookup80 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_2_0_batch).2).2).1))
#print axioms case2PortValue13_2_6

theorem case2PortKey13_2_6 : decide (((13,⟨1,1,1,2,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem80)
#print axioms case2PortKey13_2_6

theorem case2PortValue13_2_7 : case2RowOk ((13,⟨1,1,1,2,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry91 case2PortBLookup91 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_2_0_batch).2).2).2))
#print axioms case2PortValue13_2_7

theorem case2PortKey13_2_7 : decide (((13,⟨1,1,1,2,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem91)
#print axioms case2PortKey13_2_7

theorem case2PortValues13Part2 : case2R13Part2.all case2RowOk = true := by
  simp only [case2R13Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue13_2_0, case2PortValue13_2_1, case2PortValue13_2_2, case2PortValue13_2_3, case2PortValue13_2_4, case2PortValue13_2_5, case2PortValue13_2_6, case2PortValue13_2_7]
#print axioms case2PortValues13Part2

theorem case2PortKeys13Part2 : case2R13Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R13Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey13_2_0, case2PortKey13_2_1, case2PortKey13_2_2, case2PortKey13_2_3, case2PortKey13_2_4, case2PortKey13_2_5, case2PortKey13_2_6, case2PortKey13_2_7, True.intro⟩
#print axioms case2PortKeys13Part2

private theorem case2PortValue13_3_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry81.2) && (sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry93.2)) && ((sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry57.2) && (sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry61.2))) && (((sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry65.2) && (sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry72.2)) && ((sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry66.2) && (sparseRow (case2LookupBlock case2BlockCache 13) case2BEntry73.2)))) = true := by decide +kernel

theorem case2PortValue13_3_0 : case2RowOk ((13,⟨1,1,1,2,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry81 case2PortBLookup81 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_3_0_batch).1).1).1))
#print axioms case2PortValue13_3_0

theorem case2PortKey13_3_0 : decide (((13,⟨1,1,1,2,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem81)
#print axioms case2PortKey13_3_0

theorem case2PortValue13_3_1 : case2RowOk ((13,⟨1,1,1,2,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry93 case2PortBLookup93 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_3_0_batch).1).1).2))
#print axioms case2PortValue13_3_1

theorem case2PortKey13_3_1 : decide (((13,⟨1,1,1,2,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem93)
#print axioms case2PortKey13_3_1

theorem case2PortValue13_3_2 : case2RowOk ((13,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry57 case2PortBLookup57 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_3_0_batch).1).2).1))
#print axioms case2PortValue13_3_2

theorem case2PortKey13_3_2 : decide (((13,⟨1,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem57)
#print axioms case2PortKey13_3_2

theorem case2PortValue13_3_3 : case2RowOk ((13,⟨1,1,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry61 case2PortBLookup61 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_3_0_batch).1).2).2))
#print axioms case2PortValue13_3_3

theorem case2PortKey13_3_3 : decide (((13,⟨1,1,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem61)
#print axioms case2PortKey13_3_3

theorem case2PortValue13_3_4 : case2RowOk ((13,⟨1,1,2,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry65 case2PortBLookup65 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_3_0_batch).2).1).1))
#print axioms case2PortValue13_3_4

theorem case2PortKey13_3_4 : decide (((13,⟨1,1,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem65)
#print axioms case2PortKey13_3_4

theorem case2PortValue13_3_5 : case2RowOk ((13,⟨1,1,2,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry72 case2PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_3_0_batch).2).1).2))
#print axioms case2PortValue13_3_5

theorem case2PortKey13_3_5 : decide (((13,⟨1,1,2,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem72)
#print axioms case2PortKey13_3_5

theorem case2PortValue13_3_6 : case2RowOk ((13,⟨1,1,2,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry66 case2PortBLookup66 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_3_0_batch).2).2).1))
#print axioms case2PortValue13_3_6

theorem case2PortKey13_3_6 : decide (((13,⟨1,1,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem66)
#print axioms case2PortKey13_3_6

theorem case2PortValue13_3_7 : case2RowOk ((13,⟨1,1,2,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 13 case2BEntry73 case2PortBLookup73 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue13_3_0_batch).2).2).2))
#print axioms case2PortValue13_3_7

theorem case2PortKey13_3_7 : decide (((13,⟨1,1,2,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem73)
#print axioms case2PortKey13_3_7

theorem case2PortValues13Part3 : case2R13Part3.all case2RowOk = true := by
  simp only [case2R13Part3, List.all_cons, List.all_nil, Bool.true_and, case2PortValue13_3_0, case2PortValue13_3_1, case2PortValue13_3_2, case2PortValue13_3_3, case2PortValue13_3_4, case2PortValue13_3_5, case2PortValue13_3_6, case2PortValue13_3_7]
#print axioms case2PortValues13Part3

theorem case2PortKeys13Part3 : case2R13Part3.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R13Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey13_3_0, case2PortKey13_3_1, case2PortKey13_3_2, case2PortKey13_3_3, case2PortKey13_3_4, case2PortKey13_3_5, case2PortKey13_3_6, case2PortKey13_3_7, True.intro⟩
#print axioms case2PortKeys13Part3

theorem case2PortValues13 : case2R13.all case2RowOk = true := by
  simp only [case2R13, List.all_append, Bool.true_and, case2PortValues13Part0, case2PortValues13Part1, case2PortValues13Part2, case2PortValues13Part3]
#print axioms case2PortValues13

theorem case2PortKeys13 : case2R13.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R13, List.all_append, Bool.true_and, case2PortKeys13Part0, case2PortKeys13Part1, case2PortKeys13Part2, case2PortKeys13Part3]
#print axioms case2PortKeys13

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue14_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 14) case2BEntry0.2) && (sparseRow (case2LookupBlock case2BlockCache 14) case2BEntry1.2)) && ((sparseRow (case2LookupBlock case2BlockCache 14) case2BEntry2.2) && (sparseRow (case2LookupBlock case2BlockCache 14) case2BEntry3.2))) && (((sparseRow (case2LookupBlock case2BlockCache 14) case2BEntry4.2) && (sparseRow (case2LookupBlock case2BlockCache 14) case2BEntry5.2)) && ((sparseRow (case2LookupBlock case2BlockCache 14) case2BEntry6.2) && (sparseRow (case2LookupBlock case2BlockCache 14) case2BEntry9.2)))) = true := by decide +kernel

theorem case2PortValue14_0_0 : case2RowOk ((14,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 14 case2BEntry0 case2PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue14_0_0_batch).1).1).1))
#print axioms case2PortValue14_0_0

theorem case2PortKey14_0_0 : decide (((14,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey14_0_0

theorem case2PortValue14_0_1 : case2RowOk ((14,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 14 case2BEntry1 case2PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue14_0_0_batch).1).1).2))
#print axioms case2PortValue14_0_1

theorem case2PortKey14_0_1 : decide (((14,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey14_0_1

theorem case2PortValue14_0_2 : case2RowOk ((14,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 14 case2BEntry2 case2PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue14_0_0_batch).1).2).1))
#print axioms case2PortValue14_0_2

theorem case2PortKey14_0_2 : decide (((14,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem2)
#print axioms case2PortKey14_0_2

theorem case2PortValue14_0_3 : case2RowOk ((14,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 14 case2BEntry3 case2PortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue14_0_0_batch).1).2).2))
#print axioms case2PortValue14_0_3

theorem case2PortKey14_0_3 : decide (((14,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem3)
#print axioms case2PortKey14_0_3

theorem case2PortValue14_0_4 : case2RowOk ((14,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 14 case2BEntry4 case2PortBLookup4 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue14_0_0_batch).2).1).1))
#print axioms case2PortValue14_0_4

theorem case2PortKey14_0_4 : decide (((14,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem4)
#print axioms case2PortKey14_0_4

theorem case2PortValue14_0_5 : case2RowOk ((14,⟨1,0,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 14 case2BEntry5 case2PortBLookup5 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue14_0_0_batch).2).1).2))
#print axioms case2PortValue14_0_5

theorem case2PortKey14_0_5 : decide (((14,⟨1,0,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem5)
#print axioms case2PortKey14_0_5

theorem case2PortValue14_0_6 : case2RowOk ((14,⟨1,0,1,1,6,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 14 case2BEntry6 case2PortBLookup6 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue14_0_0_batch).2).2).1))
#print axioms case2PortValue14_0_6

theorem case2PortKey14_0_6 : decide (((14,⟨1,0,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem6)
#print axioms case2PortKey14_0_6

theorem case2PortValue14_0_7 : case2RowOk ((14,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 14 case2BEntry9 case2PortBLookup9 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue14_0_0_batch).2).2).2))
#print axioms case2PortValue14_0_7

theorem case2PortKey14_0_7 : decide (((14,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem9)
#print axioms case2PortKey14_0_7

theorem case2PortValues14Part0 : case2R14Part0.all case2RowOk = true := by
  simp only [case2R14Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue14_0_0, case2PortValue14_0_1, case2PortValue14_0_2, case2PortValue14_0_3, case2PortValue14_0_4, case2PortValue14_0_5, case2PortValue14_0_6, case2PortValue14_0_7]
#print axioms case2PortValues14Part0

theorem case2PortKeys14Part0 : case2R14Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R14Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey14_0_0, case2PortKey14_0_1, case2PortKey14_0_2, case2PortKey14_0_3, case2PortKey14_0_4, case2PortKey14_0_5, case2PortKey14_0_6, case2PortKey14_0_7, True.intro⟩
#print axioms case2PortKeys14Part0

private theorem case2PortValue14_1_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 14) case2BEntry10.2) && (sparseRow (case2LookupBlock case2BlockCache 14) case2BEntry11.2)) && ((sparseRow (case2LookupBlock case2BlockCache 14) case2BEntry12.2) && (sparseRow (case2LookupBlock case2BlockCache 14) case2BEntry13.2))) && (((sparseRow (case2LookupBlock case2BlockCache 14) case2BEntry16.2) && (sparseRow (case2LookupBlock case2BlockCache 14) case2BEntry17.2)) && ((sparseRow (case2LookupBlock case2BlockCache 14) case2BEntry18.2) && (sparseRow (case2LookupBlock case2BlockCache 14) case2BEntry21.2)))) = true := by decide +kernel

theorem case2PortValue14_1_0 : case2RowOk ((14,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 14 case2BEntry10 case2PortBLookup10 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue14_1_0_batch).1).1).1))
#print axioms case2PortValue14_1_0

theorem case2PortKey14_1_0 : decide (((14,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem10)
#print axioms case2PortKey14_1_0

theorem case2PortValue14_1_1 : case2RowOk ((14,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 14 case2BEntry11 case2PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue14_1_0_batch).1).1).2))
#print axioms case2PortValue14_1_1

theorem case2PortKey14_1_1 : decide (((14,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem11)
#print axioms case2PortKey14_1_1

theorem case2PortValue14_1_2 : case2RowOk ((14,⟨1,0,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 14 case2BEntry12 case2PortBLookup12 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue14_1_0_batch).1).2).1))
#print axioms case2PortValue14_1_2

theorem case2PortKey14_1_2 : decide (((14,⟨1,0,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem12)
#print axioms case2PortKey14_1_2

theorem case2PortValue14_1_3 : case2RowOk ((14,⟨1,0,1,1,4,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 14 case2BEntry13 case2PortBLookup13 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue14_1_0_batch).1).2).2))
#print axioms case2PortValue14_1_3

theorem case2PortKey14_1_3 : decide (((14,⟨1,0,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem13)
#print axioms case2PortKey14_1_3

theorem case2PortValue14_1_4 : case2RowOk ((14,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 14 case2BEntry16 case2PortBLookup16 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue14_1_0_batch).2).1).1))
#print axioms case2PortValue14_1_4

theorem case2PortKey14_1_4 : decide (((14,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem16)
#print axioms case2PortKey14_1_4

theorem case2PortValue14_1_5 : case2RowOk ((14,⟨1,0,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 14 case2BEntry17 case2PortBLookup17 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue14_1_0_batch).2).1).2))
#print axioms case2PortValue14_1_5

theorem case2PortKey14_1_5 : decide (((14,⟨1,0,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem17)
#print axioms case2PortKey14_1_5

theorem case2PortValue14_1_6 : case2RowOk ((14,⟨1,0,1,1,2,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 14 case2BEntry18 case2PortBLookup18 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue14_1_0_batch).2).2).1))
#print axioms case2PortValue14_1_6

theorem case2PortKey14_1_6 : decide (((14,⟨1,0,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem18)
#print axioms case2PortKey14_1_6

theorem case2PortValue14_1_7 : case2RowOk ((14,⟨1,0,1,1,0,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 14 case2BEntry21 case2PortBLookup21 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue14_1_0_batch).2).2).2))
#print axioms case2PortValue14_1_7

theorem case2PortKey14_1_7 : decide (((14,⟨1,0,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem21)
#print axioms case2PortKey14_1_7

theorem case2PortValues14Part1 : case2R14Part1.all case2RowOk = true := by
  simp only [case2R14Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue14_1_0, case2PortValue14_1_1, case2PortValue14_1_2, case2PortValue14_1_3, case2PortValue14_1_4, case2PortValue14_1_5, case2PortValue14_1_6, case2PortValue14_1_7]
#print axioms case2PortValues14Part1

theorem case2PortKeys14Part1 : case2R14Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R14Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey14_1_0, case2PortKey14_1_1, case2PortKey14_1_2, case2PortKey14_1_3, case2PortKey14_1_4, case2PortKey14_1_5, case2PortKey14_1_6, case2PortKey14_1_7, True.intro⟩
#print axioms case2PortKeys14Part1

private theorem case2PortValue14_2_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 14) case2BEntry25.2) && ((sparseRow (case2LookupBlock case2BlockCache 14) case2BEntry26.2) && (sparseRow (case2LookupBlock case2BlockCache 14) case2BEntry27.2))) && (((sparseRow (case2LookupBlock case2BlockCache 14) case2BEntry30.2) && (sparseRow (case2LookupBlock case2BlockCache 14) case2BEntry35.2)) && ((sparseRow (case2LookupBlock case2BlockCache 14) case2BEntry36.2) && (sparseRow (case2LookupBlock case2BlockCache 14) case2BEntry51.2)))) = true := by decide +kernel

theorem case2PortValue14_2_0 : case2RowOk ((14,⟨1,0,1,2,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 14 case2BEntry25 case2PortBLookup25 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue14_2_0_batch).1).1))
#print axioms case2PortValue14_2_0

theorem case2PortKey14_2_0 : decide (((14,⟨1,0,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem25)
#print axioms case2PortKey14_2_0

theorem case2PortValue14_2_1 : case2RowOk ((14,⟨1,0,1,2,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 14 case2BEntry26 case2PortBLookup26 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue14_2_0_batch).1).2).1))
#print axioms case2PortValue14_2_1

theorem case2PortKey14_2_1 : decide (((14,⟨1,0,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem26)
#print axioms case2PortKey14_2_1

theorem case2PortValue14_2_2 : case2RowOk ((14,⟨1,0,1,2,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 14 case2BEntry27 case2PortBLookup27 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue14_2_0_batch).1).2).2))
#print axioms case2PortValue14_2_2

theorem case2PortKey14_2_2 : decide (((14,⟨1,0,1,2,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem27)
#print axioms case2PortKey14_2_2

theorem case2PortValue14_2_3 : case2RowOk ((14,⟨1,0,1,2,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 14 case2BEntry30 case2PortBLookup30 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue14_2_0_batch).2).1).1))
#print axioms case2PortValue14_2_3

theorem case2PortKey14_2_3 : decide (((14,⟨1,0,1,2,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem30)
#print axioms case2PortKey14_2_3

theorem case2PortValue14_2_4 : case2RowOk ((14,⟨1,0,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 14 case2BEntry35 case2PortBLookup35 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue14_2_0_batch).2).1).2))
#print axioms case2PortValue14_2_4

theorem case2PortKey14_2_4 : decide (((14,⟨1,0,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem35)
#print axioms case2PortKey14_2_4

theorem case2PortValue14_2_5 : case2RowOk ((14,⟨1,0,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 14 case2BEntry36 case2PortBLookup36 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue14_2_0_batch).2).2).1))
#print axioms case2PortValue14_2_5

theorem case2PortKey14_2_5 : decide (((14,⟨1,0,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem36)
#print axioms case2PortKey14_2_5

theorem case2PortValue14_2_6 : case2RowOk ((14,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 14 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue14_2_0_batch).2).2).2))
#print axioms case2PortValue14_2_6

theorem case2PortKey14_2_6 : decide (((14,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey14_2_6

theorem case2PortValues14Part2 : case2R14Part2.all case2RowOk = true := by
  simp only [case2R14Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue14_2_0, case2PortValue14_2_1, case2PortValue14_2_2, case2PortValue14_2_3, case2PortValue14_2_4, case2PortValue14_2_5, case2PortValue14_2_6]
#print axioms case2PortValues14Part2

theorem case2PortKeys14Part2 : case2R14Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R14Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey14_2_0, case2PortKey14_2_1, case2PortKey14_2_2, case2PortKey14_2_3, case2PortKey14_2_4, case2PortKey14_2_5, case2PortKey14_2_6, True.intro⟩
#print axioms case2PortKeys14Part2

theorem case2PortValues14 : case2R14.all case2RowOk = true := by
  simp only [case2R14, List.all_append, Bool.true_and, case2PortValues14Part0, case2PortValues14Part1, case2PortValues14Part2]
#print axioms case2PortValues14

theorem case2PortKeys14 : case2R14.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R14, List.all_append, Bool.true_and, case2PortKeys14Part0, case2PortKeys14Part1, case2PortKeys14Part2]
#print axioms case2PortKeys14

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue15_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 15) case2BEntry0.2) && (sparseRow (case2LookupBlock case2BlockCache 15) case2BEntry1.2)) && ((sparseRow (case2LookupBlock case2BlockCache 15) case2BEntry2.2) && (sparseRow (case2LookupBlock case2BlockCache 15) case2BEntry3.2))) && (((sparseRow (case2LookupBlock case2BlockCache 15) case2BEntry4.2) && (sparseRow (case2LookupBlock case2BlockCache 15) case2BEntry9.2)) && ((sparseRow (case2LookupBlock case2BlockCache 15) case2BEntry10.2) && (sparseRow (case2LookupBlock case2BlockCache 15) case2BEntry11.2)))) = true := by decide +kernel

theorem case2PortValue15_0_0 : case2RowOk ((15,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 15 case2BEntry0 case2PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue15_0_0_batch).1).1).1))
#print axioms case2PortValue15_0_0

theorem case2PortKey15_0_0 : decide (((15,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey15_0_0

theorem case2PortValue15_0_1 : case2RowOk ((15,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 15 case2BEntry1 case2PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue15_0_0_batch).1).1).2))
#print axioms case2PortValue15_0_1

theorem case2PortKey15_0_1 : decide (((15,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey15_0_1

theorem case2PortValue15_0_2 : case2RowOk ((15,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 15 case2BEntry2 case2PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue15_0_0_batch).1).2).1))
#print axioms case2PortValue15_0_2

theorem case2PortKey15_0_2 : decide (((15,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem2)
#print axioms case2PortKey15_0_2

theorem case2PortValue15_0_3 : case2RowOk ((15,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 15 case2BEntry3 case2PortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue15_0_0_batch).1).2).2))
#print axioms case2PortValue15_0_3

theorem case2PortKey15_0_3 : decide (((15,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem3)
#print axioms case2PortKey15_0_3

theorem case2PortValue15_0_4 : case2RowOk ((15,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 15 case2BEntry4 case2PortBLookup4 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue15_0_0_batch).2).1).1))
#print axioms case2PortValue15_0_4

theorem case2PortKey15_0_4 : decide (((15,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem4)
#print axioms case2PortKey15_0_4

theorem case2PortValue15_0_5 : case2RowOk ((15,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 15 case2BEntry9 case2PortBLookup9 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue15_0_0_batch).2).1).2))
#print axioms case2PortValue15_0_5

theorem case2PortKey15_0_5 : decide (((15,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem9)
#print axioms case2PortKey15_0_5

theorem case2PortValue15_0_6 : case2RowOk ((15,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 15 case2BEntry10 case2PortBLookup10 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue15_0_0_batch).2).2).1))
#print axioms case2PortValue15_0_6

theorem case2PortKey15_0_6 : decide (((15,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem10)
#print axioms case2PortKey15_0_6

theorem case2PortValue15_0_7 : case2RowOk ((15,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 15 case2BEntry11 case2PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue15_0_0_batch).2).2).2))
#print axioms case2PortValue15_0_7

theorem case2PortKey15_0_7 : decide (((15,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem11)
#print axioms case2PortKey15_0_7

theorem case2PortValues15Part0 : case2R15Part0.all case2RowOk = true := by
  simp only [case2R15Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue15_0_0, case2PortValue15_0_1, case2PortValue15_0_2, case2PortValue15_0_3, case2PortValue15_0_4, case2PortValue15_0_5, case2PortValue15_0_6, case2PortValue15_0_7]
#print axioms case2PortValues15Part0

theorem case2PortKeys15Part0 : case2R15Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R15Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey15_0_0, case2PortKey15_0_1, case2PortKey15_0_2, case2PortKey15_0_3, case2PortKey15_0_4, case2PortKey15_0_5, case2PortKey15_0_6, case2PortKey15_0_7, True.intro⟩
#print axioms case2PortKeys15Part0

private theorem case2PortValue15_1_0_batch :
    ((sparseRow (case2LookupBlock case2BlockCache 15) case2BEntry16.2) && ((sparseRow (case2LookupBlock case2BlockCache 15) case2BEntry51.2) && (sparseRow (case2LookupBlock case2BlockCache 15) case2BEntry52.2))) = true := by decide +kernel

theorem case2PortValue15_1_0 : case2RowOk ((15,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 15 case2BEntry16 case2PortBLookup16 (decide_eq_true (sparseRow_zero (sparseRow_split case2PortValue15_1_0_batch).1))
#print axioms case2PortValue15_1_0

theorem case2PortKey15_1_0 : decide (((15,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem16)
#print axioms case2PortKey15_1_0

theorem case2PortValue15_1_1 : case2RowOk ((15,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 15 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue15_1_0_batch).2).1))
#print axioms case2PortValue15_1_1

theorem case2PortKey15_1_1 : decide (((15,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey15_1_1

theorem case2PortValue15_1_2 : case2RowOk ((15,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 15 case2BEntry52 case2PortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue15_1_0_batch).2).2))
#print axioms case2PortValue15_1_2

theorem case2PortKey15_1_2 : decide (((15,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey15_1_2

theorem case2PortValues15Part1 : case2R15Part1.all case2RowOk = true := by
  simp only [case2R15Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue15_1_0, case2PortValue15_1_1, case2PortValue15_1_2]
#print axioms case2PortValues15Part1

theorem case2PortKeys15Part1 : case2R15Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R15Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey15_1_0, case2PortKey15_1_1, case2PortKey15_1_2, True.intro⟩
#print axioms case2PortKeys15Part1

theorem case2PortValues15 : case2R15.all case2RowOk = true := by
  simp only [case2R15, List.all_append, Bool.true_and, case2PortValues15Part0, case2PortValues15Part1]
#print axioms case2PortValues15

theorem case2PortKeys15 : case2R15.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R15, List.all_append, Bool.true_and, case2PortKeys15Part0, case2PortKeys15Part1]
#print axioms case2PortKeys15

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue16_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 16) case2BEntry0.2) && (sparseRow (case2LookupBlock case2BlockCache 16) case2BEntry1.2)) && ((sparseRow (case2LookupBlock case2BlockCache 16) case2BEntry2.2) && (sparseRow (case2LookupBlock case2BlockCache 16) case2BEntry9.2))) && (((sparseRow (case2LookupBlock case2BlockCache 16) case2BEntry51.2) && (sparseRow (case2LookupBlock case2BlockCache 16) case2BEntry52.2)) && ((sparseRow (case2LookupBlock case2BlockCache 16) case2BEntry53.2) && (sparseRow (case2LookupBlock case2BlockCache 16) case2BEntry54.2)))) = true := by decide +kernel

theorem case2PortValue16_0_0 : case2RowOk ((16,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 16 case2BEntry0 case2PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue16_0_0_batch).1).1).1))
#print axioms case2PortValue16_0_0

theorem case2PortKey16_0_0 : decide (((16,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey16_0_0

theorem case2PortValue16_0_1 : case2RowOk ((16,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 16 case2BEntry1 case2PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue16_0_0_batch).1).1).2))
#print axioms case2PortValue16_0_1

theorem case2PortKey16_0_1 : decide (((16,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey16_0_1

theorem case2PortValue16_0_2 : case2RowOk ((16,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 16 case2BEntry2 case2PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue16_0_0_batch).1).2).1))
#print axioms case2PortValue16_0_2

theorem case2PortKey16_0_2 : decide (((16,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem2)
#print axioms case2PortKey16_0_2

theorem case2PortValue16_0_3 : case2RowOk ((16,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 16 case2BEntry9 case2PortBLookup9 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue16_0_0_batch).1).2).2))
#print axioms case2PortValue16_0_3

theorem case2PortKey16_0_3 : decide (((16,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem9)
#print axioms case2PortKey16_0_3

theorem case2PortValue16_0_4 : case2RowOk ((16,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 16 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue16_0_0_batch).2).1).1))
#print axioms case2PortValue16_0_4

theorem case2PortKey16_0_4 : decide (((16,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey16_0_4

theorem case2PortValue16_0_5 : case2RowOk ((16,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 16 case2BEntry52 case2PortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue16_0_0_batch).2).1).2))
#print axioms case2PortValue16_0_5

theorem case2PortKey16_0_5 : decide (((16,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey16_0_5

theorem case2PortValue16_0_6 : case2RowOk ((16,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 16 case2BEntry53 case2PortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue16_0_0_batch).2).2).1))
#print axioms case2PortValue16_0_6

theorem case2PortKey16_0_6 : decide (((16,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey16_0_6

theorem case2PortValue16_0_7 : case2RowOk ((16,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 16 case2BEntry54 case2PortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue16_0_0_batch).2).2).2))
#print axioms case2PortValue16_0_7

theorem case2PortKey16_0_7 : decide (((16,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey16_0_7

theorem case2PortValues16Part0 : case2R16Part0.all case2RowOk = true := by
  simp only [case2R16Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue16_0_0, case2PortValue16_0_1, case2PortValue16_0_2, case2PortValue16_0_3, case2PortValue16_0_4, case2PortValue16_0_5, case2PortValue16_0_6, case2PortValue16_0_7]
#print axioms case2PortValues16Part0

theorem case2PortKeys16Part0 : case2R16Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R16Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey16_0_0, case2PortKey16_0_1, case2PortKey16_0_2, case2PortKey16_0_3, case2PortKey16_0_4, case2PortKey16_0_5, case2PortKey16_0_6, case2PortKey16_0_7, True.intro⟩
#print axioms case2PortKeys16Part0

theorem case2PortValues16 : case2R16.all case2RowOk = true := case2PortValues16Part0
#print axioms case2PortValues16

theorem case2PortKeys16 : case2R16.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys16Part0
#print axioms case2PortKeys16

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue17_0_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 17) case2BEntry0.2) && ((sparseRow (case2LookupBlock case2BlockCache 17) case2BEntry51.2) && (sparseRow (case2LookupBlock case2BlockCache 17) case2BEntry52.2))) && (((sparseRow (case2LookupBlock case2BlockCache 17) case2BEntry53.2) && (sparseRow (case2LookupBlock case2BlockCache 17) case2BEntry55.2)) && ((sparseRow (case2LookupBlock case2BlockCache 17) case2BEntry54.2) && (sparseRow (case2LookupBlock case2BlockCache 17) case2BEntry56.2)))) = true := by decide +kernel

theorem case2PortValue17_0_0 : case2RowOk ((17,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 17 case2BEntry0 case2PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue17_0_0_batch).1).1))
#print axioms case2PortValue17_0_0

theorem case2PortKey17_0_0 : decide (((17,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey17_0_0

theorem case2PortValue17_0_1 : case2RowOk ((17,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 17 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue17_0_0_batch).1).2).1))
#print axioms case2PortValue17_0_1

theorem case2PortKey17_0_1 : decide (((17,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey17_0_1

theorem case2PortValue17_0_2 : case2RowOk ((17,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 17 case2BEntry52 case2PortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue17_0_0_batch).1).2).2))
#print axioms case2PortValue17_0_2

theorem case2PortKey17_0_2 : decide (((17,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey17_0_2

theorem case2PortValue17_0_3 : case2RowOk ((17,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 17 case2BEntry53 case2PortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue17_0_0_batch).2).1).1))
#print axioms case2PortValue17_0_3

theorem case2PortKey17_0_3 : decide (((17,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey17_0_3

theorem case2PortValue17_0_4 : case2RowOk ((17,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 17 case2BEntry55 case2PortBLookup55 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue17_0_0_batch).2).1).2))
#print axioms case2PortValue17_0_4

theorem case2PortKey17_0_4 : decide (((17,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem55)
#print axioms case2PortKey17_0_4

theorem case2PortValue17_0_5 : case2RowOk ((17,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 17 case2BEntry54 case2PortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue17_0_0_batch).2).2).1))
#print axioms case2PortValue17_0_5

theorem case2PortKey17_0_5 : decide (((17,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey17_0_5

theorem case2PortValue17_0_6 : case2RowOk ((17,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 17 case2BEntry56 case2PortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue17_0_0_batch).2).2).2))
#print axioms case2PortValue17_0_6

theorem case2PortKey17_0_6 : decide (((17,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem56)
#print axioms case2PortKey17_0_6

theorem case2PortValues17Part0 : case2R17Part0.all case2RowOk = true := by
  simp only [case2R17Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue17_0_0, case2PortValue17_0_1, case2PortValue17_0_2, case2PortValue17_0_3, case2PortValue17_0_4, case2PortValue17_0_5, case2PortValue17_0_6]
#print axioms case2PortValues17Part0

theorem case2PortKeys17Part0 : case2R17Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R17Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey17_0_0, case2PortKey17_0_1, case2PortKey17_0_2, case2PortKey17_0_3, case2PortKey17_0_4, case2PortKey17_0_5, case2PortKey17_0_6, True.intro⟩
#print axioms case2PortKeys17Part0

theorem case2PortValues17 : case2R17.all case2RowOk = true := case2PortValues17Part0
#print axioms case2PortValues17

theorem case2PortKeys17 : case2R17.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys17Part0
#print axioms case2PortKeys17

end Conjectures.Erdos.P931.FourThree
