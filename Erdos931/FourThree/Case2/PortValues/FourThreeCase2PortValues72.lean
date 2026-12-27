module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue72_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 72) case2BEntry102.2) && (sparseRow (case2LookupBlock case2BlockCache 72) case2BEntry103.2)) && ((sparseRow (case2LookupBlock case2BlockCache 72) case2BEntry104.2) && (sparseRow (case2LookupBlock case2BlockCache 72) case2BEntry105.2))) && (((sparseRow (case2LookupBlock case2BlockCache 72) case2BEntry111.2) && (sparseRow (case2LookupBlock case2BlockCache 72) case2BEntry112.2)) && ((sparseRow (case2LookupBlock case2BlockCache 72) case2BEntry153.2) && (sparseRow (case2LookupBlock case2BlockCache 72) case2BEntry154.2)))) = true := by decide +kernel

theorem case2PortValue72_0_0 : case2RowOk ((72,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 72 case2BEntry102 case2PortBLookup102 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue72_0_0_batch).1).1).1))
#print axioms case2PortValue72_0_0

theorem case2PortKey72_0_0 : decide (((72,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey72_0_0

theorem case2PortValue72_0_1 : case2RowOk ((72,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 72 case2BEntry103 case2PortBLookup103 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue72_0_0_batch).1).1).2))
#print axioms case2PortValue72_0_1

theorem case2PortKey72_0_1 : decide (((72,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey72_0_1

theorem case2PortValue72_0_2 : case2RowOk ((72,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 72 case2BEntry104 case2PortBLookup104 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue72_0_0_batch).1).2).1))
#print axioms case2PortValue72_0_2

theorem case2PortKey72_0_2 : decide (((72,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey72_0_2

theorem case2PortValue72_0_3 : case2RowOk ((72,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 72 case2BEntry105 case2PortBLookup105 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue72_0_0_batch).1).2).2))
#print axioms case2PortValue72_0_3

theorem case2PortKey72_0_3 : decide (((72,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem105)
#print axioms case2PortKey72_0_3

theorem case2PortValue72_0_4 : case2RowOk ((72,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 72 case2BEntry111 case2PortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue72_0_0_batch).2).1).1))
#print axioms case2PortValue72_0_4

theorem case2PortKey72_0_4 : decide (((72,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem111)
#print axioms case2PortKey72_0_4

theorem case2PortValue72_0_5 : case2RowOk ((72,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 72 case2BEntry112 case2PortBLookup112 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue72_0_0_batch).2).1).2))
#print axioms case2PortValue72_0_5

theorem case2PortKey72_0_5 : decide (((72,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem112)
#print axioms case2PortKey72_0_5

theorem case2PortValue72_0_6 : case2RowOk ((72,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 72 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue72_0_0_batch).2).2).1))
#print axioms case2PortValue72_0_6

theorem case2PortKey72_0_6 : decide (((72,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey72_0_6

theorem case2PortValue72_0_7 : case2RowOk ((72,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 72 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue72_0_0_batch).2).2).2))
#print axioms case2PortValue72_0_7

theorem case2PortKey72_0_7 : decide (((72,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey72_0_7

theorem case2PortValues72Part0 : case2R72Part0.all case2RowOk = true := by
  simp only [case2R72Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue72_0_0, case2PortValue72_0_1, case2PortValue72_0_2, case2PortValue72_0_3, case2PortValue72_0_4, case2PortValue72_0_5, case2PortValue72_0_6, case2PortValue72_0_7]
#print axioms case2PortValues72Part0

theorem case2PortKeys72Part0 : case2R72Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R72Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey72_0_0, case2PortKey72_0_1, case2PortKey72_0_2, case2PortKey72_0_3, case2PortKey72_0_4, case2PortKey72_0_5, case2PortKey72_0_6, case2PortKey72_0_7, True.intro⟩
#print axioms case2PortKeys72Part0

private theorem case2PortValue72_1_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 72) case2BEntry155.2) && (sparseRow (case2LookupBlock case2BlockCache 72) case2BEntry157.2)) && ((sparseRow (case2LookupBlock case2BlockCache 72) case2BEntry156.2) && (sparseRow (case2LookupBlock case2BlockCache 72) case2BEntry158.2))) = true := by decide +kernel

theorem case2PortValue72_1_0 : case2RowOk ((72,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 72 case2BEntry155 case2PortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue72_1_0_batch).1).1))
#print axioms case2PortValue72_1_0

theorem case2PortKey72_1_0 : decide (((72,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey72_1_0

theorem case2PortValue72_1_1 : case2RowOk ((72,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 72 case2BEntry157 case2PortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue72_1_0_batch).1).2))
#print axioms case2PortValue72_1_1

theorem case2PortKey72_1_1 : decide (((72,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey72_1_1

theorem case2PortValue72_1_2 : case2RowOk ((72,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 72 case2BEntry156 case2PortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue72_1_0_batch).2).1))
#print axioms case2PortValue72_1_2

theorem case2PortKey72_1_2 : decide (((72,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey72_1_2

theorem case2PortValue72_1_3 : case2RowOk ((72,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 72 case2BEntry158 case2PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue72_1_0_batch).2).2))
#print axioms case2PortValue72_1_3

theorem case2PortKey72_1_3 : decide (((72,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey72_1_3

theorem case2PortValues72Part1 : case2R72Part1.all case2RowOk = true := by
  simp only [case2R72Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue72_1_0, case2PortValue72_1_1, case2PortValue72_1_2, case2PortValue72_1_3]
#print axioms case2PortValues72Part1

theorem case2PortKeys72Part1 : case2R72Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R72Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey72_1_0, case2PortKey72_1_1, case2PortKey72_1_2, case2PortKey72_1_3, True.intro⟩
#print axioms case2PortKeys72Part1

theorem case2PortValues72 : case2R72.all case2RowOk = true := by
  simp only [case2R72, List.all_append, Bool.true_and, case2PortValues72Part0, case2PortValues72Part1]
#print axioms case2PortValues72

theorem case2PortKeys72 : case2R72.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R72, List.all_append, Bool.true_and, case2PortKeys72Part0, case2PortKeys72Part1]
#print axioms case2PortKeys72

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue73_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 73) case2BEntry102.2) && (sparseRow (case2LookupBlock case2BlockCache 73) case2BEntry103.2)) && ((sparseRow (case2LookupBlock case2BlockCache 73) case2BEntry153.2) && (sparseRow (case2LookupBlock case2BlockCache 73) case2BEntry154.2))) && (((sparseRow (case2LookupBlock case2BlockCache 73) case2BEntry155.2) && (sparseRow (case2LookupBlock case2BlockCache 73) case2BEntry157.2)) && ((sparseRow (case2LookupBlock case2BlockCache 73) case2BEntry160.2) && (sparseRow (case2LookupBlock case2BlockCache 73) case2BEntry156.2)))) = true := by decide +kernel

theorem case2PortValue73_0_0 : case2RowOk ((73,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 73 case2BEntry102 case2PortBLookup102 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue73_0_0_batch).1).1).1))
#print axioms case2PortValue73_0_0

theorem case2PortKey73_0_0 : decide (((73,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey73_0_0

theorem case2PortValue73_0_1 : case2RowOk ((73,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 73 case2BEntry103 case2PortBLookup103 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue73_0_0_batch).1).1).2))
#print axioms case2PortValue73_0_1

theorem case2PortKey73_0_1 : decide (((73,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey73_0_1

theorem case2PortValue73_0_2 : case2RowOk ((73,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 73 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue73_0_0_batch).1).2).1))
#print axioms case2PortValue73_0_2

theorem case2PortKey73_0_2 : decide (((73,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey73_0_2

theorem case2PortValue73_0_3 : case2RowOk ((73,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 73 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue73_0_0_batch).1).2).2))
#print axioms case2PortValue73_0_3

theorem case2PortKey73_0_3 : decide (((73,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey73_0_3

theorem case2PortValue73_0_4 : case2RowOk ((73,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 73 case2BEntry155 case2PortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue73_0_0_batch).2).1).1))
#print axioms case2PortValue73_0_4

theorem case2PortKey73_0_4 : decide (((73,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey73_0_4

theorem case2PortValue73_0_5 : case2RowOk ((73,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 73 case2BEntry157 case2PortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue73_0_0_batch).2).1).2))
#print axioms case2PortValue73_0_5

theorem case2PortKey73_0_5 : decide (((73,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey73_0_5

theorem case2PortValue73_0_6 : case2RowOk ((73,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 73 case2BEntry160 case2PortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue73_0_0_batch).2).2).1))
#print axioms case2PortValue73_0_6

theorem case2PortKey73_0_6 : decide (((73,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem160)
#print axioms case2PortKey73_0_6

theorem case2PortValue73_0_7 : case2RowOk ((73,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 73 case2BEntry156 case2PortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue73_0_0_batch).2).2).2))
#print axioms case2PortValue73_0_7

theorem case2PortKey73_0_7 : decide (((73,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey73_0_7

theorem case2PortValues73Part0 : case2R73Part0.all case2RowOk = true := by
  simp only [case2R73Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue73_0_0, case2PortValue73_0_1, case2PortValue73_0_2, case2PortValue73_0_3, case2PortValue73_0_4, case2PortValue73_0_5, case2PortValue73_0_6, case2PortValue73_0_7]
#print axioms case2PortValues73Part0

theorem case2PortKeys73Part0 : case2R73Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R73Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey73_0_0, case2PortKey73_0_1, case2PortKey73_0_2, case2PortKey73_0_3, case2PortKey73_0_4, case2PortKey73_0_5, case2PortKey73_0_6, case2PortKey73_0_7, True.intro⟩
#print axioms case2PortKeys73Part0

private theorem case2PortValue73_1_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 73) case2BEntry158.2) && (sparseRow (case2LookupBlock case2BlockCache 73) case2BEntry161.2)) && ((sparseRow (case2LookupBlock case2BlockCache 73) case2BEntry162.2) && (sparseRow (case2LookupBlock case2BlockCache 73) case2BEntry159.2))) = true := by decide +kernel

theorem case2PortValue73_1_0 : case2RowOk ((73,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 73 case2BEntry158 case2PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue73_1_0_batch).1).1))
#print axioms case2PortValue73_1_0

theorem case2PortKey73_1_0 : decide (((73,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey73_1_0

theorem case2PortValue73_1_1 : case2RowOk ((73,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 73 case2BEntry161 case2PortBLookup161 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue73_1_0_batch).1).2))
#print axioms case2PortValue73_1_1

theorem case2PortKey73_1_1 : decide (((73,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem161)
#print axioms case2PortKey73_1_1

theorem case2PortValue73_1_2 : case2RowOk ((73,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 73 case2BEntry162 case2PortBLookup162 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue73_1_0_batch).2).1))
#print axioms case2PortValue73_1_2

theorem case2PortKey73_1_2 : decide (((73,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem162)
#print axioms case2PortKey73_1_2

theorem case2PortValue73_1_3 : case2RowOk ((73,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 73 case2BEntry159 case2PortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue73_1_0_batch).2).2))
#print axioms case2PortValue73_1_3

theorem case2PortKey73_1_3 : decide (((73,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem159)
#print axioms case2PortKey73_1_3

theorem case2PortValues73Part1 : case2R73Part1.all case2RowOk = true := by
  simp only [case2R73Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue73_1_0, case2PortValue73_1_1, case2PortValue73_1_2, case2PortValue73_1_3]
#print axioms case2PortValues73Part1

theorem case2PortKeys73Part1 : case2R73Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R73Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey73_1_0, case2PortKey73_1_1, case2PortKey73_1_2, case2PortKey73_1_3, True.intro⟩
#print axioms case2PortKeys73Part1

theorem case2PortValues73 : case2R73.all case2RowOk = true := by
  simp only [case2R73, List.all_append, Bool.true_and, case2PortValues73Part0, case2PortValues73Part1]
#print axioms case2PortValues73

theorem case2PortKeys73 : case2R73.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R73, List.all_append, Bool.true_and, case2PortKeys73Part0, case2PortKeys73Part1]
#print axioms case2PortKeys73

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue74_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 74) case2BEntry153.2) && (sparseRow (case2LookupBlock case2BlockCache 74) case2BEntry154.2)) && ((sparseRow (case2LookupBlock case2BlockCache 74) case2BEntry155.2) && (sparseRow (case2LookupBlock case2BlockCache 74) case2BEntry157.2))) && (((sparseRow (case2LookupBlock case2BlockCache 74) case2BEntry160.2) && (sparseRow (case2LookupBlock case2BlockCache 74) case2BEntry164.2)) && ((sparseRow (case2LookupBlock case2BlockCache 74) case2BEntry156.2) && (sparseRow (case2LookupBlock case2BlockCache 74) case2BEntry158.2)))) = true := by decide +kernel

theorem case2PortValue74_0_0 : case2RowOk ((74,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 74 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue74_0_0_batch).1).1).1))
#print axioms case2PortValue74_0_0

theorem case2PortKey74_0_0 : decide (((74,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey74_0_0

theorem case2PortValue74_0_1 : case2RowOk ((74,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 74 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue74_0_0_batch).1).1).2))
#print axioms case2PortValue74_0_1

theorem case2PortKey74_0_1 : decide (((74,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey74_0_1

theorem case2PortValue74_0_2 : case2RowOk ((74,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 74 case2BEntry155 case2PortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue74_0_0_batch).1).2).1))
#print axioms case2PortValue74_0_2

theorem case2PortKey74_0_2 : decide (((74,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey74_0_2

theorem case2PortValue74_0_3 : case2RowOk ((74,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 74 case2BEntry157 case2PortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue74_0_0_batch).1).2).2))
#print axioms case2PortValue74_0_3

theorem case2PortKey74_0_3 : decide (((74,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey74_0_3

theorem case2PortValue74_0_4 : case2RowOk ((74,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 74 case2BEntry160 case2PortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue74_0_0_batch).2).1).1))
#print axioms case2PortValue74_0_4

theorem case2PortKey74_0_4 : decide (((74,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem160)
#print axioms case2PortKey74_0_4

theorem case2PortValue74_0_5 : case2RowOk ((74,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 74 case2BEntry164 case2PortBLookup164 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue74_0_0_batch).2).1).2))
#print axioms case2PortValue74_0_5

theorem case2PortKey74_0_5 : decide (((74,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem164)
#print axioms case2PortKey74_0_5

theorem case2PortValue74_0_6 : case2RowOk ((74,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 74 case2BEntry156 case2PortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue74_0_0_batch).2).2).1))
#print axioms case2PortValue74_0_6

theorem case2PortKey74_0_6 : decide (((74,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey74_0_6

theorem case2PortValue74_0_7 : case2RowOk ((74,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 74 case2BEntry158 case2PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue74_0_0_batch).2).2).2))
#print axioms case2PortValue74_0_7

theorem case2PortKey74_0_7 : decide (((74,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey74_0_7

theorem case2PortValues74Part0 : case2R74Part0.all case2RowOk = true := by
  simp only [case2R74Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue74_0_0, case2PortValue74_0_1, case2PortValue74_0_2, case2PortValue74_0_3, case2PortValue74_0_4, case2PortValue74_0_5, case2PortValue74_0_6, case2PortValue74_0_7]
#print axioms case2PortValues74Part0

theorem case2PortKeys74Part0 : case2R74Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R74Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey74_0_0, case2PortKey74_0_1, case2PortKey74_0_2, case2PortKey74_0_3, case2PortKey74_0_4, case2PortKey74_0_5, case2PortKey74_0_6, case2PortKey74_0_7, True.intro⟩
#print axioms case2PortKeys74Part0

private theorem case2PortValue74_1_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 74) case2BEntry161.2) && ((sparseRow (case2LookupBlock case2BlockCache 74) case2BEntry165.2) && (sparseRow (case2LookupBlock case2BlockCache 74) case2BEntry162.2))) && ((sparseRow (case2LookupBlock case2BlockCache 74) case2BEntry166.2) && ((sparseRow (case2LookupBlock case2BlockCache 74) case2BEntry159.2) && (sparseRow (case2LookupBlock case2BlockCache 74) case2BEntry163.2)))) = true := by decide +kernel

theorem case2PortValue74_1_0 : case2RowOk ((74,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 74 case2BEntry161 case2PortBLookup161 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue74_1_0_batch).1).1))
#print axioms case2PortValue74_1_0

theorem case2PortKey74_1_0 : decide (((74,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem161)
#print axioms case2PortKey74_1_0

theorem case2PortValue74_1_1 : case2RowOk ((74,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 74 case2BEntry165 case2PortBLookup165 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue74_1_0_batch).1).2).1))
#print axioms case2PortValue74_1_1

theorem case2PortKey74_1_1 : decide (((74,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem165)
#print axioms case2PortKey74_1_1

theorem case2PortValue74_1_2 : case2RowOk ((74,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 74 case2BEntry162 case2PortBLookup162 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue74_1_0_batch).1).2).2))
#print axioms case2PortValue74_1_2

theorem case2PortKey74_1_2 : decide (((74,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem162)
#print axioms case2PortKey74_1_2

theorem case2PortValue74_1_3 : case2RowOk ((74,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 74 case2BEntry166 case2PortBLookup166 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue74_1_0_batch).2).1))
#print axioms case2PortValue74_1_3

theorem case2PortKey74_1_3 : decide (((74,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem166)
#print axioms case2PortKey74_1_3

theorem case2PortValue74_1_4 : case2RowOk ((74,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 74 case2BEntry159 case2PortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue74_1_0_batch).2).2).1))
#print axioms case2PortValue74_1_4

theorem case2PortKey74_1_4 : decide (((74,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem159)
#print axioms case2PortKey74_1_4

theorem case2PortValue74_1_5 : case2RowOk ((74,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 74 case2BEntry163 case2PortBLookup163 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue74_1_0_batch).2).2).2))
#print axioms case2PortValue74_1_5

theorem case2PortKey74_1_5 : decide (((74,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem163)
#print axioms case2PortKey74_1_5

theorem case2PortValues74Part1 : case2R74Part1.all case2RowOk = true := by
  simp only [case2R74Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue74_1_0, case2PortValue74_1_1, case2PortValue74_1_2, case2PortValue74_1_3, case2PortValue74_1_4, case2PortValue74_1_5]
#print axioms case2PortValues74Part1

theorem case2PortKeys74Part1 : case2R74Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R74Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey74_1_0, case2PortKey74_1_1, case2PortKey74_1_2, case2PortKey74_1_3, case2PortKey74_1_4, case2PortKey74_1_5, True.intro⟩
#print axioms case2PortKeys74Part1

theorem case2PortValues74 : case2R74.all case2RowOk = true := by
  simp only [case2R74, List.all_append, Bool.true_and, case2PortValues74Part0, case2PortValues74Part1]
#print axioms case2PortValues74

theorem case2PortKeys74 : case2R74.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R74, List.all_append, Bool.true_and, case2PortKeys74Part0, case2PortKeys74Part1]
#print axioms case2PortKeys74

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue75_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 75) case2BEntry153.2) && (sparseRow (case2LookupBlock case2BlockCache 75) case2BEntry154.2)) && ((sparseRow (case2LookupBlock case2BlockCache 75) case2BEntry155.2) && (sparseRow (case2LookupBlock case2BlockCache 75) case2BEntry157.2))) && (((sparseRow (case2LookupBlock case2BlockCache 75) case2BEntry160.2) && (sparseRow (case2LookupBlock case2BlockCache 75) case2BEntry164.2)) && ((sparseRow (case2LookupBlock case2BlockCache 75) case2BEntry169.2) && (sparseRow (case2LookupBlock case2BlockCache 75) case2BEntry156.2)))) = true := by decide +kernel

theorem case2PortValue75_0_0 : case2RowOk ((75,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 75 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue75_0_0_batch).1).1).1))
#print axioms case2PortValue75_0_0

theorem case2PortKey75_0_0 : decide (((75,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey75_0_0

theorem case2PortValue75_0_1 : case2RowOk ((75,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 75 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue75_0_0_batch).1).1).2))
#print axioms case2PortValue75_0_1

theorem case2PortKey75_0_1 : decide (((75,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey75_0_1

theorem case2PortValue75_0_2 : case2RowOk ((75,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 75 case2BEntry155 case2PortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue75_0_0_batch).1).2).1))
#print axioms case2PortValue75_0_2

theorem case2PortKey75_0_2 : decide (((75,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey75_0_2

theorem case2PortValue75_0_3 : case2RowOk ((75,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 75 case2BEntry157 case2PortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue75_0_0_batch).1).2).2))
#print axioms case2PortValue75_0_3

theorem case2PortKey75_0_3 : decide (((75,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey75_0_3

theorem case2PortValue75_0_4 : case2RowOk ((75,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 75 case2BEntry160 case2PortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue75_0_0_batch).2).1).1))
#print axioms case2PortValue75_0_4

theorem case2PortKey75_0_4 : decide (((75,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem160)
#print axioms case2PortKey75_0_4

theorem case2PortValue75_0_5 : case2RowOk ((75,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 75 case2BEntry164 case2PortBLookup164 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue75_0_0_batch).2).1).2))
#print axioms case2PortValue75_0_5

theorem case2PortKey75_0_5 : decide (((75,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem164)
#print axioms case2PortKey75_0_5

theorem case2PortValue75_0_6 : case2RowOk ((75,⟨3,1,1,1,6,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 75 case2BEntry169 case2PortBLookup169 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue75_0_0_batch).2).2).1))
#print axioms case2PortValue75_0_6

theorem case2PortKey75_0_6 : decide (((75,⟨3,1,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem169)
#print axioms case2PortKey75_0_6

theorem case2PortValue75_0_7 : case2RowOk ((75,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 75 case2BEntry156 case2PortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue75_0_0_batch).2).2).2))
#print axioms case2PortValue75_0_7

theorem case2PortKey75_0_7 : decide (((75,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey75_0_7

theorem case2PortValues75Part0 : case2R75Part0.all case2RowOk = true := by
  simp only [case2R75Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue75_0_0, case2PortValue75_0_1, case2PortValue75_0_2, case2PortValue75_0_3, case2PortValue75_0_4, case2PortValue75_0_5, case2PortValue75_0_6, case2PortValue75_0_7]
#print axioms case2PortValues75Part0

theorem case2PortKeys75Part0 : case2R75Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R75Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey75_0_0, case2PortKey75_0_1, case2PortKey75_0_2, case2PortKey75_0_3, case2PortKey75_0_4, case2PortKey75_0_5, case2PortKey75_0_6, case2PortKey75_0_7, True.intro⟩
#print axioms case2PortKeys75Part0

private theorem case2PortValue75_1_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 75) case2BEntry158.2) && (sparseRow (case2LookupBlock case2BlockCache 75) case2BEntry161.2)) && ((sparseRow (case2LookupBlock case2BlockCache 75) case2BEntry165.2) && (sparseRow (case2LookupBlock case2BlockCache 75) case2BEntry170.2))) && (((sparseRow (case2LookupBlock case2BlockCache 75) case2BEntry162.2) && (sparseRow (case2LookupBlock case2BlockCache 75) case2BEntry166.2)) && ((sparseRow (case2LookupBlock case2BlockCache 75) case2BEntry171.2) && (sparseRow (case2LookupBlock case2BlockCache 75) case2BEntry172.2)))) = true := by decide +kernel

theorem case2PortValue75_1_0 : case2RowOk ((75,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 75 case2BEntry158 case2PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue75_1_0_batch).1).1).1))
#print axioms case2PortValue75_1_0

theorem case2PortKey75_1_0 : decide (((75,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey75_1_0

theorem case2PortValue75_1_1 : case2RowOk ((75,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 75 case2BEntry161 case2PortBLookup161 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue75_1_0_batch).1).1).2))
#print axioms case2PortValue75_1_1

theorem case2PortKey75_1_1 : decide (((75,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem161)
#print axioms case2PortKey75_1_1

theorem case2PortValue75_1_2 : case2RowOk ((75,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 75 case2BEntry165 case2PortBLookup165 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue75_1_0_batch).1).2).1))
#print axioms case2PortValue75_1_2

theorem case2PortKey75_1_2 : decide (((75,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem165)
#print axioms case2PortKey75_1_2

theorem case2PortValue75_1_3 : case2RowOk ((75,⟨3,1,1,1,4,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 75 case2BEntry170 case2PortBLookup170 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue75_1_0_batch).1).2).2))
#print axioms case2PortValue75_1_3

theorem case2PortKey75_1_3 : decide (((75,⟨3,1,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem170)
#print axioms case2PortKey75_1_3

theorem case2PortValue75_1_4 : case2RowOk ((75,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 75 case2BEntry162 case2PortBLookup162 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue75_1_0_batch).2).1).1))
#print axioms case2PortValue75_1_4

theorem case2PortKey75_1_4 : decide (((75,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem162)
#print axioms case2PortKey75_1_4

theorem case2PortValue75_1_5 : case2RowOk ((75,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 75 case2BEntry166 case2PortBLookup166 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue75_1_0_batch).2).1).2))
#print axioms case2PortValue75_1_5

theorem case2PortKey75_1_5 : decide (((75,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem166)
#print axioms case2PortKey75_1_5

theorem case2PortValue75_1_6 : case2RowOk ((75,⟨3,1,1,1,2,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 75 case2BEntry171 case2PortBLookup171 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue75_1_0_batch).2).2).1))
#print axioms case2PortValue75_1_6

theorem case2PortKey75_1_6 : decide (((75,⟨3,1,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem171)
#print axioms case2PortKey75_1_6

theorem case2PortValue75_1_7 : case2RowOk ((75,⟨3,1,1,1,0,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 75 case2BEntry172 case2PortBLookup172 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue75_1_0_batch).2).2).2))
#print axioms case2PortValue75_1_7

theorem case2PortKey75_1_7 : decide (((75,⟨3,1,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem172)
#print axioms case2PortKey75_1_7

theorem case2PortValues75Part1 : case2R75Part1.all case2RowOk = true := by
  simp only [case2R75Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue75_1_0, case2PortValue75_1_1, case2PortValue75_1_2, case2PortValue75_1_3, case2PortValue75_1_4, case2PortValue75_1_5, case2PortValue75_1_6, case2PortValue75_1_7]
#print axioms case2PortValues75Part1

theorem case2PortKeys75Part1 : case2R75Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R75Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey75_1_0, case2PortKey75_1_1, case2PortKey75_1_2, case2PortKey75_1_3, case2PortKey75_1_4, case2PortKey75_1_5, case2PortKey75_1_6, case2PortKey75_1_7, True.intro⟩
#print axioms case2PortKeys75Part1

private theorem case2PortValue75_2_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 75) case2BEntry173.2) && ((sparseRow (case2LookupBlock case2BlockCache 75) case2BEntry181.2) && (sparseRow (case2LookupBlock case2BlockCache 75) case2BEntry159.2))) && ((sparseRow (case2LookupBlock case2BlockCache 75) case2BEntry163.2) && ((sparseRow (case2LookupBlock case2BlockCache 75) case2BEntry167.2) && (sparseRow (case2LookupBlock case2BlockCache 75) case2BEntry168.2)))) = true := by decide +kernel

theorem case2PortValue75_2_0 : case2RowOk ((75,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 75 case2BEntry173 case2PortBLookup173 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue75_2_0_batch).1).1))
#print axioms case2PortValue75_2_0

theorem case2PortKey75_2_0 : decide (((75,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem173)
#print axioms case2PortKey75_2_0

theorem case2PortValue75_2_1 : case2RowOk ((75,⟨3,1,1,2,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 75 case2BEntry181 case2PortBLookup181 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue75_2_0_batch).1).2).1))
#print axioms case2PortValue75_2_1

theorem case2PortKey75_2_1 : decide (((75,⟨3,1,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem181)
#print axioms case2PortKey75_2_1

theorem case2PortValue75_2_2 : case2RowOk ((75,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 75 case2BEntry159 case2PortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue75_2_0_batch).1).2).2))
#print axioms case2PortValue75_2_2

theorem case2PortKey75_2_2 : decide (((75,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem159)
#print axioms case2PortKey75_2_2

theorem case2PortValue75_2_3 : case2RowOk ((75,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 75 case2BEntry163 case2PortBLookup163 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue75_2_0_batch).2).1))
#print axioms case2PortValue75_2_3

theorem case2PortKey75_2_3 : decide (((75,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem163)
#print axioms case2PortKey75_2_3

theorem case2PortValue75_2_4 : case2RowOk ((75,⟨3,1,2,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 75 case2BEntry167 case2PortBLookup167 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue75_2_0_batch).2).2).1))
#print axioms case2PortValue75_2_4

theorem case2PortKey75_2_4 : decide (((75,⟨3,1,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem167)
#print axioms case2PortKey75_2_4

theorem case2PortValue75_2_5 : case2RowOk ((75,⟨3,1,2,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 75 case2BEntry168 case2PortBLookup168 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue75_2_0_batch).2).2).2))
#print axioms case2PortValue75_2_5

theorem case2PortKey75_2_5 : decide (((75,⟨3,1,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem168)
#print axioms case2PortKey75_2_5

theorem case2PortValues75Part2 : case2R75Part2.all case2RowOk = true := by
  simp only [case2R75Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue75_2_0, case2PortValue75_2_1, case2PortValue75_2_2, case2PortValue75_2_3, case2PortValue75_2_4, case2PortValue75_2_5]
#print axioms case2PortValues75Part2

theorem case2PortKeys75Part2 : case2R75Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R75Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey75_2_0, case2PortKey75_2_1, case2PortKey75_2_2, case2PortKey75_2_3, case2PortKey75_2_4, case2PortKey75_2_5, True.intro⟩
#print axioms case2PortKeys75Part2

theorem case2PortValues75 : case2R75.all case2RowOk = true := by
  simp only [case2R75, List.all_append, Bool.true_and, case2PortValues75Part0, case2PortValues75Part1, case2PortValues75Part2]
#print axioms case2PortValues75

theorem case2PortKeys75 : case2R75.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R75, List.all_append, Bool.true_and, case2PortKeys75Part0, case2PortKeys75Part1, case2PortKeys75Part2]
#print axioms case2PortKeys75

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue76_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry153.2) && (sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry154.2)) && ((sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry155.2) && (sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry157.2))) && (((sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry160.2) && (sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry164.2)) && ((sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry169.2) && (sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry177.2)))) = true := by decide +kernel

theorem case2PortValue76_0_0 : case2RowOk ((76,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_0_0_batch).1).1).1))
#print axioms case2PortValue76_0_0

theorem case2PortKey76_0_0 : decide (((76,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey76_0_0

theorem case2PortValue76_0_1 : case2RowOk ((76,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_0_0_batch).1).1).2))
#print axioms case2PortValue76_0_1

theorem case2PortKey76_0_1 : decide (((76,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey76_0_1

theorem case2PortValue76_0_2 : case2RowOk ((76,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry155 case2PortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_0_0_batch).1).2).1))
#print axioms case2PortValue76_0_2

theorem case2PortKey76_0_2 : decide (((76,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey76_0_2

theorem case2PortValue76_0_3 : case2RowOk ((76,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry157 case2PortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_0_0_batch).1).2).2))
#print axioms case2PortValue76_0_3

theorem case2PortKey76_0_3 : decide (((76,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey76_0_3

theorem case2PortValue76_0_4 : case2RowOk ((76,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry160 case2PortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_0_0_batch).2).1).1))
#print axioms case2PortValue76_0_4

theorem case2PortKey76_0_4 : decide (((76,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem160)
#print axioms case2PortKey76_0_4

theorem case2PortValue76_0_5 : case2RowOk ((76,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry164 case2PortBLookup164 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_0_0_batch).2).1).2))
#print axioms case2PortValue76_0_5

theorem case2PortKey76_0_5 : decide (((76,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem164)
#print axioms case2PortKey76_0_5

theorem case2PortValue76_0_6 : case2RowOk ((76,⟨3,1,1,1,6,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry169 case2PortBLookup169 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_0_0_batch).2).2).1))
#print axioms case2PortValue76_0_6

theorem case2PortKey76_0_6 : decide (((76,⟨3,1,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem169)
#print axioms case2PortKey76_0_6

theorem case2PortValue76_0_7 : case2RowOk ((76,⟨3,1,1,1,7,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry177 case2PortBLookup177 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_0_0_batch).2).2).2))
#print axioms case2PortValue76_0_7

theorem case2PortKey76_0_7 : decide (((76,⟨3,1,1,1,7,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem177)
#print axioms case2PortKey76_0_7

theorem case2PortValues76Part0 : case2R76Part0.all case2RowOk = true := by
  simp only [case2R76Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue76_0_0, case2PortValue76_0_1, case2PortValue76_0_2, case2PortValue76_0_3, case2PortValue76_0_4, case2PortValue76_0_5, case2PortValue76_0_6, case2PortValue76_0_7]
#print axioms case2PortValues76Part0

theorem case2PortKeys76Part0 : case2R76Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R76Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey76_0_0, case2PortKey76_0_1, case2PortKey76_0_2, case2PortKey76_0_3, case2PortKey76_0_4, case2PortKey76_0_5, case2PortKey76_0_6, case2PortKey76_0_7, True.intro⟩
#print axioms case2PortKeys76Part0

private theorem case2PortValue76_1_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry156.2) && (sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry158.2)) && ((sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry161.2) && (sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry165.2))) && (((sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry170.2) && (sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry178.2)) && ((sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry162.2) && (sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry166.2)))) = true := by decide +kernel

theorem case2PortValue76_1_0 : case2RowOk ((76,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry156 case2PortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_1_0_batch).1).1).1))
#print axioms case2PortValue76_1_0

theorem case2PortKey76_1_0 : decide (((76,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey76_1_0

theorem case2PortValue76_1_1 : case2RowOk ((76,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry158 case2PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_1_0_batch).1).1).2))
#print axioms case2PortValue76_1_1

theorem case2PortKey76_1_1 : decide (((76,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey76_1_1

theorem case2PortValue76_1_2 : case2RowOk ((76,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry161 case2PortBLookup161 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_1_0_batch).1).2).1))
#print axioms case2PortValue76_1_2

theorem case2PortKey76_1_2 : decide (((76,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem161)
#print axioms case2PortKey76_1_2

theorem case2PortValue76_1_3 : case2RowOk ((76,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry165 case2PortBLookup165 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_1_0_batch).1).2).2))
#print axioms case2PortValue76_1_3

theorem case2PortKey76_1_3 : decide (((76,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem165)
#print axioms case2PortKey76_1_3

theorem case2PortValue76_1_4 : case2RowOk ((76,⟨3,1,1,1,4,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry170 case2PortBLookup170 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_1_0_batch).2).1).1))
#print axioms case2PortValue76_1_4

theorem case2PortKey76_1_4 : decide (((76,⟨3,1,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem170)
#print axioms case2PortKey76_1_4

theorem case2PortValue76_1_5 : case2RowOk ((76,⟨3,1,1,1,5,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry178 case2PortBLookup178 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_1_0_batch).2).1).2))
#print axioms case2PortValue76_1_5

theorem case2PortKey76_1_5 : decide (((76,⟨3,1,1,1,5,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem178)
#print axioms case2PortKey76_1_5

theorem case2PortValue76_1_6 : case2RowOk ((76,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry162 case2PortBLookup162 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_1_0_batch).2).2).1))
#print axioms case2PortValue76_1_6

theorem case2PortKey76_1_6 : decide (((76,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem162)
#print axioms case2PortKey76_1_6

theorem case2PortValue76_1_7 : case2RowOk ((76,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry166 case2PortBLookup166 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_1_0_batch).2).2).2))
#print axioms case2PortValue76_1_7

theorem case2PortKey76_1_7 : decide (((76,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem166)
#print axioms case2PortKey76_1_7

theorem case2PortValues76Part1 : case2R76Part1.all case2RowOk = true := by
  simp only [case2R76Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue76_1_0, case2PortValue76_1_1, case2PortValue76_1_2, case2PortValue76_1_3, case2PortValue76_1_4, case2PortValue76_1_5, case2PortValue76_1_6, case2PortValue76_1_7]
#print axioms case2PortValues76Part1

theorem case2PortKeys76Part1 : case2R76Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R76Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey76_1_0, case2PortKey76_1_1, case2PortKey76_1_2, case2PortKey76_1_3, case2PortKey76_1_4, case2PortKey76_1_5, case2PortKey76_1_6, case2PortKey76_1_7, True.intro⟩
#print axioms case2PortKeys76Part1

private theorem case2PortValue76_2_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry171.2) && (sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry179.2)) && ((sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry172.2) && (sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry180.2))) && (((sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry173.2) && (sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry181.2)) && ((sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry182.2) && (sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry193.2)))) = true := by decide +kernel

theorem case2PortValue76_2_0 : case2RowOk ((76,⟨3,1,1,1,2,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry171 case2PortBLookup171 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_2_0_batch).1).1).1))
#print axioms case2PortValue76_2_0

theorem case2PortKey76_2_0 : decide (((76,⟨3,1,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem171)
#print axioms case2PortKey76_2_0

theorem case2PortValue76_2_1 : case2RowOk ((76,⟨3,1,1,1,3,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry179 case2PortBLookup179 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_2_0_batch).1).1).2))
#print axioms case2PortValue76_2_1

theorem case2PortKey76_2_1 : decide (((76,⟨3,1,1,1,3,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem179)
#print axioms case2PortKey76_2_1

theorem case2PortValue76_2_2 : case2RowOk ((76,⟨3,1,1,1,0,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry172 case2PortBLookup172 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_2_0_batch).1).2).1))
#print axioms case2PortValue76_2_2

theorem case2PortKey76_2_2 : decide (((76,⟨3,1,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem172)
#print axioms case2PortKey76_2_2

theorem case2PortValue76_2_3 : case2RowOk ((76,⟨3,1,1,1,1,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry180 case2PortBLookup180 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_2_0_batch).1).2).2))
#print axioms case2PortValue76_2_3

theorem case2PortKey76_2_3 : decide (((76,⟨3,1,1,1,1,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem180)
#print axioms case2PortKey76_2_3

theorem case2PortValue76_2_4 : case2RowOk ((76,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry173 case2PortBLookup173 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_2_0_batch).2).1).1))
#print axioms case2PortValue76_2_4

theorem case2PortKey76_2_4 : decide (((76,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem173)
#print axioms case2PortKey76_2_4

theorem case2PortValue76_2_5 : case2RowOk ((76,⟨3,1,1,2,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry181 case2PortBLookup181 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_2_0_batch).2).1).2))
#print axioms case2PortValue76_2_5

theorem case2PortKey76_2_5 : decide (((76,⟨3,1,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem181)
#print axioms case2PortKey76_2_5

theorem case2PortValue76_2_6 : case2RowOk ((76,⟨3,1,1,2,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry182 case2PortBLookup182 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_2_0_batch).2).2).1))
#print axioms case2PortValue76_2_6

theorem case2PortKey76_2_6 : decide (((76,⟨3,1,1,2,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem182)
#print axioms case2PortKey76_2_6

theorem case2PortValue76_2_7 : case2RowOk ((76,⟨3,1,1,2,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry193 case2PortBLookup193 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_2_0_batch).2).2).2))
#print axioms case2PortValue76_2_7

theorem case2PortKey76_2_7 : decide (((76,⟨3,1,1,2,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem193)
#print axioms case2PortKey76_2_7

theorem case2PortValues76Part2 : case2R76Part2.all case2RowOk = true := by
  simp only [case2R76Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue76_2_0, case2PortValue76_2_1, case2PortValue76_2_2, case2PortValue76_2_3, case2PortValue76_2_4, case2PortValue76_2_5, case2PortValue76_2_6, case2PortValue76_2_7]
#print axioms case2PortValues76Part2

theorem case2PortKeys76Part2 : case2R76Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R76Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey76_2_0, case2PortKey76_2_1, case2PortKey76_2_2, case2PortKey76_2_3, case2PortKey76_2_4, case2PortKey76_2_5, case2PortKey76_2_6, case2PortKey76_2_7, True.intro⟩
#print axioms case2PortKeys76Part2

private theorem case2PortValue76_3_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry183.2) && (sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry195.2)) && ((sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry159.2) && (sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry163.2))) && (((sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry167.2) && (sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry174.2)) && ((sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry168.2) && (sparseRow (case2LookupBlock case2BlockCache 76) case2BEntry175.2)))) = true := by decide +kernel

theorem case2PortValue76_3_0 : case2RowOk ((76,⟨3,1,1,2,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry183 case2PortBLookup183 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_3_0_batch).1).1).1))
#print axioms case2PortValue76_3_0

theorem case2PortKey76_3_0 : decide (((76,⟨3,1,1,2,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem183)
#print axioms case2PortKey76_3_0

theorem case2PortValue76_3_1 : case2RowOk ((76,⟨3,1,1,2,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry195 case2PortBLookup195 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_3_0_batch).1).1).2))
#print axioms case2PortValue76_3_1

theorem case2PortKey76_3_1 : decide (((76,⟨3,1,1,2,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem195)
#print axioms case2PortKey76_3_1

theorem case2PortValue76_3_2 : case2RowOk ((76,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry159 case2PortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_3_0_batch).1).2).1))
#print axioms case2PortValue76_3_2

theorem case2PortKey76_3_2 : decide (((76,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem159)
#print axioms case2PortKey76_3_2

theorem case2PortValue76_3_3 : case2RowOk ((76,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry163 case2PortBLookup163 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_3_0_batch).1).2).2))
#print axioms case2PortValue76_3_3

theorem case2PortKey76_3_3 : decide (((76,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem163)
#print axioms case2PortKey76_3_3

theorem case2PortValue76_3_4 : case2RowOk ((76,⟨3,1,2,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry167 case2PortBLookup167 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_3_0_batch).2).1).1))
#print axioms case2PortValue76_3_4

theorem case2PortKey76_3_4 : decide (((76,⟨3,1,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem167)
#print axioms case2PortKey76_3_4

theorem case2PortValue76_3_5 : case2RowOk ((76,⟨3,1,2,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry174 case2PortBLookup174 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_3_0_batch).2).1).2))
#print axioms case2PortValue76_3_5

theorem case2PortKey76_3_5 : decide (((76,⟨3,1,2,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem174)
#print axioms case2PortKey76_3_5

theorem case2PortValue76_3_6 : case2RowOk ((76,⟨3,1,2,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry168 case2PortBLookup168 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_3_0_batch).2).2).1))
#print axioms case2PortValue76_3_6

theorem case2PortKey76_3_6 : decide (((76,⟨3,1,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem168)
#print axioms case2PortKey76_3_6

theorem case2PortValue76_3_7 : case2RowOk ((76,⟨3,1,2,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 76 case2BEntry175 case2PortBLookup175 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue76_3_0_batch).2).2).2))
#print axioms case2PortValue76_3_7

theorem case2PortKey76_3_7 : decide (((76,⟨3,1,2,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem175)
#print axioms case2PortKey76_3_7

theorem case2PortValues76Part3 : case2R76Part3.all case2RowOk = true := by
  simp only [case2R76Part3, List.all_cons, List.all_nil, Bool.true_and, case2PortValue76_3_0, case2PortValue76_3_1, case2PortValue76_3_2, case2PortValue76_3_3, case2PortValue76_3_4, case2PortValue76_3_5, case2PortValue76_3_6, case2PortValue76_3_7]
#print axioms case2PortValues76Part3

theorem case2PortKeys76Part3 : case2R76Part3.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R76Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey76_3_0, case2PortKey76_3_1, case2PortKey76_3_2, case2PortKey76_3_3, case2PortKey76_3_4, case2PortKey76_3_5, case2PortKey76_3_6, case2PortKey76_3_7, True.intro⟩
#print axioms case2PortKeys76Part3

theorem case2PortValues76 : case2R76.all case2RowOk = true := by
  simp only [case2R76, List.all_append, Bool.true_and, case2PortValues76Part0, case2PortValues76Part1, case2PortValues76Part2, case2PortValues76Part3]
#print axioms case2PortValues76

theorem case2PortKeys76 : case2R76.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R76, List.all_append, Bool.true_and, case2PortKeys76Part0, case2PortKeys76Part1, case2PortKeys76Part2, case2PortKeys76Part3]
#print axioms case2PortKeys76

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue77_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 77) case2BEntry102.2) && (sparseRow (case2LookupBlock case2BlockCache 77) case2BEntry103.2)) && ((sparseRow (case2LookupBlock case2BlockCache 77) case2BEntry104.2) && (sparseRow (case2LookupBlock case2BlockCache 77) case2BEntry105.2))) && (((sparseRow (case2LookupBlock case2BlockCache 77) case2BEntry106.2) && (sparseRow (case2LookupBlock case2BlockCache 77) case2BEntry107.2)) && ((sparseRow (case2LookupBlock case2BlockCache 77) case2BEntry108.2) && (sparseRow (case2LookupBlock case2BlockCache 77) case2BEntry111.2)))) = true := by decide +kernel

theorem case2PortValue77_0_0 : case2RowOk ((77,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 77 case2BEntry102 case2PortBLookup102 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue77_0_0_batch).1).1).1))
#print axioms case2PortValue77_0_0

theorem case2PortKey77_0_0 : decide (((77,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey77_0_0

theorem case2PortValue77_0_1 : case2RowOk ((77,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 77 case2BEntry103 case2PortBLookup103 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue77_0_0_batch).1).1).2))
#print axioms case2PortValue77_0_1

theorem case2PortKey77_0_1 : decide (((77,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey77_0_1

theorem case2PortValue77_0_2 : case2RowOk ((77,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 77 case2BEntry104 case2PortBLookup104 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue77_0_0_batch).1).2).1))
#print axioms case2PortValue77_0_2

theorem case2PortKey77_0_2 : decide (((77,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey77_0_2

theorem case2PortValue77_0_3 : case2RowOk ((77,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 77 case2BEntry105 case2PortBLookup105 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue77_0_0_batch).1).2).2))
#print axioms case2PortValue77_0_3

theorem case2PortKey77_0_3 : decide (((77,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem105)
#print axioms case2PortKey77_0_3

theorem case2PortValue77_0_4 : case2RowOk ((77,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 77 case2BEntry106 case2PortBLookup106 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue77_0_0_batch).2).1).1))
#print axioms case2PortValue77_0_4

theorem case2PortKey77_0_4 : decide (((77,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem106)
#print axioms case2PortKey77_0_4

theorem case2PortValue77_0_5 : case2RowOk ((77,⟨3,0,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 77 case2BEntry107 case2PortBLookup107 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue77_0_0_batch).2).1).2))
#print axioms case2PortValue77_0_5

theorem case2PortKey77_0_5 : decide (((77,⟨3,0,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem107)
#print axioms case2PortKey77_0_5

theorem case2PortValue77_0_6 : case2RowOk ((77,⟨3,0,1,1,6,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 77 case2BEntry108 case2PortBLookup108 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue77_0_0_batch).2).2).1))
#print axioms case2PortValue77_0_6

theorem case2PortKey77_0_6 : decide (((77,⟨3,0,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem108)
#print axioms case2PortKey77_0_6

theorem case2PortValue77_0_7 : case2RowOk ((77,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 77 case2BEntry111 case2PortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue77_0_0_batch).2).2).2))
#print axioms case2PortValue77_0_7

theorem case2PortKey77_0_7 : decide (((77,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem111)
#print axioms case2PortKey77_0_7

theorem case2PortValues77Part0 : case2R77Part0.all case2RowOk = true := by
  simp only [case2R77Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue77_0_0, case2PortValue77_0_1, case2PortValue77_0_2, case2PortValue77_0_3, case2PortValue77_0_4, case2PortValue77_0_5, case2PortValue77_0_6, case2PortValue77_0_7]
#print axioms case2PortValues77Part0

theorem case2PortKeys77Part0 : case2R77Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R77Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey77_0_0, case2PortKey77_0_1, case2PortKey77_0_2, case2PortKey77_0_3, case2PortKey77_0_4, case2PortKey77_0_5, case2PortKey77_0_6, case2PortKey77_0_7, True.intro⟩
#print axioms case2PortKeys77Part0

private theorem case2PortValue77_1_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 77) case2BEntry112.2) && (sparseRow (case2LookupBlock case2BlockCache 77) case2BEntry113.2)) && ((sparseRow (case2LookupBlock case2BlockCache 77) case2BEntry114.2) && (sparseRow (case2LookupBlock case2BlockCache 77) case2BEntry115.2))) && (((sparseRow (case2LookupBlock case2BlockCache 77) case2BEntry118.2) && (sparseRow (case2LookupBlock case2BlockCache 77) case2BEntry119.2)) && ((sparseRow (case2LookupBlock case2BlockCache 77) case2BEntry120.2) && (sparseRow (case2LookupBlock case2BlockCache 77) case2BEntry123.2)))) = true := by decide +kernel

theorem case2PortValue77_1_0 : case2RowOk ((77,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 77 case2BEntry112 case2PortBLookup112 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue77_1_0_batch).1).1).1))
#print axioms case2PortValue77_1_0

theorem case2PortKey77_1_0 : decide (((77,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem112)
#print axioms case2PortKey77_1_0

theorem case2PortValue77_1_1 : case2RowOk ((77,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 77 case2BEntry113 case2PortBLookup113 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue77_1_0_batch).1).1).2))
#print axioms case2PortValue77_1_1

theorem case2PortKey77_1_1 : decide (((77,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem113)
#print axioms case2PortKey77_1_1

theorem case2PortValue77_1_2 : case2RowOk ((77,⟨3,0,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 77 case2BEntry114 case2PortBLookup114 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue77_1_0_batch).1).2).1))
#print axioms case2PortValue77_1_2

theorem case2PortKey77_1_2 : decide (((77,⟨3,0,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem114)
#print axioms case2PortKey77_1_2

theorem case2PortValue77_1_3 : case2RowOk ((77,⟨3,0,1,1,4,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 77 case2BEntry115 case2PortBLookup115 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue77_1_0_batch).1).2).2))
#print axioms case2PortValue77_1_3

theorem case2PortKey77_1_3 : decide (((77,⟨3,0,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem115)
#print axioms case2PortKey77_1_3

theorem case2PortValue77_1_4 : case2RowOk ((77,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 77 case2BEntry118 case2PortBLookup118 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue77_1_0_batch).2).1).1))
#print axioms case2PortValue77_1_4

theorem case2PortKey77_1_4 : decide (((77,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem118)
#print axioms case2PortKey77_1_4

theorem case2PortValue77_1_5 : case2RowOk ((77,⟨3,0,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 77 case2BEntry119 case2PortBLookup119 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue77_1_0_batch).2).1).2))
#print axioms case2PortValue77_1_5

theorem case2PortKey77_1_5 : decide (((77,⟨3,0,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem119)
#print axioms case2PortKey77_1_5

theorem case2PortValue77_1_6 : case2RowOk ((77,⟨3,0,1,1,2,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 77 case2BEntry120 case2PortBLookup120 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue77_1_0_batch).2).2).1))
#print axioms case2PortValue77_1_6

theorem case2PortKey77_1_6 : decide (((77,⟨3,0,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem120)
#print axioms case2PortKey77_1_6

theorem case2PortValue77_1_7 : case2RowOk ((77,⟨3,0,1,1,0,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 77 case2BEntry123 case2PortBLookup123 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue77_1_0_batch).2).2).2))
#print axioms case2PortValue77_1_7

theorem case2PortKey77_1_7 : decide (((77,⟨3,0,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem123)
#print axioms case2PortKey77_1_7

theorem case2PortValues77Part1 : case2R77Part1.all case2RowOk = true := by
  simp only [case2R77Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue77_1_0, case2PortValue77_1_1, case2PortValue77_1_2, case2PortValue77_1_3, case2PortValue77_1_4, case2PortValue77_1_5, case2PortValue77_1_6, case2PortValue77_1_7]
#print axioms case2PortValues77Part1

theorem case2PortKeys77Part1 : case2R77Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R77Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey77_1_0, case2PortKey77_1_1, case2PortKey77_1_2, case2PortKey77_1_3, case2PortKey77_1_4, case2PortKey77_1_5, case2PortKey77_1_6, case2PortKey77_1_7, True.intro⟩
#print axioms case2PortKeys77Part1

private theorem case2PortValue77_2_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 77) case2BEntry127.2) && ((sparseRow (case2LookupBlock case2BlockCache 77) case2BEntry128.2) && (sparseRow (case2LookupBlock case2BlockCache 77) case2BEntry129.2))) && (((sparseRow (case2LookupBlock case2BlockCache 77) case2BEntry132.2) && (sparseRow (case2LookupBlock case2BlockCache 77) case2BEntry137.2)) && ((sparseRow (case2LookupBlock case2BlockCache 77) case2BEntry138.2) && (sparseRow (case2LookupBlock case2BlockCache 77) case2BEntry153.2)))) = true := by decide +kernel

theorem case2PortValue77_2_0 : case2RowOk ((77,⟨3,0,1,2,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 77 case2BEntry127 case2PortBLookup127 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue77_2_0_batch).1).1))
#print axioms case2PortValue77_2_0

theorem case2PortKey77_2_0 : decide (((77,⟨3,0,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem127)
#print axioms case2PortKey77_2_0

theorem case2PortValue77_2_1 : case2RowOk ((77,⟨3,0,1,2,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 77 case2BEntry128 case2PortBLookup128 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue77_2_0_batch).1).2).1))
#print axioms case2PortValue77_2_1

theorem case2PortKey77_2_1 : decide (((77,⟨3,0,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem128)
#print axioms case2PortKey77_2_1

theorem case2PortValue77_2_2 : case2RowOk ((77,⟨3,0,1,2,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 77 case2BEntry129 case2PortBLookup129 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue77_2_0_batch).1).2).2))
#print axioms case2PortValue77_2_2

theorem case2PortKey77_2_2 : decide (((77,⟨3,0,1,2,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem129)
#print axioms case2PortKey77_2_2

theorem case2PortValue77_2_3 : case2RowOk ((77,⟨3,0,1,2,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 77 case2BEntry132 case2PortBLookup132 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue77_2_0_batch).2).1).1))
#print axioms case2PortValue77_2_3

theorem case2PortKey77_2_3 : decide (((77,⟨3,0,1,2,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem132)
#print axioms case2PortKey77_2_3

theorem case2PortValue77_2_4 : case2RowOk ((77,⟨3,0,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 77 case2BEntry137 case2PortBLookup137 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue77_2_0_batch).2).1).2))
#print axioms case2PortValue77_2_4

theorem case2PortKey77_2_4 : decide (((77,⟨3,0,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem137)
#print axioms case2PortKey77_2_4

theorem case2PortValue77_2_5 : case2RowOk ((77,⟨3,0,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 77 case2BEntry138 case2PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue77_2_0_batch).2).2).1))
#print axioms case2PortValue77_2_5

theorem case2PortKey77_2_5 : decide (((77,⟨3,0,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem138)
#print axioms case2PortKey77_2_5

theorem case2PortValue77_2_6 : case2RowOk ((77,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 77 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue77_2_0_batch).2).2).2))
#print axioms case2PortValue77_2_6

theorem case2PortKey77_2_6 : decide (((77,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey77_2_6

theorem case2PortValues77Part2 : case2R77Part2.all case2RowOk = true := by
  simp only [case2R77Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue77_2_0, case2PortValue77_2_1, case2PortValue77_2_2, case2PortValue77_2_3, case2PortValue77_2_4, case2PortValue77_2_5, case2PortValue77_2_6]
#print axioms case2PortValues77Part2

theorem case2PortKeys77Part2 : case2R77Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R77Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey77_2_0, case2PortKey77_2_1, case2PortKey77_2_2, case2PortKey77_2_3, case2PortKey77_2_4, case2PortKey77_2_5, case2PortKey77_2_6, True.intro⟩
#print axioms case2PortKeys77Part2

theorem case2PortValues77 : case2R77.all case2RowOk = true := by
  simp only [case2R77, List.all_append, Bool.true_and, case2PortValues77Part0, case2PortValues77Part1, case2PortValues77Part2]
#print axioms case2PortValues77

theorem case2PortKeys77 : case2R77.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R77, List.all_append, Bool.true_and, case2PortKeys77Part0, case2PortKeys77Part1, case2PortKeys77Part2]
#print axioms case2PortKeys77

end Conjectures.Erdos.P931.FourThree
