module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue66_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 66) case2BEntry102.2) && (sparseRow (case2LookupBlock case2BlockCache 66) case2BEntry103.2)) && ((sparseRow (case2LookupBlock case2BlockCache 66) case2BEntry104.2) && (sparseRow (case2LookupBlock case2BlockCache 66) case2BEntry111.2))) && (((sparseRow (case2LookupBlock case2BlockCache 66) case2BEntry153.2) && (sparseRow (case2LookupBlock case2BlockCache 66) case2BEntry154.2)) && ((sparseRow (case2LookupBlock case2BlockCache 66) case2BEntry155.2) && (sparseRow (case2LookupBlock case2BlockCache 66) case2BEntry157.2)))) = true := by decide +kernel

theorem case2PortValue66_0_0 : case2RowOk ((66,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 66 case2BEntry102 case2PortBLookup102 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue66_0_0_batch).1).1).1))
#print axioms case2PortValue66_0_0

theorem case2PortKey66_0_0 : decide (((66,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey66_0_0

theorem case2PortValue66_0_1 : case2RowOk ((66,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 66 case2BEntry103 case2PortBLookup103 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue66_0_0_batch).1).1).2))
#print axioms case2PortValue66_0_1

theorem case2PortKey66_0_1 : decide (((66,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey66_0_1

theorem case2PortValue66_0_2 : case2RowOk ((66,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 66 case2BEntry104 case2PortBLookup104 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue66_0_0_batch).1).2).1))
#print axioms case2PortValue66_0_2

theorem case2PortKey66_0_2 : decide (((66,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey66_0_2

theorem case2PortValue66_0_3 : case2RowOk ((66,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 66 case2BEntry111 case2PortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue66_0_0_batch).1).2).2))
#print axioms case2PortValue66_0_3

theorem case2PortKey66_0_3 : decide (((66,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem111)
#print axioms case2PortKey66_0_3

theorem case2PortValue66_0_4 : case2RowOk ((66,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 66 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue66_0_0_batch).2).1).1))
#print axioms case2PortValue66_0_4

theorem case2PortKey66_0_4 : decide (((66,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey66_0_4

theorem case2PortValue66_0_5 : case2RowOk ((66,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 66 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue66_0_0_batch).2).1).2))
#print axioms case2PortValue66_0_5

theorem case2PortKey66_0_5 : decide (((66,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey66_0_5

theorem case2PortValue66_0_6 : case2RowOk ((66,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 66 case2BEntry155 case2PortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue66_0_0_batch).2).2).1))
#print axioms case2PortValue66_0_6

theorem case2PortKey66_0_6 : decide (((66,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey66_0_6

theorem case2PortValue66_0_7 : case2RowOk ((66,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 66 case2BEntry157 case2PortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue66_0_0_batch).2).2).2))
#print axioms case2PortValue66_0_7

theorem case2PortKey66_0_7 : decide (((66,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey66_0_7

theorem case2PortValues66Part0 : case2R66Part0.all case2RowOk = true := by
  simp only [case2R66Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue66_0_0, case2PortValue66_0_1, case2PortValue66_0_2, case2PortValue66_0_3, case2PortValue66_0_4, case2PortValue66_0_5, case2PortValue66_0_6, case2PortValue66_0_7]
#print axioms case2PortValues66Part0

theorem case2PortKeys66Part0 : case2R66Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R66Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey66_0_0, case2PortKey66_0_1, case2PortKey66_0_2, case2PortKey66_0_3, case2PortKey66_0_4, case2PortKey66_0_5, case2PortKey66_0_6, case2PortKey66_0_7, True.intro⟩
#print axioms case2PortKeys66Part0

private theorem case2PortValue66_1_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 66) case2BEntry160.2) && (sparseRow (case2LookupBlock case2BlockCache 66) case2BEntry164.2)) && ((sparseRow (case2LookupBlock case2BlockCache 66) case2BEntry156.2) && (sparseRow (case2LookupBlock case2BlockCache 66) case2BEntry158.2))) && (((sparseRow (case2LookupBlock case2BlockCache 66) case2BEntry161.2) && (sparseRow (case2LookupBlock case2BlockCache 66) case2BEntry165.2)) && ((sparseRow (case2LookupBlock case2BlockCache 66) case2BEntry162.2) && (sparseRow (case2LookupBlock case2BlockCache 66) case2BEntry166.2)))) = true := by decide +kernel

theorem case2PortValue66_1_0 : case2RowOk ((66,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 66 case2BEntry160 case2PortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue66_1_0_batch).1).1).1))
#print axioms case2PortValue66_1_0

theorem case2PortKey66_1_0 : decide (((66,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem160)
#print axioms case2PortKey66_1_0

theorem case2PortValue66_1_1 : case2RowOk ((66,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 66 case2BEntry164 case2PortBLookup164 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue66_1_0_batch).1).1).2))
#print axioms case2PortValue66_1_1

theorem case2PortKey66_1_1 : decide (((66,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem164)
#print axioms case2PortKey66_1_1

theorem case2PortValue66_1_2 : case2RowOk ((66,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 66 case2BEntry156 case2PortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue66_1_0_batch).1).2).1))
#print axioms case2PortValue66_1_2

theorem case2PortKey66_1_2 : decide (((66,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey66_1_2

theorem case2PortValue66_1_3 : case2RowOk ((66,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 66 case2BEntry158 case2PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue66_1_0_batch).1).2).2))
#print axioms case2PortValue66_1_3

theorem case2PortKey66_1_3 : decide (((66,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey66_1_3

theorem case2PortValue66_1_4 : case2RowOk ((66,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 66 case2BEntry161 case2PortBLookup161 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue66_1_0_batch).2).1).1))
#print axioms case2PortValue66_1_4

theorem case2PortKey66_1_4 : decide (((66,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem161)
#print axioms case2PortKey66_1_4

theorem case2PortValue66_1_5 : case2RowOk ((66,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 66 case2BEntry165 case2PortBLookup165 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue66_1_0_batch).2).1).2))
#print axioms case2PortValue66_1_5

theorem case2PortKey66_1_5 : decide (((66,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem165)
#print axioms case2PortKey66_1_5

theorem case2PortValue66_1_6 : case2RowOk ((66,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 66 case2BEntry162 case2PortBLookup162 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue66_1_0_batch).2).2).1))
#print axioms case2PortValue66_1_6

theorem case2PortKey66_1_6 : decide (((66,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem162)
#print axioms case2PortKey66_1_6

theorem case2PortValue66_1_7 : case2RowOk ((66,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 66 case2BEntry166 case2PortBLookup166 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue66_1_0_batch).2).2).2))
#print axioms case2PortValue66_1_7

theorem case2PortKey66_1_7 : decide (((66,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem166)
#print axioms case2PortKey66_1_7

theorem case2PortValues66Part1 : case2R66Part1.all case2RowOk = true := by
  simp only [case2R66Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue66_1_0, case2PortValue66_1_1, case2PortValue66_1_2, case2PortValue66_1_3, case2PortValue66_1_4, case2PortValue66_1_5, case2PortValue66_1_6, case2PortValue66_1_7]
#print axioms case2PortValues66Part1

theorem case2PortKeys66Part1 : case2R66Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R66Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey66_1_0, case2PortKey66_1_1, case2PortKey66_1_2, case2PortKey66_1_3, case2PortKey66_1_4, case2PortKey66_1_5, case2PortKey66_1_6, case2PortKey66_1_7, True.intro⟩
#print axioms case2PortKeys66Part1

private theorem case2PortValue66_2_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 66) case2BEntry159.2) && (sparseRow (case2LookupBlock case2BlockCache 66) case2BEntry163.2)) && ((sparseRow (case2LookupBlock case2BlockCache 66) case2BEntry167.2) && (sparseRow (case2LookupBlock case2BlockCache 66) case2BEntry168.2))) = true := by decide +kernel

theorem case2PortValue66_2_0 : case2RowOk ((66,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 66 case2BEntry159 case2PortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue66_2_0_batch).1).1))
#print axioms case2PortValue66_2_0

theorem case2PortKey66_2_0 : decide (((66,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem159)
#print axioms case2PortKey66_2_0

theorem case2PortValue66_2_1 : case2RowOk ((66,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 66 case2BEntry163 case2PortBLookup163 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue66_2_0_batch).1).2))
#print axioms case2PortValue66_2_1

theorem case2PortKey66_2_1 : decide (((66,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem163)
#print axioms case2PortKey66_2_1

theorem case2PortValue66_2_2 : case2RowOk ((66,⟨3,1,2,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 66 case2BEntry167 case2PortBLookup167 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue66_2_0_batch).2).1))
#print axioms case2PortValue66_2_2

theorem case2PortKey66_2_2 : decide (((66,⟨3,1,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem167)
#print axioms case2PortKey66_2_2

theorem case2PortValue66_2_3 : case2RowOk ((66,⟨3,1,2,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 66 case2BEntry168 case2PortBLookup168 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue66_2_0_batch).2).2))
#print axioms case2PortValue66_2_3

theorem case2PortKey66_2_3 : decide (((66,⟨3,1,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem168)
#print axioms case2PortKey66_2_3

theorem case2PortValues66Part2 : case2R66Part2.all case2RowOk = true := by
  simp only [case2R66Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue66_2_0, case2PortValue66_2_1, case2PortValue66_2_2, case2PortValue66_2_3]
#print axioms case2PortValues66Part2

theorem case2PortKeys66Part2 : case2R66Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R66Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey66_2_0, case2PortKey66_2_1, case2PortKey66_2_2, case2PortKey66_2_3, True.intro⟩
#print axioms case2PortKeys66Part2

theorem case2PortValues66 : case2R66.all case2RowOk = true := by
  simp only [case2R66, List.all_append, Bool.true_and, case2PortValues66Part0, case2PortValues66Part1, case2PortValues66Part2]
#print axioms case2PortValues66

theorem case2PortKeys66 : case2R66.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R66, List.all_append, Bool.true_and, case2PortKeys66Part0, case2PortKeys66Part1, case2PortKeys66Part2]
#print axioms case2PortKeys66

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue67_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 67) case2BEntry102.2) && (sparseRow (case2LookupBlock case2BlockCache 67) case2BEntry153.2)) && ((sparseRow (case2LookupBlock case2BlockCache 67) case2BEntry154.2) && (sparseRow (case2LookupBlock case2BlockCache 67) case2BEntry155.2))) && (((sparseRow (case2LookupBlock case2BlockCache 67) case2BEntry157.2) && (sparseRow (case2LookupBlock case2BlockCache 67) case2BEntry160.2)) && ((sparseRow (case2LookupBlock case2BlockCache 67) case2BEntry164.2) && (sparseRow (case2LookupBlock case2BlockCache 67) case2BEntry169.2)))) = true := by decide +kernel

theorem case2PortValue67_0_0 : case2RowOk ((67,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 67 case2BEntry102 case2PortBLookup102 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue67_0_0_batch).1).1).1))
#print axioms case2PortValue67_0_0

theorem case2PortKey67_0_0 : decide (((67,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey67_0_0

theorem case2PortValue67_0_1 : case2RowOk ((67,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 67 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue67_0_0_batch).1).1).2))
#print axioms case2PortValue67_0_1

theorem case2PortKey67_0_1 : decide (((67,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey67_0_1

theorem case2PortValue67_0_2 : case2RowOk ((67,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 67 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue67_0_0_batch).1).2).1))
#print axioms case2PortValue67_0_2

theorem case2PortKey67_0_2 : decide (((67,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey67_0_2

theorem case2PortValue67_0_3 : case2RowOk ((67,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 67 case2BEntry155 case2PortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue67_0_0_batch).1).2).2))
#print axioms case2PortValue67_0_3

theorem case2PortKey67_0_3 : decide (((67,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey67_0_3

theorem case2PortValue67_0_4 : case2RowOk ((67,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 67 case2BEntry157 case2PortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue67_0_0_batch).2).1).1))
#print axioms case2PortValue67_0_4

theorem case2PortKey67_0_4 : decide (((67,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey67_0_4

theorem case2PortValue67_0_5 : case2RowOk ((67,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 67 case2BEntry160 case2PortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue67_0_0_batch).2).1).2))
#print axioms case2PortValue67_0_5

theorem case2PortKey67_0_5 : decide (((67,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem160)
#print axioms case2PortKey67_0_5

theorem case2PortValue67_0_6 : case2RowOk ((67,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 67 case2BEntry164 case2PortBLookup164 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue67_0_0_batch).2).2).1))
#print axioms case2PortValue67_0_6

theorem case2PortKey67_0_6 : decide (((67,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem164)
#print axioms case2PortKey67_0_6

theorem case2PortValue67_0_7 : case2RowOk ((67,⟨3,1,1,1,6,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 67 case2BEntry169 case2PortBLookup169 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue67_0_0_batch).2).2).2))
#print axioms case2PortValue67_0_7

theorem case2PortKey67_0_7 : decide (((67,⟨3,1,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem169)
#print axioms case2PortKey67_0_7

theorem case2PortValues67Part0 : case2R67Part0.all case2RowOk = true := by
  simp only [case2R67Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue67_0_0, case2PortValue67_0_1, case2PortValue67_0_2, case2PortValue67_0_3, case2PortValue67_0_4, case2PortValue67_0_5, case2PortValue67_0_6, case2PortValue67_0_7]
#print axioms case2PortValues67Part0

theorem case2PortKeys67Part0 : case2R67Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R67Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey67_0_0, case2PortKey67_0_1, case2PortKey67_0_2, case2PortKey67_0_3, case2PortKey67_0_4, case2PortKey67_0_5, case2PortKey67_0_6, case2PortKey67_0_7, True.intro⟩
#print axioms case2PortKeys67Part0

private theorem case2PortValue67_1_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 67) case2BEntry156.2) && (sparseRow (case2LookupBlock case2BlockCache 67) case2BEntry158.2)) && ((sparseRow (case2LookupBlock case2BlockCache 67) case2BEntry161.2) && (sparseRow (case2LookupBlock case2BlockCache 67) case2BEntry165.2))) && (((sparseRow (case2LookupBlock case2BlockCache 67) case2BEntry170.2) && (sparseRow (case2LookupBlock case2BlockCache 67) case2BEntry162.2)) && ((sparseRow (case2LookupBlock case2BlockCache 67) case2BEntry166.2) && (sparseRow (case2LookupBlock case2BlockCache 67) case2BEntry171.2)))) = true := by decide +kernel

theorem case2PortValue67_1_0 : case2RowOk ((67,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 67 case2BEntry156 case2PortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue67_1_0_batch).1).1).1))
#print axioms case2PortValue67_1_0

theorem case2PortKey67_1_0 : decide (((67,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey67_1_0

theorem case2PortValue67_1_1 : case2RowOk ((67,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 67 case2BEntry158 case2PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue67_1_0_batch).1).1).2))
#print axioms case2PortValue67_1_1

theorem case2PortKey67_1_1 : decide (((67,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey67_1_1

theorem case2PortValue67_1_2 : case2RowOk ((67,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 67 case2BEntry161 case2PortBLookup161 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue67_1_0_batch).1).2).1))
#print axioms case2PortValue67_1_2

theorem case2PortKey67_1_2 : decide (((67,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem161)
#print axioms case2PortKey67_1_2

theorem case2PortValue67_1_3 : case2RowOk ((67,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 67 case2BEntry165 case2PortBLookup165 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue67_1_0_batch).1).2).2))
#print axioms case2PortValue67_1_3

theorem case2PortKey67_1_3 : decide (((67,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem165)
#print axioms case2PortKey67_1_3

theorem case2PortValue67_1_4 : case2RowOk ((67,⟨3,1,1,1,4,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 67 case2BEntry170 case2PortBLookup170 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue67_1_0_batch).2).1).1))
#print axioms case2PortValue67_1_4

theorem case2PortKey67_1_4 : decide (((67,⟨3,1,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem170)
#print axioms case2PortKey67_1_4

theorem case2PortValue67_1_5 : case2RowOk ((67,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 67 case2BEntry162 case2PortBLookup162 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue67_1_0_batch).2).1).2))
#print axioms case2PortValue67_1_5

theorem case2PortKey67_1_5 : decide (((67,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem162)
#print axioms case2PortKey67_1_5

theorem case2PortValue67_1_6 : case2RowOk ((67,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 67 case2BEntry166 case2PortBLookup166 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue67_1_0_batch).2).2).1))
#print axioms case2PortValue67_1_6

theorem case2PortKey67_1_6 : decide (((67,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem166)
#print axioms case2PortKey67_1_6

theorem case2PortValue67_1_7 : case2RowOk ((67,⟨3,1,1,1,2,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 67 case2BEntry171 case2PortBLookup171 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue67_1_0_batch).2).2).2))
#print axioms case2PortValue67_1_7

theorem case2PortKey67_1_7 : decide (((67,⟨3,1,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem171)
#print axioms case2PortKey67_1_7

theorem case2PortValues67Part1 : case2R67Part1.all case2RowOk = true := by
  simp only [case2R67Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue67_1_0, case2PortValue67_1_1, case2PortValue67_1_2, case2PortValue67_1_3, case2PortValue67_1_4, case2PortValue67_1_5, case2PortValue67_1_6, case2PortValue67_1_7]
#print axioms case2PortValues67Part1

theorem case2PortKeys67Part1 : case2R67Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R67Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey67_1_0, case2PortKey67_1_1, case2PortKey67_1_2, case2PortKey67_1_3, case2PortKey67_1_4, case2PortKey67_1_5, case2PortKey67_1_6, case2PortKey67_1_7, True.intro⟩
#print axioms case2PortKeys67Part1

private theorem case2PortValue67_2_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 67) case2BEntry172.2) && (sparseRow (case2LookupBlock case2BlockCache 67) case2BEntry173.2)) && ((sparseRow (case2LookupBlock case2BlockCache 67) case2BEntry159.2) && (sparseRow (case2LookupBlock case2BlockCache 67) case2BEntry163.2))) && (((sparseRow (case2LookupBlock case2BlockCache 67) case2BEntry167.2) && (sparseRow (case2LookupBlock case2BlockCache 67) case2BEntry174.2)) && ((sparseRow (case2LookupBlock case2BlockCache 67) case2BEntry168.2) && (sparseRow (case2LookupBlock case2BlockCache 67) case2BEntry175.2)))) = true := by decide +kernel

theorem case2PortValue67_2_0 : case2RowOk ((67,⟨3,1,1,1,0,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 67 case2BEntry172 case2PortBLookup172 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue67_2_0_batch).1).1).1))
#print axioms case2PortValue67_2_0

theorem case2PortKey67_2_0 : decide (((67,⟨3,1,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem172)
#print axioms case2PortKey67_2_0

theorem case2PortValue67_2_1 : case2RowOk ((67,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 67 case2BEntry173 case2PortBLookup173 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue67_2_0_batch).1).1).2))
#print axioms case2PortValue67_2_1

theorem case2PortKey67_2_1 : decide (((67,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem173)
#print axioms case2PortKey67_2_1

theorem case2PortValue67_2_2 : case2RowOk ((67,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 67 case2BEntry159 case2PortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue67_2_0_batch).1).2).1))
#print axioms case2PortValue67_2_2

theorem case2PortKey67_2_2 : decide (((67,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem159)
#print axioms case2PortKey67_2_2

theorem case2PortValue67_2_3 : case2RowOk ((67,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 67 case2BEntry163 case2PortBLookup163 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue67_2_0_batch).1).2).2))
#print axioms case2PortValue67_2_3

theorem case2PortKey67_2_3 : decide (((67,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem163)
#print axioms case2PortKey67_2_3

theorem case2PortValue67_2_4 : case2RowOk ((67,⟨3,1,2,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 67 case2BEntry167 case2PortBLookup167 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue67_2_0_batch).2).1).1))
#print axioms case2PortValue67_2_4

theorem case2PortKey67_2_4 : decide (((67,⟨3,1,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem167)
#print axioms case2PortKey67_2_4

theorem case2PortValue67_2_5 : case2RowOk ((67,⟨3,1,2,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 67 case2BEntry174 case2PortBLookup174 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue67_2_0_batch).2).1).2))
#print axioms case2PortValue67_2_5

theorem case2PortKey67_2_5 : decide (((67,⟨3,1,2,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem174)
#print axioms case2PortKey67_2_5

theorem case2PortValue67_2_6 : case2RowOk ((67,⟨3,1,2,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 67 case2BEntry168 case2PortBLookup168 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue67_2_0_batch).2).2).1))
#print axioms case2PortValue67_2_6

theorem case2PortKey67_2_6 : decide (((67,⟨3,1,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem168)
#print axioms case2PortKey67_2_6

theorem case2PortValue67_2_7 : case2RowOk ((67,⟨3,1,2,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 67 case2BEntry175 case2PortBLookup175 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue67_2_0_batch).2).2).2))
#print axioms case2PortValue67_2_7

theorem case2PortKey67_2_7 : decide (((67,⟨3,1,2,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem175)
#print axioms case2PortKey67_2_7

theorem case2PortValues67Part2 : case2R67Part2.all case2RowOk = true := by
  simp only [case2R67Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue67_2_0, case2PortValue67_2_1, case2PortValue67_2_2, case2PortValue67_2_3, case2PortValue67_2_4, case2PortValue67_2_5, case2PortValue67_2_6, case2PortValue67_2_7]
#print axioms case2PortValues67Part2

theorem case2PortKeys67Part2 : case2R67Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R67Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey67_2_0, case2PortKey67_2_1, case2PortKey67_2_2, case2PortKey67_2_3, case2PortKey67_2_4, case2PortKey67_2_5, case2PortKey67_2_6, case2PortKey67_2_7, True.intro⟩
#print axioms case2PortKeys67Part2

private theorem case2PortValue67_3_0_batch :
    (sparseRow (case2LookupBlock case2BlockCache 67) case2BEntry176.2) = true := by decide +kernel

theorem case2PortValue67_3_0 : case2RowOk ((67,⟨3,1,3,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 67 case2BEntry176 case2PortBLookup176 (decide_eq_true (sparseRow_zero case2PortValue67_3_0_batch))
#print axioms case2PortValue67_3_0

theorem case2PortKey67_3_0 : decide (((67,⟨3,1,3,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem176)
#print axioms case2PortKey67_3_0

theorem case2PortValues67Part3 : case2R67Part3.all case2RowOk = true := by
  simp only [case2R67Part3, List.all_cons, List.all_nil, Bool.true_and, case2PortValue67_3_0]
#print axioms case2PortValues67Part3

theorem case2PortKeys67Part3 : case2R67Part3.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R67Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey67_3_0, True.intro⟩
#print axioms case2PortKeys67Part3

theorem case2PortValues67 : case2R67.all case2RowOk = true := by
  simp only [case2R67, List.all_append, Bool.true_and, case2PortValues67Part0, case2PortValues67Part1, case2PortValues67Part2, case2PortValues67Part3]
#print axioms case2PortValues67

theorem case2PortKeys67 : case2R67.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R67, List.all_append, Bool.true_and, case2PortKeys67Part0, case2PortKeys67Part1, case2PortKeys67Part2, case2PortKeys67Part3]
#print axioms case2PortKeys67

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue68_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry153.2) && (sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry154.2)) && ((sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry155.2) && (sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry157.2))) && (((sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry160.2) && (sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry164.2)) && ((sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry169.2) && (sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry177.2)))) = true := by decide +kernel

theorem case2PortValue68_0_0 : case2RowOk ((68,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_0_0_batch).1).1).1))
#print axioms case2PortValue68_0_0

theorem case2PortKey68_0_0 : decide (((68,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey68_0_0

theorem case2PortValue68_0_1 : case2RowOk ((68,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_0_0_batch).1).1).2))
#print axioms case2PortValue68_0_1

theorem case2PortKey68_0_1 : decide (((68,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey68_0_1

theorem case2PortValue68_0_2 : case2RowOk ((68,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry155 case2PortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_0_0_batch).1).2).1))
#print axioms case2PortValue68_0_2

theorem case2PortKey68_0_2 : decide (((68,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey68_0_2

theorem case2PortValue68_0_3 : case2RowOk ((68,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry157 case2PortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_0_0_batch).1).2).2))
#print axioms case2PortValue68_0_3

theorem case2PortKey68_0_3 : decide (((68,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey68_0_3

theorem case2PortValue68_0_4 : case2RowOk ((68,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry160 case2PortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_0_0_batch).2).1).1))
#print axioms case2PortValue68_0_4

theorem case2PortKey68_0_4 : decide (((68,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem160)
#print axioms case2PortKey68_0_4

theorem case2PortValue68_0_5 : case2RowOk ((68,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry164 case2PortBLookup164 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_0_0_batch).2).1).2))
#print axioms case2PortValue68_0_5

theorem case2PortKey68_0_5 : decide (((68,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem164)
#print axioms case2PortKey68_0_5

theorem case2PortValue68_0_6 : case2RowOk ((68,⟨3,1,1,1,6,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry169 case2PortBLookup169 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_0_0_batch).2).2).1))
#print axioms case2PortValue68_0_6

theorem case2PortKey68_0_6 : decide (((68,⟨3,1,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem169)
#print axioms case2PortKey68_0_6

theorem case2PortValue68_0_7 : case2RowOk ((68,⟨3,1,1,1,7,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry177 case2PortBLookup177 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_0_0_batch).2).2).2))
#print axioms case2PortValue68_0_7

theorem case2PortKey68_0_7 : decide (((68,⟨3,1,1,1,7,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem177)
#print axioms case2PortKey68_0_7

theorem case2PortValues68Part0 : case2R68Part0.all case2RowOk = true := by
  simp only [case2R68Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue68_0_0, case2PortValue68_0_1, case2PortValue68_0_2, case2PortValue68_0_3, case2PortValue68_0_4, case2PortValue68_0_5, case2PortValue68_0_6, case2PortValue68_0_7]
#print axioms case2PortValues68Part0

theorem case2PortKeys68Part0 : case2R68Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R68Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey68_0_0, case2PortKey68_0_1, case2PortKey68_0_2, case2PortKey68_0_3, case2PortKey68_0_4, case2PortKey68_0_5, case2PortKey68_0_6, case2PortKey68_0_7, True.intro⟩
#print axioms case2PortKeys68Part0

private theorem case2PortValue68_1_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry156.2) && (sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry158.2)) && ((sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry161.2) && (sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry165.2))) && (((sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry170.2) && (sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry178.2)) && ((sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry162.2) && (sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry166.2)))) = true := by decide +kernel

theorem case2PortValue68_1_0 : case2RowOk ((68,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry156 case2PortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_1_0_batch).1).1).1))
#print axioms case2PortValue68_1_0

theorem case2PortKey68_1_0 : decide (((68,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey68_1_0

theorem case2PortValue68_1_1 : case2RowOk ((68,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry158 case2PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_1_0_batch).1).1).2))
#print axioms case2PortValue68_1_1

theorem case2PortKey68_1_1 : decide (((68,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey68_1_1

theorem case2PortValue68_1_2 : case2RowOk ((68,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry161 case2PortBLookup161 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_1_0_batch).1).2).1))
#print axioms case2PortValue68_1_2

theorem case2PortKey68_1_2 : decide (((68,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem161)
#print axioms case2PortKey68_1_2

theorem case2PortValue68_1_3 : case2RowOk ((68,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry165 case2PortBLookup165 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_1_0_batch).1).2).2))
#print axioms case2PortValue68_1_3

theorem case2PortKey68_1_3 : decide (((68,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem165)
#print axioms case2PortKey68_1_3

theorem case2PortValue68_1_4 : case2RowOk ((68,⟨3,1,1,1,4,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry170 case2PortBLookup170 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_1_0_batch).2).1).1))
#print axioms case2PortValue68_1_4

theorem case2PortKey68_1_4 : decide (((68,⟨3,1,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem170)
#print axioms case2PortKey68_1_4

theorem case2PortValue68_1_5 : case2RowOk ((68,⟨3,1,1,1,5,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry178 case2PortBLookup178 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_1_0_batch).2).1).2))
#print axioms case2PortValue68_1_5

theorem case2PortKey68_1_5 : decide (((68,⟨3,1,1,1,5,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem178)
#print axioms case2PortKey68_1_5

theorem case2PortValue68_1_6 : case2RowOk ((68,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry162 case2PortBLookup162 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_1_0_batch).2).2).1))
#print axioms case2PortValue68_1_6

theorem case2PortKey68_1_6 : decide (((68,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem162)
#print axioms case2PortKey68_1_6

theorem case2PortValue68_1_7 : case2RowOk ((68,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry166 case2PortBLookup166 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_1_0_batch).2).2).2))
#print axioms case2PortValue68_1_7

theorem case2PortKey68_1_7 : decide (((68,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem166)
#print axioms case2PortKey68_1_7

theorem case2PortValues68Part1 : case2R68Part1.all case2RowOk = true := by
  simp only [case2R68Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue68_1_0, case2PortValue68_1_1, case2PortValue68_1_2, case2PortValue68_1_3, case2PortValue68_1_4, case2PortValue68_1_5, case2PortValue68_1_6, case2PortValue68_1_7]
#print axioms case2PortValues68Part1

theorem case2PortKeys68Part1 : case2R68Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R68Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey68_1_0, case2PortKey68_1_1, case2PortKey68_1_2, case2PortKey68_1_3, case2PortKey68_1_4, case2PortKey68_1_5, case2PortKey68_1_6, case2PortKey68_1_7, True.intro⟩
#print axioms case2PortKeys68Part1

private theorem case2PortValue68_2_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry171.2) && (sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry179.2)) && ((sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry172.2) && (sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry180.2))) && (((sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry173.2) && (sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry181.2)) && ((sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry182.2) && (sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry183.2)))) = true := by decide +kernel

theorem case2PortValue68_2_0 : case2RowOk ((68,⟨3,1,1,1,2,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry171 case2PortBLookup171 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_2_0_batch).1).1).1))
#print axioms case2PortValue68_2_0

theorem case2PortKey68_2_0 : decide (((68,⟨3,1,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem171)
#print axioms case2PortKey68_2_0

theorem case2PortValue68_2_1 : case2RowOk ((68,⟨3,1,1,1,3,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry179 case2PortBLookup179 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_2_0_batch).1).1).2))
#print axioms case2PortValue68_2_1

theorem case2PortKey68_2_1 : decide (((68,⟨3,1,1,1,3,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem179)
#print axioms case2PortKey68_2_1

theorem case2PortValue68_2_2 : case2RowOk ((68,⟨3,1,1,1,0,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry172 case2PortBLookup172 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_2_0_batch).1).2).1))
#print axioms case2PortValue68_2_2

theorem case2PortKey68_2_2 : decide (((68,⟨3,1,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem172)
#print axioms case2PortKey68_2_2

theorem case2PortValue68_2_3 : case2RowOk ((68,⟨3,1,1,1,1,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry180 case2PortBLookup180 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_2_0_batch).1).2).2))
#print axioms case2PortValue68_2_3

theorem case2PortKey68_2_3 : decide (((68,⟨3,1,1,1,1,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem180)
#print axioms case2PortKey68_2_3

theorem case2PortValue68_2_4 : case2RowOk ((68,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry173 case2PortBLookup173 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_2_0_batch).2).1).1))
#print axioms case2PortValue68_2_4

theorem case2PortKey68_2_4 : decide (((68,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem173)
#print axioms case2PortKey68_2_4

theorem case2PortValue68_2_5 : case2RowOk ((68,⟨3,1,1,2,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry181 case2PortBLookup181 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_2_0_batch).2).1).2))
#print axioms case2PortValue68_2_5

theorem case2PortKey68_2_5 : decide (((68,⟨3,1,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem181)
#print axioms case2PortKey68_2_5

theorem case2PortValue68_2_6 : case2RowOk ((68,⟨3,1,1,2,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry182 case2PortBLookup182 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_2_0_batch).2).2).1))
#print axioms case2PortValue68_2_6

theorem case2PortKey68_2_6 : decide (((68,⟨3,1,1,2,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem182)
#print axioms case2PortKey68_2_6

theorem case2PortValue68_2_7 : case2RowOk ((68,⟨3,1,1,2,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry183 case2PortBLookup183 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_2_0_batch).2).2).2))
#print axioms case2PortValue68_2_7

theorem case2PortKey68_2_7 : decide (((68,⟨3,1,1,2,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem183)
#print axioms case2PortKey68_2_7

theorem case2PortValues68Part2 : case2R68Part2.all case2RowOk = true := by
  simp only [case2R68Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue68_2_0, case2PortValue68_2_1, case2PortValue68_2_2, case2PortValue68_2_3, case2PortValue68_2_4, case2PortValue68_2_5, case2PortValue68_2_6, case2PortValue68_2_7]
#print axioms case2PortValues68Part2

theorem case2PortKeys68Part2 : case2R68Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R68Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey68_2_0, case2PortKey68_2_1, case2PortKey68_2_2, case2PortKey68_2_3, case2PortKey68_2_4, case2PortKey68_2_5, case2PortKey68_2_6, case2PortKey68_2_7, True.intro⟩
#print axioms case2PortKeys68Part2

private theorem case2PortValue68_3_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry159.2) && (sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry163.2)) && ((sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry167.2) && (sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry174.2))) && (((sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry184.2) && (sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry168.2)) && ((sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry175.2) && (sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry185.2)))) = true := by decide +kernel

theorem case2PortValue68_3_0 : case2RowOk ((68,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry159 case2PortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_3_0_batch).1).1).1))
#print axioms case2PortValue68_3_0

theorem case2PortKey68_3_0 : decide (((68,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem159)
#print axioms case2PortKey68_3_0

theorem case2PortValue68_3_1 : case2RowOk ((68,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry163 case2PortBLookup163 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_3_0_batch).1).1).2))
#print axioms case2PortValue68_3_1

theorem case2PortKey68_3_1 : decide (((68,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem163)
#print axioms case2PortKey68_3_1

theorem case2PortValue68_3_2 : case2RowOk ((68,⟨3,1,2,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry167 case2PortBLookup167 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_3_0_batch).1).2).1))
#print axioms case2PortValue68_3_2

theorem case2PortKey68_3_2 : decide (((68,⟨3,1,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem167)
#print axioms case2PortKey68_3_2

theorem case2PortValue68_3_3 : case2RowOk ((68,⟨3,1,2,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry174 case2PortBLookup174 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_3_0_batch).1).2).2))
#print axioms case2PortValue68_3_3

theorem case2PortKey68_3_3 : decide (((68,⟨3,1,2,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem174)
#print axioms case2PortKey68_3_3

theorem case2PortValue68_3_4 : case2RowOk ((68,⟨3,1,2,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry184 case2PortBLookup184 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_3_0_batch).2).1).1))
#print axioms case2PortValue68_3_4

theorem case2PortKey68_3_4 : decide (((68,⟨3,1,2,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem184)
#print axioms case2PortKey68_3_4

theorem case2PortValue68_3_5 : case2RowOk ((68,⟨3,1,2,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry168 case2PortBLookup168 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_3_0_batch).2).1).2))
#print axioms case2PortValue68_3_5

theorem case2PortKey68_3_5 : decide (((68,⟨3,1,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem168)
#print axioms case2PortKey68_3_5

theorem case2PortValue68_3_6 : case2RowOk ((68,⟨3,1,2,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry175 case2PortBLookup175 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_3_0_batch).2).2).1))
#print axioms case2PortValue68_3_6

theorem case2PortKey68_3_6 : decide (((68,⟨3,1,2,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem175)
#print axioms case2PortKey68_3_6

theorem case2PortValue68_3_7 : case2RowOk ((68,⟨3,1,2,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry185 case2PortBLookup185 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue68_3_0_batch).2).2).2))
#print axioms case2PortValue68_3_7

theorem case2PortKey68_3_7 : decide (((68,⟨3,1,2,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem185)
#print axioms case2PortKey68_3_7

theorem case2PortValues68Part3 : case2R68Part3.all case2RowOk = true := by
  simp only [case2R68Part3, List.all_cons, List.all_nil, Bool.true_and, case2PortValue68_3_0, case2PortValue68_3_1, case2PortValue68_3_2, case2PortValue68_3_3, case2PortValue68_3_4, case2PortValue68_3_5, case2PortValue68_3_6, case2PortValue68_3_7]
#print axioms case2PortValues68Part3

theorem case2PortKeys68Part3 : case2R68Part3.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R68Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey68_3_0, case2PortKey68_3_1, case2PortKey68_3_2, case2PortKey68_3_3, case2PortKey68_3_4, case2PortKey68_3_5, case2PortKey68_3_6, case2PortKey68_3_7, True.intro⟩
#print axioms case2PortKeys68Part3

private theorem case2PortValue68_4_0_batch :
    ((sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry186.2) && ((sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry176.2) && (sparseRow (case2LookupBlock case2BlockCache 68) case2BEntry187.2))) = true := by decide +kernel

theorem case2PortValue68_4_0 : case2RowOk ((68,⟨3,1,2,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry186 case2PortBLookup186 (decide_eq_true (sparseRow_zero (sparseRow_split case2PortValue68_4_0_batch).1))
#print axioms case2PortValue68_4_0

theorem case2PortKey68_4_0 : decide (((68,⟨3,1,2,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem186)
#print axioms case2PortKey68_4_0

theorem case2PortValue68_4_1 : case2RowOk ((68,⟨3,1,3,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry176 case2PortBLookup176 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue68_4_0_batch).2).1))
#print axioms case2PortValue68_4_1

theorem case2PortKey68_4_1 : decide (((68,⟨3,1,3,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem176)
#print axioms case2PortKey68_4_1

theorem case2PortValue68_4_2 : case2RowOk ((68,⟨3,1,3,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 68 case2BEntry187 case2PortBLookup187 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue68_4_0_batch).2).2))
#print axioms case2PortValue68_4_2

theorem case2PortKey68_4_2 : decide (((68,⟨3,1,3,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem187)
#print axioms case2PortKey68_4_2

theorem case2PortValues68Part4 : case2R68Part4.all case2RowOk = true := by
  simp only [case2R68Part4, List.all_cons, List.all_nil, Bool.true_and, case2PortValue68_4_0, case2PortValue68_4_1, case2PortValue68_4_2]
#print axioms case2PortValues68Part4

theorem case2PortKeys68Part4 : case2R68Part4.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R68Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey68_4_0, case2PortKey68_4_1, case2PortKey68_4_2, True.intro⟩
#print axioms case2PortKeys68Part4

theorem case2PortValues68 : case2R68.all case2RowOk = true := by
  simp only [case2R68, List.all_append, Bool.true_and, case2PortValues68Part0, case2PortValues68Part1, case2PortValues68Part2, case2PortValues68Part3, case2PortValues68Part4]
#print axioms case2PortValues68

theorem case2PortKeys68 : case2R68.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R68, List.all_append, Bool.true_and, case2PortKeys68Part0, case2PortKeys68Part1, case2PortKeys68Part2, case2PortKeys68Part3, case2PortKeys68Part4]
#print axioms case2PortKeys68

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue69_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry153.2) && (sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry154.2)) && ((sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry155.2) && (sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry157.2))) && (((sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry160.2) && (sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry164.2)) && ((sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry169.2) && (sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry177.2)))) = true := by decide +kernel

theorem case2PortValue69_0_0 : case2RowOk ((69,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_0_0_batch).1).1).1))
#print axioms case2PortValue69_0_0

theorem case2PortKey69_0_0 : decide (((69,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey69_0_0

theorem case2PortValue69_0_1 : case2RowOk ((69,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_0_0_batch).1).1).2))
#print axioms case2PortValue69_0_1

theorem case2PortKey69_0_1 : decide (((69,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey69_0_1

theorem case2PortValue69_0_2 : case2RowOk ((69,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry155 case2PortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_0_0_batch).1).2).1))
#print axioms case2PortValue69_0_2

theorem case2PortKey69_0_2 : decide (((69,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey69_0_2

theorem case2PortValue69_0_3 : case2RowOk ((69,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry157 case2PortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_0_0_batch).1).2).2))
#print axioms case2PortValue69_0_3

theorem case2PortKey69_0_3 : decide (((69,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey69_0_3

theorem case2PortValue69_0_4 : case2RowOk ((69,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry160 case2PortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_0_0_batch).2).1).1))
#print axioms case2PortValue69_0_4

theorem case2PortKey69_0_4 : decide (((69,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem160)
#print axioms case2PortKey69_0_4

theorem case2PortValue69_0_5 : case2RowOk ((69,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry164 case2PortBLookup164 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_0_0_batch).2).1).2))
#print axioms case2PortValue69_0_5

theorem case2PortKey69_0_5 : decide (((69,⟨3,1,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem164)
#print axioms case2PortKey69_0_5

theorem case2PortValue69_0_6 : case2RowOk ((69,⟨3,1,1,1,6,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry169 case2PortBLookup169 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_0_0_batch).2).2).1))
#print axioms case2PortValue69_0_6

theorem case2PortKey69_0_6 : decide (((69,⟨3,1,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem169)
#print axioms case2PortKey69_0_6

theorem case2PortValue69_0_7 : case2RowOk ((69,⟨3,1,1,1,7,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry177 case2PortBLookup177 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_0_0_batch).2).2).2))
#print axioms case2PortValue69_0_7

theorem case2PortKey69_0_7 : decide (((69,⟨3,1,1,1,7,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem177)
#print axioms case2PortKey69_0_7

theorem case2PortValues69Part0 : case2R69Part0.all case2RowOk = true := by
  simp only [case2R69Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue69_0_0, case2PortValue69_0_1, case2PortValue69_0_2, case2PortValue69_0_3, case2PortValue69_0_4, case2PortValue69_0_5, case2PortValue69_0_6, case2PortValue69_0_7]
#print axioms case2PortValues69Part0

theorem case2PortKeys69Part0 : case2R69Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R69Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey69_0_0, case2PortKey69_0_1, case2PortKey69_0_2, case2PortKey69_0_3, case2PortKey69_0_4, case2PortKey69_0_5, case2PortKey69_0_6, case2PortKey69_0_7, True.intro⟩
#print axioms case2PortKeys69Part0

private theorem case2PortValue69_1_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry188.2) && (sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry156.2)) && ((sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry158.2) && (sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry161.2))) && (((sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry165.2) && (sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry170.2)) && ((sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry178.2) && (sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry189.2)))) = true := by decide +kernel

theorem case2PortValue69_1_0 : case2RowOk ((69,⟨3,1,1,1,8,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry188 case2PortBLookup188 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_1_0_batch).1).1).1))
#print axioms case2PortValue69_1_0

theorem case2PortKey69_1_0 : decide (((69,⟨3,1,1,1,8,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem188)
#print axioms case2PortKey69_1_0

theorem case2PortValue69_1_1 : case2RowOk ((69,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry156 case2PortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_1_0_batch).1).1).2))
#print axioms case2PortValue69_1_1

theorem case2PortKey69_1_1 : decide (((69,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey69_1_1

theorem case2PortValue69_1_2 : case2RowOk ((69,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry158 case2PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_1_0_batch).1).2).1))
#print axioms case2PortValue69_1_2

theorem case2PortKey69_1_2 : decide (((69,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey69_1_2

theorem case2PortValue69_1_3 : case2RowOk ((69,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry161 case2PortBLookup161 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_1_0_batch).1).2).2))
#print axioms case2PortValue69_1_3

theorem case2PortKey69_1_3 : decide (((69,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem161)
#print axioms case2PortKey69_1_3

theorem case2PortValue69_1_4 : case2RowOk ((69,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry165 case2PortBLookup165 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_1_0_batch).2).1).1))
#print axioms case2PortValue69_1_4

theorem case2PortKey69_1_4 : decide (((69,⟨3,1,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem165)
#print axioms case2PortKey69_1_4

theorem case2PortValue69_1_5 : case2RowOk ((69,⟨3,1,1,1,4,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry170 case2PortBLookup170 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_1_0_batch).2).1).2))
#print axioms case2PortValue69_1_5

theorem case2PortKey69_1_5 : decide (((69,⟨3,1,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem170)
#print axioms case2PortKey69_1_5

theorem case2PortValue69_1_6 : case2RowOk ((69,⟨3,1,1,1,5,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry178 case2PortBLookup178 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_1_0_batch).2).2).1))
#print axioms case2PortValue69_1_6

theorem case2PortKey69_1_6 : decide (((69,⟨3,1,1,1,5,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem178)
#print axioms case2PortKey69_1_6

theorem case2PortValue69_1_7 : case2RowOk ((69,⟨3,1,1,1,6,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry189 case2PortBLookup189 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_1_0_batch).2).2).2))
#print axioms case2PortValue69_1_7

theorem case2PortKey69_1_7 : decide (((69,⟨3,1,1,1,6,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem189)
#print axioms case2PortKey69_1_7

theorem case2PortValues69Part1 : case2R69Part1.all case2RowOk = true := by
  simp only [case2R69Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue69_1_0, case2PortValue69_1_1, case2PortValue69_1_2, case2PortValue69_1_3, case2PortValue69_1_4, case2PortValue69_1_5, case2PortValue69_1_6, case2PortValue69_1_7]
#print axioms case2PortValues69Part1

theorem case2PortKeys69Part1 : case2R69Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R69Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey69_1_0, case2PortKey69_1_1, case2PortKey69_1_2, case2PortKey69_1_3, case2PortKey69_1_4, case2PortKey69_1_5, case2PortKey69_1_6, case2PortKey69_1_7, True.intro⟩
#print axioms case2PortKeys69Part1

private theorem case2PortValue69_2_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry162.2) && (sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry166.2)) && ((sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry171.2) && (sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry179.2))) && (((sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry190.2) && (sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry172.2)) && ((sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry180.2) && (sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry191.2)))) = true := by decide +kernel

theorem case2PortValue69_2_0 : case2RowOk ((69,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry162 case2PortBLookup162 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_2_0_batch).1).1).1))
#print axioms case2PortValue69_2_0

theorem case2PortKey69_2_0 : decide (((69,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem162)
#print axioms case2PortKey69_2_0

theorem case2PortValue69_2_1 : case2RowOk ((69,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry166 case2PortBLookup166 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_2_0_batch).1).1).2))
#print axioms case2PortValue69_2_1

theorem case2PortKey69_2_1 : decide (((69,⟨3,1,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem166)
#print axioms case2PortKey69_2_1

theorem case2PortValue69_2_2 : case2RowOk ((69,⟨3,1,1,1,2,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry171 case2PortBLookup171 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_2_0_batch).1).2).1))
#print axioms case2PortValue69_2_2

theorem case2PortKey69_2_2 : decide (((69,⟨3,1,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem171)
#print axioms case2PortKey69_2_2

theorem case2PortValue69_2_3 : case2RowOk ((69,⟨3,1,1,1,3,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry179 case2PortBLookup179 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_2_0_batch).1).2).2))
#print axioms case2PortValue69_2_3

theorem case2PortKey69_2_3 : decide (((69,⟨3,1,1,1,3,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem179)
#print axioms case2PortKey69_2_3

theorem case2PortValue69_2_4 : case2RowOk ((69,⟨3,1,1,1,4,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry190 case2PortBLookup190 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_2_0_batch).2).1).1))
#print axioms case2PortValue69_2_4

theorem case2PortKey69_2_4 : decide (((69,⟨3,1,1,1,4,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem190)
#print axioms case2PortKey69_2_4

theorem case2PortValue69_2_5 : case2RowOk ((69,⟨3,1,1,1,0,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry172 case2PortBLookup172 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_2_0_batch).2).1).2))
#print axioms case2PortValue69_2_5

theorem case2PortKey69_2_5 : decide (((69,⟨3,1,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem172)
#print axioms case2PortKey69_2_5

theorem case2PortValue69_2_6 : case2RowOk ((69,⟨3,1,1,1,1,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry180 case2PortBLookup180 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_2_0_batch).2).2).1))
#print axioms case2PortValue69_2_6

theorem case2PortKey69_2_6 : decide (((69,⟨3,1,1,1,1,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem180)
#print axioms case2PortKey69_2_6

theorem case2PortValue69_2_7 : case2RowOk ((69,⟨3,1,1,1,2,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry191 case2PortBLookup191 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_2_0_batch).2).2).2))
#print axioms case2PortValue69_2_7

theorem case2PortKey69_2_7 : decide (((69,⟨3,1,1,1,2,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem191)
#print axioms case2PortKey69_2_7

theorem case2PortValues69Part2 : case2R69Part2.all case2RowOk = true := by
  simp only [case2R69Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue69_2_0, case2PortValue69_2_1, case2PortValue69_2_2, case2PortValue69_2_3, case2PortValue69_2_4, case2PortValue69_2_5, case2PortValue69_2_6, case2PortValue69_2_7]
#print axioms case2PortValues69Part2

theorem case2PortKeys69Part2 : case2R69Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R69Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey69_2_0, case2PortKey69_2_1, case2PortKey69_2_2, case2PortKey69_2_3, case2PortKey69_2_4, case2PortKey69_2_5, case2PortKey69_2_6, case2PortKey69_2_7, True.intro⟩
#print axioms case2PortKeys69Part2

private theorem case2PortValue69_3_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry192.2) && (sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry173.2)) && ((sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry181.2) && (sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry182.2))) && (((sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry193.2) && (sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry194.2)) && ((sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry183.2) && (sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry195.2)))) = true := by decide +kernel

theorem case2PortValue69_3_0 : case2RowOk ((69,⟨3,1,1,1,0,4⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry192 case2PortBLookup192 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_3_0_batch).1).1).1))
#print axioms case2PortValue69_3_0

theorem case2PortKey69_3_0 : decide (((69,⟨3,1,1,1,0,4⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem192)
#print axioms case2PortKey69_3_0

theorem case2PortValue69_3_1 : case2RowOk ((69,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry173 case2PortBLookup173 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_3_0_batch).1).1).2))
#print axioms case2PortValue69_3_1

theorem case2PortKey69_3_1 : decide (((69,⟨3,1,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem173)
#print axioms case2PortKey69_3_1

theorem case2PortValue69_3_2 : case2RowOk ((69,⟨3,1,1,2,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry181 case2PortBLookup181 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_3_0_batch).1).2).1))
#print axioms case2PortValue69_3_2

theorem case2PortKey69_3_2 : decide (((69,⟨3,1,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem181)
#print axioms case2PortKey69_3_2

theorem case2PortValue69_3_3 : case2RowOk ((69,⟨3,1,1,2,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry182 case2PortBLookup182 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_3_0_batch).1).2).2))
#print axioms case2PortValue69_3_3

theorem case2PortKey69_3_3 : decide (((69,⟨3,1,1,2,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem182)
#print axioms case2PortKey69_3_3

theorem case2PortValue69_3_4 : case2RowOk ((69,⟨3,1,1,2,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry193 case2PortBLookup193 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_3_0_batch).2).1).1))
#print axioms case2PortValue69_3_4

theorem case2PortKey69_3_4 : decide (((69,⟨3,1,1,2,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem193)
#print axioms case2PortKey69_3_4

theorem case2PortValue69_3_5 : case2RowOk ((69,⟨3,1,1,2,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry194 case2PortBLookup194 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_3_0_batch).2).1).2))
#print axioms case2PortValue69_3_5

theorem case2PortKey69_3_5 : decide (((69,⟨3,1,1,2,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem194)
#print axioms case2PortKey69_3_5

theorem case2PortValue69_3_6 : case2RowOk ((69,⟨3,1,1,2,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry183 case2PortBLookup183 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_3_0_batch).2).2).1))
#print axioms case2PortValue69_3_6

theorem case2PortKey69_3_6 : decide (((69,⟨3,1,1,2,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem183)
#print axioms case2PortKey69_3_6

theorem case2PortValue69_3_7 : case2RowOk ((69,⟨3,1,1,2,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry195 case2PortBLookup195 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_3_0_batch).2).2).2))
#print axioms case2PortValue69_3_7

theorem case2PortKey69_3_7 : decide (((69,⟨3,1,1,2,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem195)
#print axioms case2PortKey69_3_7

theorem case2PortValues69Part3 : case2R69Part3.all case2RowOk = true := by
  simp only [case2R69Part3, List.all_cons, List.all_nil, Bool.true_and, case2PortValue69_3_0, case2PortValue69_3_1, case2PortValue69_3_2, case2PortValue69_3_3, case2PortValue69_3_4, case2PortValue69_3_5, case2PortValue69_3_6, case2PortValue69_3_7]
#print axioms case2PortValues69Part3

theorem case2PortKeys69Part3 : case2R69Part3.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R69Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey69_3_0, case2PortKey69_3_1, case2PortKey69_3_2, case2PortKey69_3_3, case2PortKey69_3_4, case2PortKey69_3_5, case2PortKey69_3_6, case2PortKey69_3_7, True.intro⟩
#print axioms case2PortKeys69Part3

private theorem case2PortValue69_4_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry196.2) && (sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry197.2)) && ((sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry198.2) && (sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry159.2))) && (((sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry163.2) && (sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry167.2)) && ((sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry174.2) && (sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry184.2)))) = true := by decide +kernel

theorem case2PortValue69_4_0 : case2RowOk ((69,⟨3,1,1,2,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry196 case2PortBLookup196 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_4_0_batch).1).1).1))
#print axioms case2PortValue69_4_0

theorem case2PortKey69_4_0 : decide (((69,⟨3,1,1,2,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem196)
#print axioms case2PortKey69_4_0

theorem case2PortValue69_4_1 : case2RowOk ((69,⟨3,1,1,2,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry197 case2PortBLookup197 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_4_0_batch).1).1).2))
#print axioms case2PortValue69_4_1

theorem case2PortKey69_4_1 : decide (((69,⟨3,1,1,2,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem197)
#print axioms case2PortKey69_4_1

theorem case2PortValue69_4_2 : case2RowOk ((69,⟨3,1,1,3,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry198 case2PortBLookup198 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_4_0_batch).1).2).1))
#print axioms case2PortValue69_4_2

theorem case2PortKey69_4_2 : decide (((69,⟨3,1,1,3,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem198)
#print axioms case2PortKey69_4_2

theorem case2PortValue69_4_3 : case2RowOk ((69,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry159 case2PortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_4_0_batch).1).2).2))
#print axioms case2PortValue69_4_3

theorem case2PortKey69_4_3 : decide (((69,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem159)
#print axioms case2PortKey69_4_3

theorem case2PortValue69_4_4 : case2RowOk ((69,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry163 case2PortBLookup163 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_4_0_batch).2).1).1))
#print axioms case2PortValue69_4_4

theorem case2PortKey69_4_4 : decide (((69,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem163)
#print axioms case2PortKey69_4_4

theorem case2PortValue69_4_5 : case2RowOk ((69,⟨3,1,2,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry167 case2PortBLookup167 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_4_0_batch).2).1).2))
#print axioms case2PortValue69_4_5

theorem case2PortKey69_4_5 : decide (((69,⟨3,1,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem167)
#print axioms case2PortKey69_4_5

theorem case2PortValue69_4_6 : case2RowOk ((69,⟨3,1,2,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry174 case2PortBLookup174 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_4_0_batch).2).2).1))
#print axioms case2PortValue69_4_6

theorem case2PortKey69_4_6 : decide (((69,⟨3,1,2,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem174)
#print axioms case2PortKey69_4_6

theorem case2PortValue69_4_7 : case2RowOk ((69,⟨3,1,2,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry184 case2PortBLookup184 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_4_0_batch).2).2).2))
#print axioms case2PortValue69_4_7

theorem case2PortKey69_4_7 : decide (((69,⟨3,1,2,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem184)
#print axioms case2PortKey69_4_7

theorem case2PortValues69Part4 : case2R69Part4.all case2RowOk = true := by
  simp only [case2R69Part4, List.all_cons, List.all_nil, Bool.true_and, case2PortValue69_4_0, case2PortValue69_4_1, case2PortValue69_4_2, case2PortValue69_4_3, case2PortValue69_4_4, case2PortValue69_4_5, case2PortValue69_4_6, case2PortValue69_4_7]
#print axioms case2PortValues69Part4

theorem case2PortKeys69Part4 : case2R69Part4.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R69Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey69_4_0, case2PortKey69_4_1, case2PortKey69_4_2, case2PortKey69_4_3, case2PortKey69_4_4, case2PortKey69_4_5, case2PortKey69_4_6, case2PortKey69_4_7, True.intro⟩
#print axioms case2PortKeys69Part4

private theorem case2PortValue69_5_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry199.2) && (sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry168.2)) && ((sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry175.2) && (sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry185.2))) && (((sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry200.2) && (sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry186.2)) && ((sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry201.2) && (sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry176.2)))) = true := by decide +kernel

theorem case2PortValue69_5_0 : case2RowOk ((69,⟨3,1,2,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry199 case2PortBLookup199 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_5_0_batch).1).1).1))
#print axioms case2PortValue69_5_0

theorem case2PortKey69_5_0 : decide (((69,⟨3,1,2,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem199)
#print axioms case2PortKey69_5_0

theorem case2PortValue69_5_1 : case2RowOk ((69,⟨3,1,2,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry168 case2PortBLookup168 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_5_0_batch).1).1).2))
#print axioms case2PortValue69_5_1

theorem case2PortKey69_5_1 : decide (((69,⟨3,1,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem168)
#print axioms case2PortKey69_5_1

theorem case2PortValue69_5_2 : case2RowOk ((69,⟨3,1,2,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry175 case2PortBLookup175 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_5_0_batch).1).2).1))
#print axioms case2PortValue69_5_2

theorem case2PortKey69_5_2 : decide (((69,⟨3,1,2,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem175)
#print axioms case2PortKey69_5_2

theorem case2PortValue69_5_3 : case2RowOk ((69,⟨3,1,2,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry185 case2PortBLookup185 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_5_0_batch).1).2).2))
#print axioms case2PortValue69_5_3

theorem case2PortKey69_5_3 : decide (((69,⟨3,1,2,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem185)
#print axioms case2PortKey69_5_3

theorem case2PortValue69_5_4 : case2RowOk ((69,⟨3,1,2,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry200 case2PortBLookup200 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_5_0_batch).2).1).1))
#print axioms case2PortValue69_5_4

theorem case2PortKey69_5_4 : decide (((69,⟨3,1,2,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem200)
#print axioms case2PortKey69_5_4

theorem case2PortValue69_5_5 : case2RowOk ((69,⟨3,1,2,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry186 case2PortBLookup186 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_5_0_batch).2).1).2))
#print axioms case2PortValue69_5_5

theorem case2PortKey69_5_5 : decide (((69,⟨3,1,2,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem186)
#print axioms case2PortKey69_5_5

theorem case2PortValue69_5_6 : case2RowOk ((69,⟨3,1,2,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry201 case2PortBLookup201 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_5_0_batch).2).2).1))
#print axioms case2PortValue69_5_6

theorem case2PortKey69_5_6 : decide (((69,⟨3,1,2,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem201)
#print axioms case2PortKey69_5_6

theorem case2PortValue69_5_7 : case2RowOk ((69,⟨3,1,3,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry176 case2PortBLookup176 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue69_5_0_batch).2).2).2))
#print axioms case2PortValue69_5_7

theorem case2PortKey69_5_7 : decide (((69,⟨3,1,3,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem176)
#print axioms case2PortKey69_5_7

theorem case2PortValues69Part5 : case2R69Part5.all case2RowOk = true := by
  simp only [case2R69Part5, List.all_cons, List.all_nil, Bool.true_and, case2PortValue69_5_0, case2PortValue69_5_1, case2PortValue69_5_2, case2PortValue69_5_3, case2PortValue69_5_4, case2PortValue69_5_5, case2PortValue69_5_6, case2PortValue69_5_7]
#print axioms case2PortValues69Part5

theorem case2PortKeys69Part5 : case2R69Part5.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R69Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey69_5_0, case2PortKey69_5_1, case2PortKey69_5_2, case2PortKey69_5_3, case2PortKey69_5_4, case2PortKey69_5_5, case2PortKey69_5_6, case2PortKey69_5_7, True.intro⟩
#print axioms case2PortKeys69Part5

private theorem case2PortValue69_6_0_batch :
    ((sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry187.2) && ((sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry202.2) && (sparseRow (case2LookupBlock case2BlockCache 69) case2BEntry203.2))) = true := by decide +kernel

theorem case2PortValue69_6_0 : case2RowOk ((69,⟨3,1,3,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry187 case2PortBLookup187 (decide_eq_true (sparseRow_zero (sparseRow_split case2PortValue69_6_0_batch).1))
#print axioms case2PortValue69_6_0

theorem case2PortKey69_6_0 : decide (((69,⟨3,1,3,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem187)
#print axioms case2PortKey69_6_0

theorem case2PortValue69_6_1 : case2RowOk ((69,⟨3,1,3,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry202 case2PortBLookup202 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue69_6_0_batch).2).1))
#print axioms case2PortValue69_6_1

theorem case2PortKey69_6_1 : decide (((69,⟨3,1,3,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem202)
#print axioms case2PortKey69_6_1

theorem case2PortValue69_6_2 : case2RowOk ((69,⟨3,1,3,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 69 case2BEntry203 case2PortBLookup203 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue69_6_0_batch).2).2))
#print axioms case2PortValue69_6_2

theorem case2PortKey69_6_2 : decide (((69,⟨3,1,3,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem203)
#print axioms case2PortKey69_6_2

theorem case2PortValues69Part6 : case2R69Part6.all case2RowOk = true := by
  simp only [case2R69Part6, List.all_cons, List.all_nil, Bool.true_and, case2PortValue69_6_0, case2PortValue69_6_1, case2PortValue69_6_2]
#print axioms case2PortValues69Part6

theorem case2PortKeys69Part6 : case2R69Part6.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R69Part6, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey69_6_0, case2PortKey69_6_1, case2PortKey69_6_2, True.intro⟩
#print axioms case2PortKeys69Part6

theorem case2PortValues69 : case2R69.all case2RowOk = true := by
  simp only [case2R69, List.all_append, Bool.true_and, case2PortValues69Part0, case2PortValues69Part1, case2PortValues69Part2, case2PortValues69Part3, case2PortValues69Part4, case2PortValues69Part5, case2PortValues69Part6]
#print axioms case2PortValues69

theorem case2PortKeys69 : case2R69.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R69, List.all_append, Bool.true_and, case2PortKeys69Part0, case2PortKeys69Part1, case2PortKeys69Part2, case2PortKeys69Part3, case2PortKeys69Part4, case2PortKeys69Part5, case2PortKeys69Part6]
#print axioms case2PortKeys69

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue70_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry102.2) && (sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry103.2)) && ((sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry104.2) && (sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry105.2))) && (((sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry106.2) && (sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry107.2)) && ((sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry108.2) && (sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry109.2)))) = true := by decide +kernel

theorem case2PortValue70_0_0 : case2RowOk ((70,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry102 case2PortBLookup102 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_0_0_batch).1).1).1))
#print axioms case2PortValue70_0_0

theorem case2PortKey70_0_0 : decide (((70,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey70_0_0

theorem case2PortValue70_0_1 : case2RowOk ((70,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry103 case2PortBLookup103 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_0_0_batch).1).1).2))
#print axioms case2PortValue70_0_1

theorem case2PortKey70_0_1 : decide (((70,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey70_0_1

theorem case2PortValue70_0_2 : case2RowOk ((70,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry104 case2PortBLookup104 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_0_0_batch).1).2).1))
#print axioms case2PortValue70_0_2

theorem case2PortKey70_0_2 : decide (((70,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey70_0_2

theorem case2PortValue70_0_3 : case2RowOk ((70,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry105 case2PortBLookup105 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_0_0_batch).1).2).2))
#print axioms case2PortValue70_0_3

theorem case2PortKey70_0_3 : decide (((70,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem105)
#print axioms case2PortKey70_0_3

theorem case2PortValue70_0_4 : case2RowOk ((70,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry106 case2PortBLookup106 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_0_0_batch).2).1).1))
#print axioms case2PortValue70_0_4

theorem case2PortKey70_0_4 : decide (((70,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem106)
#print axioms case2PortKey70_0_4

theorem case2PortValue70_0_5 : case2RowOk ((70,⟨3,0,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry107 case2PortBLookup107 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_0_0_batch).2).1).2))
#print axioms case2PortValue70_0_5

theorem case2PortKey70_0_5 : decide (((70,⟨3,0,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem107)
#print axioms case2PortKey70_0_5

theorem case2PortValue70_0_6 : case2RowOk ((70,⟨3,0,1,1,6,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry108 case2PortBLookup108 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_0_0_batch).2).2).1))
#print axioms case2PortValue70_0_6

theorem case2PortKey70_0_6 : decide (((70,⟨3,0,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem108)
#print axioms case2PortKey70_0_6

theorem case2PortValue70_0_7 : case2RowOk ((70,⟨3,0,1,1,7,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry109 case2PortBLookup109 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_0_0_batch).2).2).2))
#print axioms case2PortValue70_0_7

theorem case2PortKey70_0_7 : decide (((70,⟨3,0,1,1,7,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem109)
#print axioms case2PortKey70_0_7

theorem case2PortValues70Part0 : case2R70Part0.all case2RowOk = true := by
  simp only [case2R70Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue70_0_0, case2PortValue70_0_1, case2PortValue70_0_2, case2PortValue70_0_3, case2PortValue70_0_4, case2PortValue70_0_5, case2PortValue70_0_6, case2PortValue70_0_7]
#print axioms case2PortValues70Part0

theorem case2PortKeys70Part0 : case2R70Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R70Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey70_0_0, case2PortKey70_0_1, case2PortKey70_0_2, case2PortKey70_0_3, case2PortKey70_0_4, case2PortKey70_0_5, case2PortKey70_0_6, case2PortKey70_0_7, True.intro⟩
#print axioms case2PortKeys70Part0

private theorem case2PortValue70_1_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry111.2) && (sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry112.2)) && ((sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry113.2) && (sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry114.2))) && (((sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry115.2) && (sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry116.2)) && ((sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry118.2) && (sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry119.2)))) = true := by decide +kernel

theorem case2PortValue70_1_0 : case2RowOk ((70,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry111 case2PortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_1_0_batch).1).1).1))
#print axioms case2PortValue70_1_0

theorem case2PortKey70_1_0 : decide (((70,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem111)
#print axioms case2PortKey70_1_0

theorem case2PortValue70_1_1 : case2RowOk ((70,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry112 case2PortBLookup112 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_1_0_batch).1).1).2))
#print axioms case2PortValue70_1_1

theorem case2PortKey70_1_1 : decide (((70,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem112)
#print axioms case2PortKey70_1_1

theorem case2PortValue70_1_2 : case2RowOk ((70,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry113 case2PortBLookup113 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_1_0_batch).1).2).1))
#print axioms case2PortValue70_1_2

theorem case2PortKey70_1_2 : decide (((70,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem113)
#print axioms case2PortKey70_1_2

theorem case2PortValue70_1_3 : case2RowOk ((70,⟨3,0,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry114 case2PortBLookup114 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_1_0_batch).1).2).2))
#print axioms case2PortValue70_1_3

theorem case2PortKey70_1_3 : decide (((70,⟨3,0,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem114)
#print axioms case2PortKey70_1_3

theorem case2PortValue70_1_4 : case2RowOk ((70,⟨3,0,1,1,4,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry115 case2PortBLookup115 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_1_0_batch).2).1).1))
#print axioms case2PortValue70_1_4

theorem case2PortKey70_1_4 : decide (((70,⟨3,0,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem115)
#print axioms case2PortKey70_1_4

theorem case2PortValue70_1_5 : case2RowOk ((70,⟨3,0,1,1,5,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry116 case2PortBLookup116 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_1_0_batch).2).1).2))
#print axioms case2PortValue70_1_5

theorem case2PortKey70_1_5 : decide (((70,⟨3,0,1,1,5,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem116)
#print axioms case2PortKey70_1_5

theorem case2PortValue70_1_6 : case2RowOk ((70,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry118 case2PortBLookup118 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_1_0_batch).2).2).1))
#print axioms case2PortValue70_1_6

theorem case2PortKey70_1_6 : decide (((70,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem118)
#print axioms case2PortKey70_1_6

theorem case2PortValue70_1_7 : case2RowOk ((70,⟨3,0,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry119 case2PortBLookup119 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_1_0_batch).2).2).2))
#print axioms case2PortValue70_1_7

theorem case2PortKey70_1_7 : decide (((70,⟨3,0,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem119)
#print axioms case2PortKey70_1_7

theorem case2PortValues70Part1 : case2R70Part1.all case2RowOk = true := by
  simp only [case2R70Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue70_1_0, case2PortValue70_1_1, case2PortValue70_1_2, case2PortValue70_1_3, case2PortValue70_1_4, case2PortValue70_1_5, case2PortValue70_1_6, case2PortValue70_1_7]
#print axioms case2PortValues70Part1

theorem case2PortKeys70Part1 : case2R70Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R70Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey70_1_0, case2PortKey70_1_1, case2PortKey70_1_2, case2PortKey70_1_3, case2PortKey70_1_4, case2PortKey70_1_5, case2PortKey70_1_6, case2PortKey70_1_7, True.intro⟩
#print axioms case2PortKeys70Part1

private theorem case2PortValue70_2_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry120.2) && (sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry121.2)) && ((sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry123.2) && (sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry124.2))) && (((sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry127.2) && (sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry128.2)) && ((sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry129.2) && (sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry130.2)))) = true := by decide +kernel

theorem case2PortValue70_2_0 : case2RowOk ((70,⟨3,0,1,1,2,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry120 case2PortBLookup120 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_2_0_batch).1).1).1))
#print axioms case2PortValue70_2_0

theorem case2PortKey70_2_0 : decide (((70,⟨3,0,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem120)
#print axioms case2PortKey70_2_0

theorem case2PortValue70_2_1 : case2RowOk ((70,⟨3,0,1,1,3,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry121 case2PortBLookup121 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_2_0_batch).1).1).2))
#print axioms case2PortValue70_2_1

theorem case2PortKey70_2_1 : decide (((70,⟨3,0,1,1,3,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem121)
#print axioms case2PortKey70_2_1

theorem case2PortValue70_2_2 : case2RowOk ((70,⟨3,0,1,1,0,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry123 case2PortBLookup123 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_2_0_batch).1).2).1))
#print axioms case2PortValue70_2_2

theorem case2PortKey70_2_2 : decide (((70,⟨3,0,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem123)
#print axioms case2PortKey70_2_2

theorem case2PortValue70_2_3 : case2RowOk ((70,⟨3,0,1,1,1,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry124 case2PortBLookup124 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_2_0_batch).1).2).2))
#print axioms case2PortValue70_2_3

theorem case2PortKey70_2_3 : decide (((70,⟨3,0,1,1,1,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem124)
#print axioms case2PortKey70_2_3

theorem case2PortValue70_2_4 : case2RowOk ((70,⟨3,0,1,2,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry127 case2PortBLookup127 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_2_0_batch).2).1).1))
#print axioms case2PortValue70_2_4

theorem case2PortKey70_2_4 : decide (((70,⟨3,0,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem127)
#print axioms case2PortKey70_2_4

theorem case2PortValue70_2_5 : case2RowOk ((70,⟨3,0,1,2,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry128 case2PortBLookup128 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_2_0_batch).2).1).2))
#print axioms case2PortValue70_2_5

theorem case2PortKey70_2_5 : decide (((70,⟨3,0,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem128)
#print axioms case2PortKey70_2_5

theorem case2PortValue70_2_6 : case2RowOk ((70,⟨3,0,1,2,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry129 case2PortBLookup129 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_2_0_batch).2).2).1))
#print axioms case2PortValue70_2_6

theorem case2PortKey70_2_6 : decide (((70,⟨3,0,1,2,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem129)
#print axioms case2PortKey70_2_6

theorem case2PortValue70_2_7 : case2RowOk ((70,⟨3,0,1,2,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry130 case2PortBLookup130 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_2_0_batch).2).2).2))
#print axioms case2PortValue70_2_7

theorem case2PortKey70_2_7 : decide (((70,⟨3,0,1,2,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem130)
#print axioms case2PortKey70_2_7

theorem case2PortValues70Part2 : case2R70Part2.all case2RowOk = true := by
  simp only [case2R70Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue70_2_0, case2PortValue70_2_1, case2PortValue70_2_2, case2PortValue70_2_3, case2PortValue70_2_4, case2PortValue70_2_5, case2PortValue70_2_6, case2PortValue70_2_7]
#print axioms case2PortValues70Part2

theorem case2PortKeys70Part2 : case2R70Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R70Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey70_2_0, case2PortKey70_2_1, case2PortKey70_2_2, case2PortKey70_2_3, case2PortKey70_2_4, case2PortKey70_2_5, case2PortKey70_2_6, case2PortKey70_2_7, True.intro⟩
#print axioms case2PortKeys70Part2

private theorem case2PortValue70_3_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry132.2) && (sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry133.2)) && ((sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry137.2) && (sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry138.2))) && (((sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry139.2) && (sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry140.2)) && ((sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry143.2) && (sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry144.2)))) = true := by decide +kernel

theorem case2PortValue70_3_0 : case2RowOk ((70,⟨3,0,1,2,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry132 case2PortBLookup132 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_3_0_batch).1).1).1))
#print axioms case2PortValue70_3_0

theorem case2PortKey70_3_0 : decide (((70,⟨3,0,1,2,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem132)
#print axioms case2PortKey70_3_0

theorem case2PortValue70_3_1 : case2RowOk ((70,⟨3,0,1,2,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry133 case2PortBLookup133 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_3_0_batch).1).1).2))
#print axioms case2PortValue70_3_1

theorem case2PortKey70_3_1 : decide (((70,⟨3,0,1,2,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem133)
#print axioms case2PortKey70_3_1

theorem case2PortValue70_3_2 : case2RowOk ((70,⟨3,0,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry137 case2PortBLookup137 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_3_0_batch).1).2).1))
#print axioms case2PortValue70_3_2

theorem case2PortKey70_3_2 : decide (((70,⟨3,0,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem137)
#print axioms case2PortKey70_3_2

theorem case2PortValue70_3_3 : case2RowOk ((70,⟨3,0,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry138 case2PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_3_0_batch).1).2).2))
#print axioms case2PortValue70_3_3

theorem case2PortKey70_3_3 : decide (((70,⟨3,0,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem138)
#print axioms case2PortKey70_3_3

theorem case2PortValue70_3_4 : case2RowOk ((70,⟨3,0,2,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry139 case2PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_3_0_batch).2).1).1))
#print axioms case2PortValue70_3_4

theorem case2PortKey70_3_4 : decide (((70,⟨3,0,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem139)
#print axioms case2PortKey70_3_4

theorem case2PortValue70_3_5 : case2RowOk ((70,⟨3,0,2,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry140 case2PortBLookup140 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_3_0_batch).2).1).2))
#print axioms case2PortValue70_3_5

theorem case2PortKey70_3_5 : decide (((70,⟨3,0,2,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem140)
#print axioms case2PortKey70_3_5

theorem case2PortValue70_3_6 : case2RowOk ((70,⟨3,0,2,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry143 case2PortBLookup143 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_3_0_batch).2).2).1))
#print axioms case2PortValue70_3_6

theorem case2PortKey70_3_6 : decide (((70,⟨3,0,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem143)
#print axioms case2PortKey70_3_6

theorem case2PortValue70_3_7 : case2RowOk ((70,⟨3,0,2,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry144 case2PortBLookup144 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue70_3_0_batch).2).2).2))
#print axioms case2PortValue70_3_7

theorem case2PortKey70_3_7 : decide (((70,⟨3,0,2,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem144)
#print axioms case2PortKey70_3_7

theorem case2PortValues70Part3 : case2R70Part3.all case2RowOk = true := by
  simp only [case2R70Part3, List.all_cons, List.all_nil, Bool.true_and, case2PortValue70_3_0, case2PortValue70_3_1, case2PortValue70_3_2, case2PortValue70_3_3, case2PortValue70_3_4, case2PortValue70_3_5, case2PortValue70_3_6, case2PortValue70_3_7]
#print axioms case2PortValues70Part3

theorem case2PortKeys70Part3 : case2R70Part3.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R70Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey70_3_0, case2PortKey70_3_1, case2PortKey70_3_2, case2PortKey70_3_3, case2PortKey70_3_4, case2PortKey70_3_5, case2PortKey70_3_6, case2PortKey70_3_7, True.intro⟩
#print axioms case2PortKeys70Part3

private theorem case2PortValue70_4_0_batch :
    ((sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry153.2) && (sparseRow (case2LookupBlock case2BlockCache 70) case2BEntry154.2)) = true := by decide +kernel

theorem case2PortValue70_4_0 : case2RowOk ((70,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split case2PortValue70_4_0_batch).1))
#print axioms case2PortValue70_4_0

theorem case2PortKey70_4_0 : decide (((70,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey70_4_0

theorem case2PortValue70_4_1 : case2RowOk ((70,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 70 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split case2PortValue70_4_0_batch).2))
#print axioms case2PortValue70_4_1

theorem case2PortKey70_4_1 : decide (((70,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey70_4_1

theorem case2PortValues70Part4 : case2R70Part4.all case2RowOk = true := by
  simp only [case2R70Part4, List.all_cons, List.all_nil, Bool.true_and, case2PortValue70_4_0, case2PortValue70_4_1]
#print axioms case2PortValues70Part4

theorem case2PortKeys70Part4 : case2R70Part4.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R70Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey70_4_0, case2PortKey70_4_1, True.intro⟩
#print axioms case2PortKeys70Part4

theorem case2PortValues70 : case2R70.all case2RowOk = true := by
  simp only [case2R70, List.all_append, Bool.true_and, case2PortValues70Part0, case2PortValues70Part1, case2PortValues70Part2, case2PortValues70Part3, case2PortValues70Part4]
#print axioms case2PortValues70

theorem case2PortKeys70 : case2R70.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R70, List.all_append, Bool.true_and, case2PortKeys70Part0, case2PortKeys70Part1, case2PortKeys70Part2, case2PortKeys70Part3, case2PortKeys70Part4]
#print axioms case2PortKeys70

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue71_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 71) case2BEntry102.2) && (sparseRow (case2LookupBlock case2BlockCache 71) case2BEntry103.2)) && ((sparseRow (case2LookupBlock case2BlockCache 71) case2BEntry104.2) && (sparseRow (case2LookupBlock case2BlockCache 71) case2BEntry105.2))) && (((sparseRow (case2LookupBlock case2BlockCache 71) case2BEntry106.2) && (sparseRow (case2LookupBlock case2BlockCache 71) case2BEntry107.2)) && ((sparseRow (case2LookupBlock case2BlockCache 71) case2BEntry111.2) && (sparseRow (case2LookupBlock case2BlockCache 71) case2BEntry112.2)))) = true := by decide +kernel

theorem case2PortValue71_0_0 : case2RowOk ((71,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 71 case2BEntry102 case2PortBLookup102 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue71_0_0_batch).1).1).1))
#print axioms case2PortValue71_0_0

theorem case2PortKey71_0_0 : decide (((71,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey71_0_0

theorem case2PortValue71_0_1 : case2RowOk ((71,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 71 case2BEntry103 case2PortBLookup103 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue71_0_0_batch).1).1).2))
#print axioms case2PortValue71_0_1

theorem case2PortKey71_0_1 : decide (((71,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey71_0_1

theorem case2PortValue71_0_2 : case2RowOk ((71,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 71 case2BEntry104 case2PortBLookup104 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue71_0_0_batch).1).2).1))
#print axioms case2PortValue71_0_2

theorem case2PortKey71_0_2 : decide (((71,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey71_0_2

theorem case2PortValue71_0_3 : case2RowOk ((71,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 71 case2BEntry105 case2PortBLookup105 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue71_0_0_batch).1).2).2))
#print axioms case2PortValue71_0_3

theorem case2PortKey71_0_3 : decide (((71,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem105)
#print axioms case2PortKey71_0_3

theorem case2PortValue71_0_4 : case2RowOk ((71,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 71 case2BEntry106 case2PortBLookup106 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue71_0_0_batch).2).1).1))
#print axioms case2PortValue71_0_4

theorem case2PortKey71_0_4 : decide (((71,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem106)
#print axioms case2PortKey71_0_4

theorem case2PortValue71_0_5 : case2RowOk ((71,⟨3,0,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 71 case2BEntry107 case2PortBLookup107 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue71_0_0_batch).2).1).2))
#print axioms case2PortValue71_0_5

theorem case2PortKey71_0_5 : decide (((71,⟨3,0,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem107)
#print axioms case2PortKey71_0_5

theorem case2PortValue71_0_6 : case2RowOk ((71,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 71 case2BEntry111 case2PortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue71_0_0_batch).2).2).1))
#print axioms case2PortValue71_0_6

theorem case2PortKey71_0_6 : decide (((71,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem111)
#print axioms case2PortKey71_0_6

theorem case2PortValue71_0_7 : case2RowOk ((71,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 71 case2BEntry112 case2PortBLookup112 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue71_0_0_batch).2).2).2))
#print axioms case2PortValue71_0_7

theorem case2PortKey71_0_7 : decide (((71,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem112)
#print axioms case2PortKey71_0_7

theorem case2PortValues71Part0 : case2R71Part0.all case2RowOk = true := by
  simp only [case2R71Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue71_0_0, case2PortValue71_0_1, case2PortValue71_0_2, case2PortValue71_0_3, case2PortValue71_0_4, case2PortValue71_0_5, case2PortValue71_0_6, case2PortValue71_0_7]
#print axioms case2PortValues71Part0

theorem case2PortKeys71Part0 : case2R71Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R71Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey71_0_0, case2PortKey71_0_1, case2PortKey71_0_2, case2PortKey71_0_3, case2PortKey71_0_4, case2PortKey71_0_5, case2PortKey71_0_6, case2PortKey71_0_7, True.intro⟩
#print axioms case2PortKeys71Part0

private theorem case2PortValue71_1_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 71) case2BEntry113.2) && (sparseRow (case2LookupBlock case2BlockCache 71) case2BEntry114.2)) && ((sparseRow (case2LookupBlock case2BlockCache 71) case2BEntry118.2) && (sparseRow (case2LookupBlock case2BlockCache 71) case2BEntry119.2))) && (((sparseRow (case2LookupBlock case2BlockCache 71) case2BEntry137.2) && (sparseRow (case2LookupBlock case2BlockCache 71) case2BEntry138.2)) && ((sparseRow (case2LookupBlock case2BlockCache 71) case2BEntry153.2) && (sparseRow (case2LookupBlock case2BlockCache 71) case2BEntry154.2)))) = true := by decide +kernel

theorem case2PortValue71_1_0 : case2RowOk ((71,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 71 case2BEntry113 case2PortBLookup113 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue71_1_0_batch).1).1).1))
#print axioms case2PortValue71_1_0

theorem case2PortKey71_1_0 : decide (((71,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem113)
#print axioms case2PortKey71_1_0

theorem case2PortValue71_1_1 : case2RowOk ((71,⟨3,0,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 71 case2BEntry114 case2PortBLookup114 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue71_1_0_batch).1).1).2))
#print axioms case2PortValue71_1_1

theorem case2PortKey71_1_1 : decide (((71,⟨3,0,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem114)
#print axioms case2PortKey71_1_1

theorem case2PortValue71_1_2 : case2RowOk ((71,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 71 case2BEntry118 case2PortBLookup118 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue71_1_0_batch).1).2).1))
#print axioms case2PortValue71_1_2

theorem case2PortKey71_1_2 : decide (((71,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem118)
#print axioms case2PortKey71_1_2

theorem case2PortValue71_1_3 : case2RowOk ((71,⟨3,0,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 71 case2BEntry119 case2PortBLookup119 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue71_1_0_batch).1).2).2))
#print axioms case2PortValue71_1_3

theorem case2PortKey71_1_3 : decide (((71,⟨3,0,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem119)
#print axioms case2PortKey71_1_3

theorem case2PortValue71_1_4 : case2RowOk ((71,⟨3,0,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 71 case2BEntry137 case2PortBLookup137 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue71_1_0_batch).2).1).1))
#print axioms case2PortValue71_1_4

theorem case2PortKey71_1_4 : decide (((71,⟨3,0,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem137)
#print axioms case2PortKey71_1_4

theorem case2PortValue71_1_5 : case2RowOk ((71,⟨3,0,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 71 case2BEntry138 case2PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue71_1_0_batch).2).1).2))
#print axioms case2PortValue71_1_5

theorem case2PortKey71_1_5 : decide (((71,⟨3,0,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem138)
#print axioms case2PortKey71_1_5

theorem case2PortValue71_1_6 : case2RowOk ((71,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 71 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue71_1_0_batch).2).2).1))
#print axioms case2PortValue71_1_6

theorem case2PortKey71_1_6 : decide (((71,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey71_1_6

theorem case2PortValue71_1_7 : case2RowOk ((71,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 71 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue71_1_0_batch).2).2).2))
#print axioms case2PortValue71_1_7

theorem case2PortKey71_1_7 : decide (((71,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey71_1_7

theorem case2PortValues71Part1 : case2R71Part1.all case2RowOk = true := by
  simp only [case2R71Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue71_1_0, case2PortValue71_1_1, case2PortValue71_1_2, case2PortValue71_1_3, case2PortValue71_1_4, case2PortValue71_1_5, case2PortValue71_1_6, case2PortValue71_1_7]
#print axioms case2PortValues71Part1

theorem case2PortKeys71Part1 : case2R71Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R71Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey71_1_0, case2PortKey71_1_1, case2PortKey71_1_2, case2PortKey71_1_3, case2PortKey71_1_4, case2PortKey71_1_5, case2PortKey71_1_6, case2PortKey71_1_7, True.intro⟩
#print axioms case2PortKeys71Part1

private theorem case2PortValue71_2_0_batch :
    ((sparseRow (case2LookupBlock case2BlockCache 71) case2BEntry155.2) && (sparseRow (case2LookupBlock case2BlockCache 71) case2BEntry156.2)) = true := by decide +kernel

theorem case2PortValue71_2_0 : case2RowOk ((71,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 71 case2BEntry155 case2PortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split case2PortValue71_2_0_batch).1))
#print axioms case2PortValue71_2_0

theorem case2PortKey71_2_0 : decide (((71,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey71_2_0

theorem case2PortValue71_2_1 : case2RowOk ((71,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 71 case2BEntry156 case2PortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split case2PortValue71_2_0_batch).2))
#print axioms case2PortValue71_2_1

theorem case2PortKey71_2_1 : decide (((71,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey71_2_1

theorem case2PortValues71Part2 : case2R71Part2.all case2RowOk = true := by
  simp only [case2R71Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue71_2_0, case2PortValue71_2_1]
#print axioms case2PortValues71Part2

theorem case2PortKeys71Part2 : case2R71Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R71Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey71_2_0, case2PortKey71_2_1, True.intro⟩
#print axioms case2PortKeys71Part2

theorem case2PortValues71 : case2R71.all case2RowOk = true := by
  simp only [case2R71, List.all_append, Bool.true_and, case2PortValues71Part0, case2PortValues71Part1, case2PortValues71Part2]
#print axioms case2PortValues71

theorem case2PortKeys71 : case2R71.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R71, List.all_append, Bool.true_and, case2PortKeys71Part0, case2PortKeys71Part1, case2PortKeys71Part2]
#print axioms case2PortKeys71

end Conjectures.Erdos.P931.FourThree
