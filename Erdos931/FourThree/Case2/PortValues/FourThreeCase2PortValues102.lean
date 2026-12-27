module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue102_0_0_batch :
    ((sparseRow (case2LookupBlock case2BlockCache 102) case2BEntry153.2) && (sparseRow (case2LookupBlock case2BlockCache 102) case2BEntry154.2)) = true := by decide +kernel

theorem case2PortValue102_0_0 : case2RowOk ((102,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 102 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split case2PortValue102_0_0_batch).1))
#print axioms case2PortValue102_0_0

theorem case2PortKey102_0_0 : decide (((102,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey102_0_0

theorem case2PortValue102_0_1 : case2RowOk ((102,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 102 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split case2PortValue102_0_0_batch).2))
#print axioms case2PortValue102_0_1

theorem case2PortKey102_0_1 : decide (((102,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey102_0_1

theorem case2PortValues102Part0 : case2R102Part0.all case2RowOk = true := by
  simp only [case2R102Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue102_0_0, case2PortValue102_0_1]
#print axioms case2PortValues102Part0

theorem case2PortKeys102Part0 : case2R102Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R102Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey102_0_0, case2PortKey102_0_1, True.intro⟩
#print axioms case2PortKeys102Part0

theorem case2PortValues102 : case2R102.all case2RowOk = true := case2PortValues102Part0
#print axioms case2PortValues102

theorem case2PortKeys102 : case2R102.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys102Part0
#print axioms case2PortKeys102

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue103_0_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 103) case2BEntry153.2) && (sparseRow (case2LookupBlock case2BlockCache 103) case2BEntry154.2)) && ((sparseRow (case2LookupBlock case2BlockCache 103) case2BEntry155.2) && (sparseRow (case2LookupBlock case2BlockCache 103) case2BEntry156.2))) = true := by decide +kernel

theorem case2PortValue103_0_0 : case2RowOk ((103,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 103 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue103_0_0_batch).1).1))
#print axioms case2PortValue103_0_0

theorem case2PortKey103_0_0 : decide (((103,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey103_0_0

theorem case2PortValue103_0_1 : case2RowOk ((103,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 103 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue103_0_0_batch).1).2))
#print axioms case2PortValue103_0_1

theorem case2PortKey103_0_1 : decide (((103,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey103_0_1

theorem case2PortValue103_0_2 : case2RowOk ((103,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 103 case2BEntry155 case2PortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue103_0_0_batch).2).1))
#print axioms case2PortValue103_0_2

theorem case2PortKey103_0_2 : decide (((103,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey103_0_2

theorem case2PortValue103_0_3 : case2RowOk ((103,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 103 case2BEntry156 case2PortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue103_0_0_batch).2).2))
#print axioms case2PortValue103_0_3

theorem case2PortKey103_0_3 : decide (((103,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey103_0_3

theorem case2PortValues103Part0 : case2R103Part0.all case2RowOk = true := by
  simp only [case2R103Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue103_0_0, case2PortValue103_0_1, case2PortValue103_0_2, case2PortValue103_0_3]
#print axioms case2PortValues103Part0

theorem case2PortKeys103Part0 : case2R103Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R103Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey103_0_0, case2PortKey103_0_1, case2PortKey103_0_2, case2PortKey103_0_3, True.intro⟩
#print axioms case2PortKeys103Part0

theorem case2PortValues103 : case2R103.all case2RowOk = true := case2PortValues103Part0
#print axioms case2PortValues103

theorem case2PortKeys103 : case2R103.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys103Part0
#print axioms case2PortKeys103

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue104_0_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 104) case2BEntry153.2) && ((sparseRow (case2LookupBlock case2BlockCache 104) case2BEntry154.2) && (sparseRow (case2LookupBlock case2BlockCache 104) case2BEntry155.2))) && ((sparseRow (case2LookupBlock case2BlockCache 104) case2BEntry157.2) && ((sparseRow (case2LookupBlock case2BlockCache 104) case2BEntry156.2) && (sparseRow (case2LookupBlock case2BlockCache 104) case2BEntry158.2)))) = true := by decide +kernel

theorem case2PortValue104_0_0 : case2RowOk ((104,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 104 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue104_0_0_batch).1).1))
#print axioms case2PortValue104_0_0

theorem case2PortKey104_0_0 : decide (((104,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey104_0_0

theorem case2PortValue104_0_1 : case2RowOk ((104,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 104 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue104_0_0_batch).1).2).1))
#print axioms case2PortValue104_0_1

theorem case2PortKey104_0_1 : decide (((104,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey104_0_1

theorem case2PortValue104_0_2 : case2RowOk ((104,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 104 case2BEntry155 case2PortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue104_0_0_batch).1).2).2))
#print axioms case2PortValue104_0_2

theorem case2PortKey104_0_2 : decide (((104,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey104_0_2

theorem case2PortValue104_0_3 : case2RowOk ((104,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 104 case2BEntry157 case2PortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue104_0_0_batch).2).1))
#print axioms case2PortValue104_0_3

theorem case2PortKey104_0_3 : decide (((104,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey104_0_3

theorem case2PortValue104_0_4 : case2RowOk ((104,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 104 case2BEntry156 case2PortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue104_0_0_batch).2).2).1))
#print axioms case2PortValue104_0_4

theorem case2PortKey104_0_4 : decide (((104,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey104_0_4

theorem case2PortValue104_0_5 : case2RowOk ((104,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 104 case2BEntry158 case2PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue104_0_0_batch).2).2).2))
#print axioms case2PortValue104_0_5

theorem case2PortKey104_0_5 : decide (((104,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey104_0_5

theorem case2PortValues104Part0 : case2R104Part0.all case2RowOk = true := by
  simp only [case2R104Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue104_0_0, case2PortValue104_0_1, case2PortValue104_0_2, case2PortValue104_0_3, case2PortValue104_0_4, case2PortValue104_0_5]
#print axioms case2PortValues104Part0

theorem case2PortKeys104Part0 : case2R104Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R104Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey104_0_0, case2PortKey104_0_1, case2PortKey104_0_2, case2PortKey104_0_3, case2PortKey104_0_4, case2PortKey104_0_5, True.intro⟩
#print axioms case2PortKeys104Part0

theorem case2PortValues104 : case2R104.all case2RowOk = true := case2PortValues104Part0
#print axioms case2PortValues104

theorem case2PortKeys104 : case2R104.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys104Part0
#print axioms case2PortKeys104

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue105_0_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 105) case2BEntry102.2) && (sparseRow (case2LookupBlock case2BlockCache 105) case2BEntry103.2)) && ((sparseRow (case2LookupBlock case2BlockCache 105) case2BEntry104.2) && (sparseRow (case2LookupBlock case2BlockCache 105) case2BEntry111.2))) = true := by decide +kernel

theorem case2PortValue105_0_0 : case2RowOk ((105,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 105 case2BEntry102 case2PortBLookup102 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue105_0_0_batch).1).1))
#print axioms case2PortValue105_0_0

theorem case2PortKey105_0_0 : decide (((105,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey105_0_0

theorem case2PortValue105_0_1 : case2RowOk ((105,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 105 case2BEntry103 case2PortBLookup103 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue105_0_0_batch).1).2))
#print axioms case2PortValue105_0_1

theorem case2PortKey105_0_1 : decide (((105,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey105_0_1

theorem case2PortValue105_0_2 : case2RowOk ((105,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 105 case2BEntry104 case2PortBLookup104 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue105_0_0_batch).2).1))
#print axioms case2PortValue105_0_2

theorem case2PortKey105_0_2 : decide (((105,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey105_0_2

theorem case2PortValue105_0_3 : case2RowOk ((105,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 105 case2BEntry111 case2PortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue105_0_0_batch).2).2))
#print axioms case2PortValue105_0_3

theorem case2PortKey105_0_3 : decide (((105,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem111)
#print axioms case2PortKey105_0_3

theorem case2PortValues105Part0 : case2R105Part0.all case2RowOk = true := by
  simp only [case2R105Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue105_0_0, case2PortValue105_0_1, case2PortValue105_0_2, case2PortValue105_0_3]
#print axioms case2PortValues105Part0

theorem case2PortKeys105Part0 : case2R105Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R105Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey105_0_0, case2PortKey105_0_1, case2PortKey105_0_2, case2PortKey105_0_3, True.intro⟩
#print axioms case2PortKeys105Part0

theorem case2PortValues105 : case2R105.all case2RowOk = true := case2PortValues105Part0
#print axioms case2PortValues105

theorem case2PortKeys105 : case2R105.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys105Part0
#print axioms case2PortKeys105

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue106_0_0_batch :
    (sparseRow (case2LookupBlock case2BlockCache 106) case2BEntry102.2) = true := by decide +kernel

theorem case2PortValue106_0_0 : case2RowOk ((106,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 106 case2BEntry102 case2PortBLookup102 (decide_eq_true (sparseRow_zero case2PortValue106_0_0_batch))
#print axioms case2PortValue106_0_0

theorem case2PortKey106_0_0 : decide (((106,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey106_0_0

theorem case2PortValues106Part0 : case2R106Part0.all case2RowOk = true := by
  simp only [case2R106Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue106_0_0]
#print axioms case2PortValues106Part0

theorem case2PortKeys106Part0 : case2R106Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R106Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey106_0_0, True.intro⟩
#print axioms case2PortKeys106Part0

theorem case2PortValues106 : case2R106.all case2RowOk = true := case2PortValues106Part0
#print axioms case2PortValues106

theorem case2PortKeys106 : case2R106.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys106Part0
#print axioms case2PortKeys106

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues107 : case2R107.all case2RowOk = true := rfl
#print axioms case2PortValues107

theorem case2PortKeys107 : case2R107.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys107

end Conjectures.Erdos.P931.FourThree
