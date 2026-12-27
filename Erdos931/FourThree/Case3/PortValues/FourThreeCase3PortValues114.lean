module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue114_0_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 114) case3BEntry138.2) && (sparseRow (case3LookupBlock case3BlockCache 114) case3BEntry139.2)) && ((sparseRow (case3LookupBlock case3BlockCache 114) case3BEntry140.2) && (sparseRow (case3LookupBlock case3BlockCache 114) case3BEntry149.2))) = true := by decide +kernel

theorem case3PortValue114_0_0 : case3RowOk ((114,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 114 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue114_0_0_batch).1).1))
#print axioms case3PortValue114_0_0

theorem case3PortKey114_0_0 : decide (((114,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey114_0_0

theorem case3PortValue114_0_1 : case3RowOk ((114,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 114 case3BEntry139 case3PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue114_0_0_batch).1).2))
#print axioms case3PortValue114_0_1

theorem case3PortKey114_0_1 : decide (((114,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey114_0_1

theorem case3PortValue114_0_2 : case3RowOk ((114,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 114 case3BEntry140 case3PortBLookup140 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue114_0_0_batch).2).1))
#print axioms case3PortValue114_0_2

theorem case3PortKey114_0_2 : decide (((114,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey114_0_2

theorem case3PortValue114_0_3 : case3RowOk ((114,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 114 case3BEntry149 case3PortBLookup149 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue114_0_0_batch).2).2))
#print axioms case3PortValue114_0_3

theorem case3PortKey114_0_3 : decide (((114,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey114_0_3

theorem case3PortValues114Part0 : case3R114Part0.all case3RowOk = true := by
  simp only [case3R114Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue114_0_0, case3PortValue114_0_1, case3PortValue114_0_2, case3PortValue114_0_3]
#print axioms case3PortValues114Part0

theorem case3PortKeys114Part0 : case3R114Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R114Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey114_0_0, case3PortKey114_0_1, case3PortKey114_0_2, case3PortKey114_0_3, True.intro⟩
#print axioms case3PortKeys114Part0

theorem case3PortValues114 : case3R114.all case3RowOk = true := case3PortValues114Part0
#print axioms case3PortValues114

theorem case3PortKeys114 : case3R114.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys114Part0
#print axioms case3PortKeys114

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue115_0_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 115) case3BEntry138.2) = true := by decide +kernel

theorem case3PortValue115_0_0 : case3RowOk ((115,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 115 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero case3PortValue115_0_0_batch))
#print axioms case3PortValue115_0_0

theorem case3PortKey115_0_0 : decide (((115,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey115_0_0

theorem case3PortValues115Part0 : case3R115Part0.all case3RowOk = true := by
  simp only [case3R115Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue115_0_0]
#print axioms case3PortValues115Part0

theorem case3PortKeys115Part0 : case3R115Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R115Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey115_0_0, True.intro⟩
#print axioms case3PortKeys115Part0

theorem case3PortValues115 : case3R115.all case3RowOk = true := case3PortValues115Part0
#print axioms case3PortValues115

theorem case3PortKeys115 : case3R115.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys115Part0
#print axioms case3PortKeys115

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValues116 : case3R116.all case3RowOk = true := rfl
#print axioms case3PortValues116

theorem case3PortKeys116 : case3R116.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := rfl
#print axioms case3PortKeys116

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue117_0_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 117) case3BEntry207.2) = true := by decide +kernel

theorem case3PortValue117_0_0 : case3RowOk ((117,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 117 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero case3PortValue117_0_0_batch))
#print axioms case3PortValue117_0_0

theorem case3PortKey117_0_0 : decide (((117,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey117_0_0

theorem case3PortValues117Part0 : case3R117Part0.all case3RowOk = true := by
  simp only [case3R117Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue117_0_0]
#print axioms case3PortValues117Part0

theorem case3PortKeys117Part0 : case3R117Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R117Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey117_0_0, True.intro⟩
#print axioms case3PortKeys117Part0

theorem case3PortValues117 : case3R117.all case3RowOk = true := case3PortValues117Part0
#print axioms case3PortValues117

theorem case3PortKeys117 : case3R117.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys117Part0
#print axioms case3PortKeys117

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue118_0_0_batch :
    ((sparseRow (case3LookupBlock case3BlockCache 118) case3BEntry207.2) && (sparseRow (case3LookupBlock case3BlockCache 118) case3BEntry208.2)) = true := by decide +kernel

theorem case3PortValue118_0_0 : case3RowOk ((118,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 118 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue118_0_0_batch).1))
#print axioms case3PortValue118_0_0

theorem case3PortKey118_0_0 : decide (((118,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey118_0_0

theorem case3PortValue118_0_1 : case3RowOk ((118,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 118 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue118_0_0_batch).2))
#print axioms case3PortValue118_0_1

theorem case3PortKey118_0_1 : decide (((118,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey118_0_1

theorem case3PortValues118Part0 : case3R118Part0.all case3RowOk = true := by
  simp only [case3R118Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue118_0_0, case3PortValue118_0_1]
#print axioms case3PortValues118Part0

theorem case3PortKeys118Part0 : case3R118Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R118Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey118_0_0, case3PortKey118_0_1, True.intro⟩
#print axioms case3PortKeys118Part0

theorem case3PortValues118 : case3R118.all case3RowOk = true := case3PortValues118Part0
#print axioms case3PortValues118

theorem case3PortKeys118 : case3R118.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys118Part0
#print axioms case3PortKeys118

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue119_0_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 119) case3BEntry207.2) && (sparseRow (case3LookupBlock case3BlockCache 119) case3BEntry208.2)) && ((sparseRow (case3LookupBlock case3BlockCache 119) case3BEntry209.2) && (sparseRow (case3LookupBlock case3BlockCache 119) case3BEntry213.2))) = true := by decide +kernel

theorem case3PortValue119_0_0 : case3RowOk ((119,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 119 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue119_0_0_batch).1).1))
#print axioms case3PortValue119_0_0

theorem case3PortKey119_0_0 : decide (((119,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey119_0_0

theorem case3PortValue119_0_1 : case3RowOk ((119,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 119 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue119_0_0_batch).1).2))
#print axioms case3PortValue119_0_1

theorem case3PortKey119_0_1 : decide (((119,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey119_0_1

theorem case3PortValue119_0_2 : case3RowOk ((119,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 119 case3BEntry209 case3PortBLookup209 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue119_0_0_batch).2).1))
#print axioms case3PortValue119_0_2

theorem case3PortKey119_0_2 : decide (((119,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey119_0_2

theorem case3PortValue119_0_3 : case3RowOk ((119,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 119 case3BEntry213 case3PortBLookup213 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue119_0_0_batch).2).2))
#print axioms case3PortValue119_0_3

theorem case3PortKey119_0_3 : decide (((119,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey119_0_3

theorem case3PortValues119Part0 : case3R119Part0.all case3RowOk = true := by
  simp only [case3R119Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue119_0_0, case3PortValue119_0_1, case3PortValue119_0_2, case3PortValue119_0_3]
#print axioms case3PortValues119Part0

theorem case3PortKeys119Part0 : case3R119Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R119Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey119_0_0, case3PortKey119_0_1, case3PortKey119_0_2, case3PortKey119_0_3, True.intro⟩
#print axioms case3PortKeys119Part0

theorem case3PortValues119 : case3R119.all case3RowOk = true := case3PortValues119Part0
#print axioms case3PortValues119

theorem case3PortKeys119 : case3R119.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys119Part0
#print axioms case3PortKeys119

end Conjectures.Erdos.P931.FourThree
