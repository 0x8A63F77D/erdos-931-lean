module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues114 : case2R114.all case2RowOk = true := rfl
#print axioms case2PortValues114

theorem case2PortKeys114 : case2R114.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys114

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues115 : case2R115.all case2RowOk = true := rfl
#print axioms case2PortValues115

theorem case2PortKeys115 : case2R115.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys115

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues116 : case2R116.all case2RowOk = true := rfl
#print axioms case2PortValues116

theorem case2PortKeys116 : case2R116.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys116

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue117_0_0_batch :
    (sparseRow (case2LookupBlock case2BlockCache 117) case2BEntry153.2) = true := by decide +kernel

theorem case2PortValue117_0_0 : case2RowOk ((117,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 117 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero case2PortValue117_0_0_batch))
#print axioms case2PortValue117_0_0

theorem case2PortKey117_0_0 : decide (((117,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey117_0_0

theorem case2PortValues117Part0 : case2R117Part0.all case2RowOk = true := by
  simp only [case2R117Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue117_0_0]
#print axioms case2PortValues117Part0

theorem case2PortKeys117Part0 : case2R117Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R117Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey117_0_0, True.intro⟩
#print axioms case2PortKeys117Part0

theorem case2PortValues117 : case2R117.all case2RowOk = true := case2PortValues117Part0
#print axioms case2PortValues117

theorem case2PortKeys117 : case2R117.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys117Part0
#print axioms case2PortKeys117

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue118_0_0_batch :
    ((sparseRow (case2LookupBlock case2BlockCache 118) case2BEntry153.2) && (sparseRow (case2LookupBlock case2BlockCache 118) case2BEntry154.2)) = true := by decide +kernel

theorem case2PortValue118_0_0 : case2RowOk ((118,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 118 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split case2PortValue118_0_0_batch).1))
#print axioms case2PortValue118_0_0

theorem case2PortKey118_0_0 : decide (((118,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey118_0_0

theorem case2PortValue118_0_1 : case2RowOk ((118,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 118 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split case2PortValue118_0_0_batch).2))
#print axioms case2PortValue118_0_1

theorem case2PortKey118_0_1 : decide (((118,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey118_0_1

theorem case2PortValues118Part0 : case2R118Part0.all case2RowOk = true := by
  simp only [case2R118Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue118_0_0, case2PortValue118_0_1]
#print axioms case2PortValues118Part0

theorem case2PortKeys118Part0 : case2R118Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R118Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey118_0_0, case2PortKey118_0_1, True.intro⟩
#print axioms case2PortKeys118Part0

theorem case2PortValues118 : case2R118.all case2RowOk = true := case2PortValues118Part0
#print axioms case2PortValues118

theorem case2PortKeys118 : case2R118.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys118Part0
#print axioms case2PortKeys118

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue119_0_0_batch :
    (sparseRow (case2LookupBlock case2BlockCache 119) case2BEntry102.2) = true := by decide +kernel

theorem case2PortValue119_0_0 : case2RowOk ((119,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 119 case2BEntry102 case2PortBLookup102 (decide_eq_true (sparseRow_zero case2PortValue119_0_0_batch))
#print axioms case2PortValue119_0_0

theorem case2PortKey119_0_0 : decide (((119,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey119_0_0

theorem case2PortValues119Part0 : case2R119Part0.all case2RowOk = true := by
  simp only [case2R119Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue119_0_0]
#print axioms case2PortValues119Part0

theorem case2PortKeys119Part0 : case2R119Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R119Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey119_0_0, True.intro⟩
#print axioms case2PortKeys119Part0

theorem case2PortValues119 : case2R119.all case2RowOk = true := case2PortValues119Part0
#print axioms case2PortValues119

theorem case2PortKeys119 : case2R119.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys119Part0
#print axioms case2PortKeys119

end Conjectures.Erdos.P931.FourThree
