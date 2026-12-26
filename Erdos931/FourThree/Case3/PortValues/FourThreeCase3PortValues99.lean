module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue99_0_0 : case3RowOk ((99,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case3RowKey) = case3BEntry207.1 from rfl, case3PortBLookup207]
  decide +kernel
#print axioms case3PortValue99_0_0

theorem case3PortKey99_0_0 : decide (((99,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey99_0_0

theorem case3PortValue99_0_1 : case3RowOk ((99,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : Case3RowKey) = case3BEntry208.1 from rfl, case3PortBLookup208]
  decide +kernel
#print axioms case3PortValue99_0_1

theorem case3PortKey99_0_1 : decide (((99,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey99_0_1

theorem case3PortValue99_0_2 : case3RowOk ((99,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : Case3RowKey) = case3BEntry209.1 from rfl, case3PortBLookup209]
  decide +kernel
#print axioms case3PortValue99_0_2

theorem case3PortKey99_0_2 : decide (((99,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey99_0_2

theorem case3PortValue99_0_3 : case3RowOk ((99,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : Case3RowKey) = case3BEntry210.1 from rfl, case3PortBLookup210]
  decide +kernel
#print axioms case3PortValue99_0_3

theorem case3PortKey99_0_3 : decide (((99,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey99_0_3

theorem case3PortValue99_0_4 : case3RowOk ((99,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : Case3RowKey) = case3BEntry213.1 from rfl, case3PortBLookup213]
  decide +kernel
#print axioms case3PortValue99_0_4

theorem case3PortKey99_0_4 : decide (((99,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey99_0_4

theorem case3PortValue99_0_5 : case3RowOk ((99,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : Case3RowKey) = case3BEntry214.1 from rfl, case3PortBLookup214]
  decide +kernel
#print axioms case3PortValue99_0_5

theorem case3PortKey99_0_5 : decide (((99,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey99_0_5

theorem case3PortValues99Part0 : case3R99Part0.all case3RowOk = true := by
  simp only [case3R99Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue99_0_0, case3PortValue99_0_1, case3PortValue99_0_2, case3PortValue99_0_3, case3PortValue99_0_4, case3PortValue99_0_5]
#print axioms case3PortValues99Part0

theorem case3PortKeys99Part0 : case3R99Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R99Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey99_0_0, case3PortKey99_0_1, case3PortKey99_0_2, case3PortKey99_0_3, case3PortKey99_0_4, case3PortKey99_0_5, True.intro⟩
#print axioms case3PortKeys99Part0

theorem case3PortValues99 : case3R99.all case3RowOk = true := case3PortValues99Part0
#print axioms case3PortValues99

theorem case3PortKeys99 : case3R99.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys99Part0
#print axioms case3PortKeys99

end Conjectures.Erdos.P931.FourThree
