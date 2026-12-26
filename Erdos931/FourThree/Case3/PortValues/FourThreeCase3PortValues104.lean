module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue104_0_0 : case3RowOk ((104,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,0⟩ : Case3RowKey) = case3BEntry138.1 from rfl, case3PortBLookup138]
  decide +kernel
#print axioms case3PortValue104_0_0

theorem case3PortKey104_0_0 : decide (((104,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey104_0_0

theorem case3PortValue104_0_1 : case3RowOk ((104,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case3RowKey) = case3BEntry207.1 from rfl, case3PortBLookup207]
  decide +kernel
#print axioms case3PortValue104_0_1

theorem case3PortKey104_0_1 : decide (((104,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey104_0_1

theorem case3PortValue104_0_2 : case3RowOk ((104,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : Case3RowKey) = case3BEntry208.1 from rfl, case3PortBLookup208]
  decide +kernel
#print axioms case3PortValue104_0_2

theorem case3PortKey104_0_2 : decide (((104,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey104_0_2

theorem case3PortValues104Part0 : case3R104Part0.all case3RowOk = true := by
  simp only [case3R104Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue104_0_0, case3PortValue104_0_1, case3PortValue104_0_2]
#print axioms case3PortValues104Part0

theorem case3PortKeys104Part0 : case3R104Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R104Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey104_0_0, case3PortKey104_0_1, case3PortKey104_0_2, True.intro⟩
#print axioms case3PortKeys104Part0

theorem case3PortValues104 : case3R104.all case3RowOk = true := case3PortValues104Part0
#print axioms case3PortValues104

theorem case3PortKeys104 : case3R104.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys104Part0
#print axioms case3PortKeys104

end Conjectures.Erdos.P931.FourThree
