module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue131_0_0 : case3RowOk ((131,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case3RowKey) = case3BEntry207.1 from rfl, case3PortBLookup207]
  decide +kernel
#print axioms case3PortValue131_0_0

theorem case3PortKey131_0_0 : decide (((131,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey131_0_0

theorem case3PortValues131Part0 : case3R131Part0.all case3RowOk = true := by
  simp only [case3R131Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue131_0_0]
#print axioms case3PortValues131Part0

theorem case3PortKeys131Part0 : case3R131Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R131Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey131_0_0, True.intro⟩
#print axioms case3PortKeys131Part0

theorem case3PortValues131 : case3R131.all case3RowOk = true := case3PortValues131Part0
#print axioms case3PortValues131

theorem case3PortKeys131 : case3R131.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys131Part0
#print axioms case3PortKeys131

end Conjectures.Erdos.P931.FourThree
