module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues120 : case2R120.all case2RowOk = true := rfl
#print axioms case2PortValues120

theorem case2PortKeys120 : case2R120.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys120

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues121 : case2R121.all case2RowOk = true := rfl
#print axioms case2PortValues121

theorem case2PortKeys121 : case2R121.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys121

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues122 : case2R122.all case2RowOk = true := rfl
#print axioms case2PortValues122

theorem case2PortKeys122 : case2R122.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys122

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues123 : case2R123.all case2RowOk = true := rfl
#print axioms case2PortValues123

theorem case2PortKeys123 : case2R123.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys123

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues124 : case2R124.all case2RowOk = true := rfl
#print axioms case2PortValues124

theorem case2PortKeys124 : case2R124.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys124

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue125_0_0_batch :
    (sparseRow (case2LookupBlock case2BlockCache 125) case2BEntry153.2) = true := by decide +kernel

theorem case2PortValue125_0_0 : case2RowOk ((125,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 125 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero case2PortValue125_0_0_batch))
#print axioms case2PortValue125_0_0

theorem case2PortKey125_0_0 : decide (((125,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey125_0_0

theorem case2PortValues125Part0 : case2R125Part0.all case2RowOk = true := by
  simp only [case2R125Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue125_0_0]
#print axioms case2PortValues125Part0

theorem case2PortKeys125Part0 : case2R125Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R125Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey125_0_0, True.intro⟩
#print axioms case2PortKeys125Part0

theorem case2PortValues125 : case2R125.all case2RowOk = true := case2PortValues125Part0
#print axioms case2PortValues125

theorem case2PortKeys125 : case2R125.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys125Part0
#print axioms case2PortKeys125

end Conjectures.Erdos.P931.FourThree
