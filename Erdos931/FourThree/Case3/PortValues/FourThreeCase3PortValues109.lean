module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue109_0_0 : case3RowOk ((109,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry138.1)
    (case3LookupBlock case3BlockCache 109) = 0) = true
  rw [case3PortBLookup138]
  decide +kernel
#print axioms case3PortValue109_0_0

theorem case3PortKey109_0_0 : decide (((109,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey109_0_0

theorem case3PortValue109_0_1 : case3RowOk ((109,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry139.1)
    (case3LookupBlock case3BlockCache 109) = 0) = true
  rw [case3PortBLookup139]
  decide +kernel
#print axioms case3PortValue109_0_1

theorem case3PortKey109_0_1 : decide (((109,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey109_0_1

theorem case3PortValues109Part0 : case3R109Part0.all case3RowOk = true := by
  simp only [case3R109Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue109_0_0, case3PortValue109_0_1]
#print axioms case3PortValues109Part0

theorem case3PortKeys109Part0 : case3R109Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R109Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey109_0_0, case3PortKey109_0_1, True.intro⟩
#print axioms case3PortKeys109Part0

theorem case3PortValues109 : case3R109.all case3RowOk = true := case3PortValues109Part0
#print axioms case3PortValues109

theorem case3PortKeys109 : case3R109.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys109Part0
#print axioms case3PortKeys109

end Conjectures.Erdos.P931.FourThree
