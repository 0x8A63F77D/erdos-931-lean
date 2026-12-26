module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue117_0_0 : case2RowOk ((117,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry153.1)
    (case2LookupBlock case2BlockCache 117) = 0) = true
  rw [case2PortBLookup153]
  decide +kernel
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
