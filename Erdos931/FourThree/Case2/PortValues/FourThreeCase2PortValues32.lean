module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue32_0_0 : case2RowOk ((32,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry51.1)
    (case2LookupBlock case2BlockCache 32) = 0) = true
  rw [case2PortBLookup51]
  decide +kernel
#print axioms case2PortValue32_0_0

theorem case2PortKey32_0_0 : decide (((32,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey32_0_0

theorem case2PortValue32_0_1 : case2RowOk ((32,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry52.1)
    (case2LookupBlock case2BlockCache 32) = 0) = true
  rw [case2PortBLookup52]
  decide +kernel
#print axioms case2PortValue32_0_1

theorem case2PortKey32_0_1 : decide (((32,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey32_0_1

theorem case2PortValue32_0_2 : case2RowOk ((32,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry53.1)
    (case2LookupBlock case2BlockCache 32) = 0) = true
  rw [case2PortBLookup53]
  decide +kernel
#print axioms case2PortValue32_0_2

theorem case2PortKey32_0_2 : decide (((32,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey32_0_2

theorem case2PortValue32_0_3 : case2RowOk ((32,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry54.1)
    (case2LookupBlock case2BlockCache 32) = 0) = true
  rw [case2PortBLookup54]
  decide +kernel
#print axioms case2PortValue32_0_3

theorem case2PortKey32_0_3 : decide (((32,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey32_0_3

theorem case2PortValues32Part0 : case2R32Part0.all case2RowOk = true := by
  simp only [case2R32Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue32_0_0, case2PortValue32_0_1, case2PortValue32_0_2, case2PortValue32_0_3]
#print axioms case2PortValues32Part0

theorem case2PortKeys32Part0 : case2R32Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R32Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey32_0_0, case2PortKey32_0_1, case2PortKey32_0_2, case2PortKey32_0_3, True.intro⟩
#print axioms case2PortKeys32Part0

theorem case2PortValues32 : case2R32.all case2RowOk = true := case2PortValues32Part0
#print axioms case2PortValues32

theorem case2PortKeys32 : case2R32.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys32Part0
#print axioms case2PortKeys32

end Conjectures.Erdos.P931.FourThree
