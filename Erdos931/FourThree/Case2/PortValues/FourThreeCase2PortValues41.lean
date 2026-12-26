module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue41_0_0 : case2RowOk ((41,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry51.1)
    (case2LookupBlock case2BlockCache 41) = 0) = true
  rw [case2PortBLookup51]
  decide +kernel
#print axioms case2PortValue41_0_0

theorem case2PortKey41_0_0 : decide (((41,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey41_0_0

theorem case2PortValue41_0_1 : case2RowOk ((41,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry52.1)
    (case2LookupBlock case2BlockCache 41) = 0) = true
  rw [case2PortBLookup52]
  decide +kernel
#print axioms case2PortValue41_0_1

theorem case2PortKey41_0_1 : decide (((41,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey41_0_1

theorem case2PortValue41_0_2 : case2RowOk ((41,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry53.1)
    (case2LookupBlock case2BlockCache 41) = 0) = true
  rw [case2PortBLookup53]
  decide +kernel
#print axioms case2PortValue41_0_2

theorem case2PortKey41_0_2 : decide (((41,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey41_0_2

theorem case2PortValue41_0_3 : case2RowOk ((41,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry55.1)
    (case2LookupBlock case2BlockCache 41) = 0) = true
  rw [case2PortBLookup55]
  decide +kernel
#print axioms case2PortValue41_0_3

theorem case2PortKey41_0_3 : decide (((41,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem55)
#print axioms case2PortKey41_0_3

theorem case2PortValue41_0_4 : case2RowOk ((41,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry54.1)
    (case2LookupBlock case2BlockCache 41) = 0) = true
  rw [case2PortBLookup54]
  decide +kernel
#print axioms case2PortValue41_0_4

theorem case2PortKey41_0_4 : decide (((41,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey41_0_4

theorem case2PortValue41_0_5 : case2RowOk ((41,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry56.1)
    (case2LookupBlock case2BlockCache 41) = 0) = true
  rw [case2PortBLookup56]
  decide +kernel
#print axioms case2PortValue41_0_5

theorem case2PortKey41_0_5 : decide (((41,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem56)
#print axioms case2PortKey41_0_5

theorem case2PortValues41Part0 : case2R41Part0.all case2RowOk = true := by
  simp only [case2R41Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue41_0_0, case2PortValue41_0_1, case2PortValue41_0_2, case2PortValue41_0_3, case2PortValue41_0_4, case2PortValue41_0_5]
#print axioms case2PortValues41Part0

theorem case2PortKeys41Part0 : case2R41Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R41Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey41_0_0, case2PortKey41_0_1, case2PortKey41_0_2, case2PortKey41_0_3, case2PortKey41_0_4, case2PortKey41_0_5, True.intro⟩
#print axioms case2PortKeys41Part0

theorem case2PortValues41 : case2R41.all case2RowOk = true := case2PortValues41Part0
#print axioms case2PortValues41

theorem case2PortKeys41 : case2R41.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys41Part0
#print axioms case2PortKeys41

end Conjectures.Erdos.P931.FourThree
