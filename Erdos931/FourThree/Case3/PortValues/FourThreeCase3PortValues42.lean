module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue42_0_0 : case3RowOk ((42,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry0.1)
    (case3LookupBlock case3BlockCache 42) = 0) = true
  rw [case3PortBLookup0]
  decide +kernel
#print axioms case3PortValue42_0_0

theorem case3PortKey42_0_0 : decide (((42,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey42_0_0

theorem case3PortValue42_0_1 : case3RowOk ((42,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry1.1)
    (case3LookupBlock case3BlockCache 42) = 0) = true
  rw [case3PortBLookup1]
  decide +kernel
#print axioms case3PortValue42_0_1

theorem case3PortKey42_0_1 : decide (((42,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey42_0_1

theorem case3PortValue42_0_2 : case3RowOk ((42,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry2.1)
    (case3LookupBlock case3BlockCache 42) = 0) = true
  rw [case3PortBLookup2]
  decide +kernel
#print axioms case3PortValue42_0_2

theorem case3PortKey42_0_2 : decide (((42,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey42_0_2

theorem case3PortValue42_0_3 : case3RowOk ((42,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry3.1)
    (case3LookupBlock case3BlockCache 42) = 0) = true
  rw [case3PortBLookup3]
  decide +kernel
#print axioms case3PortValue42_0_3

theorem case3PortKey42_0_3 : decide (((42,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey42_0_3

theorem case3PortValue42_0_4 : case3RowOk ((42,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry11.1)
    (case3LookupBlock case3BlockCache 42) = 0) = true
  rw [case3PortBLookup11]
  decide +kernel
#print axioms case3PortValue42_0_4

theorem case3PortKey42_0_4 : decide (((42,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey42_0_4

theorem case3PortValue42_0_5 : case3RowOk ((42,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry12.1)
    (case3LookupBlock case3BlockCache 42) = 0) = true
  rw [case3PortBLookup12]
  decide +kernel
#print axioms case3PortValue42_0_5

theorem case3PortKey42_0_5 : decide (((42,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey42_0_5

theorem case3PortValues42Part0 : case3R42Part0.all case3RowOk = true := by
  simp only [case3R42Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue42_0_0, case3PortValue42_0_1, case3PortValue42_0_2, case3PortValue42_0_3, case3PortValue42_0_4, case3PortValue42_0_5]
#print axioms case3PortValues42Part0

theorem case3PortKeys42Part0 : case3R42Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R42Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey42_0_0, case3PortKey42_0_1, case3PortKey42_0_2, case3PortKey42_0_3, case3PortKey42_0_4, case3PortKey42_0_5, True.intro⟩
#print axioms case3PortKeys42Part0

theorem case3PortValues42 : case3R42.all case3RowOk = true := case3PortValues42Part0
#print axioms case3PortValues42

theorem case3PortKeys42 : case3R42.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys42Part0
#print axioms case3PortKeys42

end Conjectures.Erdos.P931.FourThree
