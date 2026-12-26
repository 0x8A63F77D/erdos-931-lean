module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue38_0_0 : case3RowOk ((38,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry0.1)
    (case3LookupBlock case3BlockCache 38) = 0) = true
  rw [case3PortBLookup0]
  decide +kernel
#print axioms case3PortValue38_0_0

theorem case3PortKey38_0_0 : decide (((38,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey38_0_0

theorem case3PortValue38_0_1 : case3RowOk ((38,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 38) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue38_0_1

theorem case3PortKey38_0_1 : decide (((38,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey38_0_1

theorem case3PortValue38_0_2 : case3RowOk ((38,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry70.1)
    (case3LookupBlock case3BlockCache 38) = 0) = true
  rw [case3PortBLookup70]
  decide +kernel
#print axioms case3PortValue38_0_2

theorem case3PortKey38_0_2 : decide (((38,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey38_0_2

theorem case3PortValues38Part0 : case3R38Part0.all case3RowOk = true := by
  simp only [case3R38Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue38_0_0, case3PortValue38_0_1, case3PortValue38_0_2]
#print axioms case3PortValues38Part0

theorem case3PortKeys38Part0 : case3R38Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R38Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey38_0_0, case3PortKey38_0_1, case3PortKey38_0_2, True.intro⟩
#print axioms case3PortKeys38Part0

theorem case3PortValues38 : case3R38.all case3RowOk = true := case3PortValues38Part0
#print axioms case3PortValues38

theorem case3PortKeys38 : case3R38.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys38Part0
#print axioms case3PortKeys38

end Conjectures.Erdos.P931.FourThree
