module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue54_0_0 : case3RowOk ((54,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry0.1)
    (case3LookupBlock case3BlockCache 54) = 0) = true
  rw [case3PortBLookup0]
  decide +kernel
#print axioms case3PortValue54_0_0

theorem case3PortKey54_0_0 : decide (((54,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey54_0_0

theorem case3PortValue54_0_1 : case3RowOk ((54,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry1.1)
    (case3LookupBlock case3BlockCache 54) = 0) = true
  rw [case3PortBLookup1]
  decide +kernel
#print axioms case3PortValue54_0_1

theorem case3PortKey54_0_1 : decide (((54,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey54_0_1

theorem case3PortValues54Part0 : case3R54Part0.all case3RowOk = true := by
  simp only [case3R54Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue54_0_0, case3PortValue54_0_1]
#print axioms case3PortValues54Part0

theorem case3PortKeys54Part0 : case3R54Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R54Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey54_0_0, case3PortKey54_0_1, True.intro⟩
#print axioms case3PortKeys54Part0

theorem case3PortValues54 : case3R54.all case3RowOk = true := case3PortValues54Part0
#print axioms case3PortValues54

theorem case3PortKeys54 : case3R54.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys54Part0
#print axioms case3PortKeys54

end Conjectures.Erdos.P931.FourThree
