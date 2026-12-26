module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue60_0_0 : case3RowOk ((60,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry0.1)
    (case3LookupBlock case3BlockCache 60) = 0) = true
  rw [case3PortBLookup0]
  decide +kernel
#print axioms case3PortValue60_0_0

theorem case3PortKey60_0_0 : decide (((60,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey60_0_0

theorem case3PortValues60Part0 : case3R60Part0.all case3RowOk = true := by
  simp only [case3R60Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue60_0_0]
#print axioms case3PortValues60Part0

theorem case3PortKeys60Part0 : case3R60Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R60Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey60_0_0, True.intro⟩
#print axioms case3PortKeys60Part0

theorem case3PortValues60 : case3R60.all case3RowOk = true := case3PortValues60Part0
#print axioms case3PortValues60

theorem case3PortKeys60 : case3R60.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys60Part0
#print axioms case3PortKeys60

end Conjectures.Erdos.P931.FourThree
