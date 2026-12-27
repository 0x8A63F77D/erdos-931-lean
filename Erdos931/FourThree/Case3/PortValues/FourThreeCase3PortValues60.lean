module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue60_0_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 60) case3BEntry0.2) = true := by decide +kernel

theorem case3PortValue60_0_0 : case3RowOk ((60,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 60 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero case3PortValue60_0_0_batch))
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

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValues61 : case3R61.all case3RowOk = true := rfl
#print axioms case3PortValues61

theorem case3PortKeys61 : case3R61.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := rfl
#print axioms case3PortKeys61

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValues62 : case3R62.all case3RowOk = true := rfl
#print axioms case3PortValues62

theorem case3PortKeys62 : case3R62.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := rfl
#print axioms case3PortKeys62

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValues63 : case3R63.all case3RowOk = true := rfl
#print axioms case3PortValues63

theorem case3PortKeys63 : case3R63.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := rfl
#print axioms case3PortKeys63

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValues64 : case3R64.all case3RowOk = true := rfl
#print axioms case3PortValues64

theorem case3PortKeys64 : case3R64.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := rfl
#print axioms case3PortKeys64

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue65_0_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 65) case3BEntry69.2) = true := by decide +kernel

theorem case3PortValue65_0_0 : case3RowOk ((65,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 65 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero case3PortValue65_0_0_batch))
#print axioms case3PortValue65_0_0

theorem case3PortKey65_0_0 : decide (((65,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey65_0_0

theorem case3PortValues65Part0 : case3R65Part0.all case3RowOk = true := by
  simp only [case3R65Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue65_0_0]
#print axioms case3PortValues65Part0

theorem case3PortKeys65Part0 : case3R65Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R65Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey65_0_0, True.intro⟩
#print axioms case3PortKeys65Part0

theorem case3PortValues65 : case3R65.all case3RowOk = true := case3PortValues65Part0
#print axioms case3PortValues65

theorem case3PortKeys65 : case3R65.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys65Part0
#print axioms case3PortKeys65

end Conjectures.Erdos.P931.FourThree
