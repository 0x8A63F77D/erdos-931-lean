module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue54_0_0_batch :
    ((sparseRow (case3LookupBlock case3BlockCache 54) case3BEntry0.2) && (sparseRow (case3LookupBlock case3BlockCache 54) case3BEntry1.2)) = true := by decide +kernel

theorem case3PortValue54_0_0 : case3RowOk ((54,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 54 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue54_0_0_batch).1))
#print axioms case3PortValue54_0_0

theorem case3PortKey54_0_0 : decide (((54,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey54_0_0

theorem case3PortValue54_0_1 : case3RowOk ((54,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 54 case3BEntry1 case3PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue54_0_0_batch).2))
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

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValues55 : case3R55.all case3RowOk = true := rfl
#print axioms case3PortValues55

theorem case3PortKeys55 : case3R55.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := rfl
#print axioms case3PortKeys55

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValues56 : case3R56.all case3RowOk = true := rfl
#print axioms case3PortValues56

theorem case3PortKeys56 : case3R56.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := rfl
#print axioms case3PortKeys56

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValues57 : case3R57.all case3RowOk = true := rfl
#print axioms case3PortValues57

theorem case3PortKeys57 : case3R57.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := rfl
#print axioms case3PortKeys57

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue58_0_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 58) case3BEntry69.2) = true := by decide +kernel

theorem case3PortValue58_0_0 : case3RowOk ((58,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 58 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero case3PortValue58_0_0_batch))
#print axioms case3PortValue58_0_0

theorem case3PortKey58_0_0 : decide (((58,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey58_0_0

theorem case3PortValues58Part0 : case3R58Part0.all case3RowOk = true := by
  simp only [case3R58Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue58_0_0]
#print axioms case3PortValues58Part0

theorem case3PortKeys58Part0 : case3R58Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R58Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey58_0_0, True.intro⟩
#print axioms case3PortKeys58Part0

theorem case3PortValues58 : case3R58.all case3RowOk = true := case3PortValues58Part0
#print axioms case3PortValues58

theorem case3PortKeys58 : case3R58.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys58Part0
#print axioms case3PortKeys58

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue59_0_0_batch :
    ((sparseRow (case3LookupBlock case3BlockCache 59) case3BEntry69.2) && (sparseRow (case3LookupBlock case3BlockCache 59) case3BEntry70.2)) = true := by decide +kernel

theorem case3PortValue59_0_0 : case3RowOk ((59,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 59 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue59_0_0_batch).1))
#print axioms case3PortValue59_0_0

theorem case3PortKey59_0_0 : decide (((59,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey59_0_0

theorem case3PortValue59_0_1 : case3RowOk ((59,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 59 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue59_0_0_batch).2))
#print axioms case3PortValue59_0_1

theorem case3PortKey59_0_1 : decide (((59,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey59_0_1

theorem case3PortValues59Part0 : case3R59Part0.all case3RowOk = true := by
  simp only [case3R59Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue59_0_0, case3PortValue59_0_1]
#print axioms case3PortValues59Part0

theorem case3PortKeys59Part0 : case3R59Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R59Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey59_0_0, case3PortKey59_0_1, True.intro⟩
#print axioms case3PortKeys59Part0

theorem case3PortValues59 : case3R59.all case3RowOk = true := case3PortValues59Part0
#print axioms case3PortValues59

theorem case3PortKeys59 : case3R59.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys59Part0
#print axioms case3PortKeys59

end Conjectures.Erdos.P931.FourThree
