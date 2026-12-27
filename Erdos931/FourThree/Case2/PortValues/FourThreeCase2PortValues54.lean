module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue54_0_0_batch :
    (sparseRow (case2LookupBlock case2BlockCache 54) case2BEntry51.2) = true := by decide +kernel

theorem case2PortValue54_0_0 : case2RowOk ((54,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 54 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero case2PortValue54_0_0_batch))
#print axioms case2PortValue54_0_0

theorem case2PortKey54_0_0 : decide (((54,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey54_0_0

theorem case2PortValues54Part0 : case2R54Part0.all case2RowOk = true := by
  simp only [case2R54Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue54_0_0]
#print axioms case2PortValues54Part0

theorem case2PortKeys54Part0 : case2R54Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R54Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey54_0_0, True.intro⟩
#print axioms case2PortKeys54Part0

theorem case2PortValues54 : case2R54.all case2RowOk = true := case2PortValues54Part0
#print axioms case2PortValues54

theorem case2PortKeys54 : case2R54.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys54Part0
#print axioms case2PortKeys54

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue55_0_0_batch :
    ((sparseRow (case2LookupBlock case2BlockCache 55) case2BEntry51.2) && (sparseRow (case2LookupBlock case2BlockCache 55) case2BEntry52.2)) = true := by decide +kernel

theorem case2PortValue55_0_0 : case2RowOk ((55,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 55 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split case2PortValue55_0_0_batch).1))
#print axioms case2PortValue55_0_0

theorem case2PortKey55_0_0 : decide (((55,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey55_0_0

theorem case2PortValue55_0_1 : case2RowOk ((55,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 55 case2BEntry52 case2PortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split case2PortValue55_0_0_batch).2))
#print axioms case2PortValue55_0_1

theorem case2PortKey55_0_1 : decide (((55,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey55_0_1

theorem case2PortValues55Part0 : case2R55Part0.all case2RowOk = true := by
  simp only [case2R55Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue55_0_0, case2PortValue55_0_1]
#print axioms case2PortValues55Part0

theorem case2PortKeys55Part0 : case2R55Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R55Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey55_0_0, case2PortKey55_0_1, True.intro⟩
#print axioms case2PortKeys55Part0

theorem case2PortValues55 : case2R55.all case2RowOk = true := case2PortValues55Part0
#print axioms case2PortValues55

theorem case2PortKeys55 : case2R55.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys55Part0
#print axioms case2PortKeys55

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue56_0_0_batch :
    (sparseRow (case2LookupBlock case2BlockCache 56) case2BEntry0.2) = true := by decide +kernel

theorem case2PortValue56_0_0 : case2RowOk ((56,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 56 case2BEntry0 case2PortBLookup0 (decide_eq_true (sparseRow_zero case2PortValue56_0_0_batch))
#print axioms case2PortValue56_0_0

theorem case2PortKey56_0_0 : decide (((56,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey56_0_0

theorem case2PortValues56Part0 : case2R56Part0.all case2RowOk = true := by
  simp only [case2R56Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue56_0_0]
#print axioms case2PortValues56Part0

theorem case2PortKeys56Part0 : case2R56Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R56Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey56_0_0, True.intro⟩
#print axioms case2PortKeys56Part0

theorem case2PortValues56 : case2R56.all case2RowOk = true := case2PortValues56Part0
#print axioms case2PortValues56

theorem case2PortKeys56 : case2R56.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys56Part0
#print axioms case2PortKeys56

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues57 : case2R57.all case2RowOk = true := rfl
#print axioms case2PortValues57

theorem case2PortKeys57 : case2R57.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys57

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues58 : case2R58.all case2RowOk = true := rfl
#print axioms case2PortValues58

theorem case2PortKeys58 : case2R58.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys58

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues59 : case2R59.all case2RowOk = true := rfl
#print axioms case2PortValues59

theorem case2PortKeys59 : case2R59.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys59

end Conjectures.Erdos.P931.FourThree
