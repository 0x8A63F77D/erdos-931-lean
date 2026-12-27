module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue48_0_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 48) case2BEntry51.2) && (sparseRow (case2LookupBlock case2BlockCache 48) case2BEntry52.2)) && ((sparseRow (case2LookupBlock case2BlockCache 48) case2BEntry53.2) && (sparseRow (case2LookupBlock case2BlockCache 48) case2BEntry54.2))) = true := by decide +kernel

theorem case2PortValue48_0_0 : case2RowOk ((48,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 48 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue48_0_0_batch).1).1))
#print axioms case2PortValue48_0_0

theorem case2PortKey48_0_0 : decide (((48,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey48_0_0

theorem case2PortValue48_0_1 : case2RowOk ((48,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 48 case2BEntry52 case2PortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue48_0_0_batch).1).2))
#print axioms case2PortValue48_0_1

theorem case2PortKey48_0_1 : decide (((48,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey48_0_1

theorem case2PortValue48_0_2 : case2RowOk ((48,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 48 case2BEntry53 case2PortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue48_0_0_batch).2).1))
#print axioms case2PortValue48_0_2

theorem case2PortKey48_0_2 : decide (((48,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey48_0_2

theorem case2PortValue48_0_3 : case2RowOk ((48,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 48 case2BEntry54 case2PortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue48_0_0_batch).2).2))
#print axioms case2PortValue48_0_3

theorem case2PortKey48_0_3 : decide (((48,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey48_0_3

theorem case2PortValues48Part0 : case2R48Part0.all case2RowOk = true := by
  simp only [case2R48Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue48_0_0, case2PortValue48_0_1, case2PortValue48_0_2, case2PortValue48_0_3]
#print axioms case2PortValues48Part0

theorem case2PortKeys48Part0 : case2R48Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R48Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey48_0_0, case2PortKey48_0_1, case2PortKey48_0_2, case2PortKey48_0_3, True.intro⟩
#print axioms case2PortKeys48Part0

theorem case2PortValues48 : case2R48.all case2RowOk = true := case2PortValues48Part0
#print axioms case2PortValues48

theorem case2PortKeys48 : case2R48.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys48Part0
#print axioms case2PortKeys48

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue49_0_0_batch :
    ((sparseRow (case2LookupBlock case2BlockCache 49) case2BEntry0.2) && (sparseRow (case2LookupBlock case2BlockCache 49) case2BEntry1.2)) = true := by decide +kernel

theorem case2PortValue49_0_0 : case2RowOk ((49,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 49 case2BEntry0 case2PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split case2PortValue49_0_0_batch).1))
#print axioms case2PortValue49_0_0

theorem case2PortKey49_0_0 : decide (((49,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey49_0_0

theorem case2PortValue49_0_1 : case2RowOk ((49,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 49 case2BEntry1 case2PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split case2PortValue49_0_0_batch).2))
#print axioms case2PortValue49_0_1

theorem case2PortKey49_0_1 : decide (((49,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey49_0_1

theorem case2PortValues49Part0 : case2R49Part0.all case2RowOk = true := by
  simp only [case2R49Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue49_0_0, case2PortValue49_0_1]
#print axioms case2PortValues49Part0

theorem case2PortKeys49Part0 : case2R49Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R49Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey49_0_0, case2PortKey49_0_1, True.intro⟩
#print axioms case2PortKeys49Part0

theorem case2PortValues49 : case2R49.all case2RowOk = true := case2PortValues49Part0
#print axioms case2PortValues49

theorem case2PortKeys49 : case2R49.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys49Part0
#print axioms case2PortKeys49

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues50 : case2R50.all case2RowOk = true := rfl
#print axioms case2PortValues50

theorem case2PortKeys50 : case2R50.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys50

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues51 : case2R51.all case2RowOk = true := rfl
#print axioms case2PortValues51

theorem case2PortKeys51 : case2R51.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys51

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues52 : case2R52.all case2RowOk = true := rfl
#print axioms case2PortValues52

theorem case2PortKeys52 : case2R52.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys52

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues53 : case2R53.all case2RowOk = true := rfl
#print axioms case2PortValues53

theorem case2PortKeys53 : case2R53.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys53

end Conjectures.Erdos.P931.FourThree
