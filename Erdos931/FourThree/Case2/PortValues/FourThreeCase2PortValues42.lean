module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue42_0_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 42) case2BEntry0.2) && (sparseRow (case2LookupBlock case2BlockCache 42) case2BEntry1.2)) && ((sparseRow (case2LookupBlock case2BlockCache 42) case2BEntry2.2) && (sparseRow (case2LookupBlock case2BlockCache 42) case2BEntry9.2))) = true := by decide +kernel

theorem case2PortValue42_0_0 : case2RowOk ((42,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 42 case2BEntry0 case2PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue42_0_0_batch).1).1))
#print axioms case2PortValue42_0_0

theorem case2PortKey42_0_0 : decide (((42,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey42_0_0

theorem case2PortValue42_0_1 : case2RowOk ((42,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 42 case2BEntry1 case2PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue42_0_0_batch).1).2))
#print axioms case2PortValue42_0_1

theorem case2PortKey42_0_1 : decide (((42,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey42_0_1

theorem case2PortValue42_0_2 : case2RowOk ((42,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 42 case2BEntry2 case2PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue42_0_0_batch).2).1))
#print axioms case2PortValue42_0_2

theorem case2PortKey42_0_2 : decide (((42,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem2)
#print axioms case2PortKey42_0_2

theorem case2PortValue42_0_3 : case2RowOk ((42,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 42 case2BEntry9 case2PortBLookup9 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue42_0_0_batch).2).2))
#print axioms case2PortValue42_0_3

theorem case2PortKey42_0_3 : decide (((42,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem9)
#print axioms case2PortKey42_0_3

theorem case2PortValues42Part0 : case2R42Part0.all case2RowOk = true := by
  simp only [case2R42Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue42_0_0, case2PortValue42_0_1, case2PortValue42_0_2, case2PortValue42_0_3]
#print axioms case2PortValues42Part0

theorem case2PortKeys42Part0 : case2R42Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R42Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey42_0_0, case2PortKey42_0_1, case2PortKey42_0_2, case2PortKey42_0_3, True.intro⟩
#print axioms case2PortKeys42Part0

theorem case2PortValues42 : case2R42.all case2RowOk = true := case2PortValues42Part0
#print axioms case2PortValues42

theorem case2PortKeys42 : case2R42.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys42Part0
#print axioms case2PortKeys42

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue43_0_0_batch :
    (sparseRow (case2LookupBlock case2BlockCache 43) case2BEntry0.2) = true := by decide +kernel

theorem case2PortValue43_0_0 : case2RowOk ((43,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 43 case2BEntry0 case2PortBLookup0 (decide_eq_true (sparseRow_zero case2PortValue43_0_0_batch))
#print axioms case2PortValue43_0_0

theorem case2PortKey43_0_0 : decide (((43,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey43_0_0

theorem case2PortValues43Part0 : case2R43Part0.all case2RowOk = true := by
  simp only [case2R43Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue43_0_0]
#print axioms case2PortValues43Part0

theorem case2PortKeys43Part0 : case2R43Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R43Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey43_0_0, True.intro⟩
#print axioms case2PortKeys43Part0

theorem case2PortValues43 : case2R43.all case2RowOk = true := case2PortValues43Part0
#print axioms case2PortValues43

theorem case2PortKeys43 : case2R43.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys43Part0
#print axioms case2PortKeys43

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues44 : case2R44.all case2RowOk = true := rfl
#print axioms case2PortValues44

theorem case2PortKeys44 : case2R44.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys44

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues45 : case2R45.all case2RowOk = true := rfl
#print axioms case2PortValues45

theorem case2PortKeys45 : case2R45.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys45

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue46_0_0_batch :
    (sparseRow (case2LookupBlock case2BlockCache 46) case2BEntry51.2) = true := by decide +kernel

theorem case2PortValue46_0_0 : case2RowOk ((46,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 46 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero case2PortValue46_0_0_batch))
#print axioms case2PortValue46_0_0

theorem case2PortKey46_0_0 : decide (((46,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey46_0_0

theorem case2PortValues46Part0 : case2R46Part0.all case2RowOk = true := by
  simp only [case2R46Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue46_0_0]
#print axioms case2PortValues46Part0

theorem case2PortKeys46Part0 : case2R46Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R46Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey46_0_0, True.intro⟩
#print axioms case2PortKeys46Part0

theorem case2PortValues46 : case2R46.all case2RowOk = true := case2PortValues46Part0
#print axioms case2PortValues46

theorem case2PortKeys46 : case2R46.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys46Part0
#print axioms case2PortKeys46

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue47_0_0_batch :
    ((sparseRow (case2LookupBlock case2BlockCache 47) case2BEntry51.2) && (sparseRow (case2LookupBlock case2BlockCache 47) case2BEntry52.2)) = true := by decide +kernel

theorem case2PortValue47_0_0 : case2RowOk ((47,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 47 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split case2PortValue47_0_0_batch).1))
#print axioms case2PortValue47_0_0

theorem case2PortKey47_0_0 : decide (((47,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey47_0_0

theorem case2PortValue47_0_1 : case2RowOk ((47,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 47 case2BEntry52 case2PortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split case2PortValue47_0_0_batch).2))
#print axioms case2PortValue47_0_1

theorem case2PortKey47_0_1 : decide (((47,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey47_0_1

theorem case2PortValues47Part0 : case2R47Part0.all case2RowOk = true := by
  simp only [case2R47Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue47_0_0, case2PortValue47_0_1]
#print axioms case2PortValues47Part0

theorem case2PortKeys47Part0 : case2R47Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R47Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey47_0_0, case2PortKey47_0_1, True.intro⟩
#print axioms case2PortKeys47Part0

theorem case2PortValues47 : case2R47.all case2RowOk = true := case2PortValues47Part0
#print axioms case2PortValues47

theorem case2PortKeys47 : case2R47.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys47Part0
#print axioms case2PortKeys47

end Conjectures.Erdos.P931.FourThree
