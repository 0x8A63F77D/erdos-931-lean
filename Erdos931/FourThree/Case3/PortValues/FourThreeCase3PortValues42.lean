module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue42_0_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 42) case3BEntry0.2) && ((sparseRow (case3LookupBlock case3BlockCache 42) case3BEntry1.2) && (sparseRow (case3LookupBlock case3BlockCache 42) case3BEntry2.2))) && ((sparseRow (case3LookupBlock case3BlockCache 42) case3BEntry3.2) && ((sparseRow (case3LookupBlock case3BlockCache 42) case3BEntry11.2) && (sparseRow (case3LookupBlock case3BlockCache 42) case3BEntry12.2)))) = true := by decide +kernel

theorem case3PortValue42_0_0 : case3RowOk ((42,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 42 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue42_0_0_batch).1).1))
#print axioms case3PortValue42_0_0

theorem case3PortKey42_0_0 : decide (((42,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey42_0_0

theorem case3PortValue42_0_1 : case3RowOk ((42,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 42 case3BEntry1 case3PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue42_0_0_batch).1).2).1))
#print axioms case3PortValue42_0_1

theorem case3PortKey42_0_1 : decide (((42,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey42_0_1

theorem case3PortValue42_0_2 : case3RowOk ((42,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 42 case3BEntry2 case3PortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue42_0_0_batch).1).2).2))
#print axioms case3PortValue42_0_2

theorem case3PortKey42_0_2 : decide (((42,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey42_0_2

theorem case3PortValue42_0_3 : case3RowOk ((42,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 42 case3BEntry3 case3PortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue42_0_0_batch).2).1))
#print axioms case3PortValue42_0_3

theorem case3PortKey42_0_3 : decide (((42,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey42_0_3

theorem case3PortValue42_0_4 : case3RowOk ((42,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 42 case3BEntry11 case3PortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue42_0_0_batch).2).2).1))
#print axioms case3PortValue42_0_4

theorem case3PortKey42_0_4 : decide (((42,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey42_0_4

theorem case3PortValue42_0_5 : case3RowOk ((42,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 42 case3BEntry12 case3PortBLookup12 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue42_0_0_batch).2).2).2))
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

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue43_0_0_batch :
    ((sparseRow (case3LookupBlock case3BlockCache 43) case3BEntry0.2) && (sparseRow (case3LookupBlock case3BlockCache 43) case3BEntry1.2)) = true := by decide +kernel

theorem case3PortValue43_0_0 : case3RowOk ((43,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 43 case3BEntry0 case3PortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue43_0_0_batch).1))
#print axioms case3PortValue43_0_0

theorem case3PortKey43_0_0 : decide (((43,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey43_0_0

theorem case3PortValue43_0_1 : case3RowOk ((43,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 43 case3BEntry1 case3PortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue43_0_0_batch).2))
#print axioms case3PortValue43_0_1

theorem case3PortKey43_0_1 : decide (((43,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey43_0_1

theorem case3PortValues43Part0 : case3R43Part0.all case3RowOk = true := by
  simp only [case3R43Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue43_0_0, case3PortValue43_0_1]
#print axioms case3PortValues43Part0

theorem case3PortKeys43Part0 : case3R43Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R43Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey43_0_0, case3PortKey43_0_1, True.intro⟩
#print axioms case3PortKeys43Part0

theorem case3PortValues43 : case3R43.all case3RowOk = true := case3PortValues43Part0
#print axioms case3PortValues43

theorem case3PortKeys43 : case3R43.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys43Part0
#print axioms case3PortKeys43

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue44_0_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 44) case3BEntry69.2) = true := by decide +kernel

theorem case3PortValue44_0_0 : case3RowOk ((44,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 44 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero case3PortValue44_0_0_batch))
#print axioms case3PortValue44_0_0

theorem case3PortKey44_0_0 : decide (((44,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey44_0_0

theorem case3PortValues44Part0 : case3R44Part0.all case3RowOk = true := by
  simp only [case3R44Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue44_0_0]
#print axioms case3PortValues44Part0

theorem case3PortKeys44Part0 : case3R44Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R44Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey44_0_0, True.intro⟩
#print axioms case3PortKeys44Part0

theorem case3PortValues44 : case3R44.all case3RowOk = true := case3PortValues44Part0
#print axioms case3PortValues44

theorem case3PortKeys44 : case3R44.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys44Part0
#print axioms case3PortKeys44

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue45_0_0_batch :
    ((sparseRow (case3LookupBlock case3BlockCache 45) case3BEntry69.2) && (sparseRow (case3LookupBlock case3BlockCache 45) case3BEntry70.2)) = true := by decide +kernel

theorem case3PortValue45_0_0 : case3RowOk ((45,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 45 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue45_0_0_batch).1))
#print axioms case3PortValue45_0_0

theorem case3PortKey45_0_0 : decide (((45,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey45_0_0

theorem case3PortValue45_0_1 : case3RowOk ((45,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 45 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue45_0_0_batch).2))
#print axioms case3PortValue45_0_1

theorem case3PortKey45_0_1 : decide (((45,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey45_0_1

theorem case3PortValues45Part0 : case3R45Part0.all case3RowOk = true := by
  simp only [case3R45Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue45_0_0, case3PortValue45_0_1]
#print axioms case3PortValues45Part0

theorem case3PortKeys45Part0 : case3R45Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R45Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey45_0_0, case3PortKey45_0_1, True.intro⟩
#print axioms case3PortKeys45Part0

theorem case3PortValues45 : case3R45.all case3RowOk = true := case3PortValues45Part0
#print axioms case3PortValues45

theorem case3PortKeys45 : case3R45.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys45Part0
#print axioms case3PortKeys45

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue46_0_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 46) case3BEntry69.2) && (sparseRow (case3LookupBlock case3BlockCache 46) case3BEntry70.2)) && ((sparseRow (case3LookupBlock case3BlockCache 46) case3BEntry71.2) && (sparseRow (case3LookupBlock case3BlockCache 46) case3BEntry75.2))) = true := by decide +kernel

theorem case3PortValue46_0_0 : case3RowOk ((46,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 46 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue46_0_0_batch).1).1))
#print axioms case3PortValue46_0_0

theorem case3PortKey46_0_0 : decide (((46,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey46_0_0

theorem case3PortValue46_0_1 : case3RowOk ((46,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 46 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue46_0_0_batch).1).2))
#print axioms case3PortValue46_0_1

theorem case3PortKey46_0_1 : decide (((46,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey46_0_1

theorem case3PortValue46_0_2 : case3RowOk ((46,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 46 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue46_0_0_batch).2).1))
#print axioms case3PortValue46_0_2

theorem case3PortKey46_0_2 : decide (((46,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey46_0_2

theorem case3PortValue46_0_3 : case3RowOk ((46,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 46 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue46_0_0_batch).2).2))
#print axioms case3PortValue46_0_3

theorem case3PortKey46_0_3 : decide (((46,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey46_0_3

theorem case3PortValues46Part0 : case3R46Part0.all case3RowOk = true := by
  simp only [case3R46Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue46_0_0, case3PortValue46_0_1, case3PortValue46_0_2, case3PortValue46_0_3]
#print axioms case3PortValues46Part0

theorem case3PortKeys46Part0 : case3R46Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R46Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey46_0_0, case3PortKey46_0_1, case3PortKey46_0_2, case3PortKey46_0_3, True.intro⟩
#print axioms case3PortKeys46Part0

theorem case3PortValues46 : case3R46.all case3RowOk = true := case3PortValues46Part0
#print axioms case3PortValues46

theorem case3PortKeys46 : case3R46.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys46Part0
#print axioms case3PortKeys46

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue47_0_0_batch :
    (((sparseRow (case3LookupBlock case3BlockCache 47) case3BEntry69.2) && ((sparseRow (case3LookupBlock case3BlockCache 47) case3BEntry70.2) && (sparseRow (case3LookupBlock case3BlockCache 47) case3BEntry71.2))) && ((sparseRow (case3LookupBlock case3BlockCache 47) case3BEntry72.2) && ((sparseRow (case3LookupBlock case3BlockCache 47) case3BEntry75.2) && (sparseRow (case3LookupBlock case3BlockCache 47) case3BEntry76.2)))) = true := by decide +kernel

theorem case3PortValue47_0_0 : case3RowOk ((47,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 47 case3BEntry69 case3PortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue47_0_0_batch).1).1))
#print axioms case3PortValue47_0_0

theorem case3PortKey47_0_0 : decide (((47,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey47_0_0

theorem case3PortValue47_0_1 : case3RowOk ((47,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 47 case3BEntry70 case3PortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue47_0_0_batch).1).2).1))
#print axioms case3PortValue47_0_1

theorem case3PortKey47_0_1 : decide (((47,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey47_0_1

theorem case3PortValue47_0_2 : case3RowOk ((47,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 47 case3BEntry71 case3PortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue47_0_0_batch).1).2).2))
#print axioms case3PortValue47_0_2

theorem case3PortKey47_0_2 : decide (((47,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey47_0_2

theorem case3PortValue47_0_3 : case3RowOk ((47,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 47 case3BEntry72 case3PortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case3PortValue47_0_0_batch).2).1))
#print axioms case3PortValue47_0_3

theorem case3PortKey47_0_3 : decide (((47,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey47_0_3

theorem case3PortValue47_0_4 : case3RowOk ((47,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 47 case3BEntry75 case3PortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue47_0_0_batch).2).2).1))
#print axioms case3PortValue47_0_4

theorem case3PortKey47_0_4 : decide (((47,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey47_0_4

theorem case3PortValue47_0_5 : case3RowOk ((47,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 47 case3BEntry76 case3PortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case3PortValue47_0_0_batch).2).2).2))
#print axioms case3PortValue47_0_5

theorem case3PortKey47_0_5 : decide (((47,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey47_0_5

theorem case3PortValues47Part0 : case3R47Part0.all case3RowOk = true := by
  simp only [case3R47Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue47_0_0, case3PortValue47_0_1, case3PortValue47_0_2, case3PortValue47_0_3, case3PortValue47_0_4, case3PortValue47_0_5]
#print axioms case3PortValues47Part0

theorem case3PortKeys47Part0 : case3R47Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R47Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey47_0_0, case3PortKey47_0_1, case3PortKey47_0_2, case3PortKey47_0_3, case3PortKey47_0_4, case3PortKey47_0_5, True.intro⟩
#print axioms case3PortKeys47Part0

theorem case3PortValues47 : case3R47.all case3RowOk = true := case3PortValues47Part0
#print axioms case3PortValues47

theorem case3PortKeys47 : case3R47.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys47Part0
#print axioms case3PortKeys47

end Conjectures.Erdos.P931.FourThree
