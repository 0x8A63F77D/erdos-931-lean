module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue96_0_0 : case3RowOk ((96,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,0⟩ : Case3RowKey) = case3BEntry138.1 from rfl, case3PortBLookup138]
  decide +kernel
#print axioms case3PortValue96_0_0

theorem case3PortKey96_0_0 : decide (((96,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey96_0_0

theorem case3PortValue96_0_1 : case3RowOk ((96,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,0⟩ : Case3RowKey) = case3BEntry139.1 from rfl, case3PortBLookup139]
  decide +kernel
#print axioms case3PortValue96_0_1

theorem case3PortKey96_0_1 : decide (((96,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey96_0_1

theorem case3PortValue96_0_2 : case3RowOk ((96,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,0⟩ : Case3RowKey) = case3BEntry140.1 from rfl, case3PortBLookup140]
  decide +kernel
#print axioms case3PortValue96_0_2

theorem case3PortKey96_0_2 : decide (((96,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey96_0_2

theorem case3PortValue96_0_3 : case3RowOk ((96,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,3,0⟩ : Case3RowKey) = case3BEntry141.1 from rfl, case3PortBLookup141]
  decide +kernel
#print axioms case3PortValue96_0_3

theorem case3PortKey96_0_3 : decide (((96,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem141)
#print axioms case3PortKey96_0_3

theorem case3PortValue96_0_4 : case3RowOk ((96,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,4,0⟩ : Case3RowKey) = case3BEntry142.1 from rfl, case3PortBLookup142]
  decide +kernel
#print axioms case3PortValue96_0_4

theorem case3PortKey96_0_4 : decide (((96,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem142)
#print axioms case3PortKey96_0_4

theorem case3PortValue96_0_5 : case3RowOk ((96,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,5,0⟩ : Case3RowKey) = case3BEntry143.1 from rfl, case3PortBLookup143]
  decide +kernel
#print axioms case3PortValue96_0_5

theorem case3PortKey96_0_5 : decide (((96,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem143)
#print axioms case3PortKey96_0_5

theorem case3PortValue96_0_6 : case3RowOk ((96,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,1⟩ : Case3RowKey) = case3BEntry149.1 from rfl, case3PortBLookup149]
  decide +kernel
#print axioms case3PortValue96_0_6

theorem case3PortKey96_0_6 : decide (((96,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey96_0_6

theorem case3PortValue96_0_7 : case3RowOk ((96,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,1⟩ : Case3RowKey) = case3BEntry150.1 from rfl, case3PortBLookup150]
  decide +kernel
#print axioms case3PortValue96_0_7

theorem case3PortKey96_0_7 : decide (((96,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem150)
#print axioms case3PortKey96_0_7

theorem case3PortValues96Part0 : case3R96Part0.all case3RowOk = true := by
  simp only [case3R96Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue96_0_0, case3PortValue96_0_1, case3PortValue96_0_2, case3PortValue96_0_3, case3PortValue96_0_4, case3PortValue96_0_5, case3PortValue96_0_6, case3PortValue96_0_7]
#print axioms case3PortValues96Part0

theorem case3PortKeys96Part0 : case3R96Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R96Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey96_0_0, case3PortKey96_0_1, case3PortKey96_0_2, case3PortKey96_0_3, case3PortKey96_0_4, case3PortKey96_0_5, case3PortKey96_0_6, case3PortKey96_0_7, True.intro⟩
#print axioms case3PortKeys96Part0

theorem case3PortValue96_1_0 : case3RowOk ((96,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,1⟩ : Case3RowKey) = case3BEntry151.1 from rfl, case3PortBLookup151]
  decide +kernel
#print axioms case3PortValue96_1_0

theorem case3PortKey96_1_0 : decide (((96,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem151)
#print axioms case3PortKey96_1_0

theorem case3PortValue96_1_1 : case3RowOk ((96,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,3,1⟩ : Case3RowKey) = case3BEntry152.1 from rfl, case3PortBLookup152]
  decide +kernel
#print axioms case3PortValue96_1_1

theorem case3PortKey96_1_1 : decide (((96,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem152)
#print axioms case3PortKey96_1_1

theorem case3PortValue96_1_2 : case3RowOk ((96,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,2⟩ : Case3RowKey) = case3BEntry158.1 from rfl, case3PortBLookup158]
  decide +kernel
#print axioms case3PortValue96_1_2

theorem case3PortKey96_1_2 : decide (((96,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem158)
#print axioms case3PortKey96_1_2

theorem case3PortValue96_1_3 : case3RowOk ((96,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,2⟩ : Case3RowKey) = case3BEntry159.1 from rfl, case3PortBLookup159]
  decide +kernel
#print axioms case3PortValue96_1_3

theorem case3PortKey96_1_3 : decide (((96,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem159)
#print axioms case3PortKey96_1_3

theorem case3PortValue96_1_4 : case3RowOk ((96,⟨3,0,1,2,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,2,0,0⟩ : Case3RowKey) = case3BEntry174.1 from rfl, case3PortBLookup174]
  decide +kernel
#print axioms case3PortValue96_1_4

theorem case3PortKey96_1_4 : decide (((96,⟨3,0,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem174)
#print axioms case3PortKey96_1_4

theorem case3PortValue96_1_5 : case3RowOk ((96,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case3RowKey) = case3BEntry207.1 from rfl, case3PortBLookup207]
  decide +kernel
#print axioms case3PortValue96_1_5

theorem case3PortKey96_1_5 : decide (((96,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey96_1_5

theorem case3PortValues96Part1 : case3R96Part1.all case3RowOk = true := by
  simp only [case3R96Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue96_1_0, case3PortValue96_1_1, case3PortValue96_1_2, case3PortValue96_1_3, case3PortValue96_1_4, case3PortValue96_1_5]
#print axioms case3PortValues96Part1

theorem case3PortKeys96Part1 : case3R96Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R96Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey96_1_0, case3PortKey96_1_1, case3PortKey96_1_2, case3PortKey96_1_3, case3PortKey96_1_4, case3PortKey96_1_5, True.intro⟩
#print axioms case3PortKeys96Part1

theorem case3PortValues96 : case3R96.all case3RowOk = true := by
  simp only [case3R96, List.all_append, Bool.true_and, case3PortValues96Part0, case3PortValues96Part1]
#print axioms case3PortValues96

theorem case3PortKeys96 : case3R96.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R96, List.all_append, Bool.true_and, case3PortKeys96Part0, case3PortKeys96Part1]
#print axioms case3PortKeys96

end Conjectures.Erdos.P931.FourThree
