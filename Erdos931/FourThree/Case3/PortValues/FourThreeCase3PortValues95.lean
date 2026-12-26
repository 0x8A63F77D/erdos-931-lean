module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue95_0_0 : case3RowOk ((95,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case3RowKey) = case3BEntry207.1 from rfl, case3PortBLookup207]
  decide +kernel
#print axioms case3PortValue95_0_0

theorem case3PortKey95_0_0 : decide (((95,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey95_0_0

theorem case3PortValue95_0_1 : case3RowOk ((95,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : Case3RowKey) = case3BEntry208.1 from rfl, case3PortBLookup208]
  decide +kernel
#print axioms case3PortValue95_0_1

theorem case3PortKey95_0_1 : decide (((95,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey95_0_1

theorem case3PortValue95_0_2 : case3RowOk ((95,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : Case3RowKey) = case3BEntry209.1 from rfl, case3PortBLookup209]
  decide +kernel
#print axioms case3PortValue95_0_2

theorem case3PortKey95_0_2 : decide (((95,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey95_0_2

theorem case3PortValue95_0_3 : case3RowOk ((95,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : Case3RowKey) = case3BEntry210.1 from rfl, case3PortBLookup210]
  decide +kernel
#print axioms case3PortValue95_0_3

theorem case3PortKey95_0_3 : decide (((95,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey95_0_3

theorem case3PortValue95_0_4 : case3RowOk ((95,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : Case3RowKey) = case3BEntry211.1 from rfl, case3PortBLookup211]
  decide +kernel
#print axioms case3PortValue95_0_4

theorem case3PortKey95_0_4 : decide (((95,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey95_0_4

theorem case3PortValue95_0_5 : case3RowOk ((95,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,0⟩ : Case3RowKey) = case3BEntry212.1 from rfl, case3PortBLookup212]
  decide +kernel
#print axioms case3PortValue95_0_5

theorem case3PortKey95_0_5 : decide (((95,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem212)
#print axioms case3PortKey95_0_5

theorem case3PortValue95_0_6 : case3RowOk ((95,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,6,0⟩ : Case3RowKey) = case3BEntry221.1 from rfl, case3PortBLookup221]
  decide +kernel
#print axioms case3PortValue95_0_6

theorem case3PortKey95_0_6 : decide (((95,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem221)
#print axioms case3PortKey95_0_6

theorem case3PortValue95_0_7 : case3RowOk ((95,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : Case3RowKey) = case3BEntry213.1 from rfl, case3PortBLookup213]
  decide +kernel
#print axioms case3PortValue95_0_7

theorem case3PortKey95_0_7 : decide (((95,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey95_0_7

theorem case3PortValues95Part0 : case3R95Part0.all case3RowOk = true := by
  simp only [case3R95Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue95_0_0, case3PortValue95_0_1, case3PortValue95_0_2, case3PortValue95_0_3, case3PortValue95_0_4, case3PortValue95_0_5, case3PortValue95_0_6, case3PortValue95_0_7]
#print axioms case3PortValues95Part0

theorem case3PortKeys95Part0 : case3R95Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R95Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey95_0_0, case3PortKey95_0_1, case3PortKey95_0_2, case3PortKey95_0_3, case3PortKey95_0_4, case3PortKey95_0_5, case3PortKey95_0_6, case3PortKey95_0_7, True.intro⟩
#print axioms case3PortKeys95Part0

theorem case3PortValue95_1_0 : case3RowOk ((95,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : Case3RowKey) = case3BEntry214.1 from rfl, case3PortBLookup214]
  decide +kernel
#print axioms case3PortValue95_1_0

theorem case3PortKey95_1_0 : decide (((95,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey95_1_0

theorem case3PortValue95_1_1 : case3RowOk ((95,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : Case3RowKey) = case3BEntry215.1 from rfl, case3PortBLookup215]
  decide +kernel
#print axioms case3PortValue95_1_1

theorem case3PortKey95_1_1 : decide (((95,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey95_1_1

theorem case3PortValue95_1_2 : case3RowOk ((95,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,1⟩ : Case3RowKey) = case3BEntry216.1 from rfl, case3PortBLookup216]
  decide +kernel
#print axioms case3PortValue95_1_2

theorem case3PortKey95_1_2 : decide (((95,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem216)
#print axioms case3PortKey95_1_2

theorem case3PortValue95_1_3 : case3RowOk ((95,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,1⟩ : Case3RowKey) = case3BEntry222.1 from rfl, case3PortBLookup222]
  decide +kernel
#print axioms case3PortValue95_1_3

theorem case3PortKey95_1_3 : decide (((95,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem222)
#print axioms case3PortKey95_1_3

theorem case3PortValue95_1_4 : case3RowOk ((95,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : Case3RowKey) = case3BEntry217.1 from rfl, case3PortBLookup217]
  decide +kernel
#print axioms case3PortValue95_1_4

theorem case3PortKey95_1_4 : decide (((95,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey95_1_4

theorem case3PortValue95_1_5 : case3RowOk ((95,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,2⟩ : Case3RowKey) = case3BEntry218.1 from rfl, case3PortBLookup218]
  decide +kernel
#print axioms case3PortValue95_1_5

theorem case3PortKey95_1_5 : decide (((95,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem218)
#print axioms case3PortKey95_1_5

theorem case3PortValue95_1_6 : case3RowOk ((95,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,2⟩ : Case3RowKey) = case3BEntry223.1 from rfl, case3PortBLookup223]
  decide +kernel
#print axioms case3PortValue95_1_6

theorem case3PortKey95_1_6 : decide (((95,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem223)
#print axioms case3PortKey95_1_6

theorem case3PortValue95_1_7 : case3RowOk ((95,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,3⟩ : Case3RowKey) = case3BEntry224.1 from rfl, case3PortBLookup224]
  decide +kernel
#print axioms case3PortValue95_1_7

theorem case3PortKey95_1_7 : decide (((95,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem224)
#print axioms case3PortKey95_1_7

theorem case3PortValues95Part1 : case3R95Part1.all case3RowOk = true := by
  simp only [case3R95Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue95_1_0, case3PortValue95_1_1, case3PortValue95_1_2, case3PortValue95_1_3, case3PortValue95_1_4, case3PortValue95_1_5, case3PortValue95_1_6, case3PortValue95_1_7]
#print axioms case3PortValues95Part1

theorem case3PortKeys95Part1 : case3R95Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R95Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey95_1_0, case3PortKey95_1_1, case3PortKey95_1_2, case3PortKey95_1_3, case3PortKey95_1_4, case3PortKey95_1_5, case3PortKey95_1_6, case3PortKey95_1_7, True.intro⟩
#print axioms case3PortKeys95Part1

theorem case3PortValue95_2_0 : case3RowOk ((95,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,0⟩ : Case3RowKey) = case3BEntry238.1 from rfl, case3PortBLookup238]
  decide +kernel
#print axioms case3PortValue95_2_0

theorem case3PortKey95_2_0 : decide (((95,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem238)
#print axioms case3PortKey95_2_0

theorem case3PortValue95_2_1 : case3RowOk ((95,⟨3,1,1,2,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,1,0⟩ : Case3RowKey) = case3BEntry239.1 from rfl, case3PortBLookup239]
  decide +kernel
#print axioms case3PortValue95_2_1

theorem case3PortKey95_2_1 : decide (((95,⟨3,1,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem239)
#print axioms case3PortKey95_2_1

theorem case3PortValues95Part2 : case3R95Part2.all case3RowOk = true := by
  simp only [case3R95Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue95_2_0, case3PortValue95_2_1]
#print axioms case3PortValues95Part2

theorem case3PortKeys95Part2 : case3R95Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R95Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey95_2_0, case3PortKey95_2_1, True.intro⟩
#print axioms case3PortKeys95Part2

theorem case3PortValues95 : case3R95.all case3RowOk = true := by
  simp only [case3R95, List.all_append, Bool.true_and, case3PortValues95Part0, case3PortValues95Part1, case3PortValues95Part2]
#print axioms case3PortValues95

theorem case3PortKeys95 : case3R95.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R95, List.all_append, Bool.true_and, case3PortKeys95Part0, case3PortKeys95Part1, case3PortKeys95Part2]
#print axioms case3PortKeys95

end Conjectures.Erdos.P931.FourThree
