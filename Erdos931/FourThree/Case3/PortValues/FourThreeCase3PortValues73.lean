module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue73_0_0 : case3RowOk ((73,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,0⟩ : Case3RowKey) = case3BEntry138.1 from rfl, case3PortBLookup138]
  decide +kernel
#print axioms case3PortValue73_0_0

theorem case3PortKey73_0_0 : decide (((73,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey73_0_0

theorem case3PortValue73_0_1 : case3RowOk ((73,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,0⟩ : Case3RowKey) = case3BEntry139.1 from rfl, case3PortBLookup139]
  decide +kernel
#print axioms case3PortValue73_0_1

theorem case3PortKey73_0_1 : decide (((73,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey73_0_1

theorem case3PortValue73_0_2 : case3RowOk ((73,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,0⟩ : Case3RowKey) = case3BEntry140.1 from rfl, case3PortBLookup140]
  decide +kernel
#print axioms case3PortValue73_0_2

theorem case3PortKey73_0_2 : decide (((73,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey73_0_2

theorem case3PortValue73_0_3 : case3RowOk ((73,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,3,0⟩ : Case3RowKey) = case3BEntry141.1 from rfl, case3PortBLookup141]
  decide +kernel
#print axioms case3PortValue73_0_3

theorem case3PortKey73_0_3 : decide (((73,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem141)
#print axioms case3PortKey73_0_3

theorem case3PortValue73_0_4 : case3RowOk ((73,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,4,0⟩ : Case3RowKey) = case3BEntry142.1 from rfl, case3PortBLookup142]
  decide +kernel
#print axioms case3PortValue73_0_4

theorem case3PortKey73_0_4 : decide (((73,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem142)
#print axioms case3PortKey73_0_4

theorem case3PortValue73_0_5 : case3RowOk ((73,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,5,0⟩ : Case3RowKey) = case3BEntry143.1 from rfl, case3PortBLookup143]
  decide +kernel
#print axioms case3PortValue73_0_5

theorem case3PortKey73_0_5 : decide (((73,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem143)
#print axioms case3PortKey73_0_5

theorem case3PortValue73_0_6 : case3RowOk ((73,⟨3,0,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,6,0⟩ : Case3RowKey) = case3BEntry144.1 from rfl, case3PortBLookup144]
  decide +kernel
#print axioms case3PortValue73_0_6

theorem case3PortKey73_0_6 : decide (((73,⟨3,0,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem144)
#print axioms case3PortKey73_0_6

theorem case3PortValue73_0_7 : case3RowOk ((73,⟨3,0,1,1,7,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,7,0⟩ : Case3RowKey) = case3BEntry145.1 from rfl, case3PortBLookup145]
  decide +kernel
#print axioms case3PortValue73_0_7

theorem case3PortKey73_0_7 : decide (((73,⟨3,0,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem145)
#print axioms case3PortKey73_0_7

theorem case3PortValues73Part0 : case3R73Part0.all case3RowOk = true := by
  simp only [case3R73Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue73_0_0, case3PortValue73_0_1, case3PortValue73_0_2, case3PortValue73_0_3, case3PortValue73_0_4, case3PortValue73_0_5, case3PortValue73_0_6, case3PortValue73_0_7]
#print axioms case3PortValues73Part0

theorem case3PortKeys73Part0 : case3R73Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R73Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey73_0_0, case3PortKey73_0_1, case3PortKey73_0_2, case3PortKey73_0_3, case3PortKey73_0_4, case3PortKey73_0_5, case3PortKey73_0_6, case3PortKey73_0_7, True.intro⟩
#print axioms case3PortKeys73Part0

theorem case3PortValue73_1_0 : case3RowOk ((73,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,1⟩ : Case3RowKey) = case3BEntry149.1 from rfl, case3PortBLookup149]
  decide +kernel
#print axioms case3PortValue73_1_0

theorem case3PortKey73_1_0 : decide (((73,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey73_1_0

theorem case3PortValue73_1_1 : case3RowOk ((73,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,1⟩ : Case3RowKey) = case3BEntry150.1 from rfl, case3PortBLookup150]
  decide +kernel
#print axioms case3PortValue73_1_1

theorem case3PortKey73_1_1 : decide (((73,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem150)
#print axioms case3PortKey73_1_1

theorem case3PortValue73_1_2 : case3RowOk ((73,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,1⟩ : Case3RowKey) = case3BEntry151.1 from rfl, case3PortBLookup151]
  decide +kernel
#print axioms case3PortValue73_1_2

theorem case3PortKey73_1_2 : decide (((73,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem151)
#print axioms case3PortKey73_1_2

theorem case3PortValue73_1_3 : case3RowOk ((73,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,3,1⟩ : Case3RowKey) = case3BEntry152.1 from rfl, case3PortBLookup152]
  decide +kernel
#print axioms case3PortValue73_1_3

theorem case3PortKey73_1_3 : decide (((73,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem152)
#print axioms case3PortKey73_1_3

theorem case3PortValue73_1_4 : case3RowOk ((73,⟨3,0,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,4,1⟩ : Case3RowKey) = case3BEntry153.1 from rfl, case3PortBLookup153]
  decide +kernel
#print axioms case3PortValue73_1_4

theorem case3PortKey73_1_4 : decide (((73,⟨3,0,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem153)
#print axioms case3PortKey73_1_4

theorem case3PortValue73_1_5 : case3RowOk ((73,⟨3,0,1,1,5,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,5,1⟩ : Case3RowKey) = case3BEntry154.1 from rfl, case3PortBLookup154]
  decide +kernel
#print axioms case3PortValue73_1_5

theorem case3PortKey73_1_5 : decide (((73,⟨3,0,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem154)
#print axioms case3PortKey73_1_5

theorem case3PortValue73_1_6 : case3RowOk ((73,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,2⟩ : Case3RowKey) = case3BEntry158.1 from rfl, case3PortBLookup158]
  decide +kernel
#print axioms case3PortValue73_1_6

theorem case3PortKey73_1_6 : decide (((73,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem158)
#print axioms case3PortKey73_1_6

theorem case3PortValue73_1_7 : case3RowOk ((73,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,2⟩ : Case3RowKey) = case3BEntry159.1 from rfl, case3PortBLookup159]
  decide +kernel
#print axioms case3PortValue73_1_7

theorem case3PortKey73_1_7 : decide (((73,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem159)
#print axioms case3PortKey73_1_7

theorem case3PortValues73Part1 : case3R73Part1.all case3RowOk = true := by
  simp only [case3R73Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue73_1_0, case3PortValue73_1_1, case3PortValue73_1_2, case3PortValue73_1_3, case3PortValue73_1_4, case3PortValue73_1_5, case3PortValue73_1_6, case3PortValue73_1_7]
#print axioms case3PortValues73Part1

theorem case3PortKeys73Part1 : case3R73Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R73Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey73_1_0, case3PortKey73_1_1, case3PortKey73_1_2, case3PortKey73_1_3, case3PortKey73_1_4, case3PortKey73_1_5, case3PortKey73_1_6, case3PortKey73_1_7, True.intro⟩
#print axioms case3PortKeys73Part1

theorem case3PortValue73_2_0 : case3RowOk ((73,⟨3,0,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,2⟩ : Case3RowKey) = case3BEntry160.1 from rfl, case3PortBLookup160]
  decide +kernel
#print axioms case3PortValue73_2_0

theorem case3PortKey73_2_0 : decide (((73,⟨3,0,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem160)
#print axioms case3PortKey73_2_0

theorem case3PortValue73_2_1 : case3RowOk ((73,⟨3,0,1,1,3,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,3,2⟩ : Case3RowKey) = case3BEntry161.1 from rfl, case3PortBLookup161]
  decide +kernel
#print axioms case3PortValue73_2_1

theorem case3PortKey73_2_1 : decide (((73,⟨3,0,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem161)
#print axioms case3PortKey73_2_1

theorem case3PortValue73_2_2 : case3RowOk ((73,⟨3,0,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,3⟩ : Case3RowKey) = case3BEntry165.1 from rfl, case3PortBLookup165]
  decide +kernel
#print axioms case3PortValue73_2_2

theorem case3PortKey73_2_2 : decide (((73,⟨3,0,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem165)
#print axioms case3PortKey73_2_2

theorem case3PortValue73_2_3 : case3RowOk ((73,⟨3,0,1,1,1,3⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,3⟩ : Case3RowKey) = case3BEntry166.1 from rfl, case3PortBLookup166]
  decide +kernel
#print axioms case3PortValue73_2_3

theorem case3PortKey73_2_3 : decide (((73,⟨3,0,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem166)
#print axioms case3PortKey73_2_3

theorem case3PortValue73_2_4 : case3RowOk ((73,⟨3,0,1,2,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,2,0,0⟩ : Case3RowKey) = case3BEntry174.1 from rfl, case3PortBLookup174]
  decide +kernel
#print axioms case3PortValue73_2_4

theorem case3PortKey73_2_4 : decide (((73,⟨3,0,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem174)
#print axioms case3PortKey73_2_4

theorem case3PortValue73_2_5 : case3RowOk ((73,⟨3,0,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,0,0⟩ : Case3RowKey) = case3BEntry187.1 from rfl, case3PortBLookup187]
  decide +kernel
#print axioms case3PortValue73_2_5

theorem case3PortKey73_2_5 : decide (((73,⟨3,0,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem187)
#print axioms case3PortKey73_2_5

theorem case3PortValue73_2_6 : case3RowOk ((73,⟨3,0,2,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,1,0⟩ : Case3RowKey) = case3BEntry188.1 from rfl, case3PortBLookup188]
  decide +kernel
#print axioms case3PortValue73_2_6

theorem case3PortKey73_2_6 : decide (((73,⟨3,0,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem188)
#print axioms case3PortKey73_2_6

theorem case3PortValue73_2_7 : case3RowOk ((73,⟨3,0,2,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,2,0⟩ : Case3RowKey) = case3BEntry189.1 from rfl, case3PortBLookup189]
  decide +kernel
#print axioms case3PortValue73_2_7

theorem case3PortKey73_2_7 : decide (((73,⟨3,0,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem189)
#print axioms case3PortKey73_2_7

theorem case3PortValues73Part2 : case3R73Part2.all case3RowOk = true := by
  simp only [case3R73Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue73_2_0, case3PortValue73_2_1, case3PortValue73_2_2, case3PortValue73_2_3, case3PortValue73_2_4, case3PortValue73_2_5, case3PortValue73_2_6, case3PortValue73_2_7]
#print axioms case3PortValues73Part2

theorem case3PortKeys73Part2 : case3R73Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R73Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey73_2_0, case3PortKey73_2_1, case3PortKey73_2_2, case3PortKey73_2_3, case3PortKey73_2_4, case3PortKey73_2_5, case3PortKey73_2_6, case3PortKey73_2_7, True.intro⟩
#print axioms case3PortKeys73Part2

theorem case3PortValue73_3_0 : case3RowOk ((73,⟨3,0,2,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,0,1⟩ : Case3RowKey) = case3BEntry194.1 from rfl, case3PortBLookup194]
  decide +kernel
#print axioms case3PortValue73_3_0

theorem case3PortKey73_3_0 : decide (((73,⟨3,0,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem194)
#print axioms case3PortKey73_3_0

theorem case3PortValue73_3_1 : case3RowOk ((73,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case3RowKey) = case3BEntry207.1 from rfl, case3PortBLookup207]
  decide +kernel
#print axioms case3PortValue73_3_1

theorem case3PortKey73_3_1 : decide (((73,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey73_3_1

theorem case3PortValue73_3_2 : case3RowOk ((73,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : Case3RowKey) = case3BEntry208.1 from rfl, case3PortBLookup208]
  decide +kernel
#print axioms case3PortValue73_3_2

theorem case3PortKey73_3_2 : decide (((73,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey73_3_2

theorem case3PortValue73_3_3 : case3RowOk ((73,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : Case3RowKey) = case3BEntry209.1 from rfl, case3PortBLookup209]
  decide +kernel
#print axioms case3PortValue73_3_3

theorem case3PortKey73_3_3 : decide (((73,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey73_3_3

theorem case3PortValue73_3_4 : case3RowOk ((73,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : Case3RowKey) = case3BEntry210.1 from rfl, case3PortBLookup210]
  decide +kernel
#print axioms case3PortValue73_3_4

theorem case3PortKey73_3_4 : decide (((73,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey73_3_4

theorem case3PortValue73_3_5 : case3RowOk ((73,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : Case3RowKey) = case3BEntry211.1 from rfl, case3PortBLookup211]
  decide +kernel
#print axioms case3PortValue73_3_5

theorem case3PortKey73_3_5 : decide (((73,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey73_3_5

theorem case3PortValue73_3_6 : case3RowOk ((73,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,0⟩ : Case3RowKey) = case3BEntry212.1 from rfl, case3PortBLookup212]
  decide +kernel
#print axioms case3PortValue73_3_6

theorem case3PortKey73_3_6 : decide (((73,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem212)
#print axioms case3PortKey73_3_6

theorem case3PortValue73_3_7 : case3RowOk ((73,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : Case3RowKey) = case3BEntry213.1 from rfl, case3PortBLookup213]
  decide +kernel
#print axioms case3PortValue73_3_7

theorem case3PortKey73_3_7 : decide (((73,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey73_3_7

theorem case3PortValues73Part3 : case3R73Part3.all case3RowOk = true := by
  simp only [case3R73Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue73_3_0, case3PortValue73_3_1, case3PortValue73_3_2, case3PortValue73_3_3, case3PortValue73_3_4, case3PortValue73_3_5, case3PortValue73_3_6, case3PortValue73_3_7]
#print axioms case3PortValues73Part3

theorem case3PortKeys73Part3 : case3R73Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R73Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey73_3_0, case3PortKey73_3_1, case3PortKey73_3_2, case3PortKey73_3_3, case3PortKey73_3_4, case3PortKey73_3_5, case3PortKey73_3_6, case3PortKey73_3_7, True.intro⟩
#print axioms case3PortKeys73Part3

theorem case3PortValue73_4_0 : case3RowOk ((73,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : Case3RowKey) = case3BEntry214.1 from rfl, case3PortBLookup214]
  decide +kernel
#print axioms case3PortValue73_4_0

theorem case3PortKey73_4_0 : decide (((73,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey73_4_0

theorem case3PortValue73_4_1 : case3RowOk ((73,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : Case3RowKey) = case3BEntry215.1 from rfl, case3PortBLookup215]
  decide +kernel
#print axioms case3PortValue73_4_1

theorem case3PortKey73_4_1 : decide (((73,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey73_4_1

theorem case3PortValue73_4_2 : case3RowOk ((73,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,1⟩ : Case3RowKey) = case3BEntry216.1 from rfl, case3PortBLookup216]
  decide +kernel
#print axioms case3PortValue73_4_2

theorem case3PortKey73_4_2 : decide (((73,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem216)
#print axioms case3PortKey73_4_2

theorem case3PortValue73_4_3 : case3RowOk ((73,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : Case3RowKey) = case3BEntry217.1 from rfl, case3PortBLookup217]
  decide +kernel
#print axioms case3PortValue73_4_3

theorem case3PortKey73_4_3 : decide (((73,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey73_4_3

theorem case3PortValue73_4_4 : case3RowOk ((73,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,2⟩ : Case3RowKey) = case3BEntry218.1 from rfl, case3PortBLookup218]
  decide +kernel
#print axioms case3PortValue73_4_4

theorem case3PortKey73_4_4 : decide (((73,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem218)
#print axioms case3PortKey73_4_4

theorem case3PortValue73_4_5 : case3RowOk ((73,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : Case3RowKey) = case3BEntry219.1 from rfl, case3PortBLookup219]
  decide +kernel
#print axioms case3PortValue73_4_5

theorem case3PortKey73_4_5 : decide (((73,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem219)
#print axioms case3PortKey73_4_5

theorem case3PortValues73Part4 : case3R73Part4.all case3RowOk = true := by
  simp only [case3R73Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue73_4_0, case3PortValue73_4_1, case3PortValue73_4_2, case3PortValue73_4_3, case3PortValue73_4_4, case3PortValue73_4_5]
#print axioms case3PortValues73Part4

theorem case3PortKeys73Part4 : case3R73Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R73Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey73_4_0, case3PortKey73_4_1, case3PortKey73_4_2, case3PortKey73_4_3, case3PortKey73_4_4, case3PortKey73_4_5, True.intro⟩
#print axioms case3PortKeys73Part4

theorem case3PortValues73 : case3R73.all case3RowOk = true := by
  simp only [case3R73, List.all_append, Bool.true_and, case3PortValues73Part0, case3PortValues73Part1, case3PortValues73Part2, case3PortValues73Part3, case3PortValues73Part4]
#print axioms case3PortValues73

theorem case3PortKeys73 : case3R73.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R73, List.all_append, Bool.true_and, case3PortKeys73Part0, case3PortKeys73Part1, case3PortKeys73Part2, case3PortKeys73Part3, case3PortKeys73Part4]
#print axioms case3PortKeys73

end Conjectures.Erdos.P931.FourThree
