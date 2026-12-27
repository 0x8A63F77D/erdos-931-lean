module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue78_0_0 : case3RowOk ((78,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,0⟩ : Case3RowKey) = case3BEntry138.1 from rfl, case3PortBLookup138]
  decide +kernel
#print axioms case3PortValue78_0_0

theorem case3PortKey78_0_0 : decide (((78,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey78_0_0

theorem case3PortValue78_0_1 : case3RowOk ((78,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,0⟩ : Case3RowKey) = case3BEntry139.1 from rfl, case3PortBLookup139]
  decide +kernel
#print axioms case3PortValue78_0_1

theorem case3PortKey78_0_1 : decide (((78,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey78_0_1

theorem case3PortValue78_0_2 : case3RowOk ((78,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,0⟩ : Case3RowKey) = case3BEntry140.1 from rfl, case3PortBLookup140]
  decide +kernel
#print axioms case3PortValue78_0_2

theorem case3PortKey78_0_2 : decide (((78,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey78_0_2

theorem case3PortValue78_0_3 : case3RowOk ((78,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,3,0⟩ : Case3RowKey) = case3BEntry141.1 from rfl, case3PortBLookup141]
  decide +kernel
#print axioms case3PortValue78_0_3

theorem case3PortKey78_0_3 : decide (((78,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem141)
#print axioms case3PortKey78_0_3

theorem case3PortValue78_0_4 : case3RowOk ((78,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,4,0⟩ : Case3RowKey) = case3BEntry142.1 from rfl, case3PortBLookup142]
  decide +kernel
#print axioms case3PortValue78_0_4

theorem case3PortKey78_0_4 : decide (((78,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem142)
#print axioms case3PortKey78_0_4

theorem case3PortValue78_0_5 : case3RowOk ((78,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,5,0⟩ : Case3RowKey) = case3BEntry143.1 from rfl, case3PortBLookup143]
  decide +kernel
#print axioms case3PortValue78_0_5

theorem case3PortKey78_0_5 : decide (((78,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem143)
#print axioms case3PortKey78_0_5

theorem case3PortValue78_0_6 : case3RowOk ((78,⟨3,0,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,6,0⟩ : Case3RowKey) = case3BEntry144.1 from rfl, case3PortBLookup144]
  decide +kernel
#print axioms case3PortValue78_0_6

theorem case3PortKey78_0_6 : decide (((78,⟨3,0,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem144)
#print axioms case3PortKey78_0_6

theorem case3PortValue78_0_7 : case3RowOk ((78,⟨3,0,1,1,7,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,7,0⟩ : Case3RowKey) = case3BEntry145.1 from rfl, case3PortBLookup145]
  decide +kernel
#print axioms case3PortValue78_0_7

theorem case3PortKey78_0_7 : decide (((78,⟨3,0,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem145)
#print axioms case3PortKey78_0_7

theorem case3PortValues78Part0 : case3R78Part0.all case3RowOk = true := by
  simp only [case3R78Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue78_0_0, case3PortValue78_0_1, case3PortValue78_0_2, case3PortValue78_0_3, case3PortValue78_0_4, case3PortValue78_0_5, case3PortValue78_0_6, case3PortValue78_0_7]
#print axioms case3PortValues78Part0

theorem case3PortKeys78Part0 : case3R78Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R78Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey78_0_0, case3PortKey78_0_1, case3PortKey78_0_2, case3PortKey78_0_3, case3PortKey78_0_4, case3PortKey78_0_5, case3PortKey78_0_6, case3PortKey78_0_7, True.intro⟩
#print axioms case3PortKeys78Part0

theorem case3PortValue78_1_0 : case3RowOk ((78,⟨3,0,1,1,8,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,8,0⟩ : Case3RowKey) = case3BEntry146.1 from rfl, case3PortBLookup146]
  decide +kernel
#print axioms case3PortValue78_1_0

theorem case3PortKey78_1_0 : decide (((78,⟨3,0,1,1,8,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem146)
#print axioms case3PortKey78_1_0

theorem case3PortValue78_1_1 : case3RowOk ((78,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,1⟩ : Case3RowKey) = case3BEntry149.1 from rfl, case3PortBLookup149]
  decide +kernel
#print axioms case3PortValue78_1_1

theorem case3PortKey78_1_1 : decide (((78,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey78_1_1

theorem case3PortValue78_1_2 : case3RowOk ((78,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,1⟩ : Case3RowKey) = case3BEntry150.1 from rfl, case3PortBLookup150]
  decide +kernel
#print axioms case3PortValue78_1_2

theorem case3PortKey78_1_2 : decide (((78,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem150)
#print axioms case3PortKey78_1_2

theorem case3PortValue78_1_3 : case3RowOk ((78,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,1⟩ : Case3RowKey) = case3BEntry151.1 from rfl, case3PortBLookup151]
  decide +kernel
#print axioms case3PortValue78_1_3

theorem case3PortKey78_1_3 : decide (((78,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem151)
#print axioms case3PortKey78_1_3

theorem case3PortValue78_1_4 : case3RowOk ((78,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,3,1⟩ : Case3RowKey) = case3BEntry152.1 from rfl, case3PortBLookup152]
  decide +kernel
#print axioms case3PortValue78_1_4

theorem case3PortKey78_1_4 : decide (((78,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem152)
#print axioms case3PortKey78_1_4

theorem case3PortValue78_1_5 : case3RowOk ((78,⟨3,0,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,4,1⟩ : Case3RowKey) = case3BEntry153.1 from rfl, case3PortBLookup153]
  decide +kernel
#print axioms case3PortValue78_1_5

theorem case3PortKey78_1_5 : decide (((78,⟨3,0,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem153)
#print axioms case3PortKey78_1_5

theorem case3PortValue78_1_6 : case3RowOk ((78,⟨3,0,1,1,5,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,5,1⟩ : Case3RowKey) = case3BEntry154.1 from rfl, case3PortBLookup154]
  decide +kernel
#print axioms case3PortValue78_1_6

theorem case3PortKey78_1_6 : decide (((78,⟨3,0,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem154)
#print axioms case3PortKey78_1_6

theorem case3PortValue78_1_7 : case3RowOk ((78,⟨3,0,1,1,6,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,6,1⟩ : Case3RowKey) = case3BEntry155.1 from rfl, case3PortBLookup155]
  decide +kernel
#print axioms case3PortValue78_1_7

theorem case3PortKey78_1_7 : decide (((78,⟨3,0,1,1,6,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem155)
#print axioms case3PortKey78_1_7

theorem case3PortValues78Part1 : case3R78Part1.all case3RowOk = true := by
  simp only [case3R78Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue78_1_0, case3PortValue78_1_1, case3PortValue78_1_2, case3PortValue78_1_3, case3PortValue78_1_4, case3PortValue78_1_5, case3PortValue78_1_6, case3PortValue78_1_7]
#print axioms case3PortValues78Part1

theorem case3PortKeys78Part1 : case3R78Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R78Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey78_1_0, case3PortKey78_1_1, case3PortKey78_1_2, case3PortKey78_1_3, case3PortKey78_1_4, case3PortKey78_1_5, case3PortKey78_1_6, case3PortKey78_1_7, True.intro⟩
#print axioms case3PortKeys78Part1

theorem case3PortValue78_2_0 : case3RowOk ((78,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,2⟩ : Case3RowKey) = case3BEntry158.1 from rfl, case3PortBLookup158]
  decide +kernel
#print axioms case3PortValue78_2_0

theorem case3PortKey78_2_0 : decide (((78,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem158)
#print axioms case3PortKey78_2_0

theorem case3PortValue78_2_1 : case3RowOk ((78,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,2⟩ : Case3RowKey) = case3BEntry159.1 from rfl, case3PortBLookup159]
  decide +kernel
#print axioms case3PortValue78_2_1

theorem case3PortKey78_2_1 : decide (((78,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem159)
#print axioms case3PortKey78_2_1

theorem case3PortValue78_2_2 : case3RowOk ((78,⟨3,0,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,2⟩ : Case3RowKey) = case3BEntry160.1 from rfl, case3PortBLookup160]
  decide +kernel
#print axioms case3PortValue78_2_2

theorem case3PortKey78_2_2 : decide (((78,⟨3,0,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem160)
#print axioms case3PortKey78_2_2

theorem case3PortValue78_2_3 : case3RowOk ((78,⟨3,0,1,1,3,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,3,2⟩ : Case3RowKey) = case3BEntry161.1 from rfl, case3PortBLookup161]
  decide +kernel
#print axioms case3PortValue78_2_3

theorem case3PortKey78_2_3 : decide (((78,⟨3,0,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem161)
#print axioms case3PortKey78_2_3

theorem case3PortValue78_2_4 : case3RowOk ((78,⟨3,0,1,1,4,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,4,2⟩ : Case3RowKey) = case3BEntry162.1 from rfl, case3PortBLookup162]
  decide +kernel
#print axioms case3PortValue78_2_4

theorem case3PortKey78_2_4 : decide (((78,⟨3,0,1,1,4,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem162)
#print axioms case3PortKey78_2_4

theorem case3PortValue78_2_5 : case3RowOk ((78,⟨3,0,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,3⟩ : Case3RowKey) = case3BEntry165.1 from rfl, case3PortBLookup165]
  decide +kernel
#print axioms case3PortValue78_2_5

theorem case3PortKey78_2_5 : decide (((78,⟨3,0,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem165)
#print axioms case3PortKey78_2_5

theorem case3PortValue78_2_6 : case3RowOk ((78,⟨3,0,1,1,1,3⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,3⟩ : Case3RowKey) = case3BEntry166.1 from rfl, case3PortBLookup166]
  decide +kernel
#print axioms case3PortValue78_2_6

theorem case3PortKey78_2_6 : decide (((78,⟨3,0,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem166)
#print axioms case3PortKey78_2_6

theorem case3PortValue78_2_7 : case3RowOk ((78,⟨3,0,1,1,2,3⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,3⟩ : Case3RowKey) = case3BEntry167.1 from rfl, case3PortBLookup167]
  decide +kernel
#print axioms case3PortValue78_2_7

theorem case3PortKey78_2_7 : decide (((78,⟨3,0,1,1,2,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem167)
#print axioms case3PortKey78_2_7

theorem case3PortValues78Part2 : case3R78Part2.all case3RowOk = true := by
  simp only [case3R78Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue78_2_0, case3PortValue78_2_1, case3PortValue78_2_2, case3PortValue78_2_3, case3PortValue78_2_4, case3PortValue78_2_5, case3PortValue78_2_6, case3PortValue78_2_7]
#print axioms case3PortValues78Part2

theorem case3PortKeys78Part2 : case3R78Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R78Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey78_2_0, case3PortKey78_2_1, case3PortKey78_2_2, case3PortKey78_2_3, case3PortKey78_2_4, case3PortKey78_2_5, case3PortKey78_2_6, case3PortKey78_2_7, True.intro⟩
#print axioms case3PortKeys78Part2

theorem case3PortValue78_3_0 : case3RowOk ((78,⟨3,0,1,1,0,4⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,4⟩ : Case3RowKey) = case3BEntry170.1 from rfl, case3PortBLookup170]
  decide +kernel
#print axioms case3PortValue78_3_0

theorem case3PortKey78_3_0 : decide (((78,⟨3,0,1,1,0,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem170)
#print axioms case3PortKey78_3_0

theorem case3PortValue78_3_1 : case3RowOk ((78,⟨3,0,1,2,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,2,0,0⟩ : Case3RowKey) = case3BEntry174.1 from rfl, case3PortBLookup174]
  decide +kernel
#print axioms case3PortValue78_3_1

theorem case3PortKey78_3_1 : decide (((78,⟨3,0,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem174)
#print axioms case3PortKey78_3_1

theorem case3PortValue78_3_2 : case3RowOk ((78,⟨3,0,1,2,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,2,1,0⟩ : Case3RowKey) = case3BEntry175.1 from rfl, case3PortBLookup175]
  decide +kernel
#print axioms case3PortValue78_3_2

theorem case3PortKey78_3_2 : decide (((78,⟨3,0,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem175)
#print axioms case3PortKey78_3_2

theorem case3PortValue78_3_3 : case3RowOk ((78,⟨3,0,1,2,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,2,2,0⟩ : Case3RowKey) = case3BEntry176.1 from rfl, case3PortBLookup176]
  decide +kernel
#print axioms case3PortValue78_3_3

theorem case3PortKey78_3_3 : decide (((78,⟨3,0,1,2,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem176)
#print axioms case3PortKey78_3_3

theorem case3PortValue78_3_4 : case3RowOk ((78,⟨3,0,1,2,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,2,3,0⟩ : Case3RowKey) = case3BEntry177.1 from rfl, case3PortBLookup177]
  decide +kernel
#print axioms case3PortValue78_3_4

theorem case3PortKey78_3_4 : decide (((78,⟨3,0,1,2,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem177)
#print axioms case3PortKey78_3_4

theorem case3PortValue78_3_5 : case3RowOk ((78,⟨3,0,1,2,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,2,0,1⟩ : Case3RowKey) = case3BEntry180.1 from rfl, case3PortBLookup180]
  decide +kernel
#print axioms case3PortValue78_3_5

theorem case3PortKey78_3_5 : decide (((78,⟨3,0,1,2,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem180)
#print axioms case3PortKey78_3_5

theorem case3PortValue78_3_6 : case3RowOk ((78,⟨3,0,1,2,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,2,1,1⟩ : Case3RowKey) = case3BEntry181.1 from rfl, case3PortBLookup181]
  decide +kernel
#print axioms case3PortValue78_3_6

theorem case3PortKey78_3_6 : decide (((78,⟨3,0,1,2,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem181)
#print axioms case3PortKey78_3_6

theorem case3PortValue78_3_7 : case3RowOk ((78,⟨3,0,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,0,0⟩ : Case3RowKey) = case3BEntry187.1 from rfl, case3PortBLookup187]
  decide +kernel
#print axioms case3PortValue78_3_7

theorem case3PortKey78_3_7 : decide (((78,⟨3,0,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem187)
#print axioms case3PortKey78_3_7

theorem case3PortValues78Part3 : case3R78Part3.all case3RowOk = true := by
  simp only [case3R78Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue78_3_0, case3PortValue78_3_1, case3PortValue78_3_2, case3PortValue78_3_3, case3PortValue78_3_4, case3PortValue78_3_5, case3PortValue78_3_6, case3PortValue78_3_7]
#print axioms case3PortValues78Part3

theorem case3PortKeys78Part3 : case3R78Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R78Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey78_3_0, case3PortKey78_3_1, case3PortKey78_3_2, case3PortKey78_3_3, case3PortKey78_3_4, case3PortKey78_3_5, case3PortKey78_3_6, case3PortKey78_3_7, True.intro⟩
#print axioms case3PortKeys78Part3

theorem case3PortValue78_4_0 : case3RowOk ((78,⟨3,0,2,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,1,0⟩ : Case3RowKey) = case3BEntry188.1 from rfl, case3PortBLookup188]
  decide +kernel
#print axioms case3PortValue78_4_0

theorem case3PortKey78_4_0 : decide (((78,⟨3,0,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem188)
#print axioms case3PortKey78_4_0

theorem case3PortValue78_4_1 : case3RowOk ((78,⟨3,0,2,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,2,0⟩ : Case3RowKey) = case3BEntry189.1 from rfl, case3PortBLookup189]
  decide +kernel
#print axioms case3PortValue78_4_1

theorem case3PortKey78_4_1 : decide (((78,⟨3,0,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem189)
#print axioms case3PortKey78_4_1

theorem case3PortValue78_4_2 : case3RowOk ((78,⟨3,0,2,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,0,1⟩ : Case3RowKey) = case3BEntry194.1 from rfl, case3PortBLookup194]
  decide +kernel
#print axioms case3PortValue78_4_2

theorem case3PortKey78_4_2 : decide (((78,⟨3,0,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem194)
#print axioms case3PortKey78_4_2

theorem case3PortValue78_4_3 : case3RowOk ((78,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case3RowKey) = case3BEntry207.1 from rfl, case3PortBLookup207]
  decide +kernel
#print axioms case3PortValue78_4_3

theorem case3PortKey78_4_3 : decide (((78,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey78_4_3

theorem case3PortValue78_4_4 : case3RowOk ((78,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : Case3RowKey) = case3BEntry208.1 from rfl, case3PortBLookup208]
  decide +kernel
#print axioms case3PortValue78_4_4

theorem case3PortKey78_4_4 : decide (((78,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey78_4_4

theorem case3PortValue78_4_5 : case3RowOk ((78,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : Case3RowKey) = case3BEntry209.1 from rfl, case3PortBLookup209]
  decide +kernel
#print axioms case3PortValue78_4_5

theorem case3PortKey78_4_5 : decide (((78,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey78_4_5

theorem case3PortValue78_4_6 : case3RowOk ((78,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : Case3RowKey) = case3BEntry210.1 from rfl, case3PortBLookup210]
  decide +kernel
#print axioms case3PortValue78_4_6

theorem case3PortKey78_4_6 : decide (((78,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey78_4_6

theorem case3PortValue78_4_7 : case3RowOk ((78,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : Case3RowKey) = case3BEntry213.1 from rfl, case3PortBLookup213]
  decide +kernel
#print axioms case3PortValue78_4_7

theorem case3PortKey78_4_7 : decide (((78,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey78_4_7

theorem case3PortValues78Part4 : case3R78Part4.all case3RowOk = true := by
  simp only [case3R78Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue78_4_0, case3PortValue78_4_1, case3PortValue78_4_2, case3PortValue78_4_3, case3PortValue78_4_4, case3PortValue78_4_5, case3PortValue78_4_6, case3PortValue78_4_7]
#print axioms case3PortValues78Part4

theorem case3PortKeys78Part4 : case3R78Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R78Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey78_4_0, case3PortKey78_4_1, case3PortKey78_4_2, case3PortKey78_4_3, case3PortKey78_4_4, case3PortKey78_4_5, case3PortKey78_4_6, case3PortKey78_4_7, True.intro⟩
#print axioms case3PortKeys78Part4

theorem case3PortValue78_5_0 : case3RowOk ((78,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : Case3RowKey) = case3BEntry214.1 from rfl, case3PortBLookup214]
  decide +kernel
#print axioms case3PortValue78_5_0

theorem case3PortKey78_5_0 : decide (((78,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey78_5_0

theorem case3PortValues78Part5 : case3R78Part5.all case3RowOk = true := by
  simp only [case3R78Part5, List.all_cons, List.all_nil, Bool.true_and, case3PortValue78_5_0]
#print axioms case3PortValues78Part5

theorem case3PortKeys78Part5 : case3R78Part5.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R78Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey78_5_0, True.intro⟩
#print axioms case3PortKeys78Part5

theorem case3PortValues78 : case3R78.all case3RowOk = true := by
  simp only [case3R78, List.all_append, Bool.true_and, case3PortValues78Part0, case3PortValues78Part1, case3PortValues78Part2, case3PortValues78Part3, case3PortValues78Part4, case3PortValues78Part5]
#print axioms case3PortValues78

theorem case3PortKeys78 : case3R78.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R78, List.all_append, Bool.true_and, case3PortKeys78Part0, case3PortKeys78Part1, case3PortKeys78Part2, case3PortKeys78Part3, case3PortKeys78Part4, case3PortKeys78Part5]
#print axioms case3PortKeys78

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue79_0_0 : case3RowOk ((79,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,0⟩ : Case3RowKey) = case3BEntry138.1 from rfl, case3PortBLookup138]
  decide +kernel
#print axioms case3PortValue79_0_0

theorem case3PortKey79_0_0 : decide (((79,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey79_0_0

theorem case3PortValue79_0_1 : case3RowOk ((79,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,0⟩ : Case3RowKey) = case3BEntry139.1 from rfl, case3PortBLookup139]
  decide +kernel
#print axioms case3PortValue79_0_1

theorem case3PortKey79_0_1 : decide (((79,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey79_0_1

theorem case3PortValue79_0_2 : case3RowOk ((79,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,0⟩ : Case3RowKey) = case3BEntry140.1 from rfl, case3PortBLookup140]
  decide +kernel
#print axioms case3PortValue79_0_2

theorem case3PortKey79_0_2 : decide (((79,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey79_0_2

theorem case3PortValue79_0_3 : case3RowOk ((79,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,3,0⟩ : Case3RowKey) = case3BEntry141.1 from rfl, case3PortBLookup141]
  decide +kernel
#print axioms case3PortValue79_0_3

theorem case3PortKey79_0_3 : decide (((79,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem141)
#print axioms case3PortKey79_0_3

theorem case3PortValue79_0_4 : case3RowOk ((79,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,4,0⟩ : Case3RowKey) = case3BEntry142.1 from rfl, case3PortBLookup142]
  decide +kernel
#print axioms case3PortValue79_0_4

theorem case3PortKey79_0_4 : decide (((79,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem142)
#print axioms case3PortKey79_0_4

theorem case3PortValue79_0_5 : case3RowOk ((79,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,5,0⟩ : Case3RowKey) = case3BEntry143.1 from rfl, case3PortBLookup143]
  decide +kernel
#print axioms case3PortValue79_0_5

theorem case3PortKey79_0_5 : decide (((79,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem143)
#print axioms case3PortKey79_0_5

theorem case3PortValue79_0_6 : case3RowOk ((79,⟨3,0,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,6,0⟩ : Case3RowKey) = case3BEntry144.1 from rfl, case3PortBLookup144]
  decide +kernel
#print axioms case3PortValue79_0_6

theorem case3PortKey79_0_6 : decide (((79,⟨3,0,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem144)
#print axioms case3PortKey79_0_6

theorem case3PortValue79_0_7 : case3RowOk ((79,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,1⟩ : Case3RowKey) = case3BEntry149.1 from rfl, case3PortBLookup149]
  decide +kernel
#print axioms case3PortValue79_0_7

theorem case3PortKey79_0_7 : decide (((79,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey79_0_7

theorem case3PortValues79Part0 : case3R79Part0.all case3RowOk = true := by
  simp only [case3R79Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue79_0_0, case3PortValue79_0_1, case3PortValue79_0_2, case3PortValue79_0_3, case3PortValue79_0_4, case3PortValue79_0_5, case3PortValue79_0_6, case3PortValue79_0_7]
#print axioms case3PortValues79Part0

theorem case3PortKeys79Part0 : case3R79Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R79Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey79_0_0, case3PortKey79_0_1, case3PortKey79_0_2, case3PortKey79_0_3, case3PortKey79_0_4, case3PortKey79_0_5, case3PortKey79_0_6, case3PortKey79_0_7, True.intro⟩
#print axioms case3PortKeys79Part0

theorem case3PortValue79_1_0 : case3RowOk ((79,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,1⟩ : Case3RowKey) = case3BEntry150.1 from rfl, case3PortBLookup150]
  decide +kernel
#print axioms case3PortValue79_1_0

theorem case3PortKey79_1_0 : decide (((79,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem150)
#print axioms case3PortKey79_1_0

theorem case3PortValue79_1_1 : case3RowOk ((79,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,1⟩ : Case3RowKey) = case3BEntry151.1 from rfl, case3PortBLookup151]
  decide +kernel
#print axioms case3PortValue79_1_1

theorem case3PortKey79_1_1 : decide (((79,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem151)
#print axioms case3PortKey79_1_1

theorem case3PortValue79_1_2 : case3RowOk ((79,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,3,1⟩ : Case3RowKey) = case3BEntry152.1 from rfl, case3PortBLookup152]
  decide +kernel
#print axioms case3PortValue79_1_2

theorem case3PortKey79_1_2 : decide (((79,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem152)
#print axioms case3PortKey79_1_2

theorem case3PortValue79_1_3 : case3RowOk ((79,⟨3,0,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,4,1⟩ : Case3RowKey) = case3BEntry153.1 from rfl, case3PortBLookup153]
  decide +kernel
#print axioms case3PortValue79_1_3

theorem case3PortKey79_1_3 : decide (((79,⟨3,0,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem153)
#print axioms case3PortKey79_1_3

theorem case3PortValue79_1_4 : case3RowOk ((79,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,2⟩ : Case3RowKey) = case3BEntry158.1 from rfl, case3PortBLookup158]
  decide +kernel
#print axioms case3PortValue79_1_4

theorem case3PortKey79_1_4 : decide (((79,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem158)
#print axioms case3PortKey79_1_4

theorem case3PortValue79_1_5 : case3RowOk ((79,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,2⟩ : Case3RowKey) = case3BEntry159.1 from rfl, case3PortBLookup159]
  decide +kernel
#print axioms case3PortValue79_1_5

theorem case3PortKey79_1_5 : decide (((79,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem159)
#print axioms case3PortKey79_1_5

theorem case3PortValue79_1_6 : case3RowOk ((79,⟨3,0,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,2⟩ : Case3RowKey) = case3BEntry160.1 from rfl, case3PortBLookup160]
  decide +kernel
#print axioms case3PortValue79_1_6

theorem case3PortKey79_1_6 : decide (((79,⟨3,0,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem160)
#print axioms case3PortKey79_1_6

theorem case3PortValue79_1_7 : case3RowOk ((79,⟨3,0,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,3⟩ : Case3RowKey) = case3BEntry165.1 from rfl, case3PortBLookup165]
  decide +kernel
#print axioms case3PortValue79_1_7

theorem case3PortKey79_1_7 : decide (((79,⟨3,0,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem165)
#print axioms case3PortKey79_1_7

theorem case3PortValues79Part1 : case3R79Part1.all case3RowOk = true := by
  simp only [case3R79Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue79_1_0, case3PortValue79_1_1, case3PortValue79_1_2, case3PortValue79_1_3, case3PortValue79_1_4, case3PortValue79_1_5, case3PortValue79_1_6, case3PortValue79_1_7]
#print axioms case3PortValues79Part1

theorem case3PortKeys79Part1 : case3R79Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R79Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey79_1_0, case3PortKey79_1_1, case3PortKey79_1_2, case3PortKey79_1_3, case3PortKey79_1_4, case3PortKey79_1_5, case3PortKey79_1_6, case3PortKey79_1_7, True.intro⟩
#print axioms case3PortKeys79Part1

theorem case3PortValue79_2_0 : case3RowOk ((79,⟨3,0,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,0,0⟩ : Case3RowKey) = case3BEntry187.1 from rfl, case3PortBLookup187]
  decide +kernel
#print axioms case3PortValue79_2_0

theorem case3PortKey79_2_0 : decide (((79,⟨3,0,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem187)
#print axioms case3PortKey79_2_0

theorem case3PortValue79_2_1 : case3RowOk ((79,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case3RowKey) = case3BEntry207.1 from rfl, case3PortBLookup207]
  decide +kernel
#print axioms case3PortValue79_2_1

theorem case3PortKey79_2_1 : decide (((79,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey79_2_1

theorem case3PortValue79_2_2 : case3RowOk ((79,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : Case3RowKey) = case3BEntry208.1 from rfl, case3PortBLookup208]
  decide +kernel
#print axioms case3PortValue79_2_2

theorem case3PortKey79_2_2 : decide (((79,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey79_2_2

theorem case3PortValue79_2_3 : case3RowOk ((79,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : Case3RowKey) = case3BEntry209.1 from rfl, case3PortBLookup209]
  decide +kernel
#print axioms case3PortValue79_2_3

theorem case3PortKey79_2_3 : decide (((79,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey79_2_3

theorem case3PortValue79_2_4 : case3RowOk ((79,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : Case3RowKey) = case3BEntry210.1 from rfl, case3PortBLookup210]
  decide +kernel
#print axioms case3PortValue79_2_4

theorem case3PortKey79_2_4 : decide (((79,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey79_2_4

theorem case3PortValue79_2_5 : case3RowOk ((79,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : Case3RowKey) = case3BEntry211.1 from rfl, case3PortBLookup211]
  decide +kernel
#print axioms case3PortValue79_2_5

theorem case3PortKey79_2_5 : decide (((79,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey79_2_5

theorem case3PortValue79_2_6 : case3RowOk ((79,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : Case3RowKey) = case3BEntry213.1 from rfl, case3PortBLookup213]
  decide +kernel
#print axioms case3PortValue79_2_6

theorem case3PortKey79_2_6 : decide (((79,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey79_2_6

theorem case3PortValue79_2_7 : case3RowOk ((79,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : Case3RowKey) = case3BEntry214.1 from rfl, case3PortBLookup214]
  decide +kernel
#print axioms case3PortValue79_2_7

theorem case3PortKey79_2_7 : decide (((79,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey79_2_7

theorem case3PortValues79Part2 : case3R79Part2.all case3RowOk = true := by
  simp only [case3R79Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue79_2_0, case3PortValue79_2_1, case3PortValue79_2_2, case3PortValue79_2_3, case3PortValue79_2_4, case3PortValue79_2_5, case3PortValue79_2_6, case3PortValue79_2_7]
#print axioms case3PortValues79Part2

theorem case3PortKeys79Part2 : case3R79Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R79Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey79_2_0, case3PortKey79_2_1, case3PortKey79_2_2, case3PortKey79_2_3, case3PortKey79_2_4, case3PortKey79_2_5, case3PortKey79_2_6, case3PortKey79_2_7, True.intro⟩
#print axioms case3PortKeys79Part2

theorem case3PortValue79_3_0 : case3RowOk ((79,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : Case3RowKey) = case3BEntry215.1 from rfl, case3PortBLookup215]
  decide +kernel
#print axioms case3PortValue79_3_0

theorem case3PortKey79_3_0 : decide (((79,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey79_3_0

theorem case3PortValue79_3_1 : case3RowOk ((79,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : Case3RowKey) = case3BEntry217.1 from rfl, case3PortBLookup217]
  decide +kernel
#print axioms case3PortValue79_3_1

theorem case3PortKey79_3_1 : decide (((79,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey79_3_1

theorem case3PortValues79Part3 : case3R79Part3.all case3RowOk = true := by
  simp only [case3R79Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue79_3_0, case3PortValue79_3_1]
#print axioms case3PortValues79Part3

theorem case3PortKeys79Part3 : case3R79Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R79Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey79_3_0, case3PortKey79_3_1, True.intro⟩
#print axioms case3PortKeys79Part3

theorem case3PortValues79 : case3R79.all case3RowOk = true := by
  simp only [case3R79, List.all_append, Bool.true_and, case3PortValues79Part0, case3PortValues79Part1, case3PortValues79Part2, case3PortValues79Part3]
#print axioms case3PortValues79

theorem case3PortKeys79 : case3R79.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R79, List.all_append, Bool.true_and, case3PortKeys79Part0, case3PortKeys79Part1, case3PortKeys79Part2, case3PortKeys79Part3]
#print axioms case3PortKeys79

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue80_0_0 : case3RowOk ((80,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,0⟩ : Case3RowKey) = case3BEntry138.1 from rfl, case3PortBLookup138]
  decide +kernel
#print axioms case3PortValue80_0_0

theorem case3PortKey80_0_0 : decide (((80,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey80_0_0

theorem case3PortValue80_0_1 : case3RowOk ((80,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,0⟩ : Case3RowKey) = case3BEntry139.1 from rfl, case3PortBLookup139]
  decide +kernel
#print axioms case3PortValue80_0_1

theorem case3PortKey80_0_1 : decide (((80,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey80_0_1

theorem case3PortValue80_0_2 : case3RowOk ((80,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,0⟩ : Case3RowKey) = case3BEntry140.1 from rfl, case3PortBLookup140]
  decide +kernel
#print axioms case3PortValue80_0_2

theorem case3PortKey80_0_2 : decide (((80,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey80_0_2

theorem case3PortValue80_0_3 : case3RowOk ((80,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,3,0⟩ : Case3RowKey) = case3BEntry141.1 from rfl, case3PortBLookup141]
  decide +kernel
#print axioms case3PortValue80_0_3

theorem case3PortKey80_0_3 : decide (((80,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem141)
#print axioms case3PortKey80_0_3

theorem case3PortValue80_0_4 : case3RowOk ((80,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,4,0⟩ : Case3RowKey) = case3BEntry142.1 from rfl, case3PortBLookup142]
  decide +kernel
#print axioms case3PortValue80_0_4

theorem case3PortKey80_0_4 : decide (((80,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem142)
#print axioms case3PortKey80_0_4

theorem case3PortValue80_0_5 : case3RowOk ((80,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,1⟩ : Case3RowKey) = case3BEntry149.1 from rfl, case3PortBLookup149]
  decide +kernel
#print axioms case3PortValue80_0_5

theorem case3PortKey80_0_5 : decide (((80,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey80_0_5

theorem case3PortValue80_0_6 : case3RowOk ((80,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,1⟩ : Case3RowKey) = case3BEntry150.1 from rfl, case3PortBLookup150]
  decide +kernel
#print axioms case3PortValue80_0_6

theorem case3PortKey80_0_6 : decide (((80,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem150)
#print axioms case3PortKey80_0_6

theorem case3PortValue80_0_7 : case3RowOk ((80,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,1⟩ : Case3RowKey) = case3BEntry151.1 from rfl, case3PortBLookup151]
  decide +kernel
#print axioms case3PortValue80_0_7

theorem case3PortKey80_0_7 : decide (((80,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem151)
#print axioms case3PortKey80_0_7

theorem case3PortValues80Part0 : case3R80Part0.all case3RowOk = true := by
  simp only [case3R80Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue80_0_0, case3PortValue80_0_1, case3PortValue80_0_2, case3PortValue80_0_3, case3PortValue80_0_4, case3PortValue80_0_5, case3PortValue80_0_6, case3PortValue80_0_7]
#print axioms case3PortValues80Part0

theorem case3PortKeys80Part0 : case3R80Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R80Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey80_0_0, case3PortKey80_0_1, case3PortKey80_0_2, case3PortKey80_0_3, case3PortKey80_0_4, case3PortKey80_0_5, case3PortKey80_0_6, case3PortKey80_0_7, True.intro⟩
#print axioms case3PortKeys80Part0

theorem case3PortValue80_1_0 : case3RowOk ((80,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,2⟩ : Case3RowKey) = case3BEntry158.1 from rfl, case3PortBLookup158]
  decide +kernel
#print axioms case3PortValue80_1_0

theorem case3PortKey80_1_0 : decide (((80,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem158)
#print axioms case3PortKey80_1_0

theorem case3PortValue80_1_1 : case3RowOk ((80,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case3RowKey) = case3BEntry207.1 from rfl, case3PortBLookup207]
  decide +kernel
#print axioms case3PortValue80_1_1

theorem case3PortKey80_1_1 : decide (((80,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey80_1_1

theorem case3PortValue80_1_2 : case3RowOk ((80,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : Case3RowKey) = case3BEntry208.1 from rfl, case3PortBLookup208]
  decide +kernel
#print axioms case3PortValue80_1_2

theorem case3PortKey80_1_2 : decide (((80,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey80_1_2

theorem case3PortValue80_1_3 : case3RowOk ((80,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : Case3RowKey) = case3BEntry209.1 from rfl, case3PortBLookup209]
  decide +kernel
#print axioms case3PortValue80_1_3

theorem case3PortKey80_1_3 : decide (((80,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey80_1_3

theorem case3PortValue80_1_4 : case3RowOk ((80,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : Case3RowKey) = case3BEntry210.1 from rfl, case3PortBLookup210]
  decide +kernel
#print axioms case3PortValue80_1_4

theorem case3PortKey80_1_4 : decide (((80,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey80_1_4

theorem case3PortValue80_1_5 : case3RowOk ((80,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : Case3RowKey) = case3BEntry211.1 from rfl, case3PortBLookup211]
  decide +kernel
#print axioms case3PortValue80_1_5

theorem case3PortKey80_1_5 : decide (((80,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey80_1_5

theorem case3PortValue80_1_6 : case3RowOk ((80,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,0⟩ : Case3RowKey) = case3BEntry212.1 from rfl, case3PortBLookup212]
  decide +kernel
#print axioms case3PortValue80_1_6

theorem case3PortKey80_1_6 : decide (((80,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem212)
#print axioms case3PortKey80_1_6

theorem case3PortValue80_1_7 : case3RowOk ((80,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : Case3RowKey) = case3BEntry213.1 from rfl, case3PortBLookup213]
  decide +kernel
#print axioms case3PortValue80_1_7

theorem case3PortKey80_1_7 : decide (((80,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey80_1_7

theorem case3PortValues80Part1 : case3R80Part1.all case3RowOk = true := by
  simp only [case3R80Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue80_1_0, case3PortValue80_1_1, case3PortValue80_1_2, case3PortValue80_1_3, case3PortValue80_1_4, case3PortValue80_1_5, case3PortValue80_1_6, case3PortValue80_1_7]
#print axioms case3PortValues80Part1

theorem case3PortKeys80Part1 : case3R80Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R80Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey80_1_0, case3PortKey80_1_1, case3PortKey80_1_2, case3PortKey80_1_3, case3PortKey80_1_4, case3PortKey80_1_5, case3PortKey80_1_6, case3PortKey80_1_7, True.intro⟩
#print axioms case3PortKeys80Part1

theorem case3PortValue80_2_0 : case3RowOk ((80,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : Case3RowKey) = case3BEntry214.1 from rfl, case3PortBLookup214]
  decide +kernel
#print axioms case3PortValue80_2_0

theorem case3PortKey80_2_0 : decide (((80,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey80_2_0

theorem case3PortValue80_2_1 : case3RowOk ((80,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : Case3RowKey) = case3BEntry215.1 from rfl, case3PortBLookup215]
  decide +kernel
#print axioms case3PortValue80_2_1

theorem case3PortKey80_2_1 : decide (((80,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey80_2_1

theorem case3PortValue80_2_2 : case3RowOk ((80,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,1⟩ : Case3RowKey) = case3BEntry216.1 from rfl, case3PortBLookup216]
  decide +kernel
#print axioms case3PortValue80_2_2

theorem case3PortKey80_2_2 : decide (((80,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem216)
#print axioms case3PortKey80_2_2

theorem case3PortValue80_2_3 : case3RowOk ((80,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : Case3RowKey) = case3BEntry217.1 from rfl, case3PortBLookup217]
  decide +kernel
#print axioms case3PortValue80_2_3

theorem case3PortKey80_2_3 : decide (((80,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey80_2_3

theorem case3PortValue80_2_4 : case3RowOk ((80,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,2⟩ : Case3RowKey) = case3BEntry218.1 from rfl, case3PortBLookup218]
  decide +kernel
#print axioms case3PortValue80_2_4

theorem case3PortKey80_2_4 : decide (((80,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem218)
#print axioms case3PortKey80_2_4

theorem case3PortValues80Part2 : case3R80Part2.all case3RowOk = true := by
  simp only [case3R80Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue80_2_0, case3PortValue80_2_1, case3PortValue80_2_2, case3PortValue80_2_3, case3PortValue80_2_4]
#print axioms case3PortValues80Part2

theorem case3PortKeys80Part2 : case3R80Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R80Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey80_2_0, case3PortKey80_2_1, case3PortKey80_2_2, case3PortKey80_2_3, case3PortKey80_2_4, True.intro⟩
#print axioms case3PortKeys80Part2

theorem case3PortValues80 : case3R80.all case3RowOk = true := by
  simp only [case3R80, List.all_append, Bool.true_and, case3PortValues80Part0, case3PortValues80Part1, case3PortValues80Part2]
#print axioms case3PortValues80

theorem case3PortKeys80 : case3R80.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R80, List.all_append, Bool.true_and, case3PortKeys80Part0, case3PortKeys80Part1, case3PortKeys80Part2]
#print axioms case3PortKeys80

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue81_0_0 : case3RowOk ((81,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,0⟩ : Case3RowKey) = case3BEntry138.1 from rfl, case3PortBLookup138]
  decide +kernel
#print axioms case3PortValue81_0_0

theorem case3PortKey81_0_0 : decide (((81,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey81_0_0

theorem case3PortValue81_0_1 : case3RowOk ((81,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,0⟩ : Case3RowKey) = case3BEntry139.1 from rfl, case3PortBLookup139]
  decide +kernel
#print axioms case3PortValue81_0_1

theorem case3PortKey81_0_1 : decide (((81,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey81_0_1

theorem case3PortValue81_0_2 : case3RowOk ((81,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,0⟩ : Case3RowKey) = case3BEntry140.1 from rfl, case3PortBLookup140]
  decide +kernel
#print axioms case3PortValue81_0_2

theorem case3PortKey81_0_2 : decide (((81,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey81_0_2

theorem case3PortValue81_0_3 : case3RowOk ((81,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,1⟩ : Case3RowKey) = case3BEntry149.1 from rfl, case3PortBLookup149]
  decide +kernel
#print axioms case3PortValue81_0_3

theorem case3PortKey81_0_3 : decide (((81,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey81_0_3

theorem case3PortValue81_0_4 : case3RowOk ((81,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case3RowKey) = case3BEntry207.1 from rfl, case3PortBLookup207]
  decide +kernel
#print axioms case3PortValue81_0_4

theorem case3PortKey81_0_4 : decide (((81,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey81_0_4

theorem case3PortValue81_0_5 : case3RowOk ((81,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : Case3RowKey) = case3BEntry208.1 from rfl, case3PortBLookup208]
  decide +kernel
#print axioms case3PortValue81_0_5

theorem case3PortKey81_0_5 : decide (((81,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey81_0_5

theorem case3PortValue81_0_6 : case3RowOk ((81,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : Case3RowKey) = case3BEntry209.1 from rfl, case3PortBLookup209]
  decide +kernel
#print axioms case3PortValue81_0_6

theorem case3PortKey81_0_6 : decide (((81,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey81_0_6

theorem case3PortValue81_0_7 : case3RowOk ((81,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : Case3RowKey) = case3BEntry210.1 from rfl, case3PortBLookup210]
  decide +kernel
#print axioms case3PortValue81_0_7

theorem case3PortKey81_0_7 : decide (((81,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey81_0_7

theorem case3PortValues81Part0 : case3R81Part0.all case3RowOk = true := by
  simp only [case3R81Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue81_0_0, case3PortValue81_0_1, case3PortValue81_0_2, case3PortValue81_0_3, case3PortValue81_0_4, case3PortValue81_0_5, case3PortValue81_0_6, case3PortValue81_0_7]
#print axioms case3PortValues81Part0

theorem case3PortKeys81Part0 : case3R81Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R81Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey81_0_0, case3PortKey81_0_1, case3PortKey81_0_2, case3PortKey81_0_3, case3PortKey81_0_4, case3PortKey81_0_5, case3PortKey81_0_6, case3PortKey81_0_7, True.intro⟩
#print axioms case3PortKeys81Part0

theorem case3PortValue81_1_0 : case3RowOk ((81,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : Case3RowKey) = case3BEntry211.1 from rfl, case3PortBLookup211]
  decide +kernel
#print axioms case3PortValue81_1_0

theorem case3PortKey81_1_0 : decide (((81,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey81_1_0

theorem case3PortValue81_1_1 : case3RowOk ((81,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,0⟩ : Case3RowKey) = case3BEntry212.1 from rfl, case3PortBLookup212]
  decide +kernel
#print axioms case3PortValue81_1_1

theorem case3PortKey81_1_1 : decide (((81,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem212)
#print axioms case3PortKey81_1_1

theorem case3PortValue81_1_2 : case3RowOk ((81,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,6,0⟩ : Case3RowKey) = case3BEntry221.1 from rfl, case3PortBLookup221]
  decide +kernel
#print axioms case3PortValue81_1_2

theorem case3PortKey81_1_2 : decide (((81,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem221)
#print axioms case3PortKey81_1_2

theorem case3PortValue81_1_3 : case3RowOk ((81,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : Case3RowKey) = case3BEntry213.1 from rfl, case3PortBLookup213]
  decide +kernel
#print axioms case3PortValue81_1_3

theorem case3PortKey81_1_3 : decide (((81,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey81_1_3

theorem case3PortValue81_1_4 : case3RowOk ((81,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : Case3RowKey) = case3BEntry214.1 from rfl, case3PortBLookup214]
  decide +kernel
#print axioms case3PortValue81_1_4

theorem case3PortKey81_1_4 : decide (((81,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey81_1_4

theorem case3PortValue81_1_5 : case3RowOk ((81,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : Case3RowKey) = case3BEntry215.1 from rfl, case3PortBLookup215]
  decide +kernel
#print axioms case3PortValue81_1_5

theorem case3PortKey81_1_5 : decide (((81,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey81_1_5

theorem case3PortValue81_1_6 : case3RowOk ((81,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,1⟩ : Case3RowKey) = case3BEntry216.1 from rfl, case3PortBLookup216]
  decide +kernel
#print axioms case3PortValue81_1_6

theorem case3PortKey81_1_6 : decide (((81,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem216)
#print axioms case3PortKey81_1_6

theorem case3PortValue81_1_7 : case3RowOk ((81,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,1⟩ : Case3RowKey) = case3BEntry222.1 from rfl, case3PortBLookup222]
  decide +kernel
#print axioms case3PortValue81_1_7

theorem case3PortKey81_1_7 : decide (((81,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem222)
#print axioms case3PortKey81_1_7

theorem case3PortValues81Part1 : case3R81Part1.all case3RowOk = true := by
  simp only [case3R81Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue81_1_0, case3PortValue81_1_1, case3PortValue81_1_2, case3PortValue81_1_3, case3PortValue81_1_4, case3PortValue81_1_5, case3PortValue81_1_6, case3PortValue81_1_7]
#print axioms case3PortValues81Part1

theorem case3PortKeys81Part1 : case3R81Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R81Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey81_1_0, case3PortKey81_1_1, case3PortKey81_1_2, case3PortKey81_1_3, case3PortKey81_1_4, case3PortKey81_1_5, case3PortKey81_1_6, case3PortKey81_1_7, True.intro⟩
#print axioms case3PortKeys81Part1

theorem case3PortValue81_2_0 : case3RowOk ((81,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : Case3RowKey) = case3BEntry217.1 from rfl, case3PortBLookup217]
  decide +kernel
#print axioms case3PortValue81_2_0

theorem case3PortKey81_2_0 : decide (((81,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey81_2_0

theorem case3PortValue81_2_1 : case3RowOk ((81,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,2⟩ : Case3RowKey) = case3BEntry218.1 from rfl, case3PortBLookup218]
  decide +kernel
#print axioms case3PortValue81_2_1

theorem case3PortKey81_2_1 : decide (((81,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem218)
#print axioms case3PortKey81_2_1

theorem case3PortValue81_2_2 : case3RowOk ((81,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,2⟩ : Case3RowKey) = case3BEntry223.1 from rfl, case3PortBLookup223]
  decide +kernel
#print axioms case3PortValue81_2_2

theorem case3PortKey81_2_2 : decide (((81,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem223)
#print axioms case3PortKey81_2_2

theorem case3PortValue81_2_3 : case3RowOk ((81,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,3⟩ : Case3RowKey) = case3BEntry224.1 from rfl, case3PortBLookup224]
  decide +kernel
#print axioms case3PortValue81_2_3

theorem case3PortKey81_2_3 : decide (((81,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem224)
#print axioms case3PortKey81_2_3

theorem case3PortValue81_2_4 : case3RowOk ((81,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : Case3RowKey) = case3BEntry219.1 from rfl, case3PortBLookup219]
  decide +kernel
#print axioms case3PortValue81_2_4

theorem case3PortKey81_2_4 : decide (((81,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem219)
#print axioms case3PortKey81_2_4

theorem case3PortValues81Part2 : case3R81Part2.all case3RowOk = true := by
  simp only [case3R81Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue81_2_0, case3PortValue81_2_1, case3PortValue81_2_2, case3PortValue81_2_3, case3PortValue81_2_4]
#print axioms case3PortValues81Part2

theorem case3PortKeys81Part2 : case3R81Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R81Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey81_2_0, case3PortKey81_2_1, case3PortKey81_2_2, case3PortKey81_2_3, case3PortKey81_2_4, True.intro⟩
#print axioms case3PortKeys81Part2

theorem case3PortValues81 : case3R81.all case3RowOk = true := by
  simp only [case3R81, List.all_append, Bool.true_and, case3PortValues81Part0, case3PortValues81Part1, case3PortValues81Part2]
#print axioms case3PortValues81

theorem case3PortKeys81 : case3R81.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R81, List.all_append, Bool.true_and, case3PortKeys81Part0, case3PortKeys81Part1, case3PortKeys81Part2]
#print axioms case3PortKeys81

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue82_0_0 : case3RowOk ((82,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,0⟩ : Case3RowKey) = case3BEntry138.1 from rfl, case3PortBLookup138]
  decide +kernel
#print axioms case3PortValue82_0_0

theorem case3PortKey82_0_0 : decide (((82,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey82_0_0

theorem case3PortValue82_0_1 : case3RowOk ((82,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case3RowKey) = case3BEntry207.1 from rfl, case3PortBLookup207]
  decide +kernel
#print axioms case3PortValue82_0_1

theorem case3PortKey82_0_1 : decide (((82,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey82_0_1

theorem case3PortValue82_0_2 : case3RowOk ((82,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : Case3RowKey) = case3BEntry208.1 from rfl, case3PortBLookup208]
  decide +kernel
#print axioms case3PortValue82_0_2

theorem case3PortKey82_0_2 : decide (((82,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey82_0_2

theorem case3PortValue82_0_3 : case3RowOk ((82,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : Case3RowKey) = case3BEntry209.1 from rfl, case3PortBLookup209]
  decide +kernel
#print axioms case3PortValue82_0_3

theorem case3PortKey82_0_3 : decide (((82,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey82_0_3

theorem case3PortValue82_0_4 : case3RowOk ((82,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : Case3RowKey) = case3BEntry210.1 from rfl, case3PortBLookup210]
  decide +kernel
#print axioms case3PortValue82_0_4

theorem case3PortKey82_0_4 : decide (((82,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey82_0_4

theorem case3PortValue82_0_5 : case3RowOk ((82,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : Case3RowKey) = case3BEntry211.1 from rfl, case3PortBLookup211]
  decide +kernel
#print axioms case3PortValue82_0_5

theorem case3PortKey82_0_5 : decide (((82,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey82_0_5

theorem case3PortValue82_0_6 : case3RowOk ((82,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,0⟩ : Case3RowKey) = case3BEntry212.1 from rfl, case3PortBLookup212]
  decide +kernel
#print axioms case3PortValue82_0_6

theorem case3PortKey82_0_6 : decide (((82,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem212)
#print axioms case3PortKey82_0_6

theorem case3PortValue82_0_7 : case3RowOk ((82,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,6,0⟩ : Case3RowKey) = case3BEntry221.1 from rfl, case3PortBLookup221]
  decide +kernel
#print axioms case3PortValue82_0_7

theorem case3PortKey82_0_7 : decide (((82,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem221)
#print axioms case3PortKey82_0_7

theorem case3PortValues82Part0 : case3R82Part0.all case3RowOk = true := by
  simp only [case3R82Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue82_0_0, case3PortValue82_0_1, case3PortValue82_0_2, case3PortValue82_0_3, case3PortValue82_0_4, case3PortValue82_0_5, case3PortValue82_0_6, case3PortValue82_0_7]
#print axioms case3PortValues82Part0

theorem case3PortKeys82Part0 : case3R82Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R82Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey82_0_0, case3PortKey82_0_1, case3PortKey82_0_2, case3PortKey82_0_3, case3PortKey82_0_4, case3PortKey82_0_5, case3PortKey82_0_6, case3PortKey82_0_7, True.intro⟩
#print axioms case3PortKeys82Part0

theorem case3PortValue82_1_0 : case3RowOk ((82,⟨3,1,1,1,7,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,7,0⟩ : Case3RowKey) = case3BEntry227.1 from rfl, case3PortBLookup227]
  decide +kernel
#print axioms case3PortValue82_1_0

theorem case3PortKey82_1_0 : decide (((82,⟨3,1,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem227)
#print axioms case3PortKey82_1_0

theorem case3PortValue82_1_1 : case3RowOk ((82,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : Case3RowKey) = case3BEntry213.1 from rfl, case3PortBLookup213]
  decide +kernel
#print axioms case3PortValue82_1_1

theorem case3PortKey82_1_1 : decide (((82,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey82_1_1

theorem case3PortValue82_1_2 : case3RowOk ((82,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : Case3RowKey) = case3BEntry214.1 from rfl, case3PortBLookup214]
  decide +kernel
#print axioms case3PortValue82_1_2

theorem case3PortKey82_1_2 : decide (((82,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey82_1_2

theorem case3PortValue82_1_3 : case3RowOk ((82,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : Case3RowKey) = case3BEntry215.1 from rfl, case3PortBLookup215]
  decide +kernel
#print axioms case3PortValue82_1_3

theorem case3PortKey82_1_3 : decide (((82,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey82_1_3

theorem case3PortValue82_1_4 : case3RowOk ((82,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,1⟩ : Case3RowKey) = case3BEntry216.1 from rfl, case3PortBLookup216]
  decide +kernel
#print axioms case3PortValue82_1_4

theorem case3PortKey82_1_4 : decide (((82,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem216)
#print axioms case3PortKey82_1_4

theorem case3PortValue82_1_5 : case3RowOk ((82,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,1⟩ : Case3RowKey) = case3BEntry222.1 from rfl, case3PortBLookup222]
  decide +kernel
#print axioms case3PortValue82_1_5

theorem case3PortKey82_1_5 : decide (((82,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem222)
#print axioms case3PortKey82_1_5

theorem case3PortValue82_1_6 : case3RowOk ((82,⟨3,1,1,1,5,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,1⟩ : Case3RowKey) = case3BEntry228.1 from rfl, case3PortBLookup228]
  decide +kernel
#print axioms case3PortValue82_1_6

theorem case3PortKey82_1_6 : decide (((82,⟨3,1,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem228)
#print axioms case3PortKey82_1_6

theorem case3PortValue82_1_7 : case3RowOk ((82,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : Case3RowKey) = case3BEntry217.1 from rfl, case3PortBLookup217]
  decide +kernel
#print axioms case3PortValue82_1_7

theorem case3PortKey82_1_7 : decide (((82,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey82_1_7

theorem case3PortValues82Part1 : case3R82Part1.all case3RowOk = true := by
  simp only [case3R82Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue82_1_0, case3PortValue82_1_1, case3PortValue82_1_2, case3PortValue82_1_3, case3PortValue82_1_4, case3PortValue82_1_5, case3PortValue82_1_6, case3PortValue82_1_7]
#print axioms case3PortValues82Part1

theorem case3PortKeys82Part1 : case3R82Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R82Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey82_1_0, case3PortKey82_1_1, case3PortKey82_1_2, case3PortKey82_1_3, case3PortKey82_1_4, case3PortKey82_1_5, case3PortKey82_1_6, case3PortKey82_1_7, True.intro⟩
#print axioms case3PortKeys82Part1

theorem case3PortValue82_2_0 : case3RowOk ((82,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,2⟩ : Case3RowKey) = case3BEntry218.1 from rfl, case3PortBLookup218]
  decide +kernel
#print axioms case3PortValue82_2_0

theorem case3PortKey82_2_0 : decide (((82,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem218)
#print axioms case3PortKey82_2_0

theorem case3PortValue82_2_1 : case3RowOk ((82,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,2⟩ : Case3RowKey) = case3BEntry223.1 from rfl, case3PortBLookup223]
  decide +kernel
#print axioms case3PortValue82_2_1

theorem case3PortKey82_2_1 : decide (((82,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem223)
#print axioms case3PortKey82_2_1

theorem case3PortValue82_2_2 : case3RowOk ((82,⟨3,1,1,1,3,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,2⟩ : Case3RowKey) = case3BEntry229.1 from rfl, case3PortBLookup229]
  decide +kernel
#print axioms case3PortValue82_2_2

theorem case3PortKey82_2_2 : decide (((82,⟨3,1,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem229)
#print axioms case3PortKey82_2_2

theorem case3PortValue82_2_3 : case3RowOk ((82,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,3⟩ : Case3RowKey) = case3BEntry224.1 from rfl, case3PortBLookup224]
  decide +kernel
#print axioms case3PortValue82_2_3

theorem case3PortKey82_2_3 : decide (((82,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem224)
#print axioms case3PortKey82_2_3

theorem case3PortValue82_2_4 : case3RowOk ((82,⟨3,1,1,1,1,3⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,3⟩ : Case3RowKey) = case3BEntry230.1 from rfl, case3PortBLookup230]
  decide +kernel
#print axioms case3PortValue82_2_4

theorem case3PortKey82_2_4 : decide (((82,⟨3,1,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem230)
#print axioms case3PortKey82_2_4

theorem case3PortValue82_2_5 : case3RowOk ((82,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,0⟩ : Case3RowKey) = case3BEntry238.1 from rfl, case3PortBLookup238]
  decide +kernel
#print axioms case3PortValue82_2_5

theorem case3PortKey82_2_5 : decide (((82,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem238)
#print axioms case3PortKey82_2_5

theorem case3PortValue82_2_6 : case3RowOk ((82,⟨3,1,1,2,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,1,0⟩ : Case3RowKey) = case3BEntry239.1 from rfl, case3PortBLookup239]
  decide +kernel
#print axioms case3PortValue82_2_6

theorem case3PortKey82_2_6 : decide (((82,⟨3,1,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem239)
#print axioms case3PortKey82_2_6

theorem case3PortValue82_2_7 : case3RowOk ((82,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : Case3RowKey) = case3BEntry219.1 from rfl, case3PortBLookup219]
  decide +kernel
#print axioms case3PortValue82_2_7

theorem case3PortKey82_2_7 : decide (((82,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem219)
#print axioms case3PortKey82_2_7

theorem case3PortValues82Part2 : case3R82Part2.all case3RowOk = true := by
  simp only [case3R82Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue82_2_0, case3PortValue82_2_1, case3PortValue82_2_2, case3PortValue82_2_3, case3PortValue82_2_4, case3PortValue82_2_5, case3PortValue82_2_6, case3PortValue82_2_7]
#print axioms case3PortValues82Part2

theorem case3PortKeys82Part2 : case3R82Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R82Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey82_2_0, case3PortKey82_2_1, case3PortKey82_2_2, case3PortKey82_2_3, case3PortKey82_2_4, case3PortKey82_2_5, case3PortKey82_2_6, case3PortKey82_2_7, True.intro⟩
#print axioms case3PortKeys82Part2

theorem case3PortValue82_3_0 : case3RowOk ((82,⟨3,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,0⟩ : Case3RowKey) = case3BEntry220.1 from rfl, case3PortBLookup220]
  decide +kernel
#print axioms case3PortValue82_3_0

theorem case3PortKey82_3_0 : decide (((82,⟨3,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem220)
#print axioms case3PortKey82_3_0

theorem case3PortValues82Part3 : case3R82Part3.all case3RowOk = true := by
  simp only [case3R82Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue82_3_0]
#print axioms case3PortValues82Part3

theorem case3PortKeys82Part3 : case3R82Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R82Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey82_3_0, True.intro⟩
#print axioms case3PortKeys82Part3

theorem case3PortValues82 : case3R82.all case3RowOk = true := by
  simp only [case3R82, List.all_append, Bool.true_and, case3PortValues82Part0, case3PortValues82Part1, case3PortValues82Part2, case3PortValues82Part3]
#print axioms case3PortValues82

theorem case3PortKeys82 : case3R82.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R82, List.all_append, Bool.true_and, case3PortKeys82Part0, case3PortKeys82Part1, case3PortKeys82Part2, case3PortKeys82Part3]
#print axioms case3PortKeys82

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue83_0_0 : case3RowOk ((83,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case3RowKey) = case3BEntry207.1 from rfl, case3PortBLookup207]
  decide +kernel
#print axioms case3PortValue83_0_0

theorem case3PortKey83_0_0 : decide (((83,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey83_0_0

theorem case3PortValue83_0_1 : case3RowOk ((83,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : Case3RowKey) = case3BEntry208.1 from rfl, case3PortBLookup208]
  decide +kernel
#print axioms case3PortValue83_0_1

theorem case3PortKey83_0_1 : decide (((83,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey83_0_1

theorem case3PortValue83_0_2 : case3RowOk ((83,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : Case3RowKey) = case3BEntry209.1 from rfl, case3PortBLookup209]
  decide +kernel
#print axioms case3PortValue83_0_2

theorem case3PortKey83_0_2 : decide (((83,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey83_0_2

theorem case3PortValue83_0_3 : case3RowOk ((83,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : Case3RowKey) = case3BEntry210.1 from rfl, case3PortBLookup210]
  decide +kernel
#print axioms case3PortValue83_0_3

theorem case3PortKey83_0_3 : decide (((83,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey83_0_3

theorem case3PortValue83_0_4 : case3RowOk ((83,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : Case3RowKey) = case3BEntry211.1 from rfl, case3PortBLookup211]
  decide +kernel
#print axioms case3PortValue83_0_4

theorem case3PortKey83_0_4 : decide (((83,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey83_0_4

theorem case3PortValue83_0_5 : case3RowOk ((83,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,0⟩ : Case3RowKey) = case3BEntry212.1 from rfl, case3PortBLookup212]
  decide +kernel
#print axioms case3PortValue83_0_5

theorem case3PortKey83_0_5 : decide (((83,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem212)
#print axioms case3PortKey83_0_5

theorem case3PortValue83_0_6 : case3RowOk ((83,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,6,0⟩ : Case3RowKey) = case3BEntry221.1 from rfl, case3PortBLookup221]
  decide +kernel
#print axioms case3PortValue83_0_6

theorem case3PortKey83_0_6 : decide (((83,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem221)
#print axioms case3PortKey83_0_6

theorem case3PortValue83_0_7 : case3RowOk ((83,⟨3,1,1,1,7,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,7,0⟩ : Case3RowKey) = case3BEntry227.1 from rfl, case3PortBLookup227]
  decide +kernel
#print axioms case3PortValue83_0_7

theorem case3PortKey83_0_7 : decide (((83,⟨3,1,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem227)
#print axioms case3PortKey83_0_7

theorem case3PortValues83Part0 : case3R83Part0.all case3RowOk = true := by
  simp only [case3R83Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue83_0_0, case3PortValue83_0_1, case3PortValue83_0_2, case3PortValue83_0_3, case3PortValue83_0_4, case3PortValue83_0_5, case3PortValue83_0_6, case3PortValue83_0_7]
#print axioms case3PortValues83Part0

theorem case3PortKeys83Part0 : case3R83Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R83Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey83_0_0, case3PortKey83_0_1, case3PortKey83_0_2, case3PortKey83_0_3, case3PortKey83_0_4, case3PortKey83_0_5, case3PortKey83_0_6, case3PortKey83_0_7, True.intro⟩
#print axioms case3PortKeys83Part0

theorem case3PortValue83_1_0 : case3RowOk ((83,⟨3,1,1,1,8,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,8,0⟩ : Case3RowKey) = case3BEntry233.1 from rfl, case3PortBLookup233]
  decide +kernel
#print axioms case3PortValue83_1_0

theorem case3PortKey83_1_0 : decide (((83,⟨3,1,1,1,8,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem233)
#print axioms case3PortKey83_1_0

theorem case3PortValue83_1_1 : case3RowOk ((83,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : Case3RowKey) = case3BEntry213.1 from rfl, case3PortBLookup213]
  decide +kernel
#print axioms case3PortValue83_1_1

theorem case3PortKey83_1_1 : decide (((83,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey83_1_1

theorem case3PortValue83_1_2 : case3RowOk ((83,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : Case3RowKey) = case3BEntry214.1 from rfl, case3PortBLookup214]
  decide +kernel
#print axioms case3PortValue83_1_2

theorem case3PortKey83_1_2 : decide (((83,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey83_1_2

theorem case3PortValue83_1_3 : case3RowOk ((83,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : Case3RowKey) = case3BEntry215.1 from rfl, case3PortBLookup215]
  decide +kernel
#print axioms case3PortValue83_1_3

theorem case3PortKey83_1_3 : decide (((83,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey83_1_3

theorem case3PortValue83_1_4 : case3RowOk ((83,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,1⟩ : Case3RowKey) = case3BEntry216.1 from rfl, case3PortBLookup216]
  decide +kernel
#print axioms case3PortValue83_1_4

theorem case3PortKey83_1_4 : decide (((83,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem216)
#print axioms case3PortKey83_1_4

theorem case3PortValue83_1_5 : case3RowOk ((83,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,1⟩ : Case3RowKey) = case3BEntry222.1 from rfl, case3PortBLookup222]
  decide +kernel
#print axioms case3PortValue83_1_5

theorem case3PortKey83_1_5 : decide (((83,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem222)
#print axioms case3PortKey83_1_5

theorem case3PortValue83_1_6 : case3RowOk ((83,⟨3,1,1,1,5,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,1⟩ : Case3RowKey) = case3BEntry228.1 from rfl, case3PortBLookup228]
  decide +kernel
#print axioms case3PortValue83_1_6

theorem case3PortKey83_1_6 : decide (((83,⟨3,1,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem228)
#print axioms case3PortKey83_1_6

theorem case3PortValue83_1_7 : case3RowOk ((83,⟨3,1,1,1,6,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,6,1⟩ : Case3RowKey) = case3BEntry234.1 from rfl, case3PortBLookup234]
  decide +kernel
#print axioms case3PortValue83_1_7

theorem case3PortKey83_1_7 : decide (((83,⟨3,1,1,1,6,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem234)
#print axioms case3PortKey83_1_7

theorem case3PortValues83Part1 : case3R83Part1.all case3RowOk = true := by
  simp only [case3R83Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue83_1_0, case3PortValue83_1_1, case3PortValue83_1_2, case3PortValue83_1_3, case3PortValue83_1_4, case3PortValue83_1_5, case3PortValue83_1_6, case3PortValue83_1_7]
#print axioms case3PortValues83Part1

theorem case3PortKeys83Part1 : case3R83Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R83Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey83_1_0, case3PortKey83_1_1, case3PortKey83_1_2, case3PortKey83_1_3, case3PortKey83_1_4, case3PortKey83_1_5, case3PortKey83_1_6, case3PortKey83_1_7, True.intro⟩
#print axioms case3PortKeys83Part1

theorem case3PortValue83_2_0 : case3RowOk ((83,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : Case3RowKey) = case3BEntry217.1 from rfl, case3PortBLookup217]
  decide +kernel
#print axioms case3PortValue83_2_0

theorem case3PortKey83_2_0 : decide (((83,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey83_2_0

theorem case3PortValue83_2_1 : case3RowOk ((83,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,2⟩ : Case3RowKey) = case3BEntry218.1 from rfl, case3PortBLookup218]
  decide +kernel
#print axioms case3PortValue83_2_1

theorem case3PortKey83_2_1 : decide (((83,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem218)
#print axioms case3PortKey83_2_1

theorem case3PortValue83_2_2 : case3RowOk ((83,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,2⟩ : Case3RowKey) = case3BEntry223.1 from rfl, case3PortBLookup223]
  decide +kernel
#print axioms case3PortValue83_2_2

theorem case3PortKey83_2_2 : decide (((83,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem223)
#print axioms case3PortKey83_2_2

theorem case3PortValue83_2_3 : case3RowOk ((83,⟨3,1,1,1,3,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,2⟩ : Case3RowKey) = case3BEntry229.1 from rfl, case3PortBLookup229]
  decide +kernel
#print axioms case3PortValue83_2_3

theorem case3PortKey83_2_3 : decide (((83,⟨3,1,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem229)
#print axioms case3PortKey83_2_3

theorem case3PortValue83_2_4 : case3RowOk ((83,⟨3,1,1,1,4,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,2⟩ : Case3RowKey) = case3BEntry235.1 from rfl, case3PortBLookup235]
  decide +kernel
#print axioms case3PortValue83_2_4

theorem case3PortKey83_2_4 : decide (((83,⟨3,1,1,1,4,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem235)
#print axioms case3PortKey83_2_4

theorem case3PortValue83_2_5 : case3RowOk ((83,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,3⟩ : Case3RowKey) = case3BEntry224.1 from rfl, case3PortBLookup224]
  decide +kernel
#print axioms case3PortValue83_2_5

theorem case3PortKey83_2_5 : decide (((83,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem224)
#print axioms case3PortKey83_2_5

theorem case3PortValue83_2_6 : case3RowOk ((83,⟨3,1,1,1,1,3⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,3⟩ : Case3RowKey) = case3BEntry230.1 from rfl, case3PortBLookup230]
  decide +kernel
#print axioms case3PortValue83_2_6

theorem case3PortKey83_2_6 : decide (((83,⟨3,1,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem230)
#print axioms case3PortKey83_2_6

theorem case3PortValue83_2_7 : case3RowOk ((83,⟨3,1,1,1,2,3⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,3⟩ : Case3RowKey) = case3BEntry236.1 from rfl, case3PortBLookup236]
  decide +kernel
#print axioms case3PortValue83_2_7

theorem case3PortKey83_2_7 : decide (((83,⟨3,1,1,1,2,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem236)
#print axioms case3PortKey83_2_7

theorem case3PortValues83Part2 : case3R83Part2.all case3RowOk = true := by
  simp only [case3R83Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue83_2_0, case3PortValue83_2_1, case3PortValue83_2_2, case3PortValue83_2_3, case3PortValue83_2_4, case3PortValue83_2_5, case3PortValue83_2_6, case3PortValue83_2_7]
#print axioms case3PortValues83Part2

theorem case3PortKeys83Part2 : case3R83Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R83Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey83_2_0, case3PortKey83_2_1, case3PortKey83_2_2, case3PortKey83_2_3, case3PortKey83_2_4, case3PortKey83_2_5, case3PortKey83_2_6, case3PortKey83_2_7, True.intro⟩
#print axioms case3PortKeys83Part2

theorem case3PortValue83_3_0 : case3RowOk ((83,⟨3,1,1,1,0,4⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,4⟩ : Case3RowKey) = case3BEntry237.1 from rfl, case3PortBLookup237]
  decide +kernel
#print axioms case3PortValue83_3_0

theorem case3PortKey83_3_0 : decide (((83,⟨3,1,1,1,0,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem237)
#print axioms case3PortKey83_3_0

theorem case3PortValue83_3_1 : case3RowOk ((83,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,0⟩ : Case3RowKey) = case3BEntry238.1 from rfl, case3PortBLookup238]
  decide +kernel
#print axioms case3PortValue83_3_1

theorem case3PortKey83_3_1 : decide (((83,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem238)
#print axioms case3PortKey83_3_1

theorem case3PortValue83_3_2 : case3RowOk ((83,⟨3,1,1,2,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,1,0⟩ : Case3RowKey) = case3BEntry239.1 from rfl, case3PortBLookup239]
  decide +kernel
#print axioms case3PortValue83_3_2

theorem case3PortKey83_3_2 : decide (((83,⟨3,1,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem239)
#print axioms case3PortKey83_3_2

theorem case3PortValue83_3_3 : case3RowOk ((83,⟨3,1,1,2,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,2,0⟩ : Case3RowKey) = case3BEntry249.1 from rfl, case3PortBLookup249]
  decide +kernel
#print axioms case3PortValue83_3_3

theorem case3PortKey83_3_3 : decide (((83,⟨3,1,1,2,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem249)
#print axioms case3PortKey83_3_3

theorem case3PortValue83_3_4 : case3RowOk ((83,⟨3,1,1,2,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,3,0⟩ : Case3RowKey) = case3BEntry250.1 from rfl, case3PortBLookup250]
  decide +kernel
#print axioms case3PortValue83_3_4

theorem case3PortKey83_3_4 : decide (((83,⟨3,1,1,2,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem250)
#print axioms case3PortKey83_3_4

theorem case3PortValue83_3_5 : case3RowOk ((83,⟨3,1,1,2,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,1⟩ : Case3RowKey) = case3BEntry251.1 from rfl, case3PortBLookup251]
  decide +kernel
#print axioms case3PortValue83_3_5

theorem case3PortKey83_3_5 : decide (((83,⟨3,1,1,2,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem251)
#print axioms case3PortKey83_3_5

theorem case3PortValue83_3_6 : case3RowOk ((83,⟨3,1,1,2,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,1,1⟩ : Case3RowKey) = case3BEntry252.1 from rfl, case3PortBLookup252]
  decide +kernel
#print axioms case3PortValue83_3_6

theorem case3PortKey83_3_6 : decide (((83,⟨3,1,1,2,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem252)
#print axioms case3PortKey83_3_6

theorem case3PortValue83_3_7 : case3RowOk ((83,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : Case3RowKey) = case3BEntry219.1 from rfl, case3PortBLookup219]
  decide +kernel
#print axioms case3PortValue83_3_7

theorem case3PortKey83_3_7 : decide (((83,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem219)
#print axioms case3PortKey83_3_7

theorem case3PortValues83Part3 : case3R83Part3.all case3RowOk = true := by
  simp only [case3R83Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue83_3_0, case3PortValue83_3_1, case3PortValue83_3_2, case3PortValue83_3_3, case3PortValue83_3_4, case3PortValue83_3_5, case3PortValue83_3_6, case3PortValue83_3_7]
#print axioms case3PortValues83Part3

theorem case3PortKeys83Part3 : case3R83Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R83Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey83_3_0, case3PortKey83_3_1, case3PortKey83_3_2, case3PortKey83_3_3, case3PortKey83_3_4, case3PortKey83_3_5, case3PortKey83_3_6, case3PortKey83_3_7, True.intro⟩
#print axioms case3PortKeys83Part3

theorem case3PortValue83_4_0 : case3RowOk ((83,⟨3,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,0⟩ : Case3RowKey) = case3BEntry220.1 from rfl, case3PortBLookup220]
  decide +kernel
#print axioms case3PortValue83_4_0

theorem case3PortKey83_4_0 : decide (((83,⟨3,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem220)
#print axioms case3PortKey83_4_0

theorem case3PortValue83_4_1 : case3RowOk ((83,⟨3,1,2,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,2,0⟩ : Case3RowKey) = case3BEntry225.1 from rfl, case3PortBLookup225]
  decide +kernel
#print axioms case3PortValue83_4_1

theorem case3PortKey83_4_1 : decide (((83,⟨3,1,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem225)
#print axioms case3PortKey83_4_1

theorem case3PortValue83_4_2 : case3RowOk ((83,⟨3,1,2,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,1⟩ : Case3RowKey) = case3BEntry226.1 from rfl, case3PortBLookup226]
  decide +kernel
#print axioms case3PortValue83_4_2

theorem case3PortKey83_4_2 : decide (((83,⟨3,1,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem226)
#print axioms case3PortKey83_4_2

theorem case3PortValues83Part4 : case3R83Part4.all case3RowOk = true := by
  simp only [case3R83Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue83_4_0, case3PortValue83_4_1, case3PortValue83_4_2]
#print axioms case3PortValues83Part4

theorem case3PortKeys83Part4 : case3R83Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R83Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey83_4_0, case3PortKey83_4_1, case3PortKey83_4_2, True.intro⟩
#print axioms case3PortKeys83Part4

theorem case3PortValues83 : case3R83.all case3RowOk = true := by
  simp only [case3R83, List.all_append, Bool.true_and, case3PortValues83Part0, case3PortValues83Part1, case3PortValues83Part2, case3PortValues83Part3, case3PortValues83Part4]
#print axioms case3PortValues83

theorem case3PortKeys83 : case3R83.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R83, List.all_append, Bool.true_and, case3PortKeys83Part0, case3PortKeys83Part1, case3PortKeys83Part2, case3PortKeys83Part3, case3PortKeys83Part4]
#print axioms case3PortKeys83

end Conjectures.Erdos.P931.FourThree
