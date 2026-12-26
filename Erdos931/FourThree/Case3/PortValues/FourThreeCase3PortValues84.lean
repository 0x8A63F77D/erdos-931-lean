module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue84_0_0 : case3RowOk ((84,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,0⟩ : Case3RowKey) = case3BEntry138.1 from rfl, case3PortBLookup138]
  decide +kernel
#print axioms case3PortValue84_0_0

theorem case3PortKey84_0_0 : decide (((84,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey84_0_0

theorem case3PortValue84_0_1 : case3RowOk ((84,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,0⟩ : Case3RowKey) = case3BEntry139.1 from rfl, case3PortBLookup139]
  decide +kernel
#print axioms case3PortValue84_0_1

theorem case3PortKey84_0_1 : decide (((84,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey84_0_1

theorem case3PortValue84_0_2 : case3RowOk ((84,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,0⟩ : Case3RowKey) = case3BEntry140.1 from rfl, case3PortBLookup140]
  decide +kernel
#print axioms case3PortValue84_0_2

theorem case3PortKey84_0_2 : decide (((84,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey84_0_2

theorem case3PortValue84_0_3 : case3RowOk ((84,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,3,0⟩ : Case3RowKey) = case3BEntry141.1 from rfl, case3PortBLookup141]
  decide +kernel
#print axioms case3PortValue84_0_3

theorem case3PortKey84_0_3 : decide (((84,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem141)
#print axioms case3PortKey84_0_3

theorem case3PortValue84_0_4 : case3RowOk ((84,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,4,0⟩ : Case3RowKey) = case3BEntry142.1 from rfl, case3PortBLookup142]
  decide +kernel
#print axioms case3PortValue84_0_4

theorem case3PortKey84_0_4 : decide (((84,⟨3,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem142)
#print axioms case3PortKey84_0_4

theorem case3PortValue84_0_5 : case3RowOk ((84,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,5,0⟩ : Case3RowKey) = case3BEntry143.1 from rfl, case3PortBLookup143]
  decide +kernel
#print axioms case3PortValue84_0_5

theorem case3PortKey84_0_5 : decide (((84,⟨3,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem143)
#print axioms case3PortKey84_0_5

theorem case3PortValue84_0_6 : case3RowOk ((84,⟨3,0,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,6,0⟩ : Case3RowKey) = case3BEntry144.1 from rfl, case3PortBLookup144]
  decide +kernel
#print axioms case3PortValue84_0_6

theorem case3PortKey84_0_6 : decide (((84,⟨3,0,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem144)
#print axioms case3PortKey84_0_6

theorem case3PortValue84_0_7 : case3RowOk ((84,⟨3,0,1,1,7,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,7,0⟩ : Case3RowKey) = case3BEntry145.1 from rfl, case3PortBLookup145]
  decide +kernel
#print axioms case3PortValue84_0_7

theorem case3PortKey84_0_7 : decide (((84,⟨3,0,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem145)
#print axioms case3PortKey84_0_7

theorem case3PortValues84Part0 : case3R84Part0.all case3RowOk = true := by
  simp only [case3R84Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue84_0_0, case3PortValue84_0_1, case3PortValue84_0_2, case3PortValue84_0_3, case3PortValue84_0_4, case3PortValue84_0_5, case3PortValue84_0_6, case3PortValue84_0_7]
#print axioms case3PortValues84Part0

theorem case3PortKeys84Part0 : case3R84Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R84Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey84_0_0, case3PortKey84_0_1, case3PortKey84_0_2, case3PortKey84_0_3, case3PortKey84_0_4, case3PortKey84_0_5, case3PortKey84_0_6, case3PortKey84_0_7, True.intro⟩
#print axioms case3PortKeys84Part0

theorem case3PortValue84_1_0 : case3RowOk ((84,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,1⟩ : Case3RowKey) = case3BEntry149.1 from rfl, case3PortBLookup149]
  decide +kernel
#print axioms case3PortValue84_1_0

theorem case3PortKey84_1_0 : decide (((84,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey84_1_0

theorem case3PortValue84_1_1 : case3RowOk ((84,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,1⟩ : Case3RowKey) = case3BEntry150.1 from rfl, case3PortBLookup150]
  decide +kernel
#print axioms case3PortValue84_1_1

theorem case3PortKey84_1_1 : decide (((84,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem150)
#print axioms case3PortKey84_1_1

theorem case3PortValue84_1_2 : case3RowOk ((84,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,1⟩ : Case3RowKey) = case3BEntry151.1 from rfl, case3PortBLookup151]
  decide +kernel
#print axioms case3PortValue84_1_2

theorem case3PortKey84_1_2 : decide (((84,⟨3,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem151)
#print axioms case3PortKey84_1_2

theorem case3PortValue84_1_3 : case3RowOk ((84,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,3,1⟩ : Case3RowKey) = case3BEntry152.1 from rfl, case3PortBLookup152]
  decide +kernel
#print axioms case3PortValue84_1_3

theorem case3PortKey84_1_3 : decide (((84,⟨3,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem152)
#print axioms case3PortKey84_1_3

theorem case3PortValue84_1_4 : case3RowOk ((84,⟨3,0,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,4,1⟩ : Case3RowKey) = case3BEntry153.1 from rfl, case3PortBLookup153]
  decide +kernel
#print axioms case3PortValue84_1_4

theorem case3PortKey84_1_4 : decide (((84,⟨3,0,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem153)
#print axioms case3PortKey84_1_4

theorem case3PortValue84_1_5 : case3RowOk ((84,⟨3,0,1,1,5,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,5,1⟩ : Case3RowKey) = case3BEntry154.1 from rfl, case3PortBLookup154]
  decide +kernel
#print axioms case3PortValue84_1_5

theorem case3PortKey84_1_5 : decide (((84,⟨3,0,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem154)
#print axioms case3PortKey84_1_5

theorem case3PortValue84_1_6 : case3RowOk ((84,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,2⟩ : Case3RowKey) = case3BEntry158.1 from rfl, case3PortBLookup158]
  decide +kernel
#print axioms case3PortValue84_1_6

theorem case3PortKey84_1_6 : decide (((84,⟨3,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem158)
#print axioms case3PortKey84_1_6

theorem case3PortValue84_1_7 : case3RowOk ((84,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,2⟩ : Case3RowKey) = case3BEntry159.1 from rfl, case3PortBLookup159]
  decide +kernel
#print axioms case3PortValue84_1_7

theorem case3PortKey84_1_7 : decide (((84,⟨3,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem159)
#print axioms case3PortKey84_1_7

theorem case3PortValues84Part1 : case3R84Part1.all case3RowOk = true := by
  simp only [case3R84Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue84_1_0, case3PortValue84_1_1, case3PortValue84_1_2, case3PortValue84_1_3, case3PortValue84_1_4, case3PortValue84_1_5, case3PortValue84_1_6, case3PortValue84_1_7]
#print axioms case3PortValues84Part1

theorem case3PortKeys84Part1 : case3R84Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R84Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey84_1_0, case3PortKey84_1_1, case3PortKey84_1_2, case3PortKey84_1_3, case3PortKey84_1_4, case3PortKey84_1_5, case3PortKey84_1_6, case3PortKey84_1_7, True.intro⟩
#print axioms case3PortKeys84Part1

theorem case3PortValue84_2_0 : case3RowOk ((84,⟨3,0,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,2⟩ : Case3RowKey) = case3BEntry160.1 from rfl, case3PortBLookup160]
  decide +kernel
#print axioms case3PortValue84_2_0

theorem case3PortKey84_2_0 : decide (((84,⟨3,0,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem160)
#print axioms case3PortKey84_2_0

theorem case3PortValue84_2_1 : case3RowOk ((84,⟨3,0,1,1,3,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,3,2⟩ : Case3RowKey) = case3BEntry161.1 from rfl, case3PortBLookup161]
  decide +kernel
#print axioms case3PortValue84_2_1

theorem case3PortKey84_2_1 : decide (((84,⟨3,0,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem161)
#print axioms case3PortKey84_2_1

theorem case3PortValue84_2_2 : case3RowOk ((84,⟨3,0,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,3⟩ : Case3RowKey) = case3BEntry165.1 from rfl, case3PortBLookup165]
  decide +kernel
#print axioms case3PortValue84_2_2

theorem case3PortKey84_2_2 : decide (((84,⟨3,0,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem165)
#print axioms case3PortKey84_2_2

theorem case3PortValue84_2_3 : case3RowOk ((84,⟨3,0,1,1,1,3⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,3⟩ : Case3RowKey) = case3BEntry166.1 from rfl, case3PortBLookup166]
  decide +kernel
#print axioms case3PortValue84_2_3

theorem case3PortKey84_2_3 : decide (((84,⟨3,0,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem166)
#print axioms case3PortKey84_2_3

theorem case3PortValue84_2_4 : case3RowOk ((84,⟨3,0,1,2,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,2,0,0⟩ : Case3RowKey) = case3BEntry174.1 from rfl, case3PortBLookup174]
  decide +kernel
#print axioms case3PortValue84_2_4

theorem case3PortKey84_2_4 : decide (((84,⟨3,0,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem174)
#print axioms case3PortKey84_2_4

theorem case3PortValue84_2_5 : case3RowOk ((84,⟨3,0,1,2,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,2,1,0⟩ : Case3RowKey) = case3BEntry175.1 from rfl, case3PortBLookup175]
  decide +kernel
#print axioms case3PortValue84_2_5

theorem case3PortKey84_2_5 : decide (((84,⟨3,0,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem175)
#print axioms case3PortKey84_2_5

theorem case3PortValue84_2_6 : case3RowOk ((84,⟨3,0,1,2,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,2,2,0⟩ : Case3RowKey) = case3BEntry176.1 from rfl, case3PortBLookup176]
  decide +kernel
#print axioms case3PortValue84_2_6

theorem case3PortKey84_2_6 : decide (((84,⟨3,0,1,2,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem176)
#print axioms case3PortKey84_2_6

theorem case3PortValue84_2_7 : case3RowOk ((84,⟨3,0,1,2,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,2,0,1⟩ : Case3RowKey) = case3BEntry180.1 from rfl, case3PortBLookup180]
  decide +kernel
#print axioms case3PortValue84_2_7

theorem case3PortKey84_2_7 : decide (((84,⟨3,0,1,2,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem180)
#print axioms case3PortKey84_2_7

theorem case3PortValues84Part2 : case3R84Part2.all case3RowOk = true := by
  simp only [case3R84Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue84_2_0, case3PortValue84_2_1, case3PortValue84_2_2, case3PortValue84_2_3, case3PortValue84_2_4, case3PortValue84_2_5, case3PortValue84_2_6, case3PortValue84_2_7]
#print axioms case3PortValues84Part2

theorem case3PortKeys84Part2 : case3R84Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R84Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey84_2_0, case3PortKey84_2_1, case3PortKey84_2_2, case3PortKey84_2_3, case3PortKey84_2_4, case3PortKey84_2_5, case3PortKey84_2_6, case3PortKey84_2_7, True.intro⟩
#print axioms case3PortKeys84Part2

theorem case3PortValue84_3_0 : case3RowOk ((84,⟨3,0,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,2,1,0,0⟩ : Case3RowKey) = case3BEntry187.1 from rfl, case3PortBLookup187]
  decide +kernel
#print axioms case3PortValue84_3_0

theorem case3PortKey84_3_0 : decide (((84,⟨3,0,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem187)
#print axioms case3PortKey84_3_0

theorem case3PortValue84_3_1 : case3RowOk ((84,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case3RowKey) = case3BEntry207.1 from rfl, case3PortBLookup207]
  decide +kernel
#print axioms case3PortValue84_3_1

theorem case3PortKey84_3_1 : decide (((84,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey84_3_1

theorem case3PortValue84_3_2 : case3RowOk ((84,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : Case3RowKey) = case3BEntry208.1 from rfl, case3PortBLookup208]
  decide +kernel
#print axioms case3PortValue84_3_2

theorem case3PortKey84_3_2 : decide (((84,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey84_3_2

theorem case3PortValue84_3_3 : case3RowOk ((84,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : Case3RowKey) = case3BEntry209.1 from rfl, case3PortBLookup209]
  decide +kernel
#print axioms case3PortValue84_3_3

theorem case3PortKey84_3_3 : decide (((84,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey84_3_3

theorem case3PortValue84_3_4 : case3RowOk ((84,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : Case3RowKey) = case3BEntry213.1 from rfl, case3PortBLookup213]
  decide +kernel
#print axioms case3PortValue84_3_4

theorem case3PortKey84_3_4 : decide (((84,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey84_3_4

theorem case3PortValues84Part3 : case3R84Part3.all case3RowOk = true := by
  simp only [case3R84Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue84_3_0, case3PortValue84_3_1, case3PortValue84_3_2, case3PortValue84_3_3, case3PortValue84_3_4]
#print axioms case3PortValues84Part3

theorem case3PortKeys84Part3 : case3R84Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R84Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey84_3_0, case3PortKey84_3_1, case3PortKey84_3_2, case3PortKey84_3_3, case3PortKey84_3_4, True.intro⟩
#print axioms case3PortKeys84Part3

theorem case3PortValues84 : case3R84.all case3RowOk = true := by
  simp only [case3R84, List.all_append, Bool.true_and, case3PortValues84Part0, case3PortValues84Part1, case3PortValues84Part2, case3PortValues84Part3]
#print axioms case3PortValues84

theorem case3PortKeys84 : case3R84.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R84, List.all_append, Bool.true_and, case3PortKeys84Part0, case3PortKeys84Part1, case3PortKeys84Part2, case3PortKeys84Part3]
#print axioms case3PortKeys84

end Conjectures.Erdos.P931.FourThree
