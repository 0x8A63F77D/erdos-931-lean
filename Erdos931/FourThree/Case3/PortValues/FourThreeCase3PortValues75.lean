module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue75_0_0 : case3RowOk ((75,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,0⟩ : Case3RowKey) = case3BEntry138.1 from rfl, case3PortBLookup138]
  decide +kernel
#print axioms case3PortValue75_0_0

theorem case3PortKey75_0_0 : decide (((75,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey75_0_0

theorem case3PortValue75_0_1 : case3RowOk ((75,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,0⟩ : Case3RowKey) = case3BEntry139.1 from rfl, case3PortBLookup139]
  decide +kernel
#print axioms case3PortValue75_0_1

theorem case3PortKey75_0_1 : decide (((75,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey75_0_1

theorem case3PortValue75_0_2 : case3RowOk ((75,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,2,0⟩ : Case3RowKey) = case3BEntry140.1 from rfl, case3PortBLookup140]
  decide +kernel
#print axioms case3PortValue75_0_2

theorem case3PortKey75_0_2 : decide (((75,⟨3,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem140)
#print axioms case3PortKey75_0_2

theorem case3PortValue75_0_3 : case3RowOk ((75,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,3,0⟩ : Case3RowKey) = case3BEntry141.1 from rfl, case3PortBLookup141]
  decide +kernel
#print axioms case3PortValue75_0_3

theorem case3PortKey75_0_3 : decide (((75,⟨3,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem141)
#print axioms case3PortKey75_0_3

theorem case3PortValue75_0_4 : case3RowOk ((75,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,1⟩ : Case3RowKey) = case3BEntry149.1 from rfl, case3PortBLookup149]
  decide +kernel
#print axioms case3PortValue75_0_4

theorem case3PortKey75_0_4 : decide (((75,⟨3,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem149)
#print axioms case3PortKey75_0_4

theorem case3PortValue75_0_5 : case3RowOk ((75,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,1,1⟩ : Case3RowKey) = case3BEntry150.1 from rfl, case3PortBLookup150]
  decide +kernel
#print axioms case3PortValue75_0_5

theorem case3PortKey75_0_5 : decide (((75,⟨3,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem150)
#print axioms case3PortKey75_0_5

theorem case3PortValue75_0_6 : case3RowOk ((75,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case3RowKey) = case3BEntry207.1 from rfl, case3PortBLookup207]
  decide +kernel
#print axioms case3PortValue75_0_6

theorem case3PortKey75_0_6 : decide (((75,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey75_0_6

theorem case3PortValue75_0_7 : case3RowOk ((75,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : Case3RowKey) = case3BEntry208.1 from rfl, case3PortBLookup208]
  decide +kernel
#print axioms case3PortValue75_0_7

theorem case3PortKey75_0_7 : decide (((75,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey75_0_7

theorem case3PortValues75Part0 : case3R75Part0.all case3RowOk = true := by
  simp only [case3R75Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue75_0_0, case3PortValue75_0_1, case3PortValue75_0_2, case3PortValue75_0_3, case3PortValue75_0_4, case3PortValue75_0_5, case3PortValue75_0_6, case3PortValue75_0_7]
#print axioms case3PortValues75Part0

theorem case3PortKeys75Part0 : case3R75Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R75Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey75_0_0, case3PortKey75_0_1, case3PortKey75_0_2, case3PortKey75_0_3, case3PortKey75_0_4, case3PortKey75_0_5, case3PortKey75_0_6, case3PortKey75_0_7, True.intro⟩
#print axioms case3PortKeys75Part0

theorem case3PortValue75_1_0 : case3RowOk ((75,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : Case3RowKey) = case3BEntry209.1 from rfl, case3PortBLookup209]
  decide +kernel
#print axioms case3PortValue75_1_0

theorem case3PortKey75_1_0 : decide (((75,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey75_1_0

theorem case3PortValue75_1_1 : case3RowOk ((75,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : Case3RowKey) = case3BEntry210.1 from rfl, case3PortBLookup210]
  decide +kernel
#print axioms case3PortValue75_1_1

theorem case3PortKey75_1_1 : decide (((75,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey75_1_1

theorem case3PortValue75_1_2 : case3RowOk ((75,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : Case3RowKey) = case3BEntry211.1 from rfl, case3PortBLookup211]
  decide +kernel
#print axioms case3PortValue75_1_2

theorem case3PortKey75_1_2 : decide (((75,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey75_1_2

theorem case3PortValue75_1_3 : case3RowOk ((75,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,0⟩ : Case3RowKey) = case3BEntry212.1 from rfl, case3PortBLookup212]
  decide +kernel
#print axioms case3PortValue75_1_3

theorem case3PortKey75_1_3 : decide (((75,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem212)
#print axioms case3PortKey75_1_3

theorem case3PortValue75_1_4 : case3RowOk ((75,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,6,0⟩ : Case3RowKey) = case3BEntry221.1 from rfl, case3PortBLookup221]
  decide +kernel
#print axioms case3PortValue75_1_4

theorem case3PortKey75_1_4 : decide (((75,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem221)
#print axioms case3PortKey75_1_4

theorem case3PortValue75_1_5 : case3RowOk ((75,⟨3,1,1,1,7,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,7,0⟩ : Case3RowKey) = case3BEntry227.1 from rfl, case3PortBLookup227]
  decide +kernel
#print axioms case3PortValue75_1_5

theorem case3PortKey75_1_5 : decide (((75,⟨3,1,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem227)
#print axioms case3PortKey75_1_5

theorem case3PortValue75_1_6 : case3RowOk ((75,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : Case3RowKey) = case3BEntry213.1 from rfl, case3PortBLookup213]
  decide +kernel
#print axioms case3PortValue75_1_6

theorem case3PortKey75_1_6 : decide (((75,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey75_1_6

theorem case3PortValue75_1_7 : case3RowOk ((75,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : Case3RowKey) = case3BEntry214.1 from rfl, case3PortBLookup214]
  decide +kernel
#print axioms case3PortValue75_1_7

theorem case3PortKey75_1_7 : decide (((75,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey75_1_7

theorem case3PortValues75Part1 : case3R75Part1.all case3RowOk = true := by
  simp only [case3R75Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue75_1_0, case3PortValue75_1_1, case3PortValue75_1_2, case3PortValue75_1_3, case3PortValue75_1_4, case3PortValue75_1_5, case3PortValue75_1_6, case3PortValue75_1_7]
#print axioms case3PortValues75Part1

theorem case3PortKeys75Part1 : case3R75Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R75Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey75_1_0, case3PortKey75_1_1, case3PortKey75_1_2, case3PortKey75_1_3, case3PortKey75_1_4, case3PortKey75_1_5, case3PortKey75_1_6, case3PortKey75_1_7, True.intro⟩
#print axioms case3PortKeys75Part1

theorem case3PortValue75_2_0 : case3RowOk ((75,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : Case3RowKey) = case3BEntry215.1 from rfl, case3PortBLookup215]
  decide +kernel
#print axioms case3PortValue75_2_0

theorem case3PortKey75_2_0 : decide (((75,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey75_2_0

theorem case3PortValue75_2_1 : case3RowOk ((75,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,1⟩ : Case3RowKey) = case3BEntry216.1 from rfl, case3PortBLookup216]
  decide +kernel
#print axioms case3PortValue75_2_1

theorem case3PortKey75_2_1 : decide (((75,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem216)
#print axioms case3PortKey75_2_1

theorem case3PortValue75_2_2 : case3RowOk ((75,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,1⟩ : Case3RowKey) = case3BEntry222.1 from rfl, case3PortBLookup222]
  decide +kernel
#print axioms case3PortValue75_2_2

theorem case3PortKey75_2_2 : decide (((75,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem222)
#print axioms case3PortKey75_2_2

theorem case3PortValue75_2_3 : case3RowOk ((75,⟨3,1,1,1,5,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,1⟩ : Case3RowKey) = case3BEntry228.1 from rfl, case3PortBLookup228]
  decide +kernel
#print axioms case3PortValue75_2_3

theorem case3PortKey75_2_3 : decide (((75,⟨3,1,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem228)
#print axioms case3PortKey75_2_3

theorem case3PortValue75_2_4 : case3RowOk ((75,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : Case3RowKey) = case3BEntry217.1 from rfl, case3PortBLookup217]
  decide +kernel
#print axioms case3PortValue75_2_4

theorem case3PortKey75_2_4 : decide (((75,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey75_2_4

theorem case3PortValue75_2_5 : case3RowOk ((75,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,2⟩ : Case3RowKey) = case3BEntry218.1 from rfl, case3PortBLookup218]
  decide +kernel
#print axioms case3PortValue75_2_5

theorem case3PortKey75_2_5 : decide (((75,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem218)
#print axioms case3PortKey75_2_5

theorem case3PortValue75_2_6 : case3RowOk ((75,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,2⟩ : Case3RowKey) = case3BEntry223.1 from rfl, case3PortBLookup223]
  decide +kernel
#print axioms case3PortValue75_2_6

theorem case3PortKey75_2_6 : decide (((75,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem223)
#print axioms case3PortKey75_2_6

theorem case3PortValue75_2_7 : case3RowOk ((75,⟨3,1,1,1,3,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,2⟩ : Case3RowKey) = case3BEntry229.1 from rfl, case3PortBLookup229]
  decide +kernel
#print axioms case3PortValue75_2_7

theorem case3PortKey75_2_7 : decide (((75,⟨3,1,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem229)
#print axioms case3PortKey75_2_7

theorem case3PortValues75Part2 : case3R75Part2.all case3RowOk = true := by
  simp only [case3R75Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue75_2_0, case3PortValue75_2_1, case3PortValue75_2_2, case3PortValue75_2_3, case3PortValue75_2_4, case3PortValue75_2_5, case3PortValue75_2_6, case3PortValue75_2_7]
#print axioms case3PortValues75Part2

theorem case3PortKeys75Part2 : case3R75Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R75Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey75_2_0, case3PortKey75_2_1, case3PortKey75_2_2, case3PortKey75_2_3, case3PortKey75_2_4, case3PortKey75_2_5, case3PortKey75_2_6, case3PortKey75_2_7, True.intro⟩
#print axioms case3PortKeys75Part2

theorem case3PortValue75_3_0 : case3RowOk ((75,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,3⟩ : Case3RowKey) = case3BEntry224.1 from rfl, case3PortBLookup224]
  decide +kernel
#print axioms case3PortValue75_3_0

theorem case3PortKey75_3_0 : decide (((75,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem224)
#print axioms case3PortKey75_3_0

theorem case3PortValue75_3_1 : case3RowOk ((75,⟨3,1,1,1,1,3⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,3⟩ : Case3RowKey) = case3BEntry230.1 from rfl, case3PortBLookup230]
  decide +kernel
#print axioms case3PortValue75_3_1

theorem case3PortKey75_3_1 : decide (((75,⟨3,1,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem230)
#print axioms case3PortKey75_3_1

theorem case3PortValue75_3_2 : case3RowOk ((75,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,0⟩ : Case3RowKey) = case3BEntry238.1 from rfl, case3PortBLookup238]
  decide +kernel
#print axioms case3PortValue75_3_2

theorem case3PortKey75_3_2 : decide (((75,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem238)
#print axioms case3PortKey75_3_2

theorem case3PortValue75_3_3 : case3RowOk ((75,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : Case3RowKey) = case3BEntry219.1 from rfl, case3PortBLookup219]
  decide +kernel
#print axioms case3PortValue75_3_3

theorem case3PortKey75_3_3 : decide (((75,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem219)
#print axioms case3PortKey75_3_3

theorem case3PortValue75_3_4 : case3RowOk ((75,⟨3,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,0⟩ : Case3RowKey) = case3BEntry220.1 from rfl, case3PortBLookup220]
  decide +kernel
#print axioms case3PortValue75_3_4

theorem case3PortKey75_3_4 : decide (((75,⟨3,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem220)
#print axioms case3PortKey75_3_4

theorem case3PortValue75_3_5 : case3RowOk ((75,⟨3,1,2,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,2,0⟩ : Case3RowKey) = case3BEntry225.1 from rfl, case3PortBLookup225]
  decide +kernel
#print axioms case3PortValue75_3_5

theorem case3PortKey75_3_5 : decide (((75,⟨3,1,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem225)
#print axioms case3PortKey75_3_5

theorem case3PortValue75_3_6 : case3RowOk ((75,⟨3,1,2,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,1⟩ : Case3RowKey) = case3BEntry226.1 from rfl, case3PortBLookup226]
  decide +kernel
#print axioms case3PortValue75_3_6

theorem case3PortKey75_3_6 : decide (((75,⟨3,1,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem226)
#print axioms case3PortKey75_3_6

theorem case3PortValues75Part3 : case3R75Part3.all case3RowOk = true := by
  simp only [case3R75Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue75_3_0, case3PortValue75_3_1, case3PortValue75_3_2, case3PortValue75_3_3, case3PortValue75_3_4, case3PortValue75_3_5, case3PortValue75_3_6]
#print axioms case3PortValues75Part3

theorem case3PortKeys75Part3 : case3R75Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R75Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey75_3_0, case3PortKey75_3_1, case3PortKey75_3_2, case3PortKey75_3_3, case3PortKey75_3_4, case3PortKey75_3_5, case3PortKey75_3_6, True.intro⟩
#print axioms case3PortKeys75Part3

theorem case3PortValues75 : case3R75.all case3RowOk = true := by
  simp only [case3R75, List.all_append, Bool.true_and, case3PortValues75Part0, case3PortValues75Part1, case3PortValues75Part2, case3PortValues75Part3]
#print axioms case3PortValues75

theorem case3PortKeys75 : case3R75.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R75, List.all_append, Bool.true_and, case3PortKeys75Part0, case3PortKeys75Part1, case3PortKeys75Part2, case3PortKeys75Part3]
#print axioms case3PortKeys75

end Conjectures.Erdos.P931.FourThree
