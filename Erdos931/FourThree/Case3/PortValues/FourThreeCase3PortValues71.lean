module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue71_0_0 : case3RowOk ((71,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,0,1,1,0,0⟩ : Case3RowKey) = case3BEntry138.1 from rfl, case3PortBLookup138]
  decide +kernel
#print axioms case3PortValue71_0_0

theorem case3PortKey71_0_0 : decide (((71,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey71_0_0

theorem case3PortValue71_0_1 : case3RowOk ((71,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : Case3RowKey) = case3BEntry207.1 from rfl, case3PortBLookup207]
  decide +kernel
#print axioms case3PortValue71_0_1

theorem case3PortKey71_0_1 : decide (((71,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey71_0_1

theorem case3PortValue71_0_2 : case3RowOk ((71,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : Case3RowKey) = case3BEntry208.1 from rfl, case3PortBLookup208]
  decide +kernel
#print axioms case3PortValue71_0_2

theorem case3PortKey71_0_2 : decide (((71,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey71_0_2

theorem case3PortValue71_0_3 : case3RowOk ((71,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : Case3RowKey) = case3BEntry209.1 from rfl, case3PortBLookup209]
  decide +kernel
#print axioms case3PortValue71_0_3

theorem case3PortKey71_0_3 : decide (((71,⟨3,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem209)
#print axioms case3PortKey71_0_3

theorem case3PortValue71_0_4 : case3RowOk ((71,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : Case3RowKey) = case3BEntry210.1 from rfl, case3PortBLookup210]
  decide +kernel
#print axioms case3PortValue71_0_4

theorem case3PortKey71_0_4 : decide (((71,⟨3,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem210)
#print axioms case3PortKey71_0_4

theorem case3PortValue71_0_5 : case3RowOk ((71,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : Case3RowKey) = case3BEntry211.1 from rfl, case3PortBLookup211]
  decide +kernel
#print axioms case3PortValue71_0_5

theorem case3PortKey71_0_5 : decide (((71,⟨3,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem211)
#print axioms case3PortKey71_0_5

theorem case3PortValue71_0_6 : case3RowOk ((71,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,0⟩ : Case3RowKey) = case3BEntry212.1 from rfl, case3PortBLookup212]
  decide +kernel
#print axioms case3PortValue71_0_6

theorem case3PortKey71_0_6 : decide (((71,⟨3,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem212)
#print axioms case3PortKey71_0_6

theorem case3PortValue71_0_7 : case3RowOk ((71,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,6,0⟩ : Case3RowKey) = case3BEntry221.1 from rfl, case3PortBLookup221]
  decide +kernel
#print axioms case3PortValue71_0_7

theorem case3PortKey71_0_7 : decide (((71,⟨3,1,1,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem221)
#print axioms case3PortKey71_0_7

theorem case3PortValues71Part0 : case3R71Part0.all case3RowOk = true := by
  simp only [case3R71Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue71_0_0, case3PortValue71_0_1, case3PortValue71_0_2, case3PortValue71_0_3, case3PortValue71_0_4, case3PortValue71_0_5, case3PortValue71_0_6, case3PortValue71_0_7]
#print axioms case3PortValues71Part0

theorem case3PortKeys71Part0 : case3R71Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R71Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey71_0_0, case3PortKey71_0_1, case3PortKey71_0_2, case3PortKey71_0_3, case3PortKey71_0_4, case3PortKey71_0_5, case3PortKey71_0_6, case3PortKey71_0_7, True.intro⟩
#print axioms case3PortKeys71Part0

theorem case3PortValue71_1_0 : case3RowOk ((71,⟨3,1,1,1,7,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,7,0⟩ : Case3RowKey) = case3BEntry227.1 from rfl, case3PortBLookup227]
  decide +kernel
#print axioms case3PortValue71_1_0

theorem case3PortKey71_1_0 : decide (((71,⟨3,1,1,1,7,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem227)
#print axioms case3PortKey71_1_0

theorem case3PortValue71_1_1 : case3RowOk ((71,⟨3,1,1,1,8,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,8,0⟩ : Case3RowKey) = case3BEntry233.1 from rfl, case3PortBLookup233]
  decide +kernel
#print axioms case3PortValue71_1_1

theorem case3PortKey71_1_1 : decide (((71,⟨3,1,1,1,8,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem233)
#print axioms case3PortKey71_1_1

theorem case3PortValue71_1_2 : case3RowOk ((71,⟨3,1,1,1,9,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,9,0⟩ : Case3RowKey) = case3BEntry244.1 from rfl, case3PortBLookup244]
  decide +kernel
#print axioms case3PortValue71_1_2

theorem case3PortKey71_1_2 : decide (((71,⟨3,1,1,1,9,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem244)
#print axioms case3PortKey71_1_2

theorem case3PortValue71_1_3 : case3RowOk ((71,⟨3,1,1,1,10,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,10,0⟩ : Case3RowKey) = case3BEntry257.1 from rfl, case3PortBLookup257]
  decide +kernel
#print axioms case3PortValue71_1_3

theorem case3PortKey71_1_3 : decide (((71,⟨3,1,1,1,10,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem257)
#print axioms case3PortKey71_1_3

theorem case3PortValue71_1_4 : case3RowOk ((71,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : Case3RowKey) = case3BEntry213.1 from rfl, case3PortBLookup213]
  decide +kernel
#print axioms case3PortValue71_1_4

theorem case3PortKey71_1_4 : decide (((71,⟨3,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem213)
#print axioms case3PortKey71_1_4

theorem case3PortValue71_1_5 : case3RowOk ((71,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : Case3RowKey) = case3BEntry214.1 from rfl, case3PortBLookup214]
  decide +kernel
#print axioms case3PortValue71_1_5

theorem case3PortKey71_1_5 : decide (((71,⟨3,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem214)
#print axioms case3PortKey71_1_5

theorem case3PortValue71_1_6 : case3RowOk ((71,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : Case3RowKey) = case3BEntry215.1 from rfl, case3PortBLookup215]
  decide +kernel
#print axioms case3PortValue71_1_6

theorem case3PortKey71_1_6 : decide (((71,⟨3,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem215)
#print axioms case3PortKey71_1_6

theorem case3PortValue71_1_7 : case3RowOk ((71,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,1⟩ : Case3RowKey) = case3BEntry216.1 from rfl, case3PortBLookup216]
  decide +kernel
#print axioms case3PortValue71_1_7

theorem case3PortKey71_1_7 : decide (((71,⟨3,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem216)
#print axioms case3PortKey71_1_7

theorem case3PortValues71Part1 : case3R71Part1.all case3RowOk = true := by
  simp only [case3R71Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue71_1_0, case3PortValue71_1_1, case3PortValue71_1_2, case3PortValue71_1_3, case3PortValue71_1_4, case3PortValue71_1_5, case3PortValue71_1_6, case3PortValue71_1_7]
#print axioms case3PortValues71Part1

theorem case3PortKeys71Part1 : case3R71Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R71Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey71_1_0, case3PortKey71_1_1, case3PortKey71_1_2, case3PortKey71_1_3, case3PortKey71_1_4, case3PortKey71_1_5, case3PortKey71_1_6, case3PortKey71_1_7, True.intro⟩
#print axioms case3PortKeys71Part1

theorem case3PortValue71_2_0 : case3RowOk ((71,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,1⟩ : Case3RowKey) = case3BEntry222.1 from rfl, case3PortBLookup222]
  decide +kernel
#print axioms case3PortValue71_2_0

theorem case3PortKey71_2_0 : decide (((71,⟨3,1,1,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem222)
#print axioms case3PortKey71_2_0

theorem case3PortValue71_2_1 : case3RowOk ((71,⟨3,1,1,1,5,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,1⟩ : Case3RowKey) = case3BEntry228.1 from rfl, case3PortBLookup228]
  decide +kernel
#print axioms case3PortValue71_2_1

theorem case3PortKey71_2_1 : decide (((71,⟨3,1,1,1,5,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem228)
#print axioms case3PortKey71_2_1

theorem case3PortValue71_2_2 : case3RowOk ((71,⟨3,1,1,1,6,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,6,1⟩ : Case3RowKey) = case3BEntry234.1 from rfl, case3PortBLookup234]
  decide +kernel
#print axioms case3PortValue71_2_2

theorem case3PortKey71_2_2 : decide (((71,⟨3,1,1,1,6,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem234)
#print axioms case3PortKey71_2_2

theorem case3PortValue71_2_3 : case3RowOk ((71,⟨3,1,1,1,7,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,7,1⟩ : Case3RowKey) = case3BEntry245.1 from rfl, case3PortBLookup245]
  decide +kernel
#print axioms case3PortValue71_2_3

theorem case3PortKey71_2_3 : decide (((71,⟨3,1,1,1,7,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem245)
#print axioms case3PortKey71_2_3

theorem case3PortValue71_2_4 : case3RowOk ((71,⟨3,1,1,1,8,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,8,1⟩ : Case3RowKey) = case3BEntry258.1 from rfl, case3PortBLookup258]
  decide +kernel
#print axioms case3PortValue71_2_4

theorem case3PortKey71_2_4 : decide (((71,⟨3,1,1,1,8,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem258)
#print axioms case3PortKey71_2_4

theorem case3PortValue71_2_5 : case3RowOk ((71,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : Case3RowKey) = case3BEntry217.1 from rfl, case3PortBLookup217]
  decide +kernel
#print axioms case3PortValue71_2_5

theorem case3PortKey71_2_5 : decide (((71,⟨3,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem217)
#print axioms case3PortKey71_2_5

theorem case3PortValue71_2_6 : case3RowOk ((71,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,2⟩ : Case3RowKey) = case3BEntry218.1 from rfl, case3PortBLookup218]
  decide +kernel
#print axioms case3PortValue71_2_6

theorem case3PortKey71_2_6 : decide (((71,⟨3,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem218)
#print axioms case3PortKey71_2_6

theorem case3PortValue71_2_7 : case3RowOk ((71,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,2⟩ : Case3RowKey) = case3BEntry223.1 from rfl, case3PortBLookup223]
  decide +kernel
#print axioms case3PortValue71_2_7

theorem case3PortKey71_2_7 : decide (((71,⟨3,1,1,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem223)
#print axioms case3PortKey71_2_7

theorem case3PortValues71Part2 : case3R71Part2.all case3RowOk = true := by
  simp only [case3R71Part2, List.all_cons, List.all_nil, Bool.true_and, case3PortValue71_2_0, case3PortValue71_2_1, case3PortValue71_2_2, case3PortValue71_2_3, case3PortValue71_2_4, case3PortValue71_2_5, case3PortValue71_2_6, case3PortValue71_2_7]
#print axioms case3PortValues71Part2

theorem case3PortKeys71Part2 : case3R71Part2.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R71Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey71_2_0, case3PortKey71_2_1, case3PortKey71_2_2, case3PortKey71_2_3, case3PortKey71_2_4, case3PortKey71_2_5, case3PortKey71_2_6, case3PortKey71_2_7, True.intro⟩
#print axioms case3PortKeys71Part2

theorem case3PortValue71_3_0 : case3RowOk ((71,⟨3,1,1,1,3,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,2⟩ : Case3RowKey) = case3BEntry229.1 from rfl, case3PortBLookup229]
  decide +kernel
#print axioms case3PortValue71_3_0

theorem case3PortKey71_3_0 : decide (((71,⟨3,1,1,1,3,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem229)
#print axioms case3PortKey71_3_0

theorem case3PortValue71_3_1 : case3RowOk ((71,⟨3,1,1,1,4,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,2⟩ : Case3RowKey) = case3BEntry235.1 from rfl, case3PortBLookup235]
  decide +kernel
#print axioms case3PortValue71_3_1

theorem case3PortKey71_3_1 : decide (((71,⟨3,1,1,1,4,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem235)
#print axioms case3PortKey71_3_1

theorem case3PortValue71_3_2 : case3RowOk ((71,⟨3,1,1,1,5,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,2⟩ : Case3RowKey) = case3BEntry246.1 from rfl, case3PortBLookup246]
  decide +kernel
#print axioms case3PortValue71_3_2

theorem case3PortKey71_3_2 : decide (((71,⟨3,1,1,1,5,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem246)
#print axioms case3PortKey71_3_2

theorem case3PortValue71_3_3 : case3RowOk ((71,⟨3,1,1,1,6,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,6,2⟩ : Case3RowKey) = case3BEntry259.1 from rfl, case3PortBLookup259]
  decide +kernel
#print axioms case3PortValue71_3_3

theorem case3PortKey71_3_3 : decide (((71,⟨3,1,1,1,6,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem259)
#print axioms case3PortKey71_3_3

theorem case3PortValue71_3_4 : case3RowOk ((71,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,3⟩ : Case3RowKey) = case3BEntry224.1 from rfl, case3PortBLookup224]
  decide +kernel
#print axioms case3PortValue71_3_4

theorem case3PortKey71_3_4 : decide (((71,⟨3,1,1,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem224)
#print axioms case3PortKey71_3_4

theorem case3PortValue71_3_5 : case3RowOk ((71,⟨3,1,1,1,1,3⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,3⟩ : Case3RowKey) = case3BEntry230.1 from rfl, case3PortBLookup230]
  decide +kernel
#print axioms case3PortValue71_3_5

theorem case3PortKey71_3_5 : decide (((71,⟨3,1,1,1,1,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem230)
#print axioms case3PortKey71_3_5

theorem case3PortValue71_3_6 : case3RowOk ((71,⟨3,1,1,1,2,3⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,3⟩ : Case3RowKey) = case3BEntry236.1 from rfl, case3PortBLookup236]
  decide +kernel
#print axioms case3PortValue71_3_6

theorem case3PortKey71_3_6 : decide (((71,⟨3,1,1,1,2,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem236)
#print axioms case3PortKey71_3_6

theorem case3PortValue71_3_7 : case3RowOk ((71,⟨3,1,1,1,3,3⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,3⟩ : Case3RowKey) = case3BEntry247.1 from rfl, case3PortBLookup247]
  decide +kernel
#print axioms case3PortValue71_3_7

theorem case3PortKey71_3_7 : decide (((71,⟨3,1,1,1,3,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem247)
#print axioms case3PortKey71_3_7

theorem case3PortValues71Part3 : case3R71Part3.all case3RowOk = true := by
  simp only [case3R71Part3, List.all_cons, List.all_nil, Bool.true_and, case3PortValue71_3_0, case3PortValue71_3_1, case3PortValue71_3_2, case3PortValue71_3_3, case3PortValue71_3_4, case3PortValue71_3_5, case3PortValue71_3_6, case3PortValue71_3_7]
#print axioms case3PortValues71Part3

theorem case3PortKeys71Part3 : case3R71Part3.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R71Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey71_3_0, case3PortKey71_3_1, case3PortKey71_3_2, case3PortKey71_3_3, case3PortKey71_3_4, case3PortKey71_3_5, case3PortKey71_3_6, case3PortKey71_3_7, True.intro⟩
#print axioms case3PortKeys71Part3

theorem case3PortValue71_4_0 : case3RowOk ((71,⟨3,1,1,1,4,3⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,3⟩ : Case3RowKey) = case3BEntry260.1 from rfl, case3PortBLookup260]
  decide +kernel
#print axioms case3PortValue71_4_0

theorem case3PortKey71_4_0 : decide (((71,⟨3,1,1,1,4,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem260)
#print axioms case3PortKey71_4_0

theorem case3PortValue71_4_1 : case3RowOk ((71,⟨3,1,1,1,0,4⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,4⟩ : Case3RowKey) = case3BEntry237.1 from rfl, case3PortBLookup237]
  decide +kernel
#print axioms case3PortValue71_4_1

theorem case3PortKey71_4_1 : decide (((71,⟨3,1,1,1,0,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem237)
#print axioms case3PortKey71_4_1

theorem case3PortValue71_4_2 : case3RowOk ((71,⟨3,1,1,1,1,4⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,4⟩ : Case3RowKey) = case3BEntry248.1 from rfl, case3PortBLookup248]
  decide +kernel
#print axioms case3PortValue71_4_2

theorem case3PortKey71_4_2 : decide (((71,⟨3,1,1,1,1,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem248)
#print axioms case3PortKey71_4_2

theorem case3PortValue71_4_3 : case3RowOk ((71,⟨3,1,1,1,2,4⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,4⟩ : Case3RowKey) = case3BEntry261.1 from rfl, case3PortBLookup261]
  decide +kernel
#print axioms case3PortValue71_4_3

theorem case3PortKey71_4_3 : decide (((71,⟨3,1,1,1,2,4⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem261)
#print axioms case3PortKey71_4_3

theorem case3PortValue71_4_4 : case3RowOk ((71,⟨3,1,1,1,0,5⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,5⟩ : Case3RowKey) = case3BEntry262.1 from rfl, case3PortBLookup262]
  decide +kernel
#print axioms case3PortValue71_4_4

theorem case3PortKey71_4_4 : decide (((71,⟨3,1,1,1,0,5⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem262)
#print axioms case3PortKey71_4_4

theorem case3PortValue71_4_5 : case3RowOk ((71,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,0⟩ : Case3RowKey) = case3BEntry238.1 from rfl, case3PortBLookup238]
  decide +kernel
#print axioms case3PortValue71_4_5

theorem case3PortKey71_4_5 : decide (((71,⟨3,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem238)
#print axioms case3PortKey71_4_5

theorem case3PortValue71_4_6 : case3RowOk ((71,⟨3,1,1,2,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,1,0⟩ : Case3RowKey) = case3BEntry239.1 from rfl, case3PortBLookup239]
  decide +kernel
#print axioms case3PortValue71_4_6

theorem case3PortKey71_4_6 : decide (((71,⟨3,1,1,2,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem239)
#print axioms case3PortKey71_4_6

theorem case3PortValue71_4_7 : case3RowOk ((71,⟨3,1,1,2,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,2,0⟩ : Case3RowKey) = case3BEntry249.1 from rfl, case3PortBLookup249]
  decide +kernel
#print axioms case3PortValue71_4_7

theorem case3PortKey71_4_7 : decide (((71,⟨3,1,1,2,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem249)
#print axioms case3PortKey71_4_7

theorem case3PortValues71Part4 : case3R71Part4.all case3RowOk = true := by
  simp only [case3R71Part4, List.all_cons, List.all_nil, Bool.true_and, case3PortValue71_4_0, case3PortValue71_4_1, case3PortValue71_4_2, case3PortValue71_4_3, case3PortValue71_4_4, case3PortValue71_4_5, case3PortValue71_4_6, case3PortValue71_4_7]
#print axioms case3PortValues71Part4

theorem case3PortKeys71Part4 : case3R71Part4.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R71Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey71_4_0, case3PortKey71_4_1, case3PortKey71_4_2, case3PortKey71_4_3, case3PortKey71_4_4, case3PortKey71_4_5, case3PortKey71_4_6, case3PortKey71_4_7, True.intro⟩
#print axioms case3PortKeys71Part4

theorem case3PortValue71_5_0 : case3RowOk ((71,⟨3,1,1,2,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,3,0⟩ : Case3RowKey) = case3BEntry250.1 from rfl, case3PortBLookup250]
  decide +kernel
#print axioms case3PortValue71_5_0

theorem case3PortKey71_5_0 : decide (((71,⟨3,1,1,2,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem250)
#print axioms case3PortKey71_5_0

theorem case3PortValue71_5_1 : case3RowOk ((71,⟨3,1,1,2,4,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,4,0⟩ : Case3RowKey) = case3BEntry263.1 from rfl, case3PortBLookup263]
  decide +kernel
#print axioms case3PortValue71_5_1

theorem case3PortKey71_5_1 : decide (((71,⟨3,1,1,2,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem263)
#print axioms case3PortKey71_5_1

theorem case3PortValue71_5_2 : case3RowOk ((71,⟨3,1,1,2,5,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,5,0⟩ : Case3RowKey) = case3BEntry264.1 from rfl, case3PortBLookup264]
  decide +kernel
#print axioms case3PortValue71_5_2

theorem case3PortKey71_5_2 : decide (((71,⟨3,1,1,2,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem264)
#print axioms case3PortKey71_5_2

theorem case3PortValue71_5_3 : case3RowOk ((71,⟨3,1,1,2,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,1⟩ : Case3RowKey) = case3BEntry251.1 from rfl, case3PortBLookup251]
  decide +kernel
#print axioms case3PortValue71_5_3

theorem case3PortKey71_5_3 : decide (((71,⟨3,1,1,2,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem251)
#print axioms case3PortKey71_5_3

theorem case3PortValue71_5_4 : case3RowOk ((71,⟨3,1,1,2,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,1,1⟩ : Case3RowKey) = case3BEntry252.1 from rfl, case3PortBLookup252]
  decide +kernel
#print axioms case3PortValue71_5_4

theorem case3PortKey71_5_4 : decide (((71,⟨3,1,1,2,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem252)
#print axioms case3PortKey71_5_4

theorem case3PortValue71_5_5 : case3RowOk ((71,⟨3,1,1,2,2,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,2,1⟩ : Case3RowKey) = case3BEntry265.1 from rfl, case3PortBLookup265]
  decide +kernel
#print axioms case3PortValue71_5_5

theorem case3PortKey71_5_5 : decide (((71,⟨3,1,1,2,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem265)
#print axioms case3PortKey71_5_5

theorem case3PortValue71_5_6 : case3RowOk ((71,⟨3,1,1,2,3,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,3,1⟩ : Case3RowKey) = case3BEntry266.1 from rfl, case3PortBLookup266]
  decide +kernel
#print axioms case3PortValue71_5_6

theorem case3PortKey71_5_6 : decide (((71,⟨3,1,1,2,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem266)
#print axioms case3PortKey71_5_6

theorem case3PortValue71_5_7 : case3RowOk ((71,⟨3,1,1,2,0,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,2⟩ : Case3RowKey) = case3BEntry267.1 from rfl, case3PortBLookup267]
  decide +kernel
#print axioms case3PortValue71_5_7

theorem case3PortKey71_5_7 : decide (((71,⟨3,1,1,2,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem267)
#print axioms case3PortKey71_5_7

theorem case3PortValues71Part5 : case3R71Part5.all case3RowOk = true := by
  simp only [case3R71Part5, List.all_cons, List.all_nil, Bool.true_and, case3PortValue71_5_0, case3PortValue71_5_1, case3PortValue71_5_2, case3PortValue71_5_3, case3PortValue71_5_4, case3PortValue71_5_5, case3PortValue71_5_6, case3PortValue71_5_7]
#print axioms case3PortValues71Part5

theorem case3PortKeys71Part5 : case3R71Part5.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R71Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey71_5_0, case3PortKey71_5_1, case3PortKey71_5_2, case3PortKey71_5_3, case3PortKey71_5_4, case3PortKey71_5_5, case3PortKey71_5_6, case3PortKey71_5_7, True.intro⟩
#print axioms case3PortKeys71Part5

theorem case3PortValue71_6_0 : case3RowOk ((71,⟨3,1,1,2,1,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,1,2⟩ : Case3RowKey) = case3BEntry268.1 from rfl, case3PortBLookup268]
  decide +kernel
#print axioms case3PortValue71_6_0

theorem case3PortKey71_6_0 : decide (((71,⟨3,1,1,2,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem268)
#print axioms case3PortKey71_6_0

theorem case3PortValue71_6_1 : case3RowOk ((71,⟨3,1,1,3,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,3,0,0⟩ : Case3RowKey) = case3BEntry269.1 from rfl, case3PortBLookup269]
  decide +kernel
#print axioms case3PortValue71_6_1

theorem case3PortKey71_6_1 : decide (((71,⟨3,1,1,3,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem269)
#print axioms case3PortKey71_6_1

theorem case3PortValue71_6_2 : case3RowOk ((71,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : Case3RowKey) = case3BEntry219.1 from rfl, case3PortBLookup219]
  decide +kernel
#print axioms case3PortValue71_6_2

theorem case3PortKey71_6_2 : decide (((71,⟨3,1,2,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem219)
#print axioms case3PortKey71_6_2

theorem case3PortValue71_6_3 : case3RowOk ((71,⟨3,1,2,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,0⟩ : Case3RowKey) = case3BEntry220.1 from rfl, case3PortBLookup220]
  decide +kernel
#print axioms case3PortValue71_6_3

theorem case3PortKey71_6_3 : decide (((71,⟨3,1,2,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem220)
#print axioms case3PortKey71_6_3

theorem case3PortValue71_6_4 : case3RowOk ((71,⟨3,1,2,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,2,0⟩ : Case3RowKey) = case3BEntry225.1 from rfl, case3PortBLookup225]
  decide +kernel
#print axioms case3PortValue71_6_4

theorem case3PortKey71_6_4 : decide (((71,⟨3,1,2,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem225)
#print axioms case3PortKey71_6_4

theorem case3PortValue71_6_5 : case3RowOk ((71,⟨3,1,2,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,3,0⟩ : Case3RowKey) = case3BEntry231.1 from rfl, case3PortBLookup231]
  decide +kernel
#print axioms case3PortValue71_6_5

theorem case3PortKey71_6_5 : decide (((71,⟨3,1,2,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem231)
#print axioms case3PortKey71_6_5

theorem case3PortValue71_6_6 : case3RowOk ((71,⟨3,1,2,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,4,0⟩ : Case3RowKey) = case3BEntry240.1 from rfl, case3PortBLookup240]
  decide +kernel
#print axioms case3PortValue71_6_6

theorem case3PortKey71_6_6 : decide (((71,⟨3,1,2,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem240)
#print axioms case3PortKey71_6_6

theorem case3PortValue71_6_7 : case3RowOk ((71,⟨3,1,2,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,5,0⟩ : Case3RowKey) = case3BEntry253.1 from rfl, case3PortBLookup253]
  decide +kernel
#print axioms case3PortValue71_6_7

theorem case3PortKey71_6_7 : decide (((71,⟨3,1,2,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem253)
#print axioms case3PortKey71_6_7

theorem case3PortValues71Part6 : case3R71Part6.all case3RowOk = true := by
  simp only [case3R71Part6, List.all_cons, List.all_nil, Bool.true_and, case3PortValue71_6_0, case3PortValue71_6_1, case3PortValue71_6_2, case3PortValue71_6_3, case3PortValue71_6_4, case3PortValue71_6_5, case3PortValue71_6_6, case3PortValue71_6_7]
#print axioms case3PortValues71Part6

theorem case3PortKeys71Part6 : case3R71Part6.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R71Part6, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey71_6_0, case3PortKey71_6_1, case3PortKey71_6_2, case3PortKey71_6_3, case3PortKey71_6_4, case3PortKey71_6_5, case3PortKey71_6_6, case3PortKey71_6_7, True.intro⟩
#print axioms case3PortKeys71Part6

theorem case3PortValue71_7_0 : case3RowOk ((71,⟨3,1,2,1,6,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,6,0⟩ : Case3RowKey) = case3BEntry270.1 from rfl, case3PortBLookup270]
  decide +kernel
#print axioms case3PortValue71_7_0

theorem case3PortKey71_7_0 : decide (((71,⟨3,1,2,1,6,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem270)
#print axioms case3PortKey71_7_0

theorem case3PortValue71_7_1 : case3RowOk ((71,⟨3,1,2,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,1⟩ : Case3RowKey) = case3BEntry226.1 from rfl, case3PortBLookup226]
  decide +kernel
#print axioms case3PortValue71_7_1

theorem case3PortKey71_7_1 : decide (((71,⟨3,1,2,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem226)
#print axioms case3PortKey71_7_1

theorem case3PortValue71_7_2 : case3RowOk ((71,⟨3,1,2,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,1⟩ : Case3RowKey) = case3BEntry232.1 from rfl, case3PortBLookup232]
  decide +kernel
#print axioms case3PortValue71_7_2

theorem case3PortKey71_7_2 : decide (((71,⟨3,1,2,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem232)
#print axioms case3PortKey71_7_2

theorem case3PortValue71_7_3 : case3RowOk ((71,⟨3,1,2,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,2,1⟩ : Case3RowKey) = case3BEntry241.1 from rfl, case3PortBLookup241]
  decide +kernel
#print axioms case3PortValue71_7_3

theorem case3PortKey71_7_3 : decide (((71,⟨3,1,2,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem241)
#print axioms case3PortKey71_7_3

theorem case3PortValue71_7_4 : case3RowOk ((71,⟨3,1,2,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,3,1⟩ : Case3RowKey) = case3BEntry254.1 from rfl, case3PortBLookup254]
  decide +kernel
#print axioms case3PortValue71_7_4

theorem case3PortKey71_7_4 : decide (((71,⟨3,1,2,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem254)
#print axioms case3PortKey71_7_4

theorem case3PortValue71_7_5 : case3RowOk ((71,⟨3,1,2,1,4,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,4,1⟩ : Case3RowKey) = case3BEntry271.1 from rfl, case3PortBLookup271]
  decide +kernel
#print axioms case3PortValue71_7_5

theorem case3PortKey71_7_5 : decide (((71,⟨3,1,2,1,4,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem271)
#print axioms case3PortKey71_7_5

theorem case3PortValue71_7_6 : case3RowOk ((71,⟨3,1,2,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,2⟩ : Case3RowKey) = case3BEntry242.1 from rfl, case3PortBLookup242]
  decide +kernel
#print axioms case3PortValue71_7_6

theorem case3PortKey71_7_6 : decide (((71,⟨3,1,2,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem242)
#print axioms case3PortKey71_7_6

theorem case3PortValue71_7_7 : case3RowOk ((71,⟨3,1,2,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,2⟩ : Case3RowKey) = case3BEntry255.1 from rfl, case3PortBLookup255]
  decide +kernel
#print axioms case3PortValue71_7_7

theorem case3PortKey71_7_7 : decide (((71,⟨3,1,2,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem255)
#print axioms case3PortKey71_7_7

theorem case3PortValues71Part7 : case3R71Part7.all case3RowOk = true := by
  simp only [case3R71Part7, List.all_cons, List.all_nil, Bool.true_and, case3PortValue71_7_0, case3PortValue71_7_1, case3PortValue71_7_2, case3PortValue71_7_3, case3PortValue71_7_4, case3PortValue71_7_5, case3PortValue71_7_6, case3PortValue71_7_7]
#print axioms case3PortValues71Part7

theorem case3PortKeys71Part7 : case3R71Part7.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R71Part7, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey71_7_0, case3PortKey71_7_1, case3PortKey71_7_2, case3PortKey71_7_3, case3PortKey71_7_4, case3PortKey71_7_5, case3PortKey71_7_6, case3PortKey71_7_7, True.intro⟩
#print axioms case3PortKeys71Part7

theorem case3PortValue71_8_0 : case3RowOk ((71,⟨3,1,2,1,2,2⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,2,2⟩ : Case3RowKey) = case3BEntry272.1 from rfl, case3PortBLookup272]
  decide +kernel
#print axioms case3PortValue71_8_0

theorem case3PortKey71_8_0 : decide (((71,⟨3,1,2,1,2,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem272)
#print axioms case3PortKey71_8_0

theorem case3PortValue71_8_1 : case3RowOk ((71,⟨3,1,2,1,0,3⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,3⟩ : Case3RowKey) = case3BEntry273.1 from rfl, case3PortBLookup273]
  decide +kernel
#print axioms case3PortValue71_8_1

theorem case3PortKey71_8_1 : decide (((71,⟨3,1,2,1,0,3⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem273)
#print axioms case3PortKey71_8_1

theorem case3PortValue71_8_2 : case3RowOk ((71,⟨3,1,3,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,0,0⟩ : Case3RowKey) = case3BEntry243.1 from rfl, case3PortBLookup243]
  decide +kernel
#print axioms case3PortValue71_8_2

theorem case3PortKey71_8_2 : decide (((71,⟨3,1,3,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem243)
#print axioms case3PortKey71_8_2

theorem case3PortValue71_8_3 : case3RowOk ((71,⟨3,1,3,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,1,0⟩ : Case3RowKey) = case3BEntry256.1 from rfl, case3PortBLookup256]
  decide +kernel
#print axioms case3PortValue71_8_3

theorem case3PortKey71_8_3 : decide (((71,⟨3,1,3,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem256)
#print axioms case3PortKey71_8_3

theorem case3PortValue71_8_4 : case3RowOk ((71,⟨3,1,3,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,2,0⟩ : Case3RowKey) = case3BEntry274.1 from rfl, case3PortBLookup274]
  decide +kernel
#print axioms case3PortValue71_8_4

theorem case3PortKey71_8_4 : decide (((71,⟨3,1,3,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem274)
#print axioms case3PortKey71_8_4

theorem case3PortValue71_8_5 : case3RowOk ((71,⟨3,1,3,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  unfold case3RowOk case3RowValue
  apply decide_eq_true
  rw [show (⟨3,1,3,1,0,1⟩ : Case3RowKey) = case3BEntry275.1 from rfl, case3PortBLookup275]
  decide +kernel
#print axioms case3PortValue71_8_5

theorem case3PortKey71_8_5 : decide (((71,⟨3,1,3,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem275)
#print axioms case3PortKey71_8_5

theorem case3PortValues71Part8 : case3R71Part8.all case3RowOk = true := by
  simp only [case3R71Part8, List.all_cons, List.all_nil, Bool.true_and, case3PortValue71_8_0, case3PortValue71_8_1, case3PortValue71_8_2, case3PortValue71_8_3, case3PortValue71_8_4, case3PortValue71_8_5]
#print axioms case3PortValues71Part8

theorem case3PortKeys71Part8 : case3R71Part8.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R71Part8, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey71_8_0, case3PortKey71_8_1, case3PortKey71_8_2, case3PortKey71_8_3, case3PortKey71_8_4, case3PortKey71_8_5, True.intro⟩
#print axioms case3PortKeys71Part8

theorem case3PortValues71 : case3R71.all case3RowOk = true := by
  simp only [case3R71, List.all_append, Bool.true_and, case3PortValues71Part0, case3PortValues71Part1, case3PortValues71Part2, case3PortValues71Part3, case3PortValues71Part4, case3PortValues71Part5, case3PortValues71Part6, case3PortValues71Part7, case3PortValues71Part8]
#print axioms case3PortValues71

theorem case3PortKeys71 : case3R71.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R71, List.all_append, Bool.true_and, case3PortKeys71Part0, case3PortKeys71Part1, case3PortKeys71Part2, case3PortKeys71Part3, case3PortKeys71Part4, case3PortKeys71Part5, case3PortKeys71Part6, case3PortKeys71Part7, case3PortKeys71Part8]
#print axioms case3PortKeys71

end Conjectures.Erdos.P931.FourThree
