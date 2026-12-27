module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue42_0_0_batch :
    ((sparseRow (firstLookupBlock firstBlockCache 42) firstBEntry0.2) && (sparseRow (firstLookupBlock firstBlockCache 42) firstBEntry1.2)) = true := by decide +kernel

theorem firstPortValue42_0_0 : firstRowOk ((42,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 42 firstBEntry0 firstPortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue42_0_0_batch).1))
#print axioms firstPortValue42_0_0

theorem firstPortKey42_0_0 : decide (((42,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey42_0_0

theorem firstPortValue42_0_1 : firstRowOk ((42,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 42 firstBEntry1 firstPortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue42_0_0_batch).2))
#print axioms firstPortValue42_0_1

theorem firstPortKey42_0_1 : decide (((42,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey42_0_1

theorem firstPortValues42Part0 : firstR42Part0.all firstRowOk = true := by
  simp only [firstR42Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue42_0_0, firstPortValue42_0_1]
#print axioms firstPortValues42Part0

theorem firstPortKeys42Part0 : firstR42Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR42Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey42_0_0, firstPortKey42_0_1, True.intro⟩
#print axioms firstPortKeys42Part0

theorem firstPortValues42 : firstR42.all firstRowOk = true := firstPortValues42Part0
#print axioms firstPortValues42

theorem firstPortKeys42 : firstR42.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys42Part0
#print axioms firstPortKeys42

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues43 : firstR43.all firstRowOk = true := rfl
#print axioms firstPortValues43

theorem firstPortKeys43 : firstR43.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys43

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues44 : firstR44.all firstRowOk = true := rfl
#print axioms firstPortValues44

theorem firstPortKeys44 : firstR44.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys44

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues45 : firstR45.all firstRowOk = true := rfl
#print axioms firstPortValues45

theorem firstPortKeys45 : firstR45.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys45

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue46_0_0_batch :
    (sparseRow (firstLookupBlock firstBlockCache 46) firstBEntry44.2) = true := by decide +kernel

theorem firstPortValue46_0_0 : firstRowOk ((46,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 46 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero firstPortValue46_0_0_batch))
#print axioms firstPortValue46_0_0

theorem firstPortKey46_0_0 : decide (((46,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey46_0_0

theorem firstPortValues46Part0 : firstR46Part0.all firstRowOk = true := by
  simp only [firstR46Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue46_0_0]
#print axioms firstPortValues46Part0

theorem firstPortKeys46Part0 : firstR46Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR46Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey46_0_0, True.intro⟩
#print axioms firstPortKeys46Part0

theorem firstPortValues46 : firstR46.all firstRowOk = true := firstPortValues46Part0
#print axioms firstPortValues46

theorem firstPortKeys46 : firstR46.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys46Part0
#print axioms firstPortKeys46

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue47_0_0_batch :
    ((sparseRow (firstLookupBlock firstBlockCache 47) firstBEntry44.2) && (sparseRow (firstLookupBlock firstBlockCache 47) firstBEntry45.2)) = true := by decide +kernel

theorem firstPortValue47_0_0 : firstRowOk ((47,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 47 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue47_0_0_batch).1))
#print axioms firstPortValue47_0_0

theorem firstPortKey47_0_0 : decide (((47,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey47_0_0

theorem firstPortValue47_0_1 : firstRowOk ((47,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 47 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue47_0_0_batch).2))
#print axioms firstPortValue47_0_1

theorem firstPortKey47_0_1 : decide (((47,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey47_0_1

theorem firstPortValues47Part0 : firstR47Part0.all firstRowOk = true := by
  simp only [firstR47Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue47_0_0, firstPortValue47_0_1]
#print axioms firstPortValues47Part0

theorem firstPortKeys47Part0 : firstR47Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR47Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey47_0_0, firstPortKey47_0_1, True.intro⟩
#print axioms firstPortKeys47Part0

theorem firstPortValues47 : firstR47.all firstRowOk = true := firstPortValues47Part0
#print axioms firstPortValues47

theorem firstPortKeys47 : firstR47.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys47Part0
#print axioms firstPortKeys47

end Conjectures.Erdos.P931.FourThree
