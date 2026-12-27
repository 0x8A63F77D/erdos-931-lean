module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue24_0_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 24) firstBEntry44.2) && (sparseRow (firstLookupBlock firstBlockCache 24) firstBEntry45.2)) && ((sparseRow (firstLookupBlock firstBlockCache 24) firstBEntry46.2) && (sparseRow (firstLookupBlock firstBlockCache 24) firstBEntry47.2))) = true := by decide +kernel

theorem firstPortValue24_0_0 : firstRowOk ((24,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 24 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue24_0_0_batch).1).1))
#print axioms firstPortValue24_0_0

theorem firstPortKey24_0_0 : decide (((24,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey24_0_0

theorem firstPortValue24_0_1 : firstRowOk ((24,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 24 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue24_0_0_batch).1).2))
#print axioms firstPortValue24_0_1

theorem firstPortKey24_0_1 : decide (((24,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey24_0_1

theorem firstPortValue24_0_2 : firstRowOk ((24,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 24 firstBEntry46 firstPortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue24_0_0_batch).2).1))
#print axioms firstPortValue24_0_2

theorem firstPortKey24_0_2 : decide (((24,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey24_0_2

theorem firstPortValue24_0_3 : firstRowOk ((24,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 24 firstBEntry47 firstPortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue24_0_0_batch).2).2))
#print axioms firstPortValue24_0_3

theorem firstPortKey24_0_3 : decide (((24,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey24_0_3

theorem firstPortValues24Part0 : firstR24Part0.all firstRowOk = true := by
  simp only [firstR24Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue24_0_0, firstPortValue24_0_1, firstPortValue24_0_2, firstPortValue24_0_3]
#print axioms firstPortValues24Part0

theorem firstPortKeys24Part0 : firstR24Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR24Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey24_0_0, firstPortKey24_0_1, firstPortKey24_0_2, firstPortKey24_0_3, True.intro⟩
#print axioms firstPortKeys24Part0

theorem firstPortValues24 : firstR24.all firstRowOk = true := firstPortValues24Part0
#print axioms firstPortValues24

theorem firstPortKeys24 : firstR24.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys24Part0
#print axioms firstPortKeys24

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue25_0_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 25) firstBEntry44.2) && ((sparseRow (firstLookupBlock firstBlockCache 25) firstBEntry45.2) && (sparseRow (firstLookupBlock firstBlockCache 25) firstBEntry46.2))) && ((sparseRow (firstLookupBlock firstBlockCache 25) firstBEntry49.2) && ((sparseRow (firstLookupBlock firstBlockCache 25) firstBEntry47.2) && (sparseRow (firstLookupBlock firstBlockCache 25) firstBEntry50.2)))) = true := by decide +kernel

theorem firstPortValue25_0_0 : firstRowOk ((25,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 25 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue25_0_0_batch).1).1))
#print axioms firstPortValue25_0_0

theorem firstPortKey25_0_0 : decide (((25,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey25_0_0

theorem firstPortValue25_0_1 : firstRowOk ((25,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 25 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue25_0_0_batch).1).2).1))
#print axioms firstPortValue25_0_1

theorem firstPortKey25_0_1 : decide (((25,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey25_0_1

theorem firstPortValue25_0_2 : firstRowOk ((25,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 25 firstBEntry46 firstPortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue25_0_0_batch).1).2).2))
#print axioms firstPortValue25_0_2

theorem firstPortKey25_0_2 : decide (((25,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey25_0_2

theorem firstPortValue25_0_3 : firstRowOk ((25,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 25 firstBEntry49 firstPortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue25_0_0_batch).2).1))
#print axioms firstPortValue25_0_3

theorem firstPortKey25_0_3 : decide (((25,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey25_0_3

theorem firstPortValue25_0_4 : firstRowOk ((25,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 25 firstBEntry47 firstPortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue25_0_0_batch).2).2).1))
#print axioms firstPortValue25_0_4

theorem firstPortKey25_0_4 : decide (((25,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey25_0_4

theorem firstPortValue25_0_5 : firstRowOk ((25,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 25 firstBEntry50 firstPortBLookup50 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue25_0_0_batch).2).2).2))
#print axioms firstPortValue25_0_5

theorem firstPortKey25_0_5 : decide (((25,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey25_0_5

theorem firstPortValues25Part0 : firstR25Part0.all firstRowOk = true := by
  simp only [firstR25Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue25_0_0, firstPortValue25_0_1, firstPortValue25_0_2, firstPortValue25_0_3, firstPortValue25_0_4, firstPortValue25_0_5]
#print axioms firstPortValues25Part0

theorem firstPortKeys25Part0 : firstR25Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR25Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey25_0_0, firstPortKey25_0_1, firstPortKey25_0_2, firstPortKey25_0_3, firstPortKey25_0_4, firstPortKey25_0_5, True.intro⟩
#print axioms firstPortKeys25Part0

theorem firstPortValues25 : firstR25.all firstRowOk = true := firstPortValues25Part0
#print axioms firstPortValues25

theorem firstPortKeys25 : firstR25.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys25Part0
#print axioms firstPortKeys25

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue26_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 26) firstBEntry44.2) && (sparseRow (firstLookupBlock firstBlockCache 26) firstBEntry45.2)) && ((sparseRow (firstLookupBlock firstBlockCache 26) firstBEntry46.2) && (sparseRow (firstLookupBlock firstBlockCache 26) firstBEntry49.2))) && (((sparseRow (firstLookupBlock firstBlockCache 26) firstBEntry52.2) && (sparseRow (firstLookupBlock firstBlockCache 26) firstBEntry47.2)) && ((sparseRow (firstLookupBlock firstBlockCache 26) firstBEntry50.2) && (sparseRow (firstLookupBlock firstBlockCache 26) firstBEntry53.2)))) = true := by decide +kernel

theorem firstPortValue26_0_0 : firstRowOk ((26,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 26 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue26_0_0_batch).1).1).1))
#print axioms firstPortValue26_0_0

theorem firstPortKey26_0_0 : decide (((26,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey26_0_0

theorem firstPortValue26_0_1 : firstRowOk ((26,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 26 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue26_0_0_batch).1).1).2))
#print axioms firstPortValue26_0_1

theorem firstPortKey26_0_1 : decide (((26,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey26_0_1

theorem firstPortValue26_0_2 : firstRowOk ((26,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 26 firstBEntry46 firstPortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue26_0_0_batch).1).2).1))
#print axioms firstPortValue26_0_2

theorem firstPortKey26_0_2 : decide (((26,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey26_0_2

theorem firstPortValue26_0_3 : firstRowOk ((26,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 26 firstBEntry49 firstPortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue26_0_0_batch).1).2).2))
#print axioms firstPortValue26_0_3

theorem firstPortKey26_0_3 : decide (((26,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey26_0_3

theorem firstPortValue26_0_4 : firstRowOk ((26,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 26 firstBEntry52 firstPortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue26_0_0_batch).2).1).1))
#print axioms firstPortValue26_0_4

theorem firstPortKey26_0_4 : decide (((26,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey26_0_4

theorem firstPortValue26_0_5 : firstRowOk ((26,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 26 firstBEntry47 firstPortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue26_0_0_batch).2).1).2))
#print axioms firstPortValue26_0_5

theorem firstPortKey26_0_5 : decide (((26,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey26_0_5

theorem firstPortValue26_0_6 : firstRowOk ((26,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 26 firstBEntry50 firstPortBLookup50 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue26_0_0_batch).2).2).1))
#print axioms firstPortValue26_0_6

theorem firstPortKey26_0_6 : decide (((26,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey26_0_6

theorem firstPortValue26_0_7 : firstRowOk ((26,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 26 firstBEntry53 firstPortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue26_0_0_batch).2).2).2))
#print axioms firstPortValue26_0_7

theorem firstPortKey26_0_7 : decide (((26,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey26_0_7

theorem firstPortValues26Part0 : firstR26Part0.all firstRowOk = true := by
  simp only [firstR26Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue26_0_0, firstPortValue26_0_1, firstPortValue26_0_2, firstPortValue26_0_3, firstPortValue26_0_4, firstPortValue26_0_5, firstPortValue26_0_6, firstPortValue26_0_7]
#print axioms firstPortValues26Part0

theorem firstPortKeys26Part0 : firstR26Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR26Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey26_0_0, firstPortKey26_0_1, firstPortKey26_0_2, firstPortKey26_0_3, firstPortKey26_0_4, firstPortKey26_0_5, firstPortKey26_0_6, firstPortKey26_0_7, True.intro⟩
#print axioms firstPortKeys26Part0

private theorem firstPortValue26_1_0_batch :
    (sparseRow (firstLookupBlock firstBlockCache 26) firstBEntry54.2) = true := by decide +kernel

theorem firstPortValue26_1_0 : firstRowOk ((26,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 26 firstBEntry54 firstPortBLookup54 (decide_eq_true (sparseRow_zero firstPortValue26_1_0_batch))
#print axioms firstPortValue26_1_0

theorem firstPortKey26_1_0 : decide (((26,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey26_1_0

theorem firstPortValues26Part1 : firstR26Part1.all firstRowOk = true := by
  simp only [firstR26Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue26_1_0]
#print axioms firstPortValues26Part1

theorem firstPortKeys26Part1 : firstR26Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR26Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey26_1_0, True.intro⟩
#print axioms firstPortKeys26Part1

theorem firstPortValues26 : firstR26.all firstRowOk = true := by
  simp only [firstR26, List.all_append, Bool.true_and, firstPortValues26Part0, firstPortValues26Part1]
#print axioms firstPortValues26

theorem firstPortKeys26 : firstR26.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR26, List.all_append, Bool.true_and, firstPortKeys26Part0, firstPortKeys26Part1]
#print axioms firstPortKeys26

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue27_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 27) firstBEntry44.2) && (sparseRow (firstLookupBlock firstBlockCache 27) firstBEntry45.2)) && ((sparseRow (firstLookupBlock firstBlockCache 27) firstBEntry46.2) && (sparseRow (firstLookupBlock firstBlockCache 27) firstBEntry49.2))) && (((sparseRow (firstLookupBlock firstBlockCache 27) firstBEntry52.2) && (sparseRow (firstLookupBlock firstBlockCache 27) firstBEntry58.2)) && ((sparseRow (firstLookupBlock firstBlockCache 27) firstBEntry47.2) && (sparseRow (firstLookupBlock firstBlockCache 27) firstBEntry50.2)))) = true := by decide +kernel

theorem firstPortValue27_0_0 : firstRowOk ((27,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 27 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue27_0_0_batch).1).1).1))
#print axioms firstPortValue27_0_0

theorem firstPortKey27_0_0 : decide (((27,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey27_0_0

theorem firstPortValue27_0_1 : firstRowOk ((27,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 27 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue27_0_0_batch).1).1).2))
#print axioms firstPortValue27_0_1

theorem firstPortKey27_0_1 : decide (((27,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey27_0_1

theorem firstPortValue27_0_2 : firstRowOk ((27,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 27 firstBEntry46 firstPortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue27_0_0_batch).1).2).1))
#print axioms firstPortValue27_0_2

theorem firstPortKey27_0_2 : decide (((27,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey27_0_2

theorem firstPortValue27_0_3 : firstRowOk ((27,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 27 firstBEntry49 firstPortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue27_0_0_batch).1).2).2))
#print axioms firstPortValue27_0_3

theorem firstPortKey27_0_3 : decide (((27,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey27_0_3

theorem firstPortValue27_0_4 : firstRowOk ((27,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 27 firstBEntry52 firstPortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue27_0_0_batch).2).1).1))
#print axioms firstPortValue27_0_4

theorem firstPortKey27_0_4 : decide (((27,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey27_0_4

theorem firstPortValue27_0_5 : firstRowOk ((27,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 27 firstBEntry58 firstPortBLookup58 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue27_0_0_batch).2).1).2))
#print axioms firstPortValue27_0_5

theorem firstPortKey27_0_5 : decide (((27,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem58)
#print axioms firstPortKey27_0_5

theorem firstPortValue27_0_6 : firstRowOk ((27,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 27 firstBEntry47 firstPortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue27_0_0_batch).2).2).1))
#print axioms firstPortValue27_0_6

theorem firstPortKey27_0_6 : decide (((27,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey27_0_6

theorem firstPortValue27_0_7 : firstRowOk ((27,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 27 firstBEntry50 firstPortBLookup50 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue27_0_0_batch).2).2).2))
#print axioms firstPortValue27_0_7

theorem firstPortKey27_0_7 : decide (((27,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey27_0_7

theorem firstPortValues27Part0 : firstR27Part0.all firstRowOk = true := by
  simp only [firstR27Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue27_0_0, firstPortValue27_0_1, firstPortValue27_0_2, firstPortValue27_0_3, firstPortValue27_0_4, firstPortValue27_0_5, firstPortValue27_0_6, firstPortValue27_0_7]
#print axioms firstPortValues27Part0

theorem firstPortKeys27Part0 : firstR27Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR27Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey27_0_0, firstPortKey27_0_1, firstPortKey27_0_2, firstPortKey27_0_3, firstPortKey27_0_4, firstPortKey27_0_5, firstPortKey27_0_6, firstPortKey27_0_7, True.intro⟩
#print axioms firstPortKeys27Part0

private theorem firstPortValue27_1_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 27) firstBEntry53.2) && ((sparseRow (firstLookupBlock firstBlockCache 27) firstBEntry59.2) && (sparseRow (firstLookupBlock firstBlockCache 27) firstBEntry54.2))) && (((sparseRow (firstLookupBlock firstBlockCache 27) firstBEntry60.2) && (sparseRow (firstLookupBlock firstBlockCache 27) firstBEntry68.2)) && ((sparseRow (firstLookupBlock firstBlockCache 27) firstBEntry79.2) && (sparseRow (firstLookupBlock firstBlockCache 27) firstBEntry48.2)))) = true := by decide +kernel

theorem firstPortValue27_1_0 : firstRowOk ((27,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 27 firstBEntry53 firstPortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue27_1_0_batch).1).1))
#print axioms firstPortValue27_1_0

theorem firstPortKey27_1_0 : decide (((27,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey27_1_0

theorem firstPortValue27_1_1 : firstRowOk ((27,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 27 firstBEntry59 firstPortBLookup59 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue27_1_0_batch).1).2).1))
#print axioms firstPortValue27_1_1

theorem firstPortKey27_1_1 : decide (((27,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem59)
#print axioms firstPortKey27_1_1

theorem firstPortValue27_1_2 : firstRowOk ((27,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 27 firstBEntry54 firstPortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue27_1_0_batch).1).2).2))
#print axioms firstPortValue27_1_2

theorem firstPortKey27_1_2 : decide (((27,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey27_1_2

theorem firstPortValue27_1_3 : firstRowOk ((27,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 27 firstBEntry60 firstPortBLookup60 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue27_1_0_batch).2).1).1))
#print axioms firstPortValue27_1_3

theorem firstPortKey27_1_3 : decide (((27,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem60)
#print axioms firstPortKey27_1_3

theorem firstPortValue27_1_4 : firstRowOk ((27,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 27 firstBEntry68 firstPortBLookup68 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue27_1_0_batch).2).1).2))
#print axioms firstPortValue27_1_4

theorem firstPortKey27_1_4 : decide (((27,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem68)
#print axioms firstPortKey27_1_4

theorem firstPortValue27_1_5 : firstRowOk ((27,⟨1,1,1,2,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 27 firstBEntry79 firstPortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue27_1_0_batch).2).2).1))
#print axioms firstPortValue27_1_5

theorem firstPortKey27_1_5 : decide (((27,⟨1,1,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem79)
#print axioms firstPortKey27_1_5

theorem firstPortValue27_1_6 : firstRowOk ((27,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 27 firstBEntry48 firstPortBLookup48 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue27_1_0_batch).2).2).2))
#print axioms firstPortValue27_1_6

theorem firstPortKey27_1_6 : decide (((27,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey27_1_6

theorem firstPortValues27Part1 : firstR27Part1.all firstRowOk = true := by
  simp only [firstR27Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue27_1_0, firstPortValue27_1_1, firstPortValue27_1_2, firstPortValue27_1_3, firstPortValue27_1_4, firstPortValue27_1_5, firstPortValue27_1_6]
#print axioms firstPortValues27Part1

theorem firstPortKeys27Part1 : firstR27Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR27Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey27_1_0, firstPortKey27_1_1, firstPortKey27_1_2, firstPortKey27_1_3, firstPortKey27_1_4, firstPortKey27_1_5, firstPortKey27_1_6, True.intro⟩
#print axioms firstPortKeys27Part1

theorem firstPortValues27 : firstR27.all firstRowOk = true := by
  simp only [firstR27, List.all_append, Bool.true_and, firstPortValues27Part0, firstPortValues27Part1]
#print axioms firstPortValues27

theorem firstPortKeys27 : firstR27.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR27, List.all_append, Bool.true_and, firstPortKeys27Part0, firstPortKeys27Part1]
#print axioms firstPortKeys27

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue28_0_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 28) firstBEntry0.2) && ((sparseRow (firstLookupBlock firstBlockCache 28) firstBEntry1.2) && (sparseRow (firstLookupBlock firstBlockCache 28) firstBEntry2.2))) && ((sparseRow (firstLookupBlock firstBlockCache 28) firstBEntry3.2) && ((sparseRow (firstLookupBlock firstBlockCache 28) firstBEntry8.2) && (sparseRow (firstLookupBlock firstBlockCache 28) firstBEntry9.2)))) = true := by decide +kernel

theorem firstPortValue28_0_0 : firstRowOk ((28,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 28 firstBEntry0 firstPortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue28_0_0_batch).1).1))
#print axioms firstPortValue28_0_0

theorem firstPortKey28_0_0 : decide (((28,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey28_0_0

theorem firstPortValue28_0_1 : firstRowOk ((28,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 28 firstBEntry1 firstPortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue28_0_0_batch).1).2).1))
#print axioms firstPortValue28_0_1

theorem firstPortKey28_0_1 : decide (((28,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey28_0_1

theorem firstPortValue28_0_2 : firstRowOk ((28,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 28 firstBEntry2 firstPortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue28_0_0_batch).1).2).2))
#print axioms firstPortValue28_0_2

theorem firstPortKey28_0_2 : decide (((28,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem2)
#print axioms firstPortKey28_0_2

theorem firstPortValue28_0_3 : firstRowOk ((28,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 28 firstBEntry3 firstPortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue28_0_0_batch).2).1))
#print axioms firstPortValue28_0_3

theorem firstPortKey28_0_3 : decide (((28,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem3)
#print axioms firstPortKey28_0_3

theorem firstPortValue28_0_4 : firstRowOk ((28,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 28 firstBEntry8 firstPortBLookup8 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue28_0_0_batch).2).2).1))
#print axioms firstPortValue28_0_4

theorem firstPortKey28_0_4 : decide (((28,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem8)
#print axioms firstPortKey28_0_4

theorem firstPortValue28_0_5 : firstRowOk ((28,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 28 firstBEntry9 firstPortBLookup9 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue28_0_0_batch).2).2).2))
#print axioms firstPortValue28_0_5

theorem firstPortKey28_0_5 : decide (((28,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem9)
#print axioms firstPortKey28_0_5

theorem firstPortValues28Part0 : firstR28Part0.all firstRowOk = true := by
  simp only [firstR28Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue28_0_0, firstPortValue28_0_1, firstPortValue28_0_2, firstPortValue28_0_3, firstPortValue28_0_4, firstPortValue28_0_5]
#print axioms firstPortValues28Part0

theorem firstPortKeys28Part0 : firstR28Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR28Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey28_0_0, firstPortKey28_0_1, firstPortKey28_0_2, firstPortKey28_0_3, firstPortKey28_0_4, firstPortKey28_0_5, True.intro⟩
#print axioms firstPortKeys28Part0

theorem firstPortValues28 : firstR28.all firstRowOk = true := firstPortValues28Part0
#print axioms firstPortValues28

theorem firstPortKeys28 : firstR28.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys28Part0
#print axioms firstPortKeys28

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue29_0_0_batch :
    ((sparseRow (firstLookupBlock firstBlockCache 29) firstBEntry0.2) && (sparseRow (firstLookupBlock firstBlockCache 29) firstBEntry1.2)) = true := by decide +kernel

theorem firstPortValue29_0_0 : firstRowOk ((29,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 29 firstBEntry0 firstPortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue29_0_0_batch).1))
#print axioms firstPortValue29_0_0

theorem firstPortKey29_0_0 : decide (((29,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey29_0_0

theorem firstPortValue29_0_1 : firstRowOk ((29,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 29 firstBEntry1 firstPortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue29_0_0_batch).2))
#print axioms firstPortValue29_0_1

theorem firstPortKey29_0_1 : decide (((29,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey29_0_1

theorem firstPortValues29Part0 : firstR29Part0.all firstRowOk = true := by
  simp only [firstR29Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue29_0_0, firstPortValue29_0_1]
#print axioms firstPortValues29Part0

theorem firstPortKeys29Part0 : firstR29Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR29Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey29_0_0, firstPortKey29_0_1, True.intro⟩
#print axioms firstPortKeys29Part0

theorem firstPortValues29 : firstR29.all firstRowOk = true := firstPortValues29Part0
#print axioms firstPortValues29

theorem firstPortKeys29 : firstR29.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys29Part0
#print axioms firstPortKeys29

end Conjectures.Erdos.P931.FourThree
