module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue24_0_0 : firstRowOk ((24,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 24) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue24_0_0

theorem firstPortKey24_0_0 : decide (((24,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey24_0_0

theorem firstPortValue24_0_1 : firstRowOk ((24,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 24) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue24_0_1

theorem firstPortKey24_0_1 : decide (((24,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey24_0_1

theorem firstPortValue24_0_2 : firstRowOk ((24,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 24) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue24_0_2

theorem firstPortKey24_0_2 : decide (((24,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey24_0_2

theorem firstPortValue24_0_3 : firstRowOk ((24,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 24) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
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

theorem firstPortValue25_0_0 : firstRowOk ((25,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 25) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue25_0_0

theorem firstPortKey25_0_0 : decide (((25,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey25_0_0

theorem firstPortValue25_0_1 : firstRowOk ((25,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 25) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue25_0_1

theorem firstPortKey25_0_1 : decide (((25,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey25_0_1

theorem firstPortValue25_0_2 : firstRowOk ((25,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 25) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue25_0_2

theorem firstPortKey25_0_2 : decide (((25,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey25_0_2

theorem firstPortValue25_0_3 : firstRowOk ((25,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry49.1)
    (firstLookupBlock firstBlockCache 25) = 0) = true
  rw [firstPortBLookup49]
  decide +kernel
#print axioms firstPortValue25_0_3

theorem firstPortKey25_0_3 : decide (((25,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey25_0_3

theorem firstPortValue25_0_4 : firstRowOk ((25,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 25) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue25_0_4

theorem firstPortKey25_0_4 : decide (((25,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey25_0_4

theorem firstPortValue25_0_5 : firstRowOk ((25,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry50.1)
    (firstLookupBlock firstBlockCache 25) = 0) = true
  rw [firstPortBLookup50]
  decide +kernel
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

theorem firstPortValue26_0_0 : firstRowOk ((26,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 26) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue26_0_0

theorem firstPortKey26_0_0 : decide (((26,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey26_0_0

theorem firstPortValue26_0_1 : firstRowOk ((26,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 26) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue26_0_1

theorem firstPortKey26_0_1 : decide (((26,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey26_0_1

theorem firstPortValue26_0_2 : firstRowOk ((26,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 26) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue26_0_2

theorem firstPortKey26_0_2 : decide (((26,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey26_0_2

theorem firstPortValue26_0_3 : firstRowOk ((26,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry49.1)
    (firstLookupBlock firstBlockCache 26) = 0) = true
  rw [firstPortBLookup49]
  decide +kernel
#print axioms firstPortValue26_0_3

theorem firstPortKey26_0_3 : decide (((26,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey26_0_3

theorem firstPortValue26_0_4 : firstRowOk ((26,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry52.1)
    (firstLookupBlock firstBlockCache 26) = 0) = true
  rw [firstPortBLookup52]
  decide +kernel
#print axioms firstPortValue26_0_4

theorem firstPortKey26_0_4 : decide (((26,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey26_0_4

theorem firstPortValue26_0_5 : firstRowOk ((26,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 26) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue26_0_5

theorem firstPortKey26_0_5 : decide (((26,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey26_0_5

theorem firstPortValue26_0_6 : firstRowOk ((26,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry50.1)
    (firstLookupBlock firstBlockCache 26) = 0) = true
  rw [firstPortBLookup50]
  decide +kernel
#print axioms firstPortValue26_0_6

theorem firstPortKey26_0_6 : decide (((26,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey26_0_6

theorem firstPortValue26_0_7 : firstRowOk ((26,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry53.1)
    (firstLookupBlock firstBlockCache 26) = 0) = true
  rw [firstPortBLookup53]
  decide +kernel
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

theorem firstPortValue26_1_0 : firstRowOk ((26,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry54.1)
    (firstLookupBlock firstBlockCache 26) = 0) = true
  rw [firstPortBLookup54]
  decide +kernel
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

theorem firstPortValue27_0_0 : firstRowOk ((27,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 27) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue27_0_0

theorem firstPortKey27_0_0 : decide (((27,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey27_0_0

theorem firstPortValue27_0_1 : firstRowOk ((27,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 27) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue27_0_1

theorem firstPortKey27_0_1 : decide (((27,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey27_0_1

theorem firstPortValue27_0_2 : firstRowOk ((27,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 27) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue27_0_2

theorem firstPortKey27_0_2 : decide (((27,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey27_0_2

theorem firstPortValue27_0_3 : firstRowOk ((27,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry49.1)
    (firstLookupBlock firstBlockCache 27) = 0) = true
  rw [firstPortBLookup49]
  decide +kernel
#print axioms firstPortValue27_0_3

theorem firstPortKey27_0_3 : decide (((27,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey27_0_3

theorem firstPortValue27_0_4 : firstRowOk ((27,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry52.1)
    (firstLookupBlock firstBlockCache 27) = 0) = true
  rw [firstPortBLookup52]
  decide +kernel
#print axioms firstPortValue27_0_4

theorem firstPortKey27_0_4 : decide (((27,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey27_0_4

theorem firstPortValue27_0_5 : firstRowOk ((27,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry58.1)
    (firstLookupBlock firstBlockCache 27) = 0) = true
  rw [firstPortBLookup58]
  decide +kernel
#print axioms firstPortValue27_0_5

theorem firstPortKey27_0_5 : decide (((27,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem58)
#print axioms firstPortKey27_0_5

theorem firstPortValue27_0_6 : firstRowOk ((27,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 27) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue27_0_6

theorem firstPortKey27_0_6 : decide (((27,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey27_0_6

theorem firstPortValue27_0_7 : firstRowOk ((27,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry50.1)
    (firstLookupBlock firstBlockCache 27) = 0) = true
  rw [firstPortBLookup50]
  decide +kernel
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

theorem firstPortValue27_1_0 : firstRowOk ((27,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry53.1)
    (firstLookupBlock firstBlockCache 27) = 0) = true
  rw [firstPortBLookup53]
  decide +kernel
#print axioms firstPortValue27_1_0

theorem firstPortKey27_1_0 : decide (((27,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey27_1_0

theorem firstPortValue27_1_1 : firstRowOk ((27,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry59.1)
    (firstLookupBlock firstBlockCache 27) = 0) = true
  rw [firstPortBLookup59]
  decide +kernel
#print axioms firstPortValue27_1_1

theorem firstPortKey27_1_1 : decide (((27,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem59)
#print axioms firstPortKey27_1_1

theorem firstPortValue27_1_2 : firstRowOk ((27,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry54.1)
    (firstLookupBlock firstBlockCache 27) = 0) = true
  rw [firstPortBLookup54]
  decide +kernel
#print axioms firstPortValue27_1_2

theorem firstPortKey27_1_2 : decide (((27,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey27_1_2

theorem firstPortValue27_1_3 : firstRowOk ((27,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry60.1)
    (firstLookupBlock firstBlockCache 27) = 0) = true
  rw [firstPortBLookup60]
  decide +kernel
#print axioms firstPortValue27_1_3

theorem firstPortKey27_1_3 : decide (((27,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem60)
#print axioms firstPortKey27_1_3

theorem firstPortValue27_1_4 : firstRowOk ((27,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry68.1)
    (firstLookupBlock firstBlockCache 27) = 0) = true
  rw [firstPortBLookup68]
  decide +kernel
#print axioms firstPortValue27_1_4

theorem firstPortKey27_1_4 : decide (((27,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem68)
#print axioms firstPortKey27_1_4

theorem firstPortValue27_1_5 : firstRowOk ((27,⟨1,1,1,2,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry79.1)
    (firstLookupBlock firstBlockCache 27) = 0) = true
  rw [firstPortBLookup79]
  decide +kernel
#print axioms firstPortValue27_1_5

theorem firstPortKey27_1_5 : decide (((27,⟨1,1,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem79)
#print axioms firstPortKey27_1_5

theorem firstPortValue27_1_6 : firstRowOk ((27,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry48.1)
    (firstLookupBlock firstBlockCache 27) = 0) = true
  rw [firstPortBLookup48]
  decide +kernel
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

theorem firstPortValue28_0_0 : firstRowOk ((28,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry0.1)
    (firstLookupBlock firstBlockCache 28) = 0) = true
  rw [firstPortBLookup0]
  decide +kernel
#print axioms firstPortValue28_0_0

theorem firstPortKey28_0_0 : decide (((28,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey28_0_0

theorem firstPortValue28_0_1 : firstRowOk ((28,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry1.1)
    (firstLookupBlock firstBlockCache 28) = 0) = true
  rw [firstPortBLookup1]
  decide +kernel
#print axioms firstPortValue28_0_1

theorem firstPortKey28_0_1 : decide (((28,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey28_0_1

theorem firstPortValue28_0_2 : firstRowOk ((28,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry2.1)
    (firstLookupBlock firstBlockCache 28) = 0) = true
  rw [firstPortBLookup2]
  decide +kernel
#print axioms firstPortValue28_0_2

theorem firstPortKey28_0_2 : decide (((28,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem2)
#print axioms firstPortKey28_0_2

theorem firstPortValue28_0_3 : firstRowOk ((28,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry3.1)
    (firstLookupBlock firstBlockCache 28) = 0) = true
  rw [firstPortBLookup3]
  decide +kernel
#print axioms firstPortValue28_0_3

theorem firstPortKey28_0_3 : decide (((28,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem3)
#print axioms firstPortKey28_0_3

theorem firstPortValue28_0_4 : firstRowOk ((28,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry8.1)
    (firstLookupBlock firstBlockCache 28) = 0) = true
  rw [firstPortBLookup8]
  decide +kernel
#print axioms firstPortValue28_0_4

theorem firstPortKey28_0_4 : decide (((28,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem8)
#print axioms firstPortKey28_0_4

theorem firstPortValue28_0_5 : firstRowOk ((28,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry9.1)
    (firstLookupBlock firstBlockCache 28) = 0) = true
  rw [firstPortBLookup9]
  decide +kernel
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

theorem firstPortValue29_0_0 : firstRowOk ((29,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry0.1)
    (firstLookupBlock firstBlockCache 29) = 0) = true
  rw [firstPortBLookup0]
  decide +kernel
#print axioms firstPortValue29_0_0

theorem firstPortKey29_0_0 : decide (((29,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey29_0_0

theorem firstPortValue29_0_1 : firstRowOk ((29,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry1.1)
    (firstLookupBlock firstBlockCache 29) = 0) = true
  rw [firstPortBLookup1]
  decide +kernel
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
