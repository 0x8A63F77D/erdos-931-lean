module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue34_0_0 : firstRowOk ((34,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 34) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue34_0_0

theorem firstPortKey34_0_0 : decide (((34,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey34_0_0

theorem firstPortValue34_0_1 : firstRowOk ((34,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 34) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue34_0_1

theorem firstPortKey34_0_1 : decide (((34,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey34_0_1

theorem firstPortValue34_0_2 : firstRowOk ((34,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 34) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue34_0_2

theorem firstPortKey34_0_2 : decide (((34,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey34_0_2

theorem firstPortValue34_0_3 : firstRowOk ((34,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry49.1)
    (firstLookupBlock firstBlockCache 34) = 0) = true
  rw [firstPortBLookup49]
  decide +kernel
#print axioms firstPortValue34_0_3

theorem firstPortKey34_0_3 : decide (((34,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey34_0_3

theorem firstPortValue34_0_4 : firstRowOk ((34,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry52.1)
    (firstLookupBlock firstBlockCache 34) = 0) = true
  rw [firstPortBLookup52]
  decide +kernel
#print axioms firstPortValue34_0_4

theorem firstPortKey34_0_4 : decide (((34,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey34_0_4

theorem firstPortValue34_0_5 : firstRowOk ((34,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 34) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue34_0_5

theorem firstPortKey34_0_5 : decide (((34,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey34_0_5

theorem firstPortValue34_0_6 : firstRowOk ((34,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry50.1)
    (firstLookupBlock firstBlockCache 34) = 0) = true
  rw [firstPortBLookup50]
  decide +kernel
#print axioms firstPortValue34_0_6

theorem firstPortKey34_0_6 : decide (((34,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey34_0_6

theorem firstPortValue34_0_7 : firstRowOk ((34,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry53.1)
    (firstLookupBlock firstBlockCache 34) = 0) = true
  rw [firstPortBLookup53]
  decide +kernel
#print axioms firstPortValue34_0_7

theorem firstPortKey34_0_7 : decide (((34,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey34_0_7

theorem firstPortValues34Part0 : firstR34Part0.all firstRowOk = true := by
  simp only [firstR34Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue34_0_0, firstPortValue34_0_1, firstPortValue34_0_2, firstPortValue34_0_3, firstPortValue34_0_4, firstPortValue34_0_5, firstPortValue34_0_6, firstPortValue34_0_7]
#print axioms firstPortValues34Part0

theorem firstPortKeys34Part0 : firstR34Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR34Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey34_0_0, firstPortKey34_0_1, firstPortKey34_0_2, firstPortKey34_0_3, firstPortKey34_0_4, firstPortKey34_0_5, firstPortKey34_0_6, firstPortKey34_0_7, True.intro⟩
#print axioms firstPortKeys34Part0

theorem firstPortValue34_1_0 : firstRowOk ((34,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry54.1)
    (firstLookupBlock firstBlockCache 34) = 0) = true
  rw [firstPortBLookup54]
  decide +kernel
#print axioms firstPortValue34_1_0

theorem firstPortKey34_1_0 : decide (((34,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey34_1_0

theorem firstPortValue34_1_1 : firstRowOk ((34,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry68.1)
    (firstLookupBlock firstBlockCache 34) = 0) = true
  rw [firstPortBLookup68]
  decide +kernel
#print axioms firstPortValue34_1_1

theorem firstPortKey34_1_1 : decide (((34,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem68)
#print axioms firstPortKey34_1_1

theorem firstPortValues34Part1 : firstR34Part1.all firstRowOk = true := by
  simp only [firstR34Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue34_1_0, firstPortValue34_1_1]
#print axioms firstPortValues34Part1

theorem firstPortKeys34Part1 : firstR34Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR34Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey34_1_0, firstPortKey34_1_1, True.intro⟩
#print axioms firstPortKeys34Part1

theorem firstPortValues34 : firstR34.all firstRowOk = true := by
  simp only [firstR34, List.all_append, Bool.true_and, firstPortValues34Part0, firstPortValues34Part1]
#print axioms firstPortValues34

theorem firstPortKeys34 : firstR34.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR34, List.all_append, Bool.true_and, firstPortKeys34Part0, firstPortKeys34Part1]
#print axioms firstPortKeys34

end Conjectures.Erdos.P931.FourThree
