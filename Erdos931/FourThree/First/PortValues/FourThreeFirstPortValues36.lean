module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue36_0_0 : firstRowOk ((36,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry0.1)
    (firstLookupBlock firstBlockCache 36) = 0) = true
  rw [firstPortBLookup0]
  decide +kernel
#print axioms firstPortValue36_0_0

theorem firstPortKey36_0_0 : decide (((36,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey36_0_0

theorem firstPortValues36Part0 : firstR36Part0.all firstRowOk = true := by
  simp only [firstR36Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue36_0_0]
#print axioms firstPortValues36Part0

theorem firstPortKeys36Part0 : firstR36Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR36Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey36_0_0, True.intro⟩
#print axioms firstPortKeys36Part0

theorem firstPortValues36 : firstR36.all firstRowOk = true := firstPortValues36Part0
#print axioms firstPortValues36

theorem firstPortKeys36 : firstR36.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys36Part0
#print axioms firstPortKeys36

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues37 : firstR37.all firstRowOk = true := rfl
#print axioms firstPortValues37

theorem firstPortKeys37 : firstR37.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys37

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue38_0_0 : firstRowOk ((38,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 38) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue38_0_0

theorem firstPortKey38_0_0 : decide (((38,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey38_0_0

theorem firstPortValues38Part0 : firstR38Part0.all firstRowOk = true := by
  simp only [firstR38Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue38_0_0]
#print axioms firstPortValues38Part0

theorem firstPortKeys38Part0 : firstR38Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR38Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey38_0_0, True.intro⟩
#print axioms firstPortKeys38Part0

theorem firstPortValues38 : firstR38.all firstRowOk = true := firstPortValues38Part0
#print axioms firstPortValues38

theorem firstPortKeys38 : firstR38.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys38Part0
#print axioms firstPortKeys38

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue39_0_0 : firstRowOk ((39,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 39) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue39_0_0

theorem firstPortKey39_0_0 : decide (((39,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey39_0_0

theorem firstPortValue39_0_1 : firstRowOk ((39,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 39) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue39_0_1

theorem firstPortKey39_0_1 : decide (((39,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey39_0_1

theorem firstPortValues39Part0 : firstR39Part0.all firstRowOk = true := by
  simp only [firstR39Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue39_0_0, firstPortValue39_0_1]
#print axioms firstPortValues39Part0

theorem firstPortKeys39Part0 : firstR39Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR39Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey39_0_0, firstPortKey39_0_1, True.intro⟩
#print axioms firstPortKeys39Part0

theorem firstPortValues39 : firstR39.all firstRowOk = true := firstPortValues39Part0
#print axioms firstPortValues39

theorem firstPortKeys39 : firstR39.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys39Part0
#print axioms firstPortKeys39

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue40_0_0 : firstRowOk ((40,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 40) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue40_0_0

theorem firstPortKey40_0_0 : decide (((40,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey40_0_0

theorem firstPortValue40_0_1 : firstRowOk ((40,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 40) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue40_0_1

theorem firstPortKey40_0_1 : decide (((40,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey40_0_1

theorem firstPortValue40_0_2 : firstRowOk ((40,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 40) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue40_0_2

theorem firstPortKey40_0_2 : decide (((40,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey40_0_2

theorem firstPortValue40_0_3 : firstRowOk ((40,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 40) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue40_0_3

theorem firstPortKey40_0_3 : decide (((40,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey40_0_3

theorem firstPortValues40Part0 : firstR40Part0.all firstRowOk = true := by
  simp only [firstR40Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue40_0_0, firstPortValue40_0_1, firstPortValue40_0_2, firstPortValue40_0_3]
#print axioms firstPortValues40Part0

theorem firstPortKeys40Part0 : firstR40Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR40Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey40_0_0, firstPortKey40_0_1, firstPortKey40_0_2, firstPortKey40_0_3, True.intro⟩
#print axioms firstPortKeys40Part0

theorem firstPortValues40 : firstR40.all firstRowOk = true := firstPortValues40Part0
#print axioms firstPortValues40

theorem firstPortKeys40 : firstR40.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys40Part0
#print axioms firstPortKeys40

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue41_0_0 : firstRowOk ((41,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry44.1)
    (firstLookupBlock firstBlockCache 41) = 0) = true
  rw [firstPortBLookup44]
  decide +kernel
#print axioms firstPortValue41_0_0

theorem firstPortKey41_0_0 : decide (((41,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey41_0_0

theorem firstPortValue41_0_1 : firstRowOk ((41,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry45.1)
    (firstLookupBlock firstBlockCache 41) = 0) = true
  rw [firstPortBLookup45]
  decide +kernel
#print axioms firstPortValue41_0_1

theorem firstPortKey41_0_1 : decide (((41,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey41_0_1

theorem firstPortValue41_0_2 : firstRowOk ((41,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry46.1)
    (firstLookupBlock firstBlockCache 41) = 0) = true
  rw [firstPortBLookup46]
  decide +kernel
#print axioms firstPortValue41_0_2

theorem firstPortKey41_0_2 : decide (((41,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey41_0_2

theorem firstPortValue41_0_3 : firstRowOk ((41,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry49.1)
    (firstLookupBlock firstBlockCache 41) = 0) = true
  rw [firstPortBLookup49]
  decide +kernel
#print axioms firstPortValue41_0_3

theorem firstPortKey41_0_3 : decide (((41,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey41_0_3

theorem firstPortValue41_0_4 : firstRowOk ((41,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry47.1)
    (firstLookupBlock firstBlockCache 41) = 0) = true
  rw [firstPortBLookup47]
  decide +kernel
#print axioms firstPortValue41_0_4

theorem firstPortKey41_0_4 : decide (((41,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey41_0_4

theorem firstPortValue41_0_5 : firstRowOk ((41,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry50.1)
    (firstLookupBlock firstBlockCache 41) = 0) = true
  rw [firstPortBLookup50]
  decide +kernel
#print axioms firstPortValue41_0_5

theorem firstPortKey41_0_5 : decide (((41,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey41_0_5

theorem firstPortValues41Part0 : firstR41Part0.all firstRowOk = true := by
  simp only [firstR41Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue41_0_0, firstPortValue41_0_1, firstPortValue41_0_2, firstPortValue41_0_3, firstPortValue41_0_4, firstPortValue41_0_5]
#print axioms firstPortValues41Part0

theorem firstPortKeys41Part0 : firstR41Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR41Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey41_0_0, firstPortKey41_0_1, firstPortKey41_0_2, firstPortKey41_0_3, firstPortKey41_0_4, firstPortKey41_0_5, True.intro⟩
#print axioms firstPortKeys41Part0

theorem firstPortValues41 : firstR41.all firstRowOk = true := firstPortValues41Part0
#print axioms firstPortValues41

theorem firstPortKeys41 : firstR41.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys41Part0
#print axioms firstPortKeys41

end Conjectures.Erdos.P931.FourThree
