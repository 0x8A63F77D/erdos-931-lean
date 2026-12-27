module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue84_0_0 : firstRowOk ((84,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry110.1)
    (firstLookupBlock firstBlockCache 84) = 0) = true
  rw [firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue84_0_0

theorem firstPortKey84_0_0 : decide (((84,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey84_0_0

theorem firstPortValue84_0_1 : firstRowOk ((84,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry111.1)
    (firstLookupBlock firstBlockCache 84) = 0) = true
  rw [firstPortBLookup111]
  decide +kernel
#print axioms firstPortValue84_0_1

theorem firstPortKey84_0_1 : decide (((84,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey84_0_1

theorem firstPortValue84_0_2 : firstRowOk ((84,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry112.1)
    (firstLookupBlock firstBlockCache 84) = 0) = true
  rw [firstPortBLookup112]
  decide +kernel
#print axioms firstPortValue84_0_2

theorem firstPortKey84_0_2 : decide (((84,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey84_0_2

theorem firstPortValue84_0_3 : firstRowOk ((84,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry113.1)
    (firstLookupBlock firstBlockCache 84) = 0) = true
  rw [firstPortBLookup113]
  decide +kernel
#print axioms firstPortValue84_0_3

theorem firstPortKey84_0_3 : decide (((84,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem113)
#print axioms firstPortKey84_0_3

theorem firstPortValue84_0_4 : firstRowOk ((84,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry114.1)
    (firstLookupBlock firstBlockCache 84) = 0) = true
  rw [firstPortBLookup114]
  decide +kernel
#print axioms firstPortValue84_0_4

theorem firstPortKey84_0_4 : decide (((84,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem114)
#print axioms firstPortKey84_0_4

theorem firstPortValue84_0_5 : firstRowOk ((84,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry118.1)
    (firstLookupBlock firstBlockCache 84) = 0) = true
  rw [firstPortBLookup118]
  decide +kernel
#print axioms firstPortValue84_0_5

theorem firstPortKey84_0_5 : decide (((84,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey84_0_5

theorem firstPortValue84_0_6 : firstRowOk ((84,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry119.1)
    (firstLookupBlock firstBlockCache 84) = 0) = true
  rw [firstPortBLookup119]
  decide +kernel
#print axioms firstPortValue84_0_6

theorem firstPortKey84_0_6 : decide (((84,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem119)
#print axioms firstPortKey84_0_6

theorem firstPortValue84_0_7 : firstRowOk ((84,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry120.1)
    (firstLookupBlock firstBlockCache 84) = 0) = true
  rw [firstPortBLookup120]
  decide +kernel
#print axioms firstPortValue84_0_7

theorem firstPortKey84_0_7 : decide (((84,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem120)
#print axioms firstPortKey84_0_7

theorem firstPortValues84Part0 : firstR84Part0.all firstRowOk = true := by
  simp only [firstR84Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue84_0_0, firstPortValue84_0_1, firstPortValue84_0_2, firstPortValue84_0_3, firstPortValue84_0_4, firstPortValue84_0_5, firstPortValue84_0_6, firstPortValue84_0_7]
#print axioms firstPortValues84Part0

theorem firstPortKeys84Part0 : firstR84Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR84Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey84_0_0, firstPortKey84_0_1, firstPortKey84_0_2, firstPortKey84_0_3, firstPortKey84_0_4, firstPortKey84_0_5, firstPortKey84_0_6, firstPortKey84_0_7, True.intro⟩
#print axioms firstPortKeys84Part0

theorem firstPortValue84_1_0 : firstRowOk ((84,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry124.1)
    (firstLookupBlock firstBlockCache 84) = 0) = true
  rw [firstPortBLookup124]
  decide +kernel
#print axioms firstPortValue84_1_0

theorem firstPortKey84_1_0 : decide (((84,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem124)
#print axioms firstPortKey84_1_0

theorem firstPortValues84Part1 : firstR84Part1.all firstRowOk = true := by
  simp only [firstR84Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue84_1_0]
#print axioms firstPortValues84Part1

theorem firstPortKeys84Part1 : firstR84Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR84Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey84_1_0, True.intro⟩
#print axioms firstPortKeys84Part1

theorem firstPortValues84 : firstR84.all firstRowOk = true := by
  simp only [firstR84, List.all_append, Bool.true_and, firstPortValues84Part0, firstPortValues84Part1]
#print axioms firstPortValues84

theorem firstPortKeys84 : firstR84.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR84, List.all_append, Bool.true_and, firstPortKeys84Part0, firstPortKeys84Part1]
#print axioms firstPortKeys84

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue85_0_0 : firstRowOk ((85,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry110.1)
    (firstLookupBlock firstBlockCache 85) = 0) = true
  rw [firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue85_0_0

theorem firstPortKey85_0_0 : decide (((85,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey85_0_0

theorem firstPortValue85_0_1 : firstRowOk ((85,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry111.1)
    (firstLookupBlock firstBlockCache 85) = 0) = true
  rw [firstPortBLookup111]
  decide +kernel
#print axioms firstPortValue85_0_1

theorem firstPortKey85_0_1 : decide (((85,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey85_0_1

theorem firstPortValue85_0_2 : firstRowOk ((85,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry112.1)
    (firstLookupBlock firstBlockCache 85) = 0) = true
  rw [firstPortBLookup112]
  decide +kernel
#print axioms firstPortValue85_0_2

theorem firstPortKey85_0_2 : decide (((85,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey85_0_2

theorem firstPortValue85_0_3 : firstRowOk ((85,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry118.1)
    (firstLookupBlock firstBlockCache 85) = 0) = true
  rw [firstPortBLookup118]
  decide +kernel
#print axioms firstPortValue85_0_3

theorem firstPortKey85_0_3 : decide (((85,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey85_0_3

theorem firstPortValue85_0_4 : firstRowOk ((85,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 85) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue85_0_4

theorem firstPortKey85_0_4 : decide (((85,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey85_0_4

theorem firstPortValues85Part0 : firstR85Part0.all firstRowOk = true := by
  simp only [firstR85Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue85_0_0, firstPortValue85_0_1, firstPortValue85_0_2, firstPortValue85_0_3, firstPortValue85_0_4]
#print axioms firstPortValues85Part0

theorem firstPortKeys85Part0 : firstR85Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR85Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey85_0_0, firstPortKey85_0_1, firstPortKey85_0_2, firstPortKey85_0_3, firstPortKey85_0_4, True.intro⟩
#print axioms firstPortKeys85Part0

theorem firstPortValues85 : firstR85.all firstRowOk = true := firstPortValues85Part0
#print axioms firstPortValues85

theorem firstPortKeys85 : firstR85.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys85Part0
#print axioms firstPortKeys85

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue86_0_0 : firstRowOk ((86,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry110.1)
    (firstLookupBlock firstBlockCache 86) = 0) = true
  rw [firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue86_0_0

theorem firstPortKey86_0_0 : decide (((86,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey86_0_0

theorem firstPortValue86_0_1 : firstRowOk ((86,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 86) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue86_0_1

theorem firstPortKey86_0_1 : decide (((86,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey86_0_1

theorem firstPortValue86_0_2 : firstRowOk ((86,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry155.1)
    (firstLookupBlock firstBlockCache 86) = 0) = true
  rw [firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue86_0_2

theorem firstPortKey86_0_2 : decide (((86,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey86_0_2

theorem firstPortValues86Part0 : firstR86Part0.all firstRowOk = true := by
  simp only [firstR86Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue86_0_0, firstPortValue86_0_1, firstPortValue86_0_2]
#print axioms firstPortValues86Part0

theorem firstPortKeys86Part0 : firstR86Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR86Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey86_0_0, firstPortKey86_0_1, firstPortKey86_0_2, True.intro⟩
#print axioms firstPortKeys86Part0

theorem firstPortValues86 : firstR86.all firstRowOk = true := firstPortValues86Part0
#print axioms firstPortValues86

theorem firstPortKeys86 : firstR86.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys86Part0
#print axioms firstPortKeys86

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue87_0_0 : firstRowOk ((87,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 87) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue87_0_0

theorem firstPortKey87_0_0 : decide (((87,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey87_0_0

theorem firstPortValue87_0_1 : firstRowOk ((87,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry155.1)
    (firstLookupBlock firstBlockCache 87) = 0) = true
  rw [firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue87_0_1

theorem firstPortKey87_0_1 : decide (((87,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey87_0_1

theorem firstPortValue87_0_2 : firstRowOk ((87,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry156.1)
    (firstLookupBlock firstBlockCache 87) = 0) = true
  rw [firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue87_0_2

theorem firstPortKey87_0_2 : decide (((87,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey87_0_2

theorem firstPortValue87_0_3 : firstRowOk ((87,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry157.1)
    (firstLookupBlock firstBlockCache 87) = 0) = true
  rw [firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue87_0_3

theorem firstPortKey87_0_3 : decide (((87,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey87_0_3

theorem firstPortValues87Part0 : firstR87Part0.all firstRowOk = true := by
  simp only [firstR87Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue87_0_0, firstPortValue87_0_1, firstPortValue87_0_2, firstPortValue87_0_3]
#print axioms firstPortValues87Part0

theorem firstPortKeys87Part0 : firstR87Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR87Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey87_0_0, firstPortKey87_0_1, firstPortKey87_0_2, firstPortKey87_0_3, True.intro⟩
#print axioms firstPortKeys87Part0

theorem firstPortValues87 : firstR87.all firstRowOk = true := firstPortValues87Part0
#print axioms firstPortValues87

theorem firstPortKeys87 : firstR87.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys87Part0
#print axioms firstPortKeys87

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue88_0_0 : firstRowOk ((88,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 88) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue88_0_0

theorem firstPortKey88_0_0 : decide (((88,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey88_0_0

theorem firstPortValue88_0_1 : firstRowOk ((88,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry155.1)
    (firstLookupBlock firstBlockCache 88) = 0) = true
  rw [firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue88_0_1

theorem firstPortKey88_0_1 : decide (((88,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey88_0_1

theorem firstPortValue88_0_2 : firstRowOk ((88,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry156.1)
    (firstLookupBlock firstBlockCache 88) = 0) = true
  rw [firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue88_0_2

theorem firstPortKey88_0_2 : decide (((88,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey88_0_2

theorem firstPortValue88_0_3 : firstRowOk ((88,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry159.1)
    (firstLookupBlock firstBlockCache 88) = 0) = true
  rw [firstPortBLookup159]
  decide +kernel
#print axioms firstPortValue88_0_3

theorem firstPortKey88_0_3 : decide (((88,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey88_0_3

theorem firstPortValue88_0_4 : firstRowOk ((88,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry157.1)
    (firstLookupBlock firstBlockCache 88) = 0) = true
  rw [firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue88_0_4

theorem firstPortKey88_0_4 : decide (((88,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey88_0_4

theorem firstPortValue88_0_5 : firstRowOk ((88,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry160.1)
    (firstLookupBlock firstBlockCache 88) = 0) = true
  rw [firstPortBLookup160]
  decide +kernel
#print axioms firstPortValue88_0_5

theorem firstPortKey88_0_5 : decide (((88,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey88_0_5

theorem firstPortValues88Part0 : firstR88Part0.all firstRowOk = true := by
  simp only [firstR88Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue88_0_0, firstPortValue88_0_1, firstPortValue88_0_2, firstPortValue88_0_3, firstPortValue88_0_4, firstPortValue88_0_5]
#print axioms firstPortValues88Part0

theorem firstPortKeys88Part0 : firstR88Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR88Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey88_0_0, firstPortKey88_0_1, firstPortKey88_0_2, firstPortKey88_0_3, firstPortKey88_0_4, firstPortKey88_0_5, True.intro⟩
#print axioms firstPortKeys88Part0

theorem firstPortValues88 : firstR88.all firstRowOk = true := firstPortValues88Part0
#print axioms firstPortValues88

theorem firstPortKeys88 : firstR88.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys88Part0
#print axioms firstPortKeys88

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue89_0_0 : firstRowOk ((89,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : FirstRowKey) = firstBEntry154.1 from rfl, firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue89_0_0

theorem firstPortKey89_0_0 : decide (((89,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey89_0_0

theorem firstPortValue89_0_1 : firstRowOk ((89,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : FirstRowKey) = firstBEntry155.1 from rfl, firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue89_0_1

theorem firstPortKey89_0_1 : decide (((89,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey89_0_1

theorem firstPortValue89_0_2 : firstRowOk ((89,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : FirstRowKey) = firstBEntry156.1 from rfl, firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue89_0_2

theorem firstPortKey89_0_2 : decide (((89,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey89_0_2

theorem firstPortValue89_0_3 : firstRowOk ((89,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : FirstRowKey) = firstBEntry159.1 from rfl, firstPortBLookup159]
  decide +kernel
#print axioms firstPortValue89_0_3

theorem firstPortKey89_0_3 : decide (((89,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey89_0_3

theorem firstPortValue89_0_4 : firstRowOk ((89,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : FirstRowKey) = firstBEntry162.1 from rfl, firstPortBLookup162]
  decide +kernel
#print axioms firstPortValue89_0_4

theorem firstPortKey89_0_4 : decide (((89,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey89_0_4

theorem firstPortValue89_0_5 : firstRowOk ((89,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : FirstRowKey) = firstBEntry157.1 from rfl, firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue89_0_5

theorem firstPortKey89_0_5 : decide (((89,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey89_0_5

theorem firstPortValue89_0_6 : firstRowOk ((89,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : FirstRowKey) = firstBEntry160.1 from rfl, firstPortBLookup160]
  decide +kernel
#print axioms firstPortValue89_0_6

theorem firstPortKey89_0_6 : decide (((89,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey89_0_6

theorem firstPortValue89_0_7 : firstRowOk ((89,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : FirstRowKey) = firstBEntry163.1 from rfl, firstPortBLookup163]
  decide +kernel
#print axioms firstPortValue89_0_7

theorem firstPortKey89_0_7 : decide (((89,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey89_0_7

theorem firstPortValues89Part0 : firstR89Part0.all firstRowOk = true := by
  simp only [firstR89Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue89_0_0, firstPortValue89_0_1, firstPortValue89_0_2, firstPortValue89_0_3, firstPortValue89_0_4, firstPortValue89_0_5, firstPortValue89_0_6, firstPortValue89_0_7]
#print axioms firstPortValues89Part0

theorem firstPortKeys89Part0 : firstR89Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR89Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey89_0_0, firstPortKey89_0_1, firstPortKey89_0_2, firstPortKey89_0_3, firstPortKey89_0_4, firstPortKey89_0_5, firstPortKey89_0_6, firstPortKey89_0_7, True.intro⟩
#print axioms firstPortKeys89Part0

theorem firstPortValue89_1_0 : firstRowOk ((89,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : FirstRowKey) = firstBEntry164.1 from rfl, firstPortBLookup164]
  decide +kernel
#print axioms firstPortValue89_1_0

theorem firstPortKey89_1_0 : decide (((89,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey89_1_0

theorem firstPortValues89Part1 : firstR89Part1.all firstRowOk = true := by
  simp only [firstR89Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue89_1_0]
#print axioms firstPortValues89Part1

theorem firstPortKeys89Part1 : firstR89Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR89Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey89_1_0, True.intro⟩
#print axioms firstPortKeys89Part1

theorem firstPortValues89 : firstR89.all firstRowOk = true := by
  simp only [firstR89, List.all_append, Bool.true_and, firstPortValues89Part0, firstPortValues89Part1]
#print axioms firstPortValues89

theorem firstPortKeys89 : firstR89.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR89, List.all_append, Bool.true_and, firstPortKeys89Part0, firstPortKeys89Part1]
#print axioms firstPortKeys89

end Conjectures.Erdos.P931.FourThree
