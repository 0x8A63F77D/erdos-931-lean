module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue84_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 84) firstBEntry110.2) && (sparseRow (firstLookupBlock firstBlockCache 84) firstBEntry111.2)) && ((sparseRow (firstLookupBlock firstBlockCache 84) firstBEntry112.2) && (sparseRow (firstLookupBlock firstBlockCache 84) firstBEntry113.2))) && (((sparseRow (firstLookupBlock firstBlockCache 84) firstBEntry114.2) && (sparseRow (firstLookupBlock firstBlockCache 84) firstBEntry118.2)) && ((sparseRow (firstLookupBlock firstBlockCache 84) firstBEntry119.2) && (sparseRow (firstLookupBlock firstBlockCache 84) firstBEntry120.2)))) = true := by decide +kernel

theorem firstPortValue84_0_0 : firstRowOk ((84,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 84 firstBEntry110 firstPortBLookup110 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue84_0_0_batch).1).1).1))
#print axioms firstPortValue84_0_0

theorem firstPortKey84_0_0 : decide (((84,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey84_0_0

theorem firstPortValue84_0_1 : firstRowOk ((84,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 84 firstBEntry111 firstPortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue84_0_0_batch).1).1).2))
#print axioms firstPortValue84_0_1

theorem firstPortKey84_0_1 : decide (((84,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey84_0_1

theorem firstPortValue84_0_2 : firstRowOk ((84,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 84 firstBEntry112 firstPortBLookup112 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue84_0_0_batch).1).2).1))
#print axioms firstPortValue84_0_2

theorem firstPortKey84_0_2 : decide (((84,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey84_0_2

theorem firstPortValue84_0_3 : firstRowOk ((84,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 84 firstBEntry113 firstPortBLookup113 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue84_0_0_batch).1).2).2))
#print axioms firstPortValue84_0_3

theorem firstPortKey84_0_3 : decide (((84,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem113)
#print axioms firstPortKey84_0_3

theorem firstPortValue84_0_4 : firstRowOk ((84,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 84 firstBEntry114 firstPortBLookup114 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue84_0_0_batch).2).1).1))
#print axioms firstPortValue84_0_4

theorem firstPortKey84_0_4 : decide (((84,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem114)
#print axioms firstPortKey84_0_4

theorem firstPortValue84_0_5 : firstRowOk ((84,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 84 firstBEntry118 firstPortBLookup118 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue84_0_0_batch).2).1).2))
#print axioms firstPortValue84_0_5

theorem firstPortKey84_0_5 : decide (((84,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey84_0_5

theorem firstPortValue84_0_6 : firstRowOk ((84,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 84 firstBEntry119 firstPortBLookup119 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue84_0_0_batch).2).2).1))
#print axioms firstPortValue84_0_6

theorem firstPortKey84_0_6 : decide (((84,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem119)
#print axioms firstPortKey84_0_6

theorem firstPortValue84_0_7 : firstRowOk ((84,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 84 firstBEntry120 firstPortBLookup120 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue84_0_0_batch).2).2).2))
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

private theorem firstPortValue84_1_0_batch :
    (sparseRow (firstLookupBlock firstBlockCache 84) firstBEntry124.2) = true := by decide +kernel

theorem firstPortValue84_1_0 : firstRowOk ((84,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 84 firstBEntry124 firstPortBLookup124 (decide_eq_true (sparseRow_zero firstPortValue84_1_0_batch))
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

private theorem firstPortValue85_0_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 85) firstBEntry110.2) && (sparseRow (firstLookupBlock firstBlockCache 85) firstBEntry111.2)) && ((sparseRow (firstLookupBlock firstBlockCache 85) firstBEntry112.2) && ((sparseRow (firstLookupBlock firstBlockCache 85) firstBEntry118.2) && (sparseRow (firstLookupBlock firstBlockCache 85) firstBEntry154.2)))) = true := by decide +kernel

theorem firstPortValue85_0_0 : firstRowOk ((85,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 85 firstBEntry110 firstPortBLookup110 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue85_0_0_batch).1).1))
#print axioms firstPortValue85_0_0

theorem firstPortKey85_0_0 : decide (((85,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey85_0_0

theorem firstPortValue85_0_1 : firstRowOk ((85,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 85 firstBEntry111 firstPortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue85_0_0_batch).1).2))
#print axioms firstPortValue85_0_1

theorem firstPortKey85_0_1 : decide (((85,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey85_0_1

theorem firstPortValue85_0_2 : firstRowOk ((85,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 85 firstBEntry112 firstPortBLookup112 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue85_0_0_batch).2).1))
#print axioms firstPortValue85_0_2

theorem firstPortKey85_0_2 : decide (((85,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey85_0_2

theorem firstPortValue85_0_3 : firstRowOk ((85,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 85 firstBEntry118 firstPortBLookup118 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue85_0_0_batch).2).2).1))
#print axioms firstPortValue85_0_3

theorem firstPortKey85_0_3 : decide (((85,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey85_0_3

theorem firstPortValue85_0_4 : firstRowOk ((85,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 85 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue85_0_0_batch).2).2).2))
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

private theorem firstPortValue86_0_0_batch :
    ((sparseRow (firstLookupBlock firstBlockCache 86) firstBEntry110.2) && ((sparseRow (firstLookupBlock firstBlockCache 86) firstBEntry154.2) && (sparseRow (firstLookupBlock firstBlockCache 86) firstBEntry155.2))) = true := by decide +kernel

theorem firstPortValue86_0_0 : firstRowOk ((86,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 86 firstBEntry110 firstPortBLookup110 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue86_0_0_batch).1))
#print axioms firstPortValue86_0_0

theorem firstPortKey86_0_0 : decide (((86,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey86_0_0

theorem firstPortValue86_0_1 : firstRowOk ((86,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 86 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue86_0_0_batch).2).1))
#print axioms firstPortValue86_0_1

theorem firstPortKey86_0_1 : decide (((86,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey86_0_1

theorem firstPortValue86_0_2 : firstRowOk ((86,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 86 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue86_0_0_batch).2).2))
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

private theorem firstPortValue87_0_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 87) firstBEntry154.2) && (sparseRow (firstLookupBlock firstBlockCache 87) firstBEntry155.2)) && ((sparseRow (firstLookupBlock firstBlockCache 87) firstBEntry156.2) && (sparseRow (firstLookupBlock firstBlockCache 87) firstBEntry157.2))) = true := by decide +kernel

theorem firstPortValue87_0_0 : firstRowOk ((87,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 87 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue87_0_0_batch).1).1))
#print axioms firstPortValue87_0_0

theorem firstPortKey87_0_0 : decide (((87,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey87_0_0

theorem firstPortValue87_0_1 : firstRowOk ((87,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 87 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue87_0_0_batch).1).2))
#print axioms firstPortValue87_0_1

theorem firstPortKey87_0_1 : decide (((87,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey87_0_1

theorem firstPortValue87_0_2 : firstRowOk ((87,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 87 firstBEntry156 firstPortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue87_0_0_batch).2).1))
#print axioms firstPortValue87_0_2

theorem firstPortKey87_0_2 : decide (((87,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey87_0_2

theorem firstPortValue87_0_3 : firstRowOk ((87,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 87 firstBEntry157 firstPortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue87_0_0_batch).2).2))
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

private theorem firstPortValue88_0_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 88) firstBEntry154.2) && ((sparseRow (firstLookupBlock firstBlockCache 88) firstBEntry155.2) && (sparseRow (firstLookupBlock firstBlockCache 88) firstBEntry156.2))) && ((sparseRow (firstLookupBlock firstBlockCache 88) firstBEntry159.2) && ((sparseRow (firstLookupBlock firstBlockCache 88) firstBEntry157.2) && (sparseRow (firstLookupBlock firstBlockCache 88) firstBEntry160.2)))) = true := by decide +kernel

theorem firstPortValue88_0_0 : firstRowOk ((88,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 88 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue88_0_0_batch).1).1))
#print axioms firstPortValue88_0_0

theorem firstPortKey88_0_0 : decide (((88,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey88_0_0

theorem firstPortValue88_0_1 : firstRowOk ((88,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 88 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue88_0_0_batch).1).2).1))
#print axioms firstPortValue88_0_1

theorem firstPortKey88_0_1 : decide (((88,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey88_0_1

theorem firstPortValue88_0_2 : firstRowOk ((88,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 88 firstBEntry156 firstPortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue88_0_0_batch).1).2).2))
#print axioms firstPortValue88_0_2

theorem firstPortKey88_0_2 : decide (((88,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey88_0_2

theorem firstPortValue88_0_3 : firstRowOk ((88,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 88 firstBEntry159 firstPortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue88_0_0_batch).2).1))
#print axioms firstPortValue88_0_3

theorem firstPortKey88_0_3 : decide (((88,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey88_0_3

theorem firstPortValue88_0_4 : firstRowOk ((88,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 88 firstBEntry157 firstPortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue88_0_0_batch).2).2).1))
#print axioms firstPortValue88_0_4

theorem firstPortKey88_0_4 : decide (((88,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey88_0_4

theorem firstPortValue88_0_5 : firstRowOk ((88,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 88 firstBEntry160 firstPortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue88_0_0_batch).2).2).2))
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

private theorem firstPortValue89_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 89) firstBEntry154.2) && (sparseRow (firstLookupBlock firstBlockCache 89) firstBEntry155.2)) && ((sparseRow (firstLookupBlock firstBlockCache 89) firstBEntry156.2) && (sparseRow (firstLookupBlock firstBlockCache 89) firstBEntry159.2))) && (((sparseRow (firstLookupBlock firstBlockCache 89) firstBEntry162.2) && (sparseRow (firstLookupBlock firstBlockCache 89) firstBEntry157.2)) && ((sparseRow (firstLookupBlock firstBlockCache 89) firstBEntry160.2) && (sparseRow (firstLookupBlock firstBlockCache 89) firstBEntry163.2)))) = true := by decide +kernel

theorem firstPortValue89_0_0 : firstRowOk ((89,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 89 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue89_0_0_batch).1).1).1))
#print axioms firstPortValue89_0_0

theorem firstPortKey89_0_0 : decide (((89,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey89_0_0

theorem firstPortValue89_0_1 : firstRowOk ((89,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 89 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue89_0_0_batch).1).1).2))
#print axioms firstPortValue89_0_1

theorem firstPortKey89_0_1 : decide (((89,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey89_0_1

theorem firstPortValue89_0_2 : firstRowOk ((89,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 89 firstBEntry156 firstPortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue89_0_0_batch).1).2).1))
#print axioms firstPortValue89_0_2

theorem firstPortKey89_0_2 : decide (((89,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey89_0_2

theorem firstPortValue89_0_3 : firstRowOk ((89,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 89 firstBEntry159 firstPortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue89_0_0_batch).1).2).2))
#print axioms firstPortValue89_0_3

theorem firstPortKey89_0_3 : decide (((89,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey89_0_3

theorem firstPortValue89_0_4 : firstRowOk ((89,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 89 firstBEntry162 firstPortBLookup162 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue89_0_0_batch).2).1).1))
#print axioms firstPortValue89_0_4

theorem firstPortKey89_0_4 : decide (((89,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey89_0_4

theorem firstPortValue89_0_5 : firstRowOk ((89,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 89 firstBEntry157 firstPortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue89_0_0_batch).2).1).2))
#print axioms firstPortValue89_0_5

theorem firstPortKey89_0_5 : decide (((89,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey89_0_5

theorem firstPortValue89_0_6 : firstRowOk ((89,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 89 firstBEntry160 firstPortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue89_0_0_batch).2).2).1))
#print axioms firstPortValue89_0_6

theorem firstPortKey89_0_6 : decide (((89,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey89_0_6

theorem firstPortValue89_0_7 : firstRowOk ((89,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 89 firstBEntry163 firstPortBLookup163 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue89_0_0_batch).2).2).2))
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

private theorem firstPortValue89_1_0_batch :
    (sparseRow (firstLookupBlock firstBlockCache 89) firstBEntry164.2) = true := by decide +kernel

theorem firstPortValue89_1_0 : firstRowOk ((89,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 89 firstBEntry164 firstPortBLookup164 (decide_eq_true (sparseRow_zero firstPortValue89_1_0_batch))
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
