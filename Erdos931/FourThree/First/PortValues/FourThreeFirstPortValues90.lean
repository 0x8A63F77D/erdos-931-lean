module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue90_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 90) firstBEntry154.2) && (sparseRow (firstLookupBlock firstBlockCache 90) firstBEntry155.2)) && ((sparseRow (firstLookupBlock firstBlockCache 90) firstBEntry156.2) && (sparseRow (firstLookupBlock firstBlockCache 90) firstBEntry159.2))) && (((sparseRow (firstLookupBlock firstBlockCache 90) firstBEntry162.2) && (sparseRow (firstLookupBlock firstBlockCache 90) firstBEntry168.2)) && ((sparseRow (firstLookupBlock firstBlockCache 90) firstBEntry157.2) && (sparseRow (firstLookupBlock firstBlockCache 90) firstBEntry160.2)))) = true := by decide +kernel

theorem firstPortValue90_0_0 : firstRowOk ((90,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 90 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue90_0_0_batch).1).1).1))
#print axioms firstPortValue90_0_0

theorem firstPortKey90_0_0 : decide (((90,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey90_0_0

theorem firstPortValue90_0_1 : firstRowOk ((90,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 90 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue90_0_0_batch).1).1).2))
#print axioms firstPortValue90_0_1

theorem firstPortKey90_0_1 : decide (((90,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey90_0_1

theorem firstPortValue90_0_2 : firstRowOk ((90,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 90 firstBEntry156 firstPortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue90_0_0_batch).1).2).1))
#print axioms firstPortValue90_0_2

theorem firstPortKey90_0_2 : decide (((90,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey90_0_2

theorem firstPortValue90_0_3 : firstRowOk ((90,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 90 firstBEntry159 firstPortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue90_0_0_batch).1).2).2))
#print axioms firstPortValue90_0_3

theorem firstPortKey90_0_3 : decide (((90,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey90_0_3

theorem firstPortValue90_0_4 : firstRowOk ((90,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 90 firstBEntry162 firstPortBLookup162 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue90_0_0_batch).2).1).1))
#print axioms firstPortValue90_0_4

theorem firstPortKey90_0_4 : decide (((90,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey90_0_4

theorem firstPortValue90_0_5 : firstRowOk ((90,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 90 firstBEntry168 firstPortBLookup168 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue90_0_0_batch).2).1).2))
#print axioms firstPortValue90_0_5

theorem firstPortKey90_0_5 : decide (((90,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem168)
#print axioms firstPortKey90_0_5

theorem firstPortValue90_0_6 : firstRowOk ((90,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 90 firstBEntry157 firstPortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue90_0_0_batch).2).2).1))
#print axioms firstPortValue90_0_6

theorem firstPortKey90_0_6 : decide (((90,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey90_0_6

theorem firstPortValue90_0_7 : firstRowOk ((90,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 90 firstBEntry160 firstPortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue90_0_0_batch).2).2).2))
#print axioms firstPortValue90_0_7

theorem firstPortKey90_0_7 : decide (((90,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey90_0_7

theorem firstPortValues90Part0 : firstR90Part0.all firstRowOk = true := by
  simp only [firstR90Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue90_0_0, firstPortValue90_0_1, firstPortValue90_0_2, firstPortValue90_0_3, firstPortValue90_0_4, firstPortValue90_0_5, firstPortValue90_0_6, firstPortValue90_0_7]
#print axioms firstPortValues90Part0

theorem firstPortKeys90Part0 : firstR90Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR90Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey90_0_0, firstPortKey90_0_1, firstPortKey90_0_2, firstPortKey90_0_3, firstPortKey90_0_4, firstPortKey90_0_5, firstPortKey90_0_6, firstPortKey90_0_7, True.intro⟩
#print axioms firstPortKeys90Part0

private theorem firstPortValue90_1_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 90) firstBEntry163.2) && ((sparseRow (firstLookupBlock firstBlockCache 90) firstBEntry169.2) && (sparseRow (firstLookupBlock firstBlockCache 90) firstBEntry164.2))) && (((sparseRow (firstLookupBlock firstBlockCache 90) firstBEntry170.2) && (sparseRow (firstLookupBlock firstBlockCache 90) firstBEntry178.2)) && ((sparseRow (firstLookupBlock firstBlockCache 90) firstBEntry189.2) && (sparseRow (firstLookupBlock firstBlockCache 90) firstBEntry158.2)))) = true := by decide +kernel

theorem firstPortValue90_1_0 : firstRowOk ((90,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 90 firstBEntry163 firstPortBLookup163 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue90_1_0_batch).1).1))
#print axioms firstPortValue90_1_0

theorem firstPortKey90_1_0 : decide (((90,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey90_1_0

theorem firstPortValue90_1_1 : firstRowOk ((90,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 90 firstBEntry169 firstPortBLookup169 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue90_1_0_batch).1).2).1))
#print axioms firstPortValue90_1_1

theorem firstPortKey90_1_1 : decide (((90,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem169)
#print axioms firstPortKey90_1_1

theorem firstPortValue90_1_2 : firstRowOk ((90,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 90 firstBEntry164 firstPortBLookup164 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue90_1_0_batch).1).2).2))
#print axioms firstPortValue90_1_2

theorem firstPortKey90_1_2 : decide (((90,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey90_1_2

theorem firstPortValue90_1_3 : firstRowOk ((90,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 90 firstBEntry170 firstPortBLookup170 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue90_1_0_batch).2).1).1))
#print axioms firstPortValue90_1_3

theorem firstPortKey90_1_3 : decide (((90,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem170)
#print axioms firstPortKey90_1_3

theorem firstPortValue90_1_4 : firstRowOk ((90,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 90 firstBEntry178 firstPortBLookup178 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue90_1_0_batch).2).1).2))
#print axioms firstPortValue90_1_4

theorem firstPortKey90_1_4 : decide (((90,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem178)
#print axioms firstPortKey90_1_4

theorem firstPortValue90_1_5 : firstRowOk ((90,⟨3,1,1,2,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 90 firstBEntry189 firstPortBLookup189 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue90_1_0_batch).2).2).1))
#print axioms firstPortValue90_1_5

theorem firstPortKey90_1_5 : decide (((90,⟨3,1,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem189)
#print axioms firstPortKey90_1_5

theorem firstPortValue90_1_6 : firstRowOk ((90,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 90 firstBEntry158 firstPortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue90_1_0_batch).2).2).2))
#print axioms firstPortValue90_1_6

theorem firstPortKey90_1_6 : decide (((90,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey90_1_6

theorem firstPortValues90Part1 : firstR90Part1.all firstRowOk = true := by
  simp only [firstR90Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue90_1_0, firstPortValue90_1_1, firstPortValue90_1_2, firstPortValue90_1_3, firstPortValue90_1_4, firstPortValue90_1_5, firstPortValue90_1_6]
#print axioms firstPortValues90Part1

theorem firstPortKeys90Part1 : firstR90Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR90Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey90_1_0, firstPortKey90_1_1, firstPortKey90_1_2, firstPortKey90_1_3, firstPortKey90_1_4, firstPortKey90_1_5, firstPortKey90_1_6, True.intro⟩
#print axioms firstPortKeys90Part1

theorem firstPortValues90 : firstR90.all firstRowOk = true := by
  simp only [firstR90, List.all_append, Bool.true_and, firstPortValues90Part0, firstPortValues90Part1]
#print axioms firstPortValues90

theorem firstPortKeys90 : firstR90.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR90, List.all_append, Bool.true_and, firstPortKeys90Part0, firstPortKeys90Part1]
#print axioms firstPortKeys90

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue91_0_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 91) firstBEntry110.2) && ((sparseRow (firstLookupBlock firstBlockCache 91) firstBEntry111.2) && (sparseRow (firstLookupBlock firstBlockCache 91) firstBEntry112.2))) && ((sparseRow (firstLookupBlock firstBlockCache 91) firstBEntry113.2) && ((sparseRow (firstLookupBlock firstBlockCache 91) firstBEntry118.2) && (sparseRow (firstLookupBlock firstBlockCache 91) firstBEntry119.2)))) = true := by decide +kernel

theorem firstPortValue91_0_0 : firstRowOk ((91,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 91 firstBEntry110 firstPortBLookup110 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue91_0_0_batch).1).1))
#print axioms firstPortValue91_0_0

theorem firstPortKey91_0_0 : decide (((91,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey91_0_0

theorem firstPortValue91_0_1 : firstRowOk ((91,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 91 firstBEntry111 firstPortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue91_0_0_batch).1).2).1))
#print axioms firstPortValue91_0_1

theorem firstPortKey91_0_1 : decide (((91,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey91_0_1

theorem firstPortValue91_0_2 : firstRowOk ((91,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 91 firstBEntry112 firstPortBLookup112 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue91_0_0_batch).1).2).2))
#print axioms firstPortValue91_0_2

theorem firstPortKey91_0_2 : decide (((91,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey91_0_2

theorem firstPortValue91_0_3 : firstRowOk ((91,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 91 firstBEntry113 firstPortBLookup113 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue91_0_0_batch).2).1))
#print axioms firstPortValue91_0_3

theorem firstPortKey91_0_3 : decide (((91,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem113)
#print axioms firstPortKey91_0_3

theorem firstPortValue91_0_4 : firstRowOk ((91,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 91 firstBEntry118 firstPortBLookup118 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue91_0_0_batch).2).2).1))
#print axioms firstPortValue91_0_4

theorem firstPortKey91_0_4 : decide (((91,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey91_0_4

theorem firstPortValue91_0_5 : firstRowOk ((91,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 91 firstBEntry119 firstPortBLookup119 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue91_0_0_batch).2).2).2))
#print axioms firstPortValue91_0_5

theorem firstPortKey91_0_5 : decide (((91,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem119)
#print axioms firstPortKey91_0_5

theorem firstPortValues91Part0 : firstR91Part0.all firstRowOk = true := by
  simp only [firstR91Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue91_0_0, firstPortValue91_0_1, firstPortValue91_0_2, firstPortValue91_0_3, firstPortValue91_0_4, firstPortValue91_0_5]
#print axioms firstPortValues91Part0

theorem firstPortKeys91Part0 : firstR91Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR91Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey91_0_0, firstPortKey91_0_1, firstPortKey91_0_2, firstPortKey91_0_3, firstPortKey91_0_4, firstPortKey91_0_5, True.intro⟩
#print axioms firstPortKeys91Part0

theorem firstPortValues91 : firstR91.all firstRowOk = true := firstPortValues91Part0
#print axioms firstPortValues91

theorem firstPortKeys91 : firstR91.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys91Part0
#print axioms firstPortKeys91

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue92_0_0_batch :
    ((sparseRow (firstLookupBlock firstBlockCache 92) firstBEntry110.2) && (sparseRow (firstLookupBlock firstBlockCache 92) firstBEntry111.2)) = true := by decide +kernel

theorem firstPortValue92_0_0 : firstRowOk ((92,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 92 firstBEntry110 firstPortBLookup110 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue92_0_0_batch).1))
#print axioms firstPortValue92_0_0

theorem firstPortKey92_0_0 : decide (((92,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey92_0_0

theorem firstPortValue92_0_1 : firstRowOk ((92,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 92 firstBEntry111 firstPortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue92_0_0_batch).2))
#print axioms firstPortValue92_0_1

theorem firstPortKey92_0_1 : decide (((92,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey92_0_1

theorem firstPortValues92Part0 : firstR92Part0.all firstRowOk = true := by
  simp only [firstR92Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue92_0_0, firstPortValue92_0_1]
#print axioms firstPortValues92Part0

theorem firstPortKeys92Part0 : firstR92Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR92Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey92_0_0, firstPortKey92_0_1, True.intro⟩
#print axioms firstPortKeys92Part0

theorem firstPortValues92 : firstR92.all firstRowOk = true := firstPortValues92Part0
#print axioms firstPortValues92

theorem firstPortKeys92 : firstR92.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys92Part0
#print axioms firstPortKeys92

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue93_0_0_batch :
    (sparseRow (firstLookupBlock firstBlockCache 93) firstBEntry154.2) = true := by decide +kernel

theorem firstPortValue93_0_0 : firstRowOk ((93,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 93 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero firstPortValue93_0_0_batch))
#print axioms firstPortValue93_0_0

theorem firstPortKey93_0_0 : decide (((93,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey93_0_0

theorem firstPortValues93Part0 : firstR93Part0.all firstRowOk = true := by
  simp only [firstR93Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue93_0_0]
#print axioms firstPortValues93Part0

theorem firstPortKeys93Part0 : firstR93Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR93Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey93_0_0, True.intro⟩
#print axioms firstPortKeys93Part0

theorem firstPortValues93 : firstR93.all firstRowOk = true := firstPortValues93Part0
#print axioms firstPortValues93

theorem firstPortKeys93 : firstR93.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys93Part0
#print axioms firstPortKeys93

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue94_0_0_batch :
    ((sparseRow (firstLookupBlock firstBlockCache 94) firstBEntry154.2) && (sparseRow (firstLookupBlock firstBlockCache 94) firstBEntry155.2)) = true := by decide +kernel

theorem firstPortValue94_0_0 : firstRowOk ((94,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 94 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue94_0_0_batch).1))
#print axioms firstPortValue94_0_0

theorem firstPortKey94_0_0 : decide (((94,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey94_0_0

theorem firstPortValue94_0_1 : firstRowOk ((94,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 94 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue94_0_0_batch).2))
#print axioms firstPortValue94_0_1

theorem firstPortKey94_0_1 : decide (((94,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey94_0_1

theorem firstPortValues94Part0 : firstR94Part0.all firstRowOk = true := by
  simp only [firstR94Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue94_0_0, firstPortValue94_0_1]
#print axioms firstPortValues94Part0

theorem firstPortKeys94Part0 : firstR94Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR94Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey94_0_0, firstPortKey94_0_1, True.intro⟩
#print axioms firstPortKeys94Part0

theorem firstPortValues94 : firstR94.all firstRowOk = true := firstPortValues94Part0
#print axioms firstPortValues94

theorem firstPortKeys94 : firstR94.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys94Part0
#print axioms firstPortKeys94

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue95_0_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 95) firstBEntry154.2) && (sparseRow (firstLookupBlock firstBlockCache 95) firstBEntry155.2)) && ((sparseRow (firstLookupBlock firstBlockCache 95) firstBEntry156.2) && (sparseRow (firstLookupBlock firstBlockCache 95) firstBEntry157.2))) = true := by decide +kernel

theorem firstPortValue95_0_0 : firstRowOk ((95,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 95 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue95_0_0_batch).1).1))
#print axioms firstPortValue95_0_0

theorem firstPortKey95_0_0 : decide (((95,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey95_0_0

theorem firstPortValue95_0_1 : firstRowOk ((95,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 95 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue95_0_0_batch).1).2))
#print axioms firstPortValue95_0_1

theorem firstPortKey95_0_1 : decide (((95,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey95_0_1

theorem firstPortValue95_0_2 : firstRowOk ((95,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 95 firstBEntry156 firstPortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue95_0_0_batch).2).1))
#print axioms firstPortValue95_0_2

theorem firstPortKey95_0_2 : decide (((95,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey95_0_2

theorem firstPortValue95_0_3 : firstRowOk ((95,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 95 firstBEntry157 firstPortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue95_0_0_batch).2).2))
#print axioms firstPortValue95_0_3

theorem firstPortKey95_0_3 : decide (((95,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey95_0_3

theorem firstPortValues95Part0 : firstR95Part0.all firstRowOk = true := by
  simp only [firstR95Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue95_0_0, firstPortValue95_0_1, firstPortValue95_0_2, firstPortValue95_0_3]
#print axioms firstPortValues95Part0

theorem firstPortKeys95Part0 : firstR95Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR95Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey95_0_0, firstPortKey95_0_1, firstPortKey95_0_2, firstPortKey95_0_3, True.intro⟩
#print axioms firstPortKeys95Part0

theorem firstPortValues95 : firstR95.all firstRowOk = true := firstPortValues95Part0
#print axioms firstPortValues95

theorem firstPortKeys95 : firstR95.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys95Part0
#print axioms firstPortKeys95

end Conjectures.Erdos.P931.FourThree
