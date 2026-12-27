module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues108 : firstR108.all firstRowOk = true := rfl
#print axioms firstPortValues108

theorem firstPortKeys108 : firstR108.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys108

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue109_0_0_batch :
    (sparseRow (firstLookupBlock firstBlockCache 109) firstBEntry154.2) = true := by decide +kernel

theorem firstPortValue109_0_0 : firstRowOk ((109,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 109 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero firstPortValue109_0_0_batch))
#print axioms firstPortValue109_0_0

theorem firstPortKey109_0_0 : decide (((109,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey109_0_0

theorem firstPortValues109Part0 : firstR109Part0.all firstRowOk = true := by
  simp only [firstR109Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue109_0_0]
#print axioms firstPortValues109Part0

theorem firstPortKeys109Part0 : firstR109Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR109Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey109_0_0, True.intro⟩
#print axioms firstPortKeys109Part0

theorem firstPortValues109 : firstR109.all firstRowOk = true := firstPortValues109Part0
#print axioms firstPortValues109

theorem firstPortKeys109 : firstR109.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys109Part0
#print axioms firstPortKeys109

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue110_0_0_batch :
    ((sparseRow (firstLookupBlock firstBlockCache 110) firstBEntry154.2) && (sparseRow (firstLookupBlock firstBlockCache 110) firstBEntry155.2)) = true := by decide +kernel

theorem firstPortValue110_0_0 : firstRowOk ((110,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 110 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue110_0_0_batch).1))
#print axioms firstPortValue110_0_0

theorem firstPortKey110_0_0 : decide (((110,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey110_0_0

theorem firstPortValue110_0_1 : firstRowOk ((110,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 110 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue110_0_0_batch).2))
#print axioms firstPortValue110_0_1

theorem firstPortKey110_0_1 : decide (((110,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey110_0_1

theorem firstPortValues110Part0 : firstR110Part0.all firstRowOk = true := by
  simp only [firstR110Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue110_0_0, firstPortValue110_0_1]
#print axioms firstPortValues110Part0

theorem firstPortKeys110Part0 : firstR110Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR110Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey110_0_0, firstPortKey110_0_1, True.intro⟩
#print axioms firstPortKeys110Part0

theorem firstPortValues110 : firstR110.all firstRowOk = true := firstPortValues110Part0
#print axioms firstPortValues110

theorem firstPortKeys110 : firstR110.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys110Part0
#print axioms firstPortKeys110

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue111_0_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 111) firstBEntry154.2) && (sparseRow (firstLookupBlock firstBlockCache 111) firstBEntry155.2)) && ((sparseRow (firstLookupBlock firstBlockCache 111) firstBEntry156.2) && (sparseRow (firstLookupBlock firstBlockCache 111) firstBEntry157.2))) = true := by decide +kernel

theorem firstPortValue111_0_0 : firstRowOk ((111,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 111 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue111_0_0_batch).1).1))
#print axioms firstPortValue111_0_0

theorem firstPortKey111_0_0 : decide (((111,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey111_0_0

theorem firstPortValue111_0_1 : firstRowOk ((111,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 111 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue111_0_0_batch).1).2))
#print axioms firstPortValue111_0_1

theorem firstPortKey111_0_1 : decide (((111,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey111_0_1

theorem firstPortValue111_0_2 : firstRowOk ((111,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 111 firstBEntry156 firstPortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue111_0_0_batch).2).1))
#print axioms firstPortValue111_0_2

theorem firstPortKey111_0_2 : decide (((111,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey111_0_2

theorem firstPortValue111_0_3 : firstRowOk ((111,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 111 firstBEntry157 firstPortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue111_0_0_batch).2).2))
#print axioms firstPortValue111_0_3

theorem firstPortKey111_0_3 : decide (((111,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey111_0_3

theorem firstPortValues111Part0 : firstR111Part0.all firstRowOk = true := by
  simp only [firstR111Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue111_0_0, firstPortValue111_0_1, firstPortValue111_0_2, firstPortValue111_0_3]
#print axioms firstPortValues111Part0

theorem firstPortKeys111Part0 : firstR111Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR111Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey111_0_0, firstPortKey111_0_1, firstPortKey111_0_2, firstPortKey111_0_3, True.intro⟩
#print axioms firstPortKeys111Part0

theorem firstPortValues111 : firstR111.all firstRowOk = true := firstPortValues111Part0
#print axioms firstPortValues111

theorem firstPortKeys111 : firstR111.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys111Part0
#print axioms firstPortKeys111

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue112_0_0_batch :
    (sparseRow (firstLookupBlock firstBlockCache 112) firstBEntry110.2) = true := by decide +kernel

theorem firstPortValue112_0_0 : firstRowOk ((112,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 112 firstBEntry110 firstPortBLookup110 (decide_eq_true (sparseRow_zero firstPortValue112_0_0_batch))
#print axioms firstPortValue112_0_0

theorem firstPortKey112_0_0 : decide (((112,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey112_0_0

theorem firstPortValues112Part0 : firstR112Part0.all firstRowOk = true := by
  simp only [firstR112Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue112_0_0]
#print axioms firstPortValues112Part0

theorem firstPortKeys112Part0 : firstR112Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR112Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey112_0_0, True.intro⟩
#print axioms firstPortKeys112Part0

theorem firstPortValues112 : firstR112.all firstRowOk = true := firstPortValues112Part0
#print axioms firstPortValues112

theorem firstPortKeys112 : firstR112.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys112Part0
#print axioms firstPortKeys112

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues113 : firstR113.all firstRowOk = true := rfl
#print axioms firstPortValues113

theorem firstPortKeys113 : firstR113.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys113

end Conjectures.Erdos.P931.FourThree
