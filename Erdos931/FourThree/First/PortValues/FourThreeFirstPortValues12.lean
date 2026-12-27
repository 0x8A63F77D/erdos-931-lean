module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue12_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 12) firstBEntry44.2) && (sparseRow (firstLookupBlock firstBlockCache 12) firstBEntry45.2)) && ((sparseRow (firstLookupBlock firstBlockCache 12) firstBEntry46.2) && (sparseRow (firstLookupBlock firstBlockCache 12) firstBEntry49.2))) && (((sparseRow (firstLookupBlock firstBlockCache 12) firstBEntry52.2) && (sparseRow (firstLookupBlock firstBlockCache 12) firstBEntry58.2)) && ((sparseRow (firstLookupBlock firstBlockCache 12) firstBEntry64.2) && (sparseRow (firstLookupBlock firstBlockCache 12) firstBEntry47.2)))) = true := by decide +kernel

theorem firstPortValue12_0_0 : firstRowOk ((12,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 12 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue12_0_0_batch).1).1).1))
#print axioms firstPortValue12_0_0

theorem firstPortKey12_0_0 : decide (((12,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey12_0_0

theorem firstPortValue12_0_1 : firstRowOk ((12,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 12 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue12_0_0_batch).1).1).2))
#print axioms firstPortValue12_0_1

theorem firstPortKey12_0_1 : decide (((12,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey12_0_1

theorem firstPortValue12_0_2 : firstRowOk ((12,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 12 firstBEntry46 firstPortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue12_0_0_batch).1).2).1))
#print axioms firstPortValue12_0_2

theorem firstPortKey12_0_2 : decide (((12,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey12_0_2

theorem firstPortValue12_0_3 : firstRowOk ((12,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 12 firstBEntry49 firstPortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue12_0_0_batch).1).2).2))
#print axioms firstPortValue12_0_3

theorem firstPortKey12_0_3 : decide (((12,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey12_0_3

theorem firstPortValue12_0_4 : firstRowOk ((12,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 12 firstBEntry52 firstPortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue12_0_0_batch).2).1).1))
#print axioms firstPortValue12_0_4

theorem firstPortKey12_0_4 : decide (((12,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey12_0_4

theorem firstPortValue12_0_5 : firstRowOk ((12,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 12 firstBEntry58 firstPortBLookup58 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue12_0_0_batch).2).1).2))
#print axioms firstPortValue12_0_5

theorem firstPortKey12_0_5 : decide (((12,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem58)
#print axioms firstPortKey12_0_5

theorem firstPortValue12_0_6 : firstRowOk ((12,⟨1,1,1,1,6,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 12 firstBEntry64 firstPortBLookup64 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue12_0_0_batch).2).2).1))
#print axioms firstPortValue12_0_6

theorem firstPortKey12_0_6 : decide (((12,⟨1,1,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem64)
#print axioms firstPortKey12_0_6

theorem firstPortValue12_0_7 : firstRowOk ((12,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 12 firstBEntry47 firstPortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue12_0_0_batch).2).2).2))
#print axioms firstPortValue12_0_7

theorem firstPortKey12_0_7 : decide (((12,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey12_0_7

theorem firstPortValues12Part0 : firstR12Part0.all firstRowOk = true := by
  simp only [firstR12Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue12_0_0, firstPortValue12_0_1, firstPortValue12_0_2, firstPortValue12_0_3, firstPortValue12_0_4, firstPortValue12_0_5, firstPortValue12_0_6, firstPortValue12_0_7]
#print axioms firstPortValues12Part0

theorem firstPortKeys12Part0 : firstR12Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR12Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey12_0_0, firstPortKey12_0_1, firstPortKey12_0_2, firstPortKey12_0_3, firstPortKey12_0_4, firstPortKey12_0_5, firstPortKey12_0_6, firstPortKey12_0_7, True.intro⟩
#print axioms firstPortKeys12Part0

private theorem firstPortValue12_1_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 12) firstBEntry50.2) && (sparseRow (firstLookupBlock firstBlockCache 12) firstBEntry53.2)) && ((sparseRow (firstLookupBlock firstBlockCache 12) firstBEntry59.2) && (sparseRow (firstLookupBlock firstBlockCache 12) firstBEntry65.2))) && (((sparseRow (firstLookupBlock firstBlockCache 12) firstBEntry54.2) && (sparseRow (firstLookupBlock firstBlockCache 12) firstBEntry60.2)) && ((sparseRow (firstLookupBlock firstBlockCache 12) firstBEntry66.2) && (sparseRow (firstLookupBlock firstBlockCache 12) firstBEntry67.2)))) = true := by decide +kernel

theorem firstPortValue12_1_0 : firstRowOk ((12,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 12 firstBEntry50 firstPortBLookup50 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue12_1_0_batch).1).1).1))
#print axioms firstPortValue12_1_0

theorem firstPortKey12_1_0 : decide (((12,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey12_1_0

theorem firstPortValue12_1_1 : firstRowOk ((12,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 12 firstBEntry53 firstPortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue12_1_0_batch).1).1).2))
#print axioms firstPortValue12_1_1

theorem firstPortKey12_1_1 : decide (((12,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey12_1_1

theorem firstPortValue12_1_2 : firstRowOk ((12,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 12 firstBEntry59 firstPortBLookup59 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue12_1_0_batch).1).2).1))
#print axioms firstPortValue12_1_2

theorem firstPortKey12_1_2 : decide (((12,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem59)
#print axioms firstPortKey12_1_2

theorem firstPortValue12_1_3 : firstRowOk ((12,⟨1,1,1,1,4,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 12 firstBEntry65 firstPortBLookup65 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue12_1_0_batch).1).2).2))
#print axioms firstPortValue12_1_3

theorem firstPortKey12_1_3 : decide (((12,⟨1,1,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem65)
#print axioms firstPortKey12_1_3

theorem firstPortValue12_1_4 : firstRowOk ((12,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 12 firstBEntry54 firstPortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue12_1_0_batch).2).1).1))
#print axioms firstPortValue12_1_4

theorem firstPortKey12_1_4 : decide (((12,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey12_1_4

theorem firstPortValue12_1_5 : firstRowOk ((12,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 12 firstBEntry60 firstPortBLookup60 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue12_1_0_batch).2).1).2))
#print axioms firstPortValue12_1_5

theorem firstPortKey12_1_5 : decide (((12,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem60)
#print axioms firstPortKey12_1_5

theorem firstPortValue12_1_6 : firstRowOk ((12,⟨1,1,1,1,2,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 12 firstBEntry66 firstPortBLookup66 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue12_1_0_batch).2).2).1))
#print axioms firstPortValue12_1_6

theorem firstPortKey12_1_6 : decide (((12,⟨1,1,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem66)
#print axioms firstPortKey12_1_6

theorem firstPortValue12_1_7 : firstRowOk ((12,⟨1,1,1,1,0,3⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 12 firstBEntry67 firstPortBLookup67 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue12_1_0_batch).2).2).2))
#print axioms firstPortValue12_1_7

theorem firstPortKey12_1_7 : decide (((12,⟨1,1,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem67)
#print axioms firstPortKey12_1_7

theorem firstPortValues12Part1 : firstR12Part1.all firstRowOk = true := by
  simp only [firstR12Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue12_1_0, firstPortValue12_1_1, firstPortValue12_1_2, firstPortValue12_1_3, firstPortValue12_1_4, firstPortValue12_1_5, firstPortValue12_1_6, firstPortValue12_1_7]
#print axioms firstPortValues12Part1

theorem firstPortKeys12Part1 : firstR12Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR12Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey12_1_0, firstPortKey12_1_1, firstPortKey12_1_2, firstPortKey12_1_3, firstPortKey12_1_4, firstPortKey12_1_5, firstPortKey12_1_6, firstPortKey12_1_7, True.intro⟩
#print axioms firstPortKeys12Part1

private theorem firstPortValue12_2_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 12) firstBEntry68.2) && (sparseRow (firstLookupBlock firstBlockCache 12) firstBEntry79.2)) && ((sparseRow (firstLookupBlock firstBlockCache 12) firstBEntry48.2) && (sparseRow (firstLookupBlock firstBlockCache 12) firstBEntry51.2))) && (((sparseRow (firstLookupBlock firstBlockCache 12) firstBEntry55.2) && (sparseRow (firstLookupBlock firstBlockCache 12) firstBEntry61.2)) && ((sparseRow (firstLookupBlock firstBlockCache 12) firstBEntry56.2) && (sparseRow (firstLookupBlock firstBlockCache 12) firstBEntry62.2)))) = true := by decide +kernel

theorem firstPortValue12_2_0 : firstRowOk ((12,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 12 firstBEntry68 firstPortBLookup68 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue12_2_0_batch).1).1).1))
#print axioms firstPortValue12_2_0

theorem firstPortKey12_2_0 : decide (((12,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem68)
#print axioms firstPortKey12_2_0

theorem firstPortValue12_2_1 : firstRowOk ((12,⟨1,1,1,2,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 12 firstBEntry79 firstPortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue12_2_0_batch).1).1).2))
#print axioms firstPortValue12_2_1

theorem firstPortKey12_2_1 : decide (((12,⟨1,1,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem79)
#print axioms firstPortKey12_2_1

theorem firstPortValue12_2_2 : firstRowOk ((12,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 12 firstBEntry48 firstPortBLookup48 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue12_2_0_batch).1).2).1))
#print axioms firstPortValue12_2_2

theorem firstPortKey12_2_2 : decide (((12,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey12_2_2

theorem firstPortValue12_2_3 : firstRowOk ((12,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 12 firstBEntry51 firstPortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue12_2_0_batch).1).2).2))
#print axioms firstPortValue12_2_3

theorem firstPortKey12_2_3 : decide (((12,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem51)
#print axioms firstPortKey12_2_3

theorem firstPortValue12_2_4 : firstRowOk ((12,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 12 firstBEntry55 firstPortBLookup55 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue12_2_0_batch).2).1).1))
#print axioms firstPortValue12_2_4

theorem firstPortKey12_2_4 : decide (((12,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem55)
#print axioms firstPortKey12_2_4

theorem firstPortValue12_2_5 : firstRowOk ((12,⟨1,1,2,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 12 firstBEntry61 firstPortBLookup61 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue12_2_0_batch).2).1).2))
#print axioms firstPortValue12_2_5

theorem firstPortKey12_2_5 : decide (((12,⟨1,1,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem61)
#print axioms firstPortKey12_2_5

theorem firstPortValue12_2_6 : firstRowOk ((12,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 12 firstBEntry56 firstPortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue12_2_0_batch).2).2).1))
#print axioms firstPortValue12_2_6

theorem firstPortKey12_2_6 : decide (((12,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem56)
#print axioms firstPortKey12_2_6

theorem firstPortValue12_2_7 : firstRowOk ((12,⟨1,1,2,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 12 firstBEntry62 firstPortBLookup62 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue12_2_0_batch).2).2).2))
#print axioms firstPortValue12_2_7

theorem firstPortKey12_2_7 : decide (((12,⟨1,1,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem62)
#print axioms firstPortKey12_2_7

theorem firstPortValues12Part2 : firstR12Part2.all firstRowOk = true := by
  simp only [firstR12Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue12_2_0, firstPortValue12_2_1, firstPortValue12_2_2, firstPortValue12_2_3, firstPortValue12_2_4, firstPortValue12_2_5, firstPortValue12_2_6, firstPortValue12_2_7]
#print axioms firstPortValues12Part2

theorem firstPortKeys12Part2 : firstR12Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR12Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey12_2_0, firstPortKey12_2_1, firstPortKey12_2_2, firstPortKey12_2_3, firstPortKey12_2_4, firstPortKey12_2_5, firstPortKey12_2_6, firstPortKey12_2_7, True.intro⟩
#print axioms firstPortKeys12Part2

private theorem firstPortValue12_3_0_batch :
    (sparseRow (firstLookupBlock firstBlockCache 12) firstBEntry57.2) = true := by decide +kernel

theorem firstPortValue12_3_0 : firstRowOk ((12,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 12 firstBEntry57 firstPortBLookup57 (decide_eq_true (sparseRow_zero firstPortValue12_3_0_batch))
#print axioms firstPortValue12_3_0

theorem firstPortKey12_3_0 : decide (((12,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem57)
#print axioms firstPortKey12_3_0

theorem firstPortValues12Part3 : firstR12Part3.all firstRowOk = true := by
  simp only [firstR12Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue12_3_0]
#print axioms firstPortValues12Part3

theorem firstPortKeys12Part3 : firstR12Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR12Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey12_3_0, True.intro⟩
#print axioms firstPortKeys12Part3

theorem firstPortValues12 : firstR12.all firstRowOk = true := by
  simp only [firstR12, List.all_append, Bool.true_and, firstPortValues12Part0, firstPortValues12Part1, firstPortValues12Part2, firstPortValues12Part3]
#print axioms firstPortValues12

theorem firstPortKeys12 : firstR12.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR12, List.all_append, Bool.true_and, firstPortKeys12Part0, firstPortKeys12Part1, firstPortKeys12Part2, firstPortKeys12Part3]
#print axioms firstPortKeys12

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue13_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry44.2) && (sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry45.2)) && ((sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry46.2) && (sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry49.2))) && (((sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry52.2) && (sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry58.2)) && ((sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry64.2) && (sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry75.2)))) = true := by decide +kernel

theorem firstPortValue13_0_0 : firstRowOk ((13,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_0_0_batch).1).1).1))
#print axioms firstPortValue13_0_0

theorem firstPortKey13_0_0 : decide (((13,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey13_0_0

theorem firstPortValue13_0_1 : firstRowOk ((13,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_0_0_batch).1).1).2))
#print axioms firstPortValue13_0_1

theorem firstPortKey13_0_1 : decide (((13,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey13_0_1

theorem firstPortValue13_0_2 : firstRowOk ((13,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry46 firstPortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_0_0_batch).1).2).1))
#print axioms firstPortValue13_0_2

theorem firstPortKey13_0_2 : decide (((13,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey13_0_2

theorem firstPortValue13_0_3 : firstRowOk ((13,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry49 firstPortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_0_0_batch).1).2).2))
#print axioms firstPortValue13_0_3

theorem firstPortKey13_0_3 : decide (((13,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey13_0_3

theorem firstPortValue13_0_4 : firstRowOk ((13,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry52 firstPortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_0_0_batch).2).1).1))
#print axioms firstPortValue13_0_4

theorem firstPortKey13_0_4 : decide (((13,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey13_0_4

theorem firstPortValue13_0_5 : firstRowOk ((13,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry58 firstPortBLookup58 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_0_0_batch).2).1).2))
#print axioms firstPortValue13_0_5

theorem firstPortKey13_0_5 : decide (((13,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem58)
#print axioms firstPortKey13_0_5

theorem firstPortValue13_0_6 : firstRowOk ((13,⟨1,1,1,1,6,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry64 firstPortBLookup64 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_0_0_batch).2).2).1))
#print axioms firstPortValue13_0_6

theorem firstPortKey13_0_6 : decide (((13,⟨1,1,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem64)
#print axioms firstPortKey13_0_6

theorem firstPortValue13_0_7 : firstRowOk ((13,⟨1,1,1,1,7,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry75 firstPortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_0_0_batch).2).2).2))
#print axioms firstPortValue13_0_7

theorem firstPortKey13_0_7 : decide (((13,⟨1,1,1,1,7,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem75)
#print axioms firstPortKey13_0_7

theorem firstPortValues13Part0 : firstR13Part0.all firstRowOk = true := by
  simp only [firstR13Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue13_0_0, firstPortValue13_0_1, firstPortValue13_0_2, firstPortValue13_0_3, firstPortValue13_0_4, firstPortValue13_0_5, firstPortValue13_0_6, firstPortValue13_0_7]
#print axioms firstPortValues13Part0

theorem firstPortKeys13Part0 : firstR13Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR13Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey13_0_0, firstPortKey13_0_1, firstPortKey13_0_2, firstPortKey13_0_3, firstPortKey13_0_4, firstPortKey13_0_5, firstPortKey13_0_6, firstPortKey13_0_7, True.intro⟩
#print axioms firstPortKeys13Part0

private theorem firstPortValue13_1_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry47.2) && (sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry50.2)) && ((sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry53.2) && (sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry59.2))) && (((sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry65.2) && (sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry76.2)) && ((sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry54.2) && (sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry60.2)))) = true := by decide +kernel

theorem firstPortValue13_1_0 : firstRowOk ((13,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry47 firstPortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_1_0_batch).1).1).1))
#print axioms firstPortValue13_1_0

theorem firstPortKey13_1_0 : decide (((13,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey13_1_0

theorem firstPortValue13_1_1 : firstRowOk ((13,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry50 firstPortBLookup50 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_1_0_batch).1).1).2))
#print axioms firstPortValue13_1_1

theorem firstPortKey13_1_1 : decide (((13,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey13_1_1

theorem firstPortValue13_1_2 : firstRowOk ((13,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry53 firstPortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_1_0_batch).1).2).1))
#print axioms firstPortValue13_1_2

theorem firstPortKey13_1_2 : decide (((13,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey13_1_2

theorem firstPortValue13_1_3 : firstRowOk ((13,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry59 firstPortBLookup59 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_1_0_batch).1).2).2))
#print axioms firstPortValue13_1_3

theorem firstPortKey13_1_3 : decide (((13,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem59)
#print axioms firstPortKey13_1_3

theorem firstPortValue13_1_4 : firstRowOk ((13,⟨1,1,1,1,4,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry65 firstPortBLookup65 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_1_0_batch).2).1).1))
#print axioms firstPortValue13_1_4

theorem firstPortKey13_1_4 : decide (((13,⟨1,1,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem65)
#print axioms firstPortKey13_1_4

theorem firstPortValue13_1_5 : firstRowOk ((13,⟨1,1,1,1,5,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry76 firstPortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_1_0_batch).2).1).2))
#print axioms firstPortValue13_1_5

theorem firstPortKey13_1_5 : decide (((13,⟨1,1,1,1,5,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem76)
#print axioms firstPortKey13_1_5

theorem firstPortValue13_1_6 : firstRowOk ((13,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry54 firstPortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_1_0_batch).2).2).1))
#print axioms firstPortValue13_1_6

theorem firstPortKey13_1_6 : decide (((13,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey13_1_6

theorem firstPortValue13_1_7 : firstRowOk ((13,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry60 firstPortBLookup60 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_1_0_batch).2).2).2))
#print axioms firstPortValue13_1_7

theorem firstPortKey13_1_7 : decide (((13,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem60)
#print axioms firstPortKey13_1_7

theorem firstPortValues13Part1 : firstR13Part1.all firstRowOk = true := by
  simp only [firstR13Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue13_1_0, firstPortValue13_1_1, firstPortValue13_1_2, firstPortValue13_1_3, firstPortValue13_1_4, firstPortValue13_1_5, firstPortValue13_1_6, firstPortValue13_1_7]
#print axioms firstPortValues13Part1

theorem firstPortKeys13Part1 : firstR13Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR13Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey13_1_0, firstPortKey13_1_1, firstPortKey13_1_2, firstPortKey13_1_3, firstPortKey13_1_4, firstPortKey13_1_5, firstPortKey13_1_6, firstPortKey13_1_7, True.intro⟩
#print axioms firstPortKeys13Part1

private theorem firstPortValue13_2_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry66.2) && (sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry77.2)) && ((sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry67.2) && (sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry78.2))) && (((sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry68.2) && (sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry79.2)) && ((sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry80.2) && (sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry93.2)))) = true := by decide +kernel

theorem firstPortValue13_2_0 : firstRowOk ((13,⟨1,1,1,1,2,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry66 firstPortBLookup66 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_2_0_batch).1).1).1))
#print axioms firstPortValue13_2_0

theorem firstPortKey13_2_0 : decide (((13,⟨1,1,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem66)
#print axioms firstPortKey13_2_0

theorem firstPortValue13_2_1 : firstRowOk ((13,⟨1,1,1,1,3,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry77 firstPortBLookup77 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_2_0_batch).1).1).2))
#print axioms firstPortValue13_2_1

theorem firstPortKey13_2_1 : decide (((13,⟨1,1,1,1,3,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem77)
#print axioms firstPortKey13_2_1

theorem firstPortValue13_2_2 : firstRowOk ((13,⟨1,1,1,1,0,3⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry67 firstPortBLookup67 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_2_0_batch).1).2).1))
#print axioms firstPortValue13_2_2

theorem firstPortKey13_2_2 : decide (((13,⟨1,1,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem67)
#print axioms firstPortKey13_2_2

theorem firstPortValue13_2_3 : firstRowOk ((13,⟨1,1,1,1,1,3⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry78 firstPortBLookup78 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_2_0_batch).1).2).2))
#print axioms firstPortValue13_2_3

theorem firstPortKey13_2_3 : decide (((13,⟨1,1,1,1,1,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem78)
#print axioms firstPortKey13_2_3

theorem firstPortValue13_2_4 : firstRowOk ((13,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry68 firstPortBLookup68 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_2_0_batch).2).1).1))
#print axioms firstPortValue13_2_4

theorem firstPortKey13_2_4 : decide (((13,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem68)
#print axioms firstPortKey13_2_4

theorem firstPortValue13_2_5 : firstRowOk ((13,⟨1,1,1,2,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry79 firstPortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_2_0_batch).2).1).2))
#print axioms firstPortValue13_2_5

theorem firstPortKey13_2_5 : decide (((13,⟨1,1,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem79)
#print axioms firstPortKey13_2_5

theorem firstPortValue13_2_6 : firstRowOk ((13,⟨1,1,1,2,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry80 firstPortBLookup80 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_2_0_batch).2).2).1))
#print axioms firstPortValue13_2_6

theorem firstPortKey13_2_6 : decide (((13,⟨1,1,1,2,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem80)
#print axioms firstPortKey13_2_6

theorem firstPortValue13_2_7 : firstRowOk ((13,⟨1,1,1,2,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry93 firstPortBLookup93 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_2_0_batch).2).2).2))
#print axioms firstPortValue13_2_7

theorem firstPortKey13_2_7 : decide (((13,⟨1,1,1,2,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem93)
#print axioms firstPortKey13_2_7

theorem firstPortValues13Part2 : firstR13Part2.all firstRowOk = true := by
  simp only [firstR13Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue13_2_0, firstPortValue13_2_1, firstPortValue13_2_2, firstPortValue13_2_3, firstPortValue13_2_4, firstPortValue13_2_5, firstPortValue13_2_6, firstPortValue13_2_7]
#print axioms firstPortValues13Part2

theorem firstPortKeys13Part2 : firstR13Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR13Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey13_2_0, firstPortKey13_2_1, firstPortKey13_2_2, firstPortKey13_2_3, firstPortKey13_2_4, firstPortKey13_2_5, firstPortKey13_2_6, firstPortKey13_2_7, True.intro⟩
#print axioms firstPortKeys13Part2

private theorem firstPortValue13_3_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry81.2) && (sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry95.2)) && ((sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry48.2) && (sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry51.2))) && (((sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry55.2) && (sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry61.2)) && ((sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry69.2) && (sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry56.2)))) = true := by decide +kernel

theorem firstPortValue13_3_0 : firstRowOk ((13,⟨1,1,1,2,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry81 firstPortBLookup81 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_3_0_batch).1).1).1))
#print axioms firstPortValue13_3_0

theorem firstPortKey13_3_0 : decide (((13,⟨1,1,1,2,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem81)
#print axioms firstPortKey13_3_0

theorem firstPortValue13_3_1 : firstRowOk ((13,⟨1,1,1,2,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry95 firstPortBLookup95 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_3_0_batch).1).1).2))
#print axioms firstPortValue13_3_1

theorem firstPortKey13_3_1 : decide (((13,⟨1,1,1,2,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem95)
#print axioms firstPortKey13_3_1

theorem firstPortValue13_3_2 : firstRowOk ((13,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry48 firstPortBLookup48 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_3_0_batch).1).2).1))
#print axioms firstPortValue13_3_2

theorem firstPortKey13_3_2 : decide (((13,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey13_3_2

theorem firstPortValue13_3_3 : firstRowOk ((13,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry51 firstPortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_3_0_batch).1).2).2))
#print axioms firstPortValue13_3_3

theorem firstPortKey13_3_3 : decide (((13,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem51)
#print axioms firstPortKey13_3_3

theorem firstPortValue13_3_4 : firstRowOk ((13,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry55 firstPortBLookup55 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_3_0_batch).2).1).1))
#print axioms firstPortValue13_3_4

theorem firstPortKey13_3_4 : decide (((13,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem55)
#print axioms firstPortKey13_3_4

theorem firstPortValue13_3_5 : firstRowOk ((13,⟨1,1,2,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry61 firstPortBLookup61 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_3_0_batch).2).1).2))
#print axioms firstPortValue13_3_5

theorem firstPortKey13_3_5 : decide (((13,⟨1,1,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem61)
#print axioms firstPortKey13_3_5

theorem firstPortValue13_3_6 : firstRowOk ((13,⟨1,1,2,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry69 firstPortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_3_0_batch).2).2).1))
#print axioms firstPortValue13_3_6

theorem firstPortKey13_3_6 : decide (((13,⟨1,1,2,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem69)
#print axioms firstPortKey13_3_6

theorem firstPortValue13_3_7 : firstRowOk ((13,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry56 firstPortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_3_0_batch).2).2).2))
#print axioms firstPortValue13_3_7

theorem firstPortKey13_3_7 : decide (((13,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem56)
#print axioms firstPortKey13_3_7

theorem firstPortValues13Part3 : firstR13Part3.all firstRowOk = true := by
  simp only [firstR13Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue13_3_0, firstPortValue13_3_1, firstPortValue13_3_2, firstPortValue13_3_3, firstPortValue13_3_4, firstPortValue13_3_5, firstPortValue13_3_6, firstPortValue13_3_7]
#print axioms firstPortValues13Part3

theorem firstPortKeys13Part3 : firstR13Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR13Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey13_3_0, firstPortKey13_3_1, firstPortKey13_3_2, firstPortKey13_3_3, firstPortKey13_3_4, firstPortKey13_3_5, firstPortKey13_3_6, firstPortKey13_3_7, True.intro⟩
#print axioms firstPortKeys13Part3

private theorem firstPortValue13_4_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry62.2) && (sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry70.2)) && ((sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry71.2) && ((sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry57.2) && (sparseRow (firstLookupBlock firstBlockCache 13) firstBEntry63.2)))) = true := by decide +kernel

theorem firstPortValue13_4_0 : firstRowOk ((13,⟨1,1,2,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry62 firstPortBLookup62 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue13_4_0_batch).1).1))
#print axioms firstPortValue13_4_0

theorem firstPortKey13_4_0 : decide (((13,⟨1,1,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem62)
#print axioms firstPortKey13_4_0

theorem firstPortValue13_4_1 : firstRowOk ((13,⟨1,1,2,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry70 firstPortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue13_4_0_batch).1).2))
#print axioms firstPortValue13_4_1

theorem firstPortKey13_4_1 : decide (((13,⟨1,1,2,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem70)
#print axioms firstPortKey13_4_1

theorem firstPortValue13_4_2 : firstRowOk ((13,⟨1,1,2,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry71 firstPortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue13_4_0_batch).2).1))
#print axioms firstPortValue13_4_2

theorem firstPortKey13_4_2 : decide (((13,⟨1,1,2,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem71)
#print axioms firstPortKey13_4_2

theorem firstPortValue13_4_3 : firstRowOk ((13,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry57 firstPortBLookup57 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_4_0_batch).2).2).1))
#print axioms firstPortValue13_4_3

theorem firstPortKey13_4_3 : decide (((13,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem57)
#print axioms firstPortKey13_4_3

theorem firstPortValue13_4_4 : firstRowOk ((13,⟨1,1,3,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 13 firstBEntry63 firstPortBLookup63 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue13_4_0_batch).2).2).2))
#print axioms firstPortValue13_4_4

theorem firstPortKey13_4_4 : decide (((13,⟨1,1,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem63)
#print axioms firstPortKey13_4_4

theorem firstPortValues13Part4 : firstR13Part4.all firstRowOk = true := by
  simp only [firstR13Part4, List.all_cons, List.all_nil, Bool.true_and, firstPortValue13_4_0, firstPortValue13_4_1, firstPortValue13_4_2, firstPortValue13_4_3, firstPortValue13_4_4]
#print axioms firstPortValues13Part4

theorem firstPortKeys13Part4 : firstR13Part4.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR13Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey13_4_0, firstPortKey13_4_1, firstPortKey13_4_2, firstPortKey13_4_3, firstPortKey13_4_4, True.intro⟩
#print axioms firstPortKeys13Part4

theorem firstPortValues13 : firstR13.all firstRowOk = true := by
  simp only [firstR13, List.all_append, Bool.true_and, firstPortValues13Part0, firstPortValues13Part1, firstPortValues13Part2, firstPortValues13Part3, firstPortValues13Part4]
#print axioms firstPortValues13

theorem firstPortKeys13 : firstR13.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR13, List.all_append, Bool.true_and, firstPortKeys13Part0, firstPortKeys13Part1, firstPortKeys13Part2, firstPortKeys13Part3, firstPortKeys13Part4]
#print axioms firstPortKeys13

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue14_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 14) firstBEntry0.2) && (sparseRow (firstLookupBlock firstBlockCache 14) firstBEntry1.2)) && ((sparseRow (firstLookupBlock firstBlockCache 14) firstBEntry2.2) && (sparseRow (firstLookupBlock firstBlockCache 14) firstBEntry3.2))) && (((sparseRow (firstLookupBlock firstBlockCache 14) firstBEntry4.2) && (sparseRow (firstLookupBlock firstBlockCache 14) firstBEntry5.2)) && ((sparseRow (firstLookupBlock firstBlockCache 14) firstBEntry8.2) && (sparseRow (firstLookupBlock firstBlockCache 14) firstBEntry9.2)))) = true := by decide +kernel

theorem firstPortValue14_0_0 : firstRowOk ((14,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 14 firstBEntry0 firstPortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue14_0_0_batch).1).1).1))
#print axioms firstPortValue14_0_0

theorem firstPortKey14_0_0 : decide (((14,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey14_0_0

theorem firstPortValue14_0_1 : firstRowOk ((14,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 14 firstBEntry1 firstPortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue14_0_0_batch).1).1).2))
#print axioms firstPortValue14_0_1

theorem firstPortKey14_0_1 : decide (((14,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey14_0_1

theorem firstPortValue14_0_2 : firstRowOk ((14,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 14 firstBEntry2 firstPortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue14_0_0_batch).1).2).1))
#print axioms firstPortValue14_0_2

theorem firstPortKey14_0_2 : decide (((14,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem2)
#print axioms firstPortKey14_0_2

theorem firstPortValue14_0_3 : firstRowOk ((14,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 14 firstBEntry3 firstPortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue14_0_0_batch).1).2).2))
#print axioms firstPortValue14_0_3

theorem firstPortKey14_0_3 : decide (((14,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem3)
#print axioms firstPortKey14_0_3

theorem firstPortValue14_0_4 : firstRowOk ((14,⟨1,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 14 firstBEntry4 firstPortBLookup4 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue14_0_0_batch).2).1).1))
#print axioms firstPortValue14_0_4

theorem firstPortKey14_0_4 : decide (((14,⟨1,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem4)
#print axioms firstPortKey14_0_4

theorem firstPortValue14_0_5 : firstRowOk ((14,⟨1,0,1,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 14 firstBEntry5 firstPortBLookup5 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue14_0_0_batch).2).1).2))
#print axioms firstPortValue14_0_5

theorem firstPortKey14_0_5 : decide (((14,⟨1,0,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem5)
#print axioms firstPortKey14_0_5

theorem firstPortValue14_0_6 : firstRowOk ((14,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 14 firstBEntry8 firstPortBLookup8 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue14_0_0_batch).2).2).1))
#print axioms firstPortValue14_0_6

theorem firstPortKey14_0_6 : decide (((14,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem8)
#print axioms firstPortKey14_0_6

theorem firstPortValue14_0_7 : firstRowOk ((14,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 14 firstBEntry9 firstPortBLookup9 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue14_0_0_batch).2).2).2))
#print axioms firstPortValue14_0_7

theorem firstPortKey14_0_7 : decide (((14,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem9)
#print axioms firstPortKey14_0_7

theorem firstPortValues14Part0 : firstR14Part0.all firstRowOk = true := by
  simp only [firstR14Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue14_0_0, firstPortValue14_0_1, firstPortValue14_0_2, firstPortValue14_0_3, firstPortValue14_0_4, firstPortValue14_0_5, firstPortValue14_0_6, firstPortValue14_0_7]
#print axioms firstPortValues14Part0

theorem firstPortKeys14Part0 : firstR14Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR14Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey14_0_0, firstPortKey14_0_1, firstPortKey14_0_2, firstPortKey14_0_3, firstPortKey14_0_4, firstPortKey14_0_5, firstPortKey14_0_6, firstPortKey14_0_7, True.intro⟩
#print axioms firstPortKeys14Part0

private theorem firstPortValue14_1_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 14) firstBEntry10.2) && (sparseRow (firstLookupBlock firstBlockCache 14) firstBEntry11.2)) && ((sparseRow (firstLookupBlock firstBlockCache 14) firstBEntry14.2) && (sparseRow (firstLookupBlock firstBlockCache 14) firstBEntry15.2))) && (((sparseRow (firstLookupBlock firstBlockCache 14) firstBEntry20.2) && (sparseRow (firstLookupBlock firstBlockCache 14) firstBEntry24.2)) && ((sparseRow (firstLookupBlock firstBlockCache 14) firstBEntry25.2) && (sparseRow (firstLookupBlock firstBlockCache 14) firstBEntry44.2)))) = true := by decide +kernel

theorem firstPortValue14_1_0 : firstRowOk ((14,⟨1,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 14 firstBEntry10 firstPortBLookup10 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue14_1_0_batch).1).1).1))
#print axioms firstPortValue14_1_0

theorem firstPortKey14_1_0 : decide (((14,⟨1,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem10)
#print axioms firstPortKey14_1_0

theorem firstPortValue14_1_1 : firstRowOk ((14,⟨1,0,1,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 14 firstBEntry11 firstPortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue14_1_0_batch).1).1).2))
#print axioms firstPortValue14_1_1

theorem firstPortKey14_1_1 : decide (((14,⟨1,0,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem11)
#print axioms firstPortKey14_1_1

theorem firstPortValue14_1_2 : firstRowOk ((14,⟨1,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 14 firstBEntry14 firstPortBLookup14 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue14_1_0_batch).1).2).1))
#print axioms firstPortValue14_1_2

theorem firstPortKey14_1_2 : decide (((14,⟨1,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem14)
#print axioms firstPortKey14_1_2

theorem firstPortValue14_1_3 : firstRowOk ((14,⟨1,0,1,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 14 firstBEntry15 firstPortBLookup15 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue14_1_0_batch).1).2).2))
#print axioms firstPortValue14_1_3

theorem firstPortKey14_1_3 : decide (((14,⟨1,0,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem15)
#print axioms firstPortKey14_1_3

theorem firstPortValue14_1_4 : firstRowOk ((14,⟨1,0,1,2,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 14 firstBEntry20 firstPortBLookup20 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue14_1_0_batch).2).1).1))
#print axioms firstPortValue14_1_4

theorem firstPortKey14_1_4 : decide (((14,⟨1,0,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem20)
#print axioms firstPortKey14_1_4

theorem firstPortValue14_1_5 : firstRowOk ((14,⟨1,0,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 14 firstBEntry24 firstPortBLookup24 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue14_1_0_batch).2).1).2))
#print axioms firstPortValue14_1_5

theorem firstPortKey14_1_5 : decide (((14,⟨1,0,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem24)
#print axioms firstPortKey14_1_5

theorem firstPortValue14_1_6 : firstRowOk ((14,⟨1,0,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 14 firstBEntry25 firstPortBLookup25 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue14_1_0_batch).2).2).1))
#print axioms firstPortValue14_1_6

theorem firstPortKey14_1_6 : decide (((14,⟨1,0,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem25)
#print axioms firstPortKey14_1_6

theorem firstPortValue14_1_7 : firstRowOk ((14,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 14 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue14_1_0_batch).2).2).2))
#print axioms firstPortValue14_1_7

theorem firstPortKey14_1_7 : decide (((14,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey14_1_7

theorem firstPortValues14Part1 : firstR14Part1.all firstRowOk = true := by
  simp only [firstR14Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue14_1_0, firstPortValue14_1_1, firstPortValue14_1_2, firstPortValue14_1_3, firstPortValue14_1_4, firstPortValue14_1_5, firstPortValue14_1_6, firstPortValue14_1_7]
#print axioms firstPortValues14Part1

theorem firstPortKeys14Part1 : firstR14Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR14Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey14_1_0, firstPortKey14_1_1, firstPortKey14_1_2, firstPortKey14_1_3, firstPortKey14_1_4, firstPortKey14_1_5, firstPortKey14_1_6, firstPortKey14_1_7, True.intro⟩
#print axioms firstPortKeys14Part1

theorem firstPortValues14 : firstR14.all firstRowOk = true := by
  simp only [firstR14, List.all_append, Bool.true_and, firstPortValues14Part0, firstPortValues14Part1]
#print axioms firstPortValues14

theorem firstPortKeys14 : firstR14.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR14, List.all_append, Bool.true_and, firstPortKeys14Part0, firstPortKeys14Part1]
#print axioms firstPortKeys14

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue15_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 15) firstBEntry0.2) && (sparseRow (firstLookupBlock firstBlockCache 15) firstBEntry1.2)) && ((sparseRow (firstLookupBlock firstBlockCache 15) firstBEntry2.2) && (sparseRow (firstLookupBlock firstBlockCache 15) firstBEntry3.2))) && (((sparseRow (firstLookupBlock firstBlockCache 15) firstBEntry8.2) && (sparseRow (firstLookupBlock firstBlockCache 15) firstBEntry9.2)) && ((sparseRow (firstLookupBlock firstBlockCache 15) firstBEntry44.2) && (sparseRow (firstLookupBlock firstBlockCache 15) firstBEntry45.2)))) = true := by decide +kernel

theorem firstPortValue15_0_0 : firstRowOk ((15,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 15 firstBEntry0 firstPortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue15_0_0_batch).1).1).1))
#print axioms firstPortValue15_0_0

theorem firstPortKey15_0_0 : decide (((15,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey15_0_0

theorem firstPortValue15_0_1 : firstRowOk ((15,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 15 firstBEntry1 firstPortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue15_0_0_batch).1).1).2))
#print axioms firstPortValue15_0_1

theorem firstPortKey15_0_1 : decide (((15,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey15_0_1

theorem firstPortValue15_0_2 : firstRowOk ((15,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 15 firstBEntry2 firstPortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue15_0_0_batch).1).2).1))
#print axioms firstPortValue15_0_2

theorem firstPortKey15_0_2 : decide (((15,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem2)
#print axioms firstPortKey15_0_2

theorem firstPortValue15_0_3 : firstRowOk ((15,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 15 firstBEntry3 firstPortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue15_0_0_batch).1).2).2))
#print axioms firstPortValue15_0_3

theorem firstPortKey15_0_3 : decide (((15,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem3)
#print axioms firstPortKey15_0_3

theorem firstPortValue15_0_4 : firstRowOk ((15,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 15 firstBEntry8 firstPortBLookup8 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue15_0_0_batch).2).1).1))
#print axioms firstPortValue15_0_4

theorem firstPortKey15_0_4 : decide (((15,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem8)
#print axioms firstPortKey15_0_4

theorem firstPortValue15_0_5 : firstRowOk ((15,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 15 firstBEntry9 firstPortBLookup9 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue15_0_0_batch).2).1).2))
#print axioms firstPortValue15_0_5

theorem firstPortKey15_0_5 : decide (((15,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem9)
#print axioms firstPortKey15_0_5

theorem firstPortValue15_0_6 : firstRowOk ((15,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 15 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue15_0_0_batch).2).2).1))
#print axioms firstPortValue15_0_6

theorem firstPortKey15_0_6 : decide (((15,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey15_0_6

theorem firstPortValue15_0_7 : firstRowOk ((15,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 15 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue15_0_0_batch).2).2).2))
#print axioms firstPortValue15_0_7

theorem firstPortKey15_0_7 : decide (((15,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey15_0_7

theorem firstPortValues15Part0 : firstR15Part0.all firstRowOk = true := by
  simp only [firstR15Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue15_0_0, firstPortValue15_0_1, firstPortValue15_0_2, firstPortValue15_0_3, firstPortValue15_0_4, firstPortValue15_0_5, firstPortValue15_0_6, firstPortValue15_0_7]
#print axioms firstPortValues15Part0

theorem firstPortKeys15Part0 : firstR15Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR15Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey15_0_0, firstPortKey15_0_1, firstPortKey15_0_2, firstPortKey15_0_3, firstPortKey15_0_4, firstPortKey15_0_5, firstPortKey15_0_6, firstPortKey15_0_7, True.intro⟩
#print axioms firstPortKeys15Part0

theorem firstPortValues15 : firstR15.all firstRowOk = true := firstPortValues15Part0
#print axioms firstPortValues15

theorem firstPortKeys15 : firstR15.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys15Part0
#print axioms firstPortKeys15

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue16_0_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 16) firstBEntry0.2) && ((sparseRow (firstLookupBlock firstBlockCache 16) firstBEntry1.2) && (sparseRow (firstLookupBlock firstBlockCache 16) firstBEntry44.2))) && ((sparseRow (firstLookupBlock firstBlockCache 16) firstBEntry45.2) && ((sparseRow (firstLookupBlock firstBlockCache 16) firstBEntry46.2) && (sparseRow (firstLookupBlock firstBlockCache 16) firstBEntry47.2)))) = true := by decide +kernel

theorem firstPortValue16_0_0 : firstRowOk ((16,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 16 firstBEntry0 firstPortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue16_0_0_batch).1).1))
#print axioms firstPortValue16_0_0

theorem firstPortKey16_0_0 : decide (((16,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey16_0_0

theorem firstPortValue16_0_1 : firstRowOk ((16,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 16 firstBEntry1 firstPortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue16_0_0_batch).1).2).1))
#print axioms firstPortValue16_0_1

theorem firstPortKey16_0_1 : decide (((16,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey16_0_1

theorem firstPortValue16_0_2 : firstRowOk ((16,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 16 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue16_0_0_batch).1).2).2))
#print axioms firstPortValue16_0_2

theorem firstPortKey16_0_2 : decide (((16,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey16_0_2

theorem firstPortValue16_0_3 : firstRowOk ((16,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 16 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue16_0_0_batch).2).1))
#print axioms firstPortValue16_0_3

theorem firstPortKey16_0_3 : decide (((16,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey16_0_3

theorem firstPortValue16_0_4 : firstRowOk ((16,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 16 firstBEntry46 firstPortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue16_0_0_batch).2).2).1))
#print axioms firstPortValue16_0_4

theorem firstPortKey16_0_4 : decide (((16,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey16_0_4

theorem firstPortValue16_0_5 : firstRowOk ((16,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 16 firstBEntry47 firstPortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue16_0_0_batch).2).2).2))
#print axioms firstPortValue16_0_5

theorem firstPortKey16_0_5 : decide (((16,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey16_0_5

theorem firstPortValues16Part0 : firstR16Part0.all firstRowOk = true := by
  simp only [firstR16Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue16_0_0, firstPortValue16_0_1, firstPortValue16_0_2, firstPortValue16_0_3, firstPortValue16_0_4, firstPortValue16_0_5]
#print axioms firstPortValues16Part0

theorem firstPortKeys16Part0 : firstR16Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR16Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey16_0_0, firstPortKey16_0_1, firstPortKey16_0_2, firstPortKey16_0_3, firstPortKey16_0_4, firstPortKey16_0_5, True.intro⟩
#print axioms firstPortKeys16Part0

theorem firstPortValues16 : firstR16.all firstRowOk = true := firstPortValues16Part0
#print axioms firstPortValues16

theorem firstPortKeys16 : firstR16.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys16Part0
#print axioms firstPortKeys16

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue17_0_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 17) firstBEntry44.2) && ((sparseRow (firstLookupBlock firstBlockCache 17) firstBEntry45.2) && (sparseRow (firstLookupBlock firstBlockCache 17) firstBEntry46.2))) && ((sparseRow (firstLookupBlock firstBlockCache 17) firstBEntry49.2) && ((sparseRow (firstLookupBlock firstBlockCache 17) firstBEntry47.2) && (sparseRow (firstLookupBlock firstBlockCache 17) firstBEntry50.2)))) = true := by decide +kernel

theorem firstPortValue17_0_0 : firstRowOk ((17,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 17 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue17_0_0_batch).1).1))
#print axioms firstPortValue17_0_0

theorem firstPortKey17_0_0 : decide (((17,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey17_0_0

theorem firstPortValue17_0_1 : firstRowOk ((17,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 17 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue17_0_0_batch).1).2).1))
#print axioms firstPortValue17_0_1

theorem firstPortKey17_0_1 : decide (((17,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey17_0_1

theorem firstPortValue17_0_2 : firstRowOk ((17,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 17 firstBEntry46 firstPortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue17_0_0_batch).1).2).2))
#print axioms firstPortValue17_0_2

theorem firstPortKey17_0_2 : decide (((17,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey17_0_2

theorem firstPortValue17_0_3 : firstRowOk ((17,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 17 firstBEntry49 firstPortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue17_0_0_batch).2).1))
#print axioms firstPortValue17_0_3

theorem firstPortKey17_0_3 : decide (((17,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey17_0_3

theorem firstPortValue17_0_4 : firstRowOk ((17,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 17 firstBEntry47 firstPortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue17_0_0_batch).2).2).1))
#print axioms firstPortValue17_0_4

theorem firstPortKey17_0_4 : decide (((17,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey17_0_4

theorem firstPortValue17_0_5 : firstRowOk ((17,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 17 firstBEntry50 firstPortBLookup50 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue17_0_0_batch).2).2).2))
#print axioms firstPortValue17_0_5

theorem firstPortKey17_0_5 : decide (((17,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey17_0_5

theorem firstPortValues17Part0 : firstR17Part0.all firstRowOk = true := by
  simp only [firstR17Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue17_0_0, firstPortValue17_0_1, firstPortValue17_0_2, firstPortValue17_0_3, firstPortValue17_0_4, firstPortValue17_0_5]
#print axioms firstPortValues17Part0

theorem firstPortKeys17Part0 : firstR17Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR17Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey17_0_0, firstPortKey17_0_1, firstPortKey17_0_2, firstPortKey17_0_3, firstPortKey17_0_4, firstPortKey17_0_5, True.intro⟩
#print axioms firstPortKeys17Part0

theorem firstPortValues17 : firstR17.all firstRowOk = true := firstPortValues17Part0
#print axioms firstPortValues17

theorem firstPortKeys17 : firstR17.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys17Part0
#print axioms firstPortKeys17

end Conjectures.Erdos.P931.FourThree
