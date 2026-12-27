module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue6_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry44.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry45.2)) && ((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry46.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry49.2))) && (((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry52.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry58.2)) && ((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry64.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry75.2)))) = true := by decide +kernel

theorem firstPortValue6_0_0 : firstRowOk ((6,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_0_0_batch).1).1).1))
#print axioms firstPortValue6_0_0

theorem firstPortKey6_0_0 : decide (((6,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey6_0_0

theorem firstPortValue6_0_1 : firstRowOk ((6,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_0_0_batch).1).1).2))
#print axioms firstPortValue6_0_1

theorem firstPortKey6_0_1 : decide (((6,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey6_0_1

theorem firstPortValue6_0_2 : firstRowOk ((6,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry46 firstPortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_0_0_batch).1).2).1))
#print axioms firstPortValue6_0_2

theorem firstPortKey6_0_2 : decide (((6,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey6_0_2

theorem firstPortValue6_0_3 : firstRowOk ((6,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry49 firstPortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_0_0_batch).1).2).2))
#print axioms firstPortValue6_0_3

theorem firstPortKey6_0_3 : decide (((6,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey6_0_3

theorem firstPortValue6_0_4 : firstRowOk ((6,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry52 firstPortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_0_0_batch).2).1).1))
#print axioms firstPortValue6_0_4

theorem firstPortKey6_0_4 : decide (((6,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey6_0_4

theorem firstPortValue6_0_5 : firstRowOk ((6,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry58 firstPortBLookup58 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_0_0_batch).2).1).2))
#print axioms firstPortValue6_0_5

theorem firstPortKey6_0_5 : decide (((6,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem58)
#print axioms firstPortKey6_0_5

theorem firstPortValue6_0_6 : firstRowOk ((6,⟨1,1,1,1,6,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry64 firstPortBLookup64 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_0_0_batch).2).2).1))
#print axioms firstPortValue6_0_6

theorem firstPortKey6_0_6 : decide (((6,⟨1,1,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem64)
#print axioms firstPortKey6_0_6

theorem firstPortValue6_0_7 : firstRowOk ((6,⟨1,1,1,1,7,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry75 firstPortBLookup75 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_0_0_batch).2).2).2))
#print axioms firstPortValue6_0_7

theorem firstPortKey6_0_7 : decide (((6,⟨1,1,1,1,7,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem75)
#print axioms firstPortKey6_0_7

theorem firstPortValues6Part0 : firstR6Part0.all firstRowOk = true := by
  simp only [firstR6Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue6_0_0, firstPortValue6_0_1, firstPortValue6_0_2, firstPortValue6_0_3, firstPortValue6_0_4, firstPortValue6_0_5, firstPortValue6_0_6, firstPortValue6_0_7]
#print axioms firstPortValues6Part0

theorem firstPortKeys6Part0 : firstR6Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR6Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey6_0_0, firstPortKey6_0_1, firstPortKey6_0_2, firstPortKey6_0_3, firstPortKey6_0_4, firstPortKey6_0_5, firstPortKey6_0_6, firstPortKey6_0_7, True.intro⟩
#print axioms firstPortKeys6Part0

private theorem firstPortValue6_1_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry88.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry47.2)) && ((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry50.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry53.2))) && (((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry59.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry65.2)) && ((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry76.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry89.2)))) = true := by decide +kernel

theorem firstPortValue6_1_0 : firstRowOk ((6,⟨1,1,1,1,8,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry88 firstPortBLookup88 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_1_0_batch).1).1).1))
#print axioms firstPortValue6_1_0

theorem firstPortKey6_1_0 : decide (((6,⟨1,1,1,1,8,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem88)
#print axioms firstPortKey6_1_0

theorem firstPortValue6_1_1 : firstRowOk ((6,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry47 firstPortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_1_0_batch).1).1).2))
#print axioms firstPortValue6_1_1

theorem firstPortKey6_1_1 : decide (((6,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey6_1_1

theorem firstPortValue6_1_2 : firstRowOk ((6,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry50 firstPortBLookup50 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_1_0_batch).1).2).1))
#print axioms firstPortValue6_1_2

theorem firstPortKey6_1_2 : decide (((6,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey6_1_2

theorem firstPortValue6_1_3 : firstRowOk ((6,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry53 firstPortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_1_0_batch).1).2).2))
#print axioms firstPortValue6_1_3

theorem firstPortKey6_1_3 : decide (((6,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey6_1_3

theorem firstPortValue6_1_4 : firstRowOk ((6,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry59 firstPortBLookup59 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_1_0_batch).2).1).1))
#print axioms firstPortValue6_1_4

theorem firstPortKey6_1_4 : decide (((6,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem59)
#print axioms firstPortKey6_1_4

theorem firstPortValue6_1_5 : firstRowOk ((6,⟨1,1,1,1,4,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry65 firstPortBLookup65 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_1_0_batch).2).1).2))
#print axioms firstPortValue6_1_5

theorem firstPortKey6_1_5 : decide (((6,⟨1,1,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem65)
#print axioms firstPortKey6_1_5

theorem firstPortValue6_1_6 : firstRowOk ((6,⟨1,1,1,1,5,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry76 firstPortBLookup76 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_1_0_batch).2).2).1))
#print axioms firstPortValue6_1_6

theorem firstPortKey6_1_6 : decide (((6,⟨1,1,1,1,5,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem76)
#print axioms firstPortKey6_1_6

theorem firstPortValue6_1_7 : firstRowOk ((6,⟨1,1,1,1,6,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry89 firstPortBLookup89 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_1_0_batch).2).2).2))
#print axioms firstPortValue6_1_7

theorem firstPortKey6_1_7 : decide (((6,⟨1,1,1,1,6,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem89)
#print axioms firstPortKey6_1_7

theorem firstPortValues6Part1 : firstR6Part1.all firstRowOk = true := by
  simp only [firstR6Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue6_1_0, firstPortValue6_1_1, firstPortValue6_1_2, firstPortValue6_1_3, firstPortValue6_1_4, firstPortValue6_1_5, firstPortValue6_1_6, firstPortValue6_1_7]
#print axioms firstPortValues6Part1

theorem firstPortKeys6Part1 : firstR6Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR6Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey6_1_0, firstPortKey6_1_1, firstPortKey6_1_2, firstPortKey6_1_3, firstPortKey6_1_4, firstPortKey6_1_5, firstPortKey6_1_6, firstPortKey6_1_7, True.intro⟩
#print axioms firstPortKeys6Part1

private theorem firstPortValue6_2_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry54.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry60.2)) && ((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry66.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry77.2))) && (((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry90.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry67.2)) && ((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry78.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry91.2)))) = true := by decide +kernel

theorem firstPortValue6_2_0 : firstRowOk ((6,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry54 firstPortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_2_0_batch).1).1).1))
#print axioms firstPortValue6_2_0

theorem firstPortKey6_2_0 : decide (((6,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey6_2_0

theorem firstPortValue6_2_1 : firstRowOk ((6,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry60 firstPortBLookup60 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_2_0_batch).1).1).2))
#print axioms firstPortValue6_2_1

theorem firstPortKey6_2_1 : decide (((6,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem60)
#print axioms firstPortKey6_2_1

theorem firstPortValue6_2_2 : firstRowOk ((6,⟨1,1,1,1,2,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry66 firstPortBLookup66 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_2_0_batch).1).2).1))
#print axioms firstPortValue6_2_2

theorem firstPortKey6_2_2 : decide (((6,⟨1,1,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem66)
#print axioms firstPortKey6_2_2

theorem firstPortValue6_2_3 : firstRowOk ((6,⟨1,1,1,1,3,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry77 firstPortBLookup77 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_2_0_batch).1).2).2))
#print axioms firstPortValue6_2_3

theorem firstPortKey6_2_3 : decide (((6,⟨1,1,1,1,3,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem77)
#print axioms firstPortKey6_2_3

theorem firstPortValue6_2_4 : firstRowOk ((6,⟨1,1,1,1,4,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry90 firstPortBLookup90 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_2_0_batch).2).1).1))
#print axioms firstPortValue6_2_4

theorem firstPortKey6_2_4 : decide (((6,⟨1,1,1,1,4,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem90)
#print axioms firstPortKey6_2_4

theorem firstPortValue6_2_5 : firstRowOk ((6,⟨1,1,1,1,0,3⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry67 firstPortBLookup67 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_2_0_batch).2).1).2))
#print axioms firstPortValue6_2_5

theorem firstPortKey6_2_5 : decide (((6,⟨1,1,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem67)
#print axioms firstPortKey6_2_5

theorem firstPortValue6_2_6 : firstRowOk ((6,⟨1,1,1,1,1,3⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry78 firstPortBLookup78 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_2_0_batch).2).2).1))
#print axioms firstPortValue6_2_6

theorem firstPortKey6_2_6 : decide (((6,⟨1,1,1,1,1,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem78)
#print axioms firstPortKey6_2_6

theorem firstPortValue6_2_7 : firstRowOk ((6,⟨1,1,1,1,2,3⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry91 firstPortBLookup91 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_2_0_batch).2).2).2))
#print axioms firstPortValue6_2_7

theorem firstPortKey6_2_7 : decide (((6,⟨1,1,1,1,2,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem91)
#print axioms firstPortKey6_2_7

theorem firstPortValues6Part2 : firstR6Part2.all firstRowOk = true := by
  simp only [firstR6Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue6_2_0, firstPortValue6_2_1, firstPortValue6_2_2, firstPortValue6_2_3, firstPortValue6_2_4, firstPortValue6_2_5, firstPortValue6_2_6, firstPortValue6_2_7]
#print axioms firstPortValues6Part2

theorem firstPortKeys6Part2 : firstR6Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR6Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey6_2_0, firstPortKey6_2_1, firstPortKey6_2_2, firstPortKey6_2_3, firstPortKey6_2_4, firstPortKey6_2_5, firstPortKey6_2_6, firstPortKey6_2_7, True.intro⟩
#print axioms firstPortKeys6Part2

private theorem firstPortValue6_3_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry92.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry68.2)) && ((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry79.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry80.2))) && (((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry93.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry94.2)) && ((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry81.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry95.2)))) = true := by decide +kernel

theorem firstPortValue6_3_0 : firstRowOk ((6,⟨1,1,1,1,0,4⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry92 firstPortBLookup92 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_3_0_batch).1).1).1))
#print axioms firstPortValue6_3_0

theorem firstPortKey6_3_0 : decide (((6,⟨1,1,1,1,0,4⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem92)
#print axioms firstPortKey6_3_0

theorem firstPortValue6_3_1 : firstRowOk ((6,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry68 firstPortBLookup68 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_3_0_batch).1).1).2))
#print axioms firstPortValue6_3_1

theorem firstPortKey6_3_1 : decide (((6,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem68)
#print axioms firstPortKey6_3_1

theorem firstPortValue6_3_2 : firstRowOk ((6,⟨1,1,1,2,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry79 firstPortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_3_0_batch).1).2).1))
#print axioms firstPortValue6_3_2

theorem firstPortKey6_3_2 : decide (((6,⟨1,1,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem79)
#print axioms firstPortKey6_3_2

theorem firstPortValue6_3_3 : firstRowOk ((6,⟨1,1,1,2,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry80 firstPortBLookup80 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_3_0_batch).1).2).2))
#print axioms firstPortValue6_3_3

theorem firstPortKey6_3_3 : decide (((6,⟨1,1,1,2,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem80)
#print axioms firstPortKey6_3_3

theorem firstPortValue6_3_4 : firstRowOk ((6,⟨1,1,1,2,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry93 firstPortBLookup93 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_3_0_batch).2).1).1))
#print axioms firstPortValue6_3_4

theorem firstPortKey6_3_4 : decide (((6,⟨1,1,1,2,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem93)
#print axioms firstPortKey6_3_4

theorem firstPortValue6_3_5 : firstRowOk ((6,⟨1,1,1,2,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry94 firstPortBLookup94 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_3_0_batch).2).1).2))
#print axioms firstPortValue6_3_5

theorem firstPortKey6_3_5 : decide (((6,⟨1,1,1,2,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem94)
#print axioms firstPortKey6_3_5

theorem firstPortValue6_3_6 : firstRowOk ((6,⟨1,1,1,2,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry81 firstPortBLookup81 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_3_0_batch).2).2).1))
#print axioms firstPortValue6_3_6

theorem firstPortKey6_3_6 : decide (((6,⟨1,1,1,2,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem81)
#print axioms firstPortKey6_3_6

theorem firstPortValue6_3_7 : firstRowOk ((6,⟨1,1,1,2,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry95 firstPortBLookup95 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_3_0_batch).2).2).2))
#print axioms firstPortValue6_3_7

theorem firstPortKey6_3_7 : decide (((6,⟨1,1,1,2,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem95)
#print axioms firstPortKey6_3_7

theorem firstPortValues6Part3 : firstR6Part3.all firstRowOk = true := by
  simp only [firstR6Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue6_3_0, firstPortValue6_3_1, firstPortValue6_3_2, firstPortValue6_3_3, firstPortValue6_3_4, firstPortValue6_3_5, firstPortValue6_3_6, firstPortValue6_3_7]
#print axioms firstPortValues6Part3

theorem firstPortKeys6Part3 : firstR6Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR6Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey6_3_0, firstPortKey6_3_1, firstPortKey6_3_2, firstPortKey6_3_3, firstPortKey6_3_4, firstPortKey6_3_5, firstPortKey6_3_6, firstPortKey6_3_7, True.intro⟩
#print axioms firstPortKeys6Part3

private theorem firstPortValue6_4_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry96.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry97.2)) && ((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry98.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry48.2))) && (((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry51.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry55.2)) && ((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry61.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry69.2)))) = true := by decide +kernel

theorem firstPortValue6_4_0 : firstRowOk ((6,⟨1,1,1,2,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry96 firstPortBLookup96 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_4_0_batch).1).1).1))
#print axioms firstPortValue6_4_0

theorem firstPortKey6_4_0 : decide (((6,⟨1,1,1,2,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem96)
#print axioms firstPortKey6_4_0

theorem firstPortValue6_4_1 : firstRowOk ((6,⟨1,1,1,2,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry97 firstPortBLookup97 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_4_0_batch).1).1).2))
#print axioms firstPortValue6_4_1

theorem firstPortKey6_4_1 : decide (((6,⟨1,1,1,2,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem97)
#print axioms firstPortKey6_4_1

theorem firstPortValue6_4_2 : firstRowOk ((6,⟨1,1,1,3,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry98 firstPortBLookup98 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_4_0_batch).1).2).1))
#print axioms firstPortValue6_4_2

theorem firstPortKey6_4_2 : decide (((6,⟨1,1,1,3,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem98)
#print axioms firstPortKey6_4_2

theorem firstPortValue6_4_3 : firstRowOk ((6,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry48 firstPortBLookup48 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_4_0_batch).1).2).2))
#print axioms firstPortValue6_4_3

theorem firstPortKey6_4_3 : decide (((6,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey6_4_3

theorem firstPortValue6_4_4 : firstRowOk ((6,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry51 firstPortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_4_0_batch).2).1).1))
#print axioms firstPortValue6_4_4

theorem firstPortKey6_4_4 : decide (((6,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem51)
#print axioms firstPortKey6_4_4

theorem firstPortValue6_4_5 : firstRowOk ((6,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry55 firstPortBLookup55 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_4_0_batch).2).1).2))
#print axioms firstPortValue6_4_5

theorem firstPortKey6_4_5 : decide (((6,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem55)
#print axioms firstPortKey6_4_5

theorem firstPortValue6_4_6 : firstRowOk ((6,⟨1,1,2,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry61 firstPortBLookup61 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_4_0_batch).2).2).1))
#print axioms firstPortValue6_4_6

theorem firstPortKey6_4_6 : decide (((6,⟨1,1,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem61)
#print axioms firstPortKey6_4_6

theorem firstPortValue6_4_7 : firstRowOk ((6,⟨1,1,2,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry69 firstPortBLookup69 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_4_0_batch).2).2).2))
#print axioms firstPortValue6_4_7

theorem firstPortKey6_4_7 : decide (((6,⟨1,1,2,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem69)
#print axioms firstPortKey6_4_7

theorem firstPortValues6Part4 : firstR6Part4.all firstRowOk = true := by
  simp only [firstR6Part4, List.all_cons, List.all_nil, Bool.true_and, firstPortValue6_4_0, firstPortValue6_4_1, firstPortValue6_4_2, firstPortValue6_4_3, firstPortValue6_4_4, firstPortValue6_4_5, firstPortValue6_4_6, firstPortValue6_4_7]
#print axioms firstPortValues6Part4

theorem firstPortKeys6Part4 : firstR6Part4.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR6Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey6_4_0, firstPortKey6_4_1, firstPortKey6_4_2, firstPortKey6_4_3, firstPortKey6_4_4, firstPortKey6_4_5, firstPortKey6_4_6, firstPortKey6_4_7, True.intro⟩
#print axioms firstPortKeys6Part4

private theorem firstPortValue6_5_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry82.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry99.2)) && ((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry56.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry62.2))) && (((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry70.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry83.2)) && ((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry100.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry71.2)))) = true := by decide +kernel

theorem firstPortValue6_5_0 : firstRowOk ((6,⟨1,1,2,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry82 firstPortBLookup82 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_5_0_batch).1).1).1))
#print axioms firstPortValue6_5_0

theorem firstPortKey6_5_0 : decide (((6,⟨1,1,2,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem82)
#print axioms firstPortKey6_5_0

theorem firstPortValue6_5_1 : firstRowOk ((6,⟨1,1,2,1,6,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry99 firstPortBLookup99 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_5_0_batch).1).1).2))
#print axioms firstPortValue6_5_1

theorem firstPortKey6_5_1 : decide (((6,⟨1,1,2,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem99)
#print axioms firstPortKey6_5_1

theorem firstPortValue6_5_2 : firstRowOk ((6,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry56 firstPortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_5_0_batch).1).2).1))
#print axioms firstPortValue6_5_2

theorem firstPortKey6_5_2 : decide (((6,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem56)
#print axioms firstPortKey6_5_2

theorem firstPortValue6_5_3 : firstRowOk ((6,⟨1,1,2,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry62 firstPortBLookup62 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_5_0_batch).1).2).2))
#print axioms firstPortValue6_5_3

theorem firstPortKey6_5_3 : decide (((6,⟨1,1,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem62)
#print axioms firstPortKey6_5_3

theorem firstPortValue6_5_4 : firstRowOk ((6,⟨1,1,2,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry70 firstPortBLookup70 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_5_0_batch).2).1).1))
#print axioms firstPortValue6_5_4

theorem firstPortKey6_5_4 : decide (((6,⟨1,1,2,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem70)
#print axioms firstPortKey6_5_4

theorem firstPortValue6_5_5 : firstRowOk ((6,⟨1,1,2,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry83 firstPortBLookup83 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_5_0_batch).2).1).2))
#print axioms firstPortValue6_5_5

theorem firstPortKey6_5_5 : decide (((6,⟨1,1,2,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem83)
#print axioms firstPortKey6_5_5

theorem firstPortValue6_5_6 : firstRowOk ((6,⟨1,1,2,1,4,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry100 firstPortBLookup100 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_5_0_batch).2).2).1))
#print axioms firstPortValue6_5_6

theorem firstPortKey6_5_6 : decide (((6,⟨1,1,2,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem100)
#print axioms firstPortKey6_5_6

theorem firstPortValue6_5_7 : firstRowOk ((6,⟨1,1,2,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry71 firstPortBLookup71 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_5_0_batch).2).2).2))
#print axioms firstPortValue6_5_7

theorem firstPortKey6_5_7 : decide (((6,⟨1,1,2,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem71)
#print axioms firstPortKey6_5_7

theorem firstPortValues6Part5 : firstR6Part5.all firstRowOk = true := by
  simp only [firstR6Part5, List.all_cons, List.all_nil, Bool.true_and, firstPortValue6_5_0, firstPortValue6_5_1, firstPortValue6_5_2, firstPortValue6_5_3, firstPortValue6_5_4, firstPortValue6_5_5, firstPortValue6_5_6, firstPortValue6_5_7]
#print axioms firstPortValues6Part5

theorem firstPortKeys6Part5 : firstR6Part5.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR6Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey6_5_0, firstPortKey6_5_1, firstPortKey6_5_2, firstPortKey6_5_3, firstPortKey6_5_4, firstPortKey6_5_5, firstPortKey6_5_6, firstPortKey6_5_7, True.intro⟩
#print axioms firstPortKeys6Part5

private theorem firstPortValue6_6_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry84.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry101.2)) && ((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry102.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry57.2))) && (((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry63.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry72.2)) && ((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry85.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry103.2)))) = true := by decide +kernel

theorem firstPortValue6_6_0 : firstRowOk ((6,⟨1,1,2,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry84 firstPortBLookup84 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_6_0_batch).1).1).1))
#print axioms firstPortValue6_6_0

theorem firstPortKey6_6_0 : decide (((6,⟨1,1,2,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem84)
#print axioms firstPortKey6_6_0

theorem firstPortValue6_6_1 : firstRowOk ((6,⟨1,1,2,1,2,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry101 firstPortBLookup101 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_6_0_batch).1).1).2))
#print axioms firstPortValue6_6_1

theorem firstPortKey6_6_1 : decide (((6,⟨1,1,2,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem101)
#print axioms firstPortKey6_6_1

theorem firstPortValue6_6_2 : firstRowOk ((6,⟨1,1,2,1,0,3⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry102 firstPortBLookup102 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_6_0_batch).1).2).1))
#print axioms firstPortValue6_6_2

theorem firstPortKey6_6_2 : decide (((6,⟨1,1,2,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem102)
#print axioms firstPortKey6_6_2

theorem firstPortValue6_6_3 : firstRowOk ((6,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry57 firstPortBLookup57 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_6_0_batch).1).2).2))
#print axioms firstPortValue6_6_3

theorem firstPortKey6_6_3 : decide (((6,⟨1,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem57)
#print axioms firstPortKey6_6_3

theorem firstPortValue6_6_4 : firstRowOk ((6,⟨1,1,3,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry63 firstPortBLookup63 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_6_0_batch).2).1).1))
#print axioms firstPortValue6_6_4

theorem firstPortKey6_6_4 : decide (((6,⟨1,1,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem63)
#print axioms firstPortKey6_6_4

theorem firstPortValue6_6_5 : firstRowOk ((6,⟨1,1,3,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry72 firstPortBLookup72 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_6_0_batch).2).1).2))
#print axioms firstPortValue6_6_5

theorem firstPortKey6_6_5 : decide (((6,⟨1,1,3,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem72)
#print axioms firstPortKey6_6_5

theorem firstPortValue6_6_6 : firstRowOk ((6,⟨1,1,3,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry85 firstPortBLookup85 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_6_0_batch).2).2).1))
#print axioms firstPortValue6_6_6

theorem firstPortKey6_6_6 : decide (((6,⟨1,1,3,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem85)
#print axioms firstPortKey6_6_6

theorem firstPortValue6_6_7 : firstRowOk ((6,⟨1,1,3,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry103 firstPortBLookup103 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_6_0_batch).2).2).2))
#print axioms firstPortValue6_6_7

theorem firstPortKey6_6_7 : decide (((6,⟨1,1,3,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem103)
#print axioms firstPortKey6_6_7

theorem firstPortValues6Part6 : firstR6Part6.all firstRowOk = true := by
  simp only [firstR6Part6, List.all_cons, List.all_nil, Bool.true_and, firstPortValue6_6_0, firstPortValue6_6_1, firstPortValue6_6_2, firstPortValue6_6_3, firstPortValue6_6_4, firstPortValue6_6_5, firstPortValue6_6_6, firstPortValue6_6_7]
#print axioms firstPortValues6Part6

theorem firstPortKeys6Part6 : firstR6Part6.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR6Part6, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey6_6_0, firstPortKey6_6_1, firstPortKey6_6_2, firstPortKey6_6_3, firstPortKey6_6_4, firstPortKey6_6_5, firstPortKey6_6_6, firstPortKey6_6_7, True.intro⟩
#print axioms firstPortKeys6Part6

private theorem firstPortValue6_7_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry73.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry86.2)) && ((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry104.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry105.2))) && (((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry106.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry74.2)) && ((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry87.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry107.2)))) = true := by decide +kernel

theorem firstPortValue6_7_0 : firstRowOk ((6,⟨1,1,3,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry73 firstPortBLookup73 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_7_0_batch).1).1).1))
#print axioms firstPortValue6_7_0

theorem firstPortKey6_7_0 : decide (((6,⟨1,1,3,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem73)
#print axioms firstPortKey6_7_0

theorem firstPortValue6_7_1 : firstRowOk ((6,⟨1,1,3,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry86 firstPortBLookup86 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_7_0_batch).1).1).2))
#print axioms firstPortValue6_7_1

theorem firstPortKey6_7_1 : decide (((6,⟨1,1,3,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem86)
#print axioms firstPortKey6_7_1

theorem firstPortValue6_7_2 : firstRowOk ((6,⟨1,1,3,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry104 firstPortBLookup104 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_7_0_batch).1).2).1))
#print axioms firstPortValue6_7_2

theorem firstPortKey6_7_2 : decide (((6,⟨1,1,3,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem104)
#print axioms firstPortKey6_7_2

theorem firstPortValue6_7_3 : firstRowOk ((6,⟨1,1,3,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry105 firstPortBLookup105 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_7_0_batch).1).2).2))
#print axioms firstPortValue6_7_3

theorem firstPortKey6_7_3 : decide (((6,⟨1,1,3,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem105)
#print axioms firstPortKey6_7_3

theorem firstPortValue6_7_4 : firstRowOk ((6,⟨1,1,3,2,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry106 firstPortBLookup106 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_7_0_batch).2).1).1))
#print axioms firstPortValue6_7_4

theorem firstPortKey6_7_4 : decide (((6,⟨1,1,3,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem106)
#print axioms firstPortKey6_7_4

theorem firstPortValue6_7_5 : firstRowOk ((6,⟨1,1,4,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry74 firstPortBLookup74 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_7_0_batch).2).1).2))
#print axioms firstPortValue6_7_5

theorem firstPortKey6_7_5 : decide (((6,⟨1,1,4,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem74)
#print axioms firstPortKey6_7_5

theorem firstPortValue6_7_6 : firstRowOk ((6,⟨1,1,4,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry87 firstPortBLookup87 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_7_0_batch).2).2).1))
#print axioms firstPortValue6_7_6

theorem firstPortKey6_7_6 : decide (((6,⟨1,1,4,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem87)
#print axioms firstPortKey6_7_6

theorem firstPortValue6_7_7 : firstRowOk ((6,⟨1,1,4,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry107 firstPortBLookup107 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue6_7_0_batch).2).2).2))
#print axioms firstPortValue6_7_7

theorem firstPortKey6_7_7 : decide (((6,⟨1,1,4,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem107)
#print axioms firstPortKey6_7_7

theorem firstPortValues6Part7 : firstR6Part7.all firstRowOk = true := by
  simp only [firstR6Part7, List.all_cons, List.all_nil, Bool.true_and, firstPortValue6_7_0, firstPortValue6_7_1, firstPortValue6_7_2, firstPortValue6_7_3, firstPortValue6_7_4, firstPortValue6_7_5, firstPortValue6_7_6, firstPortValue6_7_7]
#print axioms firstPortValues6Part7

theorem firstPortKeys6Part7 : firstR6Part7.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR6Part7, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey6_7_0, firstPortKey6_7_1, firstPortKey6_7_2, firstPortKey6_7_3, firstPortKey6_7_4, firstPortKey6_7_5, firstPortKey6_7_6, firstPortKey6_7_7, True.intro⟩
#print axioms firstPortKeys6Part7

private theorem firstPortValue6_8_0_batch :
    ((sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry108.2) && (sparseRow (firstLookupBlock firstBlockCache 6) firstBEntry109.2)) = true := by decide +kernel

theorem firstPortValue6_8_0 : firstRowOk ((6,⟨1,1,4,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry108 firstPortBLookup108 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue6_8_0_batch).1))
#print axioms firstPortValue6_8_0

theorem firstPortKey6_8_0 : decide (((6,⟨1,1,4,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem108)
#print axioms firstPortKey6_8_0

theorem firstPortValue6_8_1 : firstRowOk ((6,⟨1,1,5,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 6 firstBEntry109 firstPortBLookup109 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue6_8_0_batch).2))
#print axioms firstPortValue6_8_1

theorem firstPortKey6_8_1 : decide (((6,⟨1,1,5,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem109)
#print axioms firstPortKey6_8_1

theorem firstPortValues6Part8 : firstR6Part8.all firstRowOk = true := by
  simp only [firstR6Part8, List.all_cons, List.all_nil, Bool.true_and, firstPortValue6_8_0, firstPortValue6_8_1]
#print axioms firstPortValues6Part8

theorem firstPortKeys6Part8 : firstR6Part8.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR6Part8, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey6_8_0, firstPortKey6_8_1, True.intro⟩
#print axioms firstPortKeys6Part8

theorem firstPortValues6 : firstR6.all firstRowOk = true := by
  simp only [firstR6, List.all_append, Bool.true_and, firstPortValues6Part0, firstPortValues6Part1, firstPortValues6Part2, firstPortValues6Part3, firstPortValues6Part4, firstPortValues6Part5, firstPortValues6Part6, firstPortValues6Part7, firstPortValues6Part8]
#print axioms firstPortValues6

theorem firstPortKeys6 : firstR6.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR6, List.all_append, Bool.true_and, firstPortKeys6Part0, firstPortKeys6Part1, firstPortKeys6Part2, firstPortKeys6Part3, firstPortKeys6Part4, firstPortKeys6Part5, firstPortKeys6Part6, firstPortKeys6Part7, firstPortKeys6Part8]
#print axioms firstPortKeys6

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue7_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 7) firstBEntry0.2) && (sparseRow (firstLookupBlock firstBlockCache 7) firstBEntry1.2)) && ((sparseRow (firstLookupBlock firstBlockCache 7) firstBEntry2.2) && (sparseRow (firstLookupBlock firstBlockCache 7) firstBEntry3.2))) && (((sparseRow (firstLookupBlock firstBlockCache 7) firstBEntry4.2) && (sparseRow (firstLookupBlock firstBlockCache 7) firstBEntry5.2)) && ((sparseRow (firstLookupBlock firstBlockCache 7) firstBEntry6.2) && (sparseRow (firstLookupBlock firstBlockCache 7) firstBEntry8.2)))) = true := by decide +kernel

theorem firstPortValue7_0_0 : firstRowOk ((7,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 7 firstBEntry0 firstPortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue7_0_0_batch).1).1).1))
#print axioms firstPortValue7_0_0

theorem firstPortKey7_0_0 : decide (((7,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey7_0_0

theorem firstPortValue7_0_1 : firstRowOk ((7,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 7 firstBEntry1 firstPortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue7_0_0_batch).1).1).2))
#print axioms firstPortValue7_0_1

theorem firstPortKey7_0_1 : decide (((7,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey7_0_1

theorem firstPortValue7_0_2 : firstRowOk ((7,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 7 firstBEntry2 firstPortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue7_0_0_batch).1).2).1))
#print axioms firstPortValue7_0_2

theorem firstPortKey7_0_2 : decide (((7,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem2)
#print axioms firstPortKey7_0_2

theorem firstPortValue7_0_3 : firstRowOk ((7,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 7 firstBEntry3 firstPortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue7_0_0_batch).1).2).2))
#print axioms firstPortValue7_0_3

theorem firstPortKey7_0_3 : decide (((7,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem3)
#print axioms firstPortKey7_0_3

theorem firstPortValue7_0_4 : firstRowOk ((7,⟨1,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 7 firstBEntry4 firstPortBLookup4 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue7_0_0_batch).2).1).1))
#print axioms firstPortValue7_0_4

theorem firstPortKey7_0_4 : decide (((7,⟨1,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem4)
#print axioms firstPortKey7_0_4

theorem firstPortValue7_0_5 : firstRowOk ((7,⟨1,0,1,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 7 firstBEntry5 firstPortBLookup5 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue7_0_0_batch).2).1).2))
#print axioms firstPortValue7_0_5

theorem firstPortKey7_0_5 : decide (((7,⟨1,0,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem5)
#print axioms firstPortKey7_0_5

theorem firstPortValue7_0_6 : firstRowOk ((7,⟨1,0,1,1,6,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 7 firstBEntry6 firstPortBLookup6 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue7_0_0_batch).2).2).1))
#print axioms firstPortValue7_0_6

theorem firstPortKey7_0_6 : decide (((7,⟨1,0,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem6)
#print axioms firstPortKey7_0_6

theorem firstPortValue7_0_7 : firstRowOk ((7,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 7 firstBEntry8 firstPortBLookup8 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue7_0_0_batch).2).2).2))
#print axioms firstPortValue7_0_7

theorem firstPortKey7_0_7 : decide (((7,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem8)
#print axioms firstPortKey7_0_7

theorem firstPortValues7Part0 : firstR7Part0.all firstRowOk = true := by
  simp only [firstR7Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue7_0_0, firstPortValue7_0_1, firstPortValue7_0_2, firstPortValue7_0_3, firstPortValue7_0_4, firstPortValue7_0_5, firstPortValue7_0_6, firstPortValue7_0_7]
#print axioms firstPortValues7Part0

theorem firstPortKeys7Part0 : firstR7Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR7Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey7_0_0, firstPortKey7_0_1, firstPortKey7_0_2, firstPortKey7_0_3, firstPortKey7_0_4, firstPortKey7_0_5, firstPortKey7_0_6, firstPortKey7_0_7, True.intro⟩
#print axioms firstPortKeys7Part0

private theorem firstPortValue7_1_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 7) firstBEntry9.2) && (sparseRow (firstLookupBlock firstBlockCache 7) firstBEntry10.2)) && ((sparseRow (firstLookupBlock firstBlockCache 7) firstBEntry11.2) && (sparseRow (firstLookupBlock firstBlockCache 7) firstBEntry12.2))) && (((sparseRow (firstLookupBlock firstBlockCache 7) firstBEntry14.2) && (sparseRow (firstLookupBlock firstBlockCache 7) firstBEntry15.2)) && ((sparseRow (firstLookupBlock firstBlockCache 7) firstBEntry16.2) && (sparseRow (firstLookupBlock firstBlockCache 7) firstBEntry18.2)))) = true := by decide +kernel

theorem firstPortValue7_1_0 : firstRowOk ((7,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 7 firstBEntry9 firstPortBLookup9 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue7_1_0_batch).1).1).1))
#print axioms firstPortValue7_1_0

theorem firstPortKey7_1_0 : decide (((7,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem9)
#print axioms firstPortKey7_1_0

theorem firstPortValue7_1_1 : firstRowOk ((7,⟨1,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 7 firstBEntry10 firstPortBLookup10 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue7_1_0_batch).1).1).2))
#print axioms firstPortValue7_1_1

theorem firstPortKey7_1_1 : decide (((7,⟨1,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem10)
#print axioms firstPortKey7_1_1

theorem firstPortValue7_1_2 : firstRowOk ((7,⟨1,0,1,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 7 firstBEntry11 firstPortBLookup11 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue7_1_0_batch).1).2).1))
#print axioms firstPortValue7_1_2

theorem firstPortKey7_1_2 : decide (((7,⟨1,0,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem11)
#print axioms firstPortKey7_1_2

theorem firstPortValue7_1_3 : firstRowOk ((7,⟨1,0,1,1,4,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 7 firstBEntry12 firstPortBLookup12 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue7_1_0_batch).1).2).2))
#print axioms firstPortValue7_1_3

theorem firstPortKey7_1_3 : decide (((7,⟨1,0,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem12)
#print axioms firstPortKey7_1_3

theorem firstPortValue7_1_4 : firstRowOk ((7,⟨1,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 7 firstBEntry14 firstPortBLookup14 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue7_1_0_batch).2).1).1))
#print axioms firstPortValue7_1_4

theorem firstPortKey7_1_4 : decide (((7,⟨1,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem14)
#print axioms firstPortKey7_1_4

theorem firstPortValue7_1_5 : firstRowOk ((7,⟨1,0,1,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 7 firstBEntry15 firstPortBLookup15 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue7_1_0_batch).2).1).2))
#print axioms firstPortValue7_1_5

theorem firstPortKey7_1_5 : decide (((7,⟨1,0,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem15)
#print axioms firstPortKey7_1_5

theorem firstPortValue7_1_6 : firstRowOk ((7,⟨1,0,1,1,2,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 7 firstBEntry16 firstPortBLookup16 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue7_1_0_batch).2).2).1))
#print axioms firstPortValue7_1_6

theorem firstPortKey7_1_6 : decide (((7,⟨1,0,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem16)
#print axioms firstPortKey7_1_6

theorem firstPortValue7_1_7 : firstRowOk ((7,⟨1,0,1,1,0,3⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 7 firstBEntry18 firstPortBLookup18 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue7_1_0_batch).2).2).2))
#print axioms firstPortValue7_1_7

theorem firstPortKey7_1_7 : decide (((7,⟨1,0,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem18)
#print axioms firstPortKey7_1_7

theorem firstPortValues7Part1 : firstR7Part1.all firstRowOk = true := by
  simp only [firstR7Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue7_1_0, firstPortValue7_1_1, firstPortValue7_1_2, firstPortValue7_1_3, firstPortValue7_1_4, firstPortValue7_1_5, firstPortValue7_1_6, firstPortValue7_1_7]
#print axioms firstPortValues7Part1

theorem firstPortKeys7Part1 : firstR7Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR7Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey7_1_0, firstPortKey7_1_1, firstPortKey7_1_2, firstPortKey7_1_3, firstPortKey7_1_4, firstPortKey7_1_5, firstPortKey7_1_6, firstPortKey7_1_7, True.intro⟩
#print axioms firstPortKeys7Part1

private theorem firstPortValue7_2_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 7) firstBEntry20.2) && (sparseRow (firstLookupBlock firstBlockCache 7) firstBEntry21.2)) && ((sparseRow (firstLookupBlock firstBlockCache 7) firstBEntry24.2) && (sparseRow (firstLookupBlock firstBlockCache 7) firstBEntry25.2))) && (((sparseRow (firstLookupBlock firstBlockCache 7) firstBEntry26.2) && (sparseRow (firstLookupBlock firstBlockCache 7) firstBEntry27.2)) && ((sparseRow (firstLookupBlock firstBlockCache 7) firstBEntry30.2) && (sparseRow (firstLookupBlock firstBlockCache 7) firstBEntry31.2)))) = true := by decide +kernel

theorem firstPortValue7_2_0 : firstRowOk ((7,⟨1,0,1,2,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 7 firstBEntry20 firstPortBLookup20 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue7_2_0_batch).1).1).1))
#print axioms firstPortValue7_2_0

theorem firstPortKey7_2_0 : decide (((7,⟨1,0,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem20)
#print axioms firstPortKey7_2_0

theorem firstPortValue7_2_1 : firstRowOk ((7,⟨1,0,1,2,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 7 firstBEntry21 firstPortBLookup21 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue7_2_0_batch).1).1).2))
#print axioms firstPortValue7_2_1

theorem firstPortKey7_2_1 : decide (((7,⟨1,0,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem21)
#print axioms firstPortKey7_2_1

theorem firstPortValue7_2_2 : firstRowOk ((7,⟨1,0,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 7 firstBEntry24 firstPortBLookup24 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue7_2_0_batch).1).2).1))
#print axioms firstPortValue7_2_2

theorem firstPortKey7_2_2 : decide (((7,⟨1,0,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem24)
#print axioms firstPortKey7_2_2

theorem firstPortValue7_2_3 : firstRowOk ((7,⟨1,0,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 7 firstBEntry25 firstPortBLookup25 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue7_2_0_batch).1).2).2))
#print axioms firstPortValue7_2_3

theorem firstPortKey7_2_3 : decide (((7,⟨1,0,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem25)
#print axioms firstPortKey7_2_3

theorem firstPortValue7_2_4 : firstRowOk ((7,⟨1,0,2,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 7 firstBEntry26 firstPortBLookup26 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue7_2_0_batch).2).1).1))
#print axioms firstPortValue7_2_4

theorem firstPortKey7_2_4 : decide (((7,⟨1,0,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem26)
#print axioms firstPortKey7_2_4

theorem firstPortValue7_2_5 : firstRowOk ((7,⟨1,0,2,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 7 firstBEntry27 firstPortBLookup27 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue7_2_0_batch).2).1).2))
#print axioms firstPortValue7_2_5

theorem firstPortKey7_2_5 : decide (((7,⟨1,0,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem27)
#print axioms firstPortKey7_2_5

theorem firstPortValue7_2_6 : firstRowOk ((7,⟨1,0,2,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 7 firstBEntry30 firstPortBLookup30 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue7_2_0_batch).2).2).1))
#print axioms firstPortValue7_2_6

theorem firstPortKey7_2_6 : decide (((7,⟨1,0,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem30)
#print axioms firstPortKey7_2_6

theorem firstPortValue7_2_7 : firstRowOk ((7,⟨1,0,2,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 7 firstBEntry31 firstPortBLookup31 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue7_2_0_batch).2).2).2))
#print axioms firstPortValue7_2_7

theorem firstPortKey7_2_7 : decide (((7,⟨1,0,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem31)
#print axioms firstPortKey7_2_7

theorem firstPortValues7Part2 : firstR7Part2.all firstRowOk = true := by
  simp only [firstR7Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue7_2_0, firstPortValue7_2_1, firstPortValue7_2_2, firstPortValue7_2_3, firstPortValue7_2_4, firstPortValue7_2_5, firstPortValue7_2_6, firstPortValue7_2_7]
#print axioms firstPortValues7Part2

theorem firstPortKeys7Part2 : firstR7Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR7Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey7_2_0, firstPortKey7_2_1, firstPortKey7_2_2, firstPortKey7_2_3, firstPortKey7_2_4, firstPortKey7_2_5, firstPortKey7_2_6, firstPortKey7_2_7, True.intro⟩
#print axioms firstPortKeys7Part2

private theorem firstPortValue7_3_0_batch :
    ((sparseRow (firstLookupBlock firstBlockCache 7) firstBEntry36.2) && ((sparseRow (firstLookupBlock firstBlockCache 7) firstBEntry44.2) && (sparseRow (firstLookupBlock firstBlockCache 7) firstBEntry45.2))) = true := by decide +kernel

theorem firstPortValue7_3_0 : firstRowOk ((7,⟨1,0,3,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 7 firstBEntry36 firstPortBLookup36 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue7_3_0_batch).1))
#print axioms firstPortValue7_3_0

theorem firstPortKey7_3_0 : decide (((7,⟨1,0,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem36)
#print axioms firstPortKey7_3_0

theorem firstPortValue7_3_1 : firstRowOk ((7,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 7 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue7_3_0_batch).2).1))
#print axioms firstPortValue7_3_1

theorem firstPortKey7_3_1 : decide (((7,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey7_3_1

theorem firstPortValue7_3_2 : firstRowOk ((7,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 7 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue7_3_0_batch).2).2))
#print axioms firstPortValue7_3_2

theorem firstPortKey7_3_2 : decide (((7,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey7_3_2

theorem firstPortValues7Part3 : firstR7Part3.all firstRowOk = true := by
  simp only [firstR7Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue7_3_0, firstPortValue7_3_1, firstPortValue7_3_2]
#print axioms firstPortValues7Part3

theorem firstPortKeys7Part3 : firstR7Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR7Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey7_3_0, firstPortKey7_3_1, firstPortKey7_3_2, True.intro⟩
#print axioms firstPortKeys7Part3

theorem firstPortValues7 : firstR7.all firstRowOk = true := by
  simp only [firstR7, List.all_append, Bool.true_and, firstPortValues7Part0, firstPortValues7Part1, firstPortValues7Part2, firstPortValues7Part3]
#print axioms firstPortValues7

theorem firstPortKeys7 : firstR7.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR7, List.all_append, Bool.true_and, firstPortKeys7Part0, firstPortKeys7Part1, firstPortKeys7Part2, firstPortKeys7Part3]
#print axioms firstPortKeys7

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue8_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 8) firstBEntry0.2) && (sparseRow (firstLookupBlock firstBlockCache 8) firstBEntry1.2)) && ((sparseRow (firstLookupBlock firstBlockCache 8) firstBEntry2.2) && (sparseRow (firstLookupBlock firstBlockCache 8) firstBEntry3.2))) && (((sparseRow (firstLookupBlock firstBlockCache 8) firstBEntry4.2) && (sparseRow (firstLookupBlock firstBlockCache 8) firstBEntry8.2)) && ((sparseRow (firstLookupBlock firstBlockCache 8) firstBEntry9.2) && (sparseRow (firstLookupBlock firstBlockCache 8) firstBEntry10.2)))) = true := by decide +kernel

theorem firstPortValue8_0_0 : firstRowOk ((8,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 8 firstBEntry0 firstPortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue8_0_0_batch).1).1).1))
#print axioms firstPortValue8_0_0

theorem firstPortKey8_0_0 : decide (((8,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey8_0_0

theorem firstPortValue8_0_1 : firstRowOk ((8,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 8 firstBEntry1 firstPortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue8_0_0_batch).1).1).2))
#print axioms firstPortValue8_0_1

theorem firstPortKey8_0_1 : decide (((8,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey8_0_1

theorem firstPortValue8_0_2 : firstRowOk ((8,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 8 firstBEntry2 firstPortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue8_0_0_batch).1).2).1))
#print axioms firstPortValue8_0_2

theorem firstPortKey8_0_2 : decide (((8,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem2)
#print axioms firstPortKey8_0_2

theorem firstPortValue8_0_3 : firstRowOk ((8,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 8 firstBEntry3 firstPortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue8_0_0_batch).1).2).2))
#print axioms firstPortValue8_0_3

theorem firstPortKey8_0_3 : decide (((8,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem3)
#print axioms firstPortKey8_0_3

theorem firstPortValue8_0_4 : firstRowOk ((8,⟨1,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 8 firstBEntry4 firstPortBLookup4 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue8_0_0_batch).2).1).1))
#print axioms firstPortValue8_0_4

theorem firstPortKey8_0_4 : decide (((8,⟨1,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem4)
#print axioms firstPortKey8_0_4

theorem firstPortValue8_0_5 : firstRowOk ((8,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 8 firstBEntry8 firstPortBLookup8 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue8_0_0_batch).2).1).2))
#print axioms firstPortValue8_0_5

theorem firstPortKey8_0_5 : decide (((8,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem8)
#print axioms firstPortKey8_0_5

theorem firstPortValue8_0_6 : firstRowOk ((8,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 8 firstBEntry9 firstPortBLookup9 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue8_0_0_batch).2).2).1))
#print axioms firstPortValue8_0_6

theorem firstPortKey8_0_6 : decide (((8,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem9)
#print axioms firstPortKey8_0_6

theorem firstPortValue8_0_7 : firstRowOk ((8,⟨1,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 8 firstBEntry10 firstPortBLookup10 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue8_0_0_batch).2).2).2))
#print axioms firstPortValue8_0_7

theorem firstPortKey8_0_7 : decide (((8,⟨1,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem10)
#print axioms firstPortKey8_0_7

theorem firstPortValues8Part0 : firstR8Part0.all firstRowOk = true := by
  simp only [firstR8Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue8_0_0, firstPortValue8_0_1, firstPortValue8_0_2, firstPortValue8_0_3, firstPortValue8_0_4, firstPortValue8_0_5, firstPortValue8_0_6, firstPortValue8_0_7]
#print axioms firstPortValues8Part0

theorem firstPortKeys8Part0 : firstR8Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR8Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey8_0_0, firstPortKey8_0_1, firstPortKey8_0_2, firstPortKey8_0_3, firstPortKey8_0_4, firstPortKey8_0_5, firstPortKey8_0_6, firstPortKey8_0_7, True.intro⟩
#print axioms firstPortKeys8Part0

private theorem firstPortValue8_1_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 8) firstBEntry14.2) && ((sparseRow (firstLookupBlock firstBlockCache 8) firstBEntry24.2) && (sparseRow (firstLookupBlock firstBlockCache 8) firstBEntry25.2))) && (((sparseRow (firstLookupBlock firstBlockCache 8) firstBEntry44.2) && (sparseRow (firstLookupBlock firstBlockCache 8) firstBEntry45.2)) && ((sparseRow (firstLookupBlock firstBlockCache 8) firstBEntry46.2) && (sparseRow (firstLookupBlock firstBlockCache 8) firstBEntry47.2)))) = true := by decide +kernel

theorem firstPortValue8_1_0 : firstRowOk ((8,⟨1,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 8 firstBEntry14 firstPortBLookup14 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue8_1_0_batch).1).1))
#print axioms firstPortValue8_1_0

theorem firstPortKey8_1_0 : decide (((8,⟨1,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem14)
#print axioms firstPortKey8_1_0

theorem firstPortValue8_1_1 : firstRowOk ((8,⟨1,0,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 8 firstBEntry24 firstPortBLookup24 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue8_1_0_batch).1).2).1))
#print axioms firstPortValue8_1_1

theorem firstPortKey8_1_1 : decide (((8,⟨1,0,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem24)
#print axioms firstPortKey8_1_1

theorem firstPortValue8_1_2 : firstRowOk ((8,⟨1,0,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 8 firstBEntry25 firstPortBLookup25 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue8_1_0_batch).1).2).2))
#print axioms firstPortValue8_1_2

theorem firstPortKey8_1_2 : decide (((8,⟨1,0,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem25)
#print axioms firstPortKey8_1_2

theorem firstPortValue8_1_3 : firstRowOk ((8,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 8 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue8_1_0_batch).2).1).1))
#print axioms firstPortValue8_1_3

theorem firstPortKey8_1_3 : decide (((8,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey8_1_3

theorem firstPortValue8_1_4 : firstRowOk ((8,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 8 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue8_1_0_batch).2).1).2))
#print axioms firstPortValue8_1_4

theorem firstPortKey8_1_4 : decide (((8,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey8_1_4

theorem firstPortValue8_1_5 : firstRowOk ((8,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 8 firstBEntry46 firstPortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue8_1_0_batch).2).2).1))
#print axioms firstPortValue8_1_5

theorem firstPortKey8_1_5 : decide (((8,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey8_1_5

theorem firstPortValue8_1_6 : firstRowOk ((8,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 8 firstBEntry47 firstPortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue8_1_0_batch).2).2).2))
#print axioms firstPortValue8_1_6

theorem firstPortKey8_1_6 : decide (((8,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey8_1_6

theorem firstPortValues8Part1 : firstR8Part1.all firstRowOk = true := by
  simp only [firstR8Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue8_1_0, firstPortValue8_1_1, firstPortValue8_1_2, firstPortValue8_1_3, firstPortValue8_1_4, firstPortValue8_1_5, firstPortValue8_1_6]
#print axioms firstPortValues8Part1

theorem firstPortKeys8Part1 : firstR8Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR8Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey8_1_0, firstPortKey8_1_1, firstPortKey8_1_2, firstPortKey8_1_3, firstPortKey8_1_4, firstPortKey8_1_5, firstPortKey8_1_6, True.intro⟩
#print axioms firstPortKeys8Part1

theorem firstPortValues8 : firstR8.all firstRowOk = true := by
  simp only [firstR8, List.all_append, Bool.true_and, firstPortValues8Part0, firstPortValues8Part1]
#print axioms firstPortValues8

theorem firstPortKeys8 : firstR8.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR8, List.all_append, Bool.true_and, firstPortKeys8Part0, firstPortKeys8Part1]
#print axioms firstPortKeys8

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue9_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 9) firstBEntry0.2) && (sparseRow (firstLookupBlock firstBlockCache 9) firstBEntry1.2)) && ((sparseRow (firstLookupBlock firstBlockCache 9) firstBEntry2.2) && (sparseRow (firstLookupBlock firstBlockCache 9) firstBEntry8.2))) && (((sparseRow (firstLookupBlock firstBlockCache 9) firstBEntry44.2) && (sparseRow (firstLookupBlock firstBlockCache 9) firstBEntry45.2)) && ((sparseRow (firstLookupBlock firstBlockCache 9) firstBEntry46.2) && (sparseRow (firstLookupBlock firstBlockCache 9) firstBEntry49.2)))) = true := by decide +kernel

theorem firstPortValue9_0_0 : firstRowOk ((9,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 9 firstBEntry0 firstPortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue9_0_0_batch).1).1).1))
#print axioms firstPortValue9_0_0

theorem firstPortKey9_0_0 : decide (((9,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey9_0_0

theorem firstPortValue9_0_1 : firstRowOk ((9,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 9 firstBEntry1 firstPortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue9_0_0_batch).1).1).2))
#print axioms firstPortValue9_0_1

theorem firstPortKey9_0_1 : decide (((9,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey9_0_1

theorem firstPortValue9_0_2 : firstRowOk ((9,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 9 firstBEntry2 firstPortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue9_0_0_batch).1).2).1))
#print axioms firstPortValue9_0_2

theorem firstPortKey9_0_2 : decide (((9,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem2)
#print axioms firstPortKey9_0_2

theorem firstPortValue9_0_3 : firstRowOk ((9,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 9 firstBEntry8 firstPortBLookup8 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue9_0_0_batch).1).2).2))
#print axioms firstPortValue9_0_3

theorem firstPortKey9_0_3 : decide (((9,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem8)
#print axioms firstPortKey9_0_3

theorem firstPortValue9_0_4 : firstRowOk ((9,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 9 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue9_0_0_batch).2).1).1))
#print axioms firstPortValue9_0_4

theorem firstPortKey9_0_4 : decide (((9,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey9_0_4

theorem firstPortValue9_0_5 : firstRowOk ((9,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 9 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue9_0_0_batch).2).1).2))
#print axioms firstPortValue9_0_5

theorem firstPortKey9_0_5 : decide (((9,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey9_0_5

theorem firstPortValue9_0_6 : firstRowOk ((9,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 9 firstBEntry46 firstPortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue9_0_0_batch).2).2).1))
#print axioms firstPortValue9_0_6

theorem firstPortKey9_0_6 : decide (((9,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey9_0_6

theorem firstPortValue9_0_7 : firstRowOk ((9,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 9 firstBEntry49 firstPortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue9_0_0_batch).2).2).2))
#print axioms firstPortValue9_0_7

theorem firstPortKey9_0_7 : decide (((9,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey9_0_7

theorem firstPortValues9Part0 : firstR9Part0.all firstRowOk = true := by
  simp only [firstR9Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue9_0_0, firstPortValue9_0_1, firstPortValue9_0_2, firstPortValue9_0_3, firstPortValue9_0_4, firstPortValue9_0_5, firstPortValue9_0_6, firstPortValue9_0_7]
#print axioms firstPortValues9Part0

theorem firstPortKeys9Part0 : firstR9Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR9Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey9_0_0, firstPortKey9_0_1, firstPortKey9_0_2, firstPortKey9_0_3, firstPortKey9_0_4, firstPortKey9_0_5, firstPortKey9_0_6, firstPortKey9_0_7, True.intro⟩
#print axioms firstPortKeys9Part0

private theorem firstPortValue9_1_0_batch :
    ((sparseRow (firstLookupBlock firstBlockCache 9) firstBEntry47.2) && ((sparseRow (firstLookupBlock firstBlockCache 9) firstBEntry50.2) && (sparseRow (firstLookupBlock firstBlockCache 9) firstBEntry48.2))) = true := by decide +kernel

theorem firstPortValue9_1_0 : firstRowOk ((9,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 9 firstBEntry47 firstPortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue9_1_0_batch).1))
#print axioms firstPortValue9_1_0

theorem firstPortKey9_1_0 : decide (((9,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey9_1_0

theorem firstPortValue9_1_1 : firstRowOk ((9,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 9 firstBEntry50 firstPortBLookup50 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue9_1_0_batch).2).1))
#print axioms firstPortValue9_1_1

theorem firstPortKey9_1_1 : decide (((9,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey9_1_1

theorem firstPortValue9_1_2 : firstRowOk ((9,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 9 firstBEntry48 firstPortBLookup48 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue9_1_0_batch).2).2))
#print axioms firstPortValue9_1_2

theorem firstPortKey9_1_2 : decide (((9,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey9_1_2

theorem firstPortValues9Part1 : firstR9Part1.all firstRowOk = true := by
  simp only [firstR9Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue9_1_0, firstPortValue9_1_1, firstPortValue9_1_2]
#print axioms firstPortValues9Part1

theorem firstPortKeys9Part1 : firstR9Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR9Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey9_1_0, firstPortKey9_1_1, firstPortKey9_1_2, True.intro⟩
#print axioms firstPortKeys9Part1

theorem firstPortValues9 : firstR9.all firstRowOk = true := by
  simp only [firstR9, List.all_append, Bool.true_and, firstPortValues9Part0, firstPortValues9Part1]
#print axioms firstPortValues9

theorem firstPortKeys9 : firstR9.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR9, List.all_append, Bool.true_and, firstPortKeys9Part0, firstPortKeys9Part1]
#print axioms firstPortKeys9

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue10_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 10) firstBEntry0.2) && (sparseRow (firstLookupBlock firstBlockCache 10) firstBEntry44.2)) && ((sparseRow (firstLookupBlock firstBlockCache 10) firstBEntry45.2) && (sparseRow (firstLookupBlock firstBlockCache 10) firstBEntry46.2))) && (((sparseRow (firstLookupBlock firstBlockCache 10) firstBEntry49.2) && (sparseRow (firstLookupBlock firstBlockCache 10) firstBEntry52.2)) && ((sparseRow (firstLookupBlock firstBlockCache 10) firstBEntry47.2) && (sparseRow (firstLookupBlock firstBlockCache 10) firstBEntry50.2)))) = true := by decide +kernel

theorem firstPortValue10_0_0 : firstRowOk ((10,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 10 firstBEntry0 firstPortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue10_0_0_batch).1).1).1))
#print axioms firstPortValue10_0_0

theorem firstPortKey10_0_0 : decide (((10,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey10_0_0

theorem firstPortValue10_0_1 : firstRowOk ((10,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 10 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue10_0_0_batch).1).1).2))
#print axioms firstPortValue10_0_1

theorem firstPortKey10_0_1 : decide (((10,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey10_0_1

theorem firstPortValue10_0_2 : firstRowOk ((10,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 10 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue10_0_0_batch).1).2).1))
#print axioms firstPortValue10_0_2

theorem firstPortKey10_0_2 : decide (((10,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey10_0_2

theorem firstPortValue10_0_3 : firstRowOk ((10,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 10 firstBEntry46 firstPortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue10_0_0_batch).1).2).2))
#print axioms firstPortValue10_0_3

theorem firstPortKey10_0_3 : decide (((10,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey10_0_3

theorem firstPortValue10_0_4 : firstRowOk ((10,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 10 firstBEntry49 firstPortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue10_0_0_batch).2).1).1))
#print axioms firstPortValue10_0_4

theorem firstPortKey10_0_4 : decide (((10,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey10_0_4

theorem firstPortValue10_0_5 : firstRowOk ((10,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 10 firstBEntry52 firstPortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue10_0_0_batch).2).1).2))
#print axioms firstPortValue10_0_5

theorem firstPortKey10_0_5 : decide (((10,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey10_0_5

theorem firstPortValue10_0_6 : firstRowOk ((10,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 10 firstBEntry47 firstPortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue10_0_0_batch).2).2).1))
#print axioms firstPortValue10_0_6

theorem firstPortKey10_0_6 : decide (((10,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey10_0_6

theorem firstPortValue10_0_7 : firstRowOk ((10,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 10 firstBEntry50 firstPortBLookup50 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue10_0_0_batch).2).2).2))
#print axioms firstPortValue10_0_7

theorem firstPortKey10_0_7 : decide (((10,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey10_0_7

theorem firstPortValues10Part0 : firstR10Part0.all firstRowOk = true := by
  simp only [firstR10Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue10_0_0, firstPortValue10_0_1, firstPortValue10_0_2, firstPortValue10_0_3, firstPortValue10_0_4, firstPortValue10_0_5, firstPortValue10_0_6, firstPortValue10_0_7]
#print axioms firstPortValues10Part0

theorem firstPortKeys10Part0 : firstR10Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR10Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey10_0_0, firstPortKey10_0_1, firstPortKey10_0_2, firstPortKey10_0_3, firstPortKey10_0_4, firstPortKey10_0_5, firstPortKey10_0_6, firstPortKey10_0_7, True.intro⟩
#print axioms firstPortKeys10Part0

private theorem firstPortValue10_1_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 10) firstBEntry53.2) && (sparseRow (firstLookupBlock firstBlockCache 10) firstBEntry54.2)) && ((sparseRow (firstLookupBlock firstBlockCache 10) firstBEntry48.2) && (sparseRow (firstLookupBlock firstBlockCache 10) firstBEntry51.2))) = true := by decide +kernel

theorem firstPortValue10_1_0 : firstRowOk ((10,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 10 firstBEntry53 firstPortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue10_1_0_batch).1).1))
#print axioms firstPortValue10_1_0

theorem firstPortKey10_1_0 : decide (((10,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey10_1_0

theorem firstPortValue10_1_1 : firstRowOk ((10,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 10 firstBEntry54 firstPortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue10_1_0_batch).1).2))
#print axioms firstPortValue10_1_1

theorem firstPortKey10_1_1 : decide (((10,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey10_1_1

theorem firstPortValue10_1_2 : firstRowOk ((10,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 10 firstBEntry48 firstPortBLookup48 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue10_1_0_batch).2).1))
#print axioms firstPortValue10_1_2

theorem firstPortKey10_1_2 : decide (((10,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey10_1_2

theorem firstPortValue10_1_3 : firstRowOk ((10,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 10 firstBEntry51 firstPortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue10_1_0_batch).2).2))
#print axioms firstPortValue10_1_3

theorem firstPortKey10_1_3 : decide (((10,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem51)
#print axioms firstPortKey10_1_3

theorem firstPortValues10Part1 : firstR10Part1.all firstRowOk = true := by
  simp only [firstR10Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue10_1_0, firstPortValue10_1_1, firstPortValue10_1_2, firstPortValue10_1_3]
#print axioms firstPortValues10Part1

theorem firstPortKeys10Part1 : firstR10Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR10Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey10_1_0, firstPortKey10_1_1, firstPortKey10_1_2, firstPortKey10_1_3, True.intro⟩
#print axioms firstPortKeys10Part1

theorem firstPortValues10 : firstR10.all firstRowOk = true := by
  simp only [firstR10, List.all_append, Bool.true_and, firstPortValues10Part0, firstPortValues10Part1]
#print axioms firstPortValues10

theorem firstPortKeys10 : firstR10.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR10, List.all_append, Bool.true_and, firstPortKeys10Part0, firstPortKeys10Part1]
#print axioms firstPortKeys10

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue11_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 11) firstBEntry44.2) && (sparseRow (firstLookupBlock firstBlockCache 11) firstBEntry45.2)) && ((sparseRow (firstLookupBlock firstBlockCache 11) firstBEntry46.2) && (sparseRow (firstLookupBlock firstBlockCache 11) firstBEntry49.2))) && (((sparseRow (firstLookupBlock firstBlockCache 11) firstBEntry52.2) && (sparseRow (firstLookupBlock firstBlockCache 11) firstBEntry58.2)) && ((sparseRow (firstLookupBlock firstBlockCache 11) firstBEntry47.2) && (sparseRow (firstLookupBlock firstBlockCache 11) firstBEntry50.2)))) = true := by decide +kernel

theorem firstPortValue11_0_0 : firstRowOk ((11,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 11 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue11_0_0_batch).1).1).1))
#print axioms firstPortValue11_0_0

theorem firstPortKey11_0_0 : decide (((11,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey11_0_0

theorem firstPortValue11_0_1 : firstRowOk ((11,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 11 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue11_0_0_batch).1).1).2))
#print axioms firstPortValue11_0_1

theorem firstPortKey11_0_1 : decide (((11,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey11_0_1

theorem firstPortValue11_0_2 : firstRowOk ((11,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 11 firstBEntry46 firstPortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue11_0_0_batch).1).2).1))
#print axioms firstPortValue11_0_2

theorem firstPortKey11_0_2 : decide (((11,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey11_0_2

theorem firstPortValue11_0_3 : firstRowOk ((11,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 11 firstBEntry49 firstPortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue11_0_0_batch).1).2).2))
#print axioms firstPortValue11_0_3

theorem firstPortKey11_0_3 : decide (((11,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey11_0_3

theorem firstPortValue11_0_4 : firstRowOk ((11,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 11 firstBEntry52 firstPortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue11_0_0_batch).2).1).1))
#print axioms firstPortValue11_0_4

theorem firstPortKey11_0_4 : decide (((11,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey11_0_4

theorem firstPortValue11_0_5 : firstRowOk ((11,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 11 firstBEntry58 firstPortBLookup58 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue11_0_0_batch).2).1).2))
#print axioms firstPortValue11_0_5

theorem firstPortKey11_0_5 : decide (((11,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem58)
#print axioms firstPortKey11_0_5

theorem firstPortValue11_0_6 : firstRowOk ((11,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 11 firstBEntry47 firstPortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue11_0_0_batch).2).2).1))
#print axioms firstPortValue11_0_6

theorem firstPortKey11_0_6 : decide (((11,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey11_0_6

theorem firstPortValue11_0_7 : firstRowOk ((11,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 11 firstBEntry50 firstPortBLookup50 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue11_0_0_batch).2).2).2))
#print axioms firstPortValue11_0_7

theorem firstPortKey11_0_7 : decide (((11,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey11_0_7

theorem firstPortValues11Part0 : firstR11Part0.all firstRowOk = true := by
  simp only [firstR11Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue11_0_0, firstPortValue11_0_1, firstPortValue11_0_2, firstPortValue11_0_3, firstPortValue11_0_4, firstPortValue11_0_5, firstPortValue11_0_6, firstPortValue11_0_7]
#print axioms firstPortValues11Part0

theorem firstPortKeys11Part0 : firstR11Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR11Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey11_0_0, firstPortKey11_0_1, firstPortKey11_0_2, firstPortKey11_0_3, firstPortKey11_0_4, firstPortKey11_0_5, firstPortKey11_0_6, firstPortKey11_0_7, True.intro⟩
#print axioms firstPortKeys11Part0

private theorem firstPortValue11_1_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 11) firstBEntry53.2) && (sparseRow (firstLookupBlock firstBlockCache 11) firstBEntry59.2)) && ((sparseRow (firstLookupBlock firstBlockCache 11) firstBEntry54.2) && (sparseRow (firstLookupBlock firstBlockCache 11) firstBEntry60.2))) && (((sparseRow (firstLookupBlock firstBlockCache 11) firstBEntry48.2) && (sparseRow (firstLookupBlock firstBlockCache 11) firstBEntry51.2)) && ((sparseRow (firstLookupBlock firstBlockCache 11) firstBEntry55.2) && (sparseRow (firstLookupBlock firstBlockCache 11) firstBEntry56.2)))) = true := by decide +kernel

theorem firstPortValue11_1_0 : firstRowOk ((11,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 11 firstBEntry53 firstPortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue11_1_0_batch).1).1).1))
#print axioms firstPortValue11_1_0

theorem firstPortKey11_1_0 : decide (((11,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey11_1_0

theorem firstPortValue11_1_1 : firstRowOk ((11,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 11 firstBEntry59 firstPortBLookup59 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue11_1_0_batch).1).1).2))
#print axioms firstPortValue11_1_1

theorem firstPortKey11_1_1 : decide (((11,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem59)
#print axioms firstPortKey11_1_1

theorem firstPortValue11_1_2 : firstRowOk ((11,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 11 firstBEntry54 firstPortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue11_1_0_batch).1).2).1))
#print axioms firstPortValue11_1_2

theorem firstPortKey11_1_2 : decide (((11,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey11_1_2

theorem firstPortValue11_1_3 : firstRowOk ((11,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 11 firstBEntry60 firstPortBLookup60 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue11_1_0_batch).1).2).2))
#print axioms firstPortValue11_1_3

theorem firstPortKey11_1_3 : decide (((11,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem60)
#print axioms firstPortKey11_1_3

theorem firstPortValue11_1_4 : firstRowOk ((11,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 11 firstBEntry48 firstPortBLookup48 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue11_1_0_batch).2).1).1))
#print axioms firstPortValue11_1_4

theorem firstPortKey11_1_4 : decide (((11,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey11_1_4

theorem firstPortValue11_1_5 : firstRowOk ((11,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 11 firstBEntry51 firstPortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue11_1_0_batch).2).1).2))
#print axioms firstPortValue11_1_5

theorem firstPortKey11_1_5 : decide (((11,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem51)
#print axioms firstPortKey11_1_5

theorem firstPortValue11_1_6 : firstRowOk ((11,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 11 firstBEntry55 firstPortBLookup55 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue11_1_0_batch).2).2).1))
#print axioms firstPortValue11_1_6

theorem firstPortKey11_1_6 : decide (((11,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem55)
#print axioms firstPortKey11_1_6

theorem firstPortValue11_1_7 : firstRowOk ((11,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 11 firstBEntry56 firstPortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue11_1_0_batch).2).2).2))
#print axioms firstPortValue11_1_7

theorem firstPortKey11_1_7 : decide (((11,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem56)
#print axioms firstPortKey11_1_7

theorem firstPortValues11Part1 : firstR11Part1.all firstRowOk = true := by
  simp only [firstR11Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue11_1_0, firstPortValue11_1_1, firstPortValue11_1_2, firstPortValue11_1_3, firstPortValue11_1_4, firstPortValue11_1_5, firstPortValue11_1_6, firstPortValue11_1_7]
#print axioms firstPortValues11Part1

theorem firstPortKeys11Part1 : firstR11Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR11Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey11_1_0, firstPortKey11_1_1, firstPortKey11_1_2, firstPortKey11_1_3, firstPortKey11_1_4, firstPortKey11_1_5, firstPortKey11_1_6, firstPortKey11_1_7, True.intro⟩
#print axioms firstPortKeys11Part1

theorem firstPortValues11 : firstR11.all firstRowOk = true := by
  simp only [firstR11, List.all_append, Bool.true_and, firstPortValues11Part0, firstPortValues11Part1]
#print axioms firstPortValues11

theorem firstPortKeys11 : firstR11.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR11, List.all_append, Bool.true_and, firstPortKeys11Part0, firstPortKeys11Part1]
#print axioms firstPortKeys11

end Conjectures.Erdos.P931.FourThree
