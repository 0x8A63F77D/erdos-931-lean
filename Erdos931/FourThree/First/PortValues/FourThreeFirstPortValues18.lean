module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue18_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 18) firstBEntry44.2) && (sparseRow (firstLookupBlock firstBlockCache 18) firstBEntry45.2)) && ((sparseRow (firstLookupBlock firstBlockCache 18) firstBEntry46.2) && (sparseRow (firstLookupBlock firstBlockCache 18) firstBEntry49.2))) && (((sparseRow (firstLookupBlock firstBlockCache 18) firstBEntry52.2) && (sparseRow (firstLookupBlock firstBlockCache 18) firstBEntry47.2)) && ((sparseRow (firstLookupBlock firstBlockCache 18) firstBEntry50.2) && (sparseRow (firstLookupBlock firstBlockCache 18) firstBEntry53.2)))) = true := by decide +kernel

theorem firstPortValue18_0_0 : firstRowOk ((18,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 18 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue18_0_0_batch).1).1).1))
#print axioms firstPortValue18_0_0

theorem firstPortKey18_0_0 : decide (((18,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey18_0_0

theorem firstPortValue18_0_1 : firstRowOk ((18,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 18 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue18_0_0_batch).1).1).2))
#print axioms firstPortValue18_0_1

theorem firstPortKey18_0_1 : decide (((18,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey18_0_1

theorem firstPortValue18_0_2 : firstRowOk ((18,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 18 firstBEntry46 firstPortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue18_0_0_batch).1).2).1))
#print axioms firstPortValue18_0_2

theorem firstPortKey18_0_2 : decide (((18,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey18_0_2

theorem firstPortValue18_0_3 : firstRowOk ((18,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 18 firstBEntry49 firstPortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue18_0_0_batch).1).2).2))
#print axioms firstPortValue18_0_3

theorem firstPortKey18_0_3 : decide (((18,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey18_0_3

theorem firstPortValue18_0_4 : firstRowOk ((18,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 18 firstBEntry52 firstPortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue18_0_0_batch).2).1).1))
#print axioms firstPortValue18_0_4

theorem firstPortKey18_0_4 : decide (((18,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey18_0_4

theorem firstPortValue18_0_5 : firstRowOk ((18,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 18 firstBEntry47 firstPortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue18_0_0_batch).2).1).2))
#print axioms firstPortValue18_0_5

theorem firstPortKey18_0_5 : decide (((18,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey18_0_5

theorem firstPortValue18_0_6 : firstRowOk ((18,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 18 firstBEntry50 firstPortBLookup50 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue18_0_0_batch).2).2).1))
#print axioms firstPortValue18_0_6

theorem firstPortKey18_0_6 : decide (((18,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey18_0_6

theorem firstPortValue18_0_7 : firstRowOk ((18,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 18 firstBEntry53 firstPortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue18_0_0_batch).2).2).2))
#print axioms firstPortValue18_0_7

theorem firstPortKey18_0_7 : decide (((18,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey18_0_7

theorem firstPortValues18Part0 : firstR18Part0.all firstRowOk = true := by
  simp only [firstR18Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue18_0_0, firstPortValue18_0_1, firstPortValue18_0_2, firstPortValue18_0_3, firstPortValue18_0_4, firstPortValue18_0_5, firstPortValue18_0_6, firstPortValue18_0_7]
#print axioms firstPortValues18Part0

theorem firstPortKeys18Part0 : firstR18Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR18Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey18_0_0, firstPortKey18_0_1, firstPortKey18_0_2, firstPortKey18_0_3, firstPortKey18_0_4, firstPortKey18_0_5, firstPortKey18_0_6, firstPortKey18_0_7, True.intro⟩
#print axioms firstPortKeys18Part0

private theorem firstPortValue18_1_0_batch :
    ((sparseRow (firstLookupBlock firstBlockCache 18) firstBEntry54.2) && (sparseRow (firstLookupBlock firstBlockCache 18) firstBEntry48.2)) = true := by decide +kernel

theorem firstPortValue18_1_0 : firstRowOk ((18,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 18 firstBEntry54 firstPortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue18_1_0_batch).1))
#print axioms firstPortValue18_1_0

theorem firstPortKey18_1_0 : decide (((18,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey18_1_0

theorem firstPortValue18_1_1 : firstRowOk ((18,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 18 firstBEntry48 firstPortBLookup48 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue18_1_0_batch).2))
#print axioms firstPortValue18_1_1

theorem firstPortKey18_1_1 : decide (((18,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey18_1_1

theorem firstPortValues18Part1 : firstR18Part1.all firstRowOk = true := by
  simp only [firstR18Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue18_1_0, firstPortValue18_1_1]
#print axioms firstPortValues18Part1

theorem firstPortKeys18Part1 : firstR18Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR18Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey18_1_0, firstPortKey18_1_1, True.intro⟩
#print axioms firstPortKeys18Part1

theorem firstPortValues18 : firstR18.all firstRowOk = true := by
  simp only [firstR18, List.all_append, Bool.true_and, firstPortValues18Part0, firstPortValues18Part1]
#print axioms firstPortValues18

theorem firstPortKeys18 : firstR18.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR18, List.all_append, Bool.true_and, firstPortKeys18Part0, firstPortKeys18Part1]
#print axioms firstPortKeys18

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue19_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 19) firstBEntry44.2) && (sparseRow (firstLookupBlock firstBlockCache 19) firstBEntry45.2)) && ((sparseRow (firstLookupBlock firstBlockCache 19) firstBEntry46.2) && (sparseRow (firstLookupBlock firstBlockCache 19) firstBEntry49.2))) && (((sparseRow (firstLookupBlock firstBlockCache 19) firstBEntry52.2) && (sparseRow (firstLookupBlock firstBlockCache 19) firstBEntry58.2)) && ((sparseRow (firstLookupBlock firstBlockCache 19) firstBEntry47.2) && (sparseRow (firstLookupBlock firstBlockCache 19) firstBEntry50.2)))) = true := by decide +kernel

theorem firstPortValue19_0_0 : firstRowOk ((19,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 19 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue19_0_0_batch).1).1).1))
#print axioms firstPortValue19_0_0

theorem firstPortKey19_0_0 : decide (((19,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey19_0_0

theorem firstPortValue19_0_1 : firstRowOk ((19,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 19 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue19_0_0_batch).1).1).2))
#print axioms firstPortValue19_0_1

theorem firstPortKey19_0_1 : decide (((19,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey19_0_1

theorem firstPortValue19_0_2 : firstRowOk ((19,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 19 firstBEntry46 firstPortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue19_0_0_batch).1).2).1))
#print axioms firstPortValue19_0_2

theorem firstPortKey19_0_2 : decide (((19,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey19_0_2

theorem firstPortValue19_0_3 : firstRowOk ((19,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 19 firstBEntry49 firstPortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue19_0_0_batch).1).2).2))
#print axioms firstPortValue19_0_3

theorem firstPortKey19_0_3 : decide (((19,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey19_0_3

theorem firstPortValue19_0_4 : firstRowOk ((19,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 19 firstBEntry52 firstPortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue19_0_0_batch).2).1).1))
#print axioms firstPortValue19_0_4

theorem firstPortKey19_0_4 : decide (((19,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey19_0_4

theorem firstPortValue19_0_5 : firstRowOk ((19,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 19 firstBEntry58 firstPortBLookup58 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue19_0_0_batch).2).1).2))
#print axioms firstPortValue19_0_5

theorem firstPortKey19_0_5 : decide (((19,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem58)
#print axioms firstPortKey19_0_5

theorem firstPortValue19_0_6 : firstRowOk ((19,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 19 firstBEntry47 firstPortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue19_0_0_batch).2).2).1))
#print axioms firstPortValue19_0_6

theorem firstPortKey19_0_6 : decide (((19,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey19_0_6

theorem firstPortValue19_0_7 : firstRowOk ((19,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 19 firstBEntry50 firstPortBLookup50 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue19_0_0_batch).2).2).2))
#print axioms firstPortValue19_0_7

theorem firstPortKey19_0_7 : decide (((19,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey19_0_7

theorem firstPortValues19Part0 : firstR19Part0.all firstRowOk = true := by
  simp only [firstR19Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue19_0_0, firstPortValue19_0_1, firstPortValue19_0_2, firstPortValue19_0_3, firstPortValue19_0_4, firstPortValue19_0_5, firstPortValue19_0_6, firstPortValue19_0_7]
#print axioms firstPortValues19Part0

theorem firstPortKeys19Part0 : firstR19Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR19Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey19_0_0, firstPortKey19_0_1, firstPortKey19_0_2, firstPortKey19_0_3, firstPortKey19_0_4, firstPortKey19_0_5, firstPortKey19_0_6, firstPortKey19_0_7, True.intro⟩
#print axioms firstPortKeys19Part0

private theorem firstPortValue19_1_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 19) firstBEntry53.2) && ((sparseRow (firstLookupBlock firstBlockCache 19) firstBEntry59.2) && (sparseRow (firstLookupBlock firstBlockCache 19) firstBEntry54.2))) && (((sparseRow (firstLookupBlock firstBlockCache 19) firstBEntry60.2) && (sparseRow (firstLookupBlock firstBlockCache 19) firstBEntry68.2)) && ((sparseRow (firstLookupBlock firstBlockCache 19) firstBEntry48.2) && (sparseRow (firstLookupBlock firstBlockCache 19) firstBEntry51.2)))) = true := by decide +kernel

theorem firstPortValue19_1_0 : firstRowOk ((19,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 19 firstBEntry53 firstPortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue19_1_0_batch).1).1))
#print axioms firstPortValue19_1_0

theorem firstPortKey19_1_0 : decide (((19,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey19_1_0

theorem firstPortValue19_1_1 : firstRowOk ((19,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 19 firstBEntry59 firstPortBLookup59 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue19_1_0_batch).1).2).1))
#print axioms firstPortValue19_1_1

theorem firstPortKey19_1_1 : decide (((19,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem59)
#print axioms firstPortKey19_1_1

theorem firstPortValue19_1_2 : firstRowOk ((19,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 19 firstBEntry54 firstPortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue19_1_0_batch).1).2).2))
#print axioms firstPortValue19_1_2

theorem firstPortKey19_1_2 : decide (((19,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey19_1_2

theorem firstPortValue19_1_3 : firstRowOk ((19,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 19 firstBEntry60 firstPortBLookup60 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue19_1_0_batch).2).1).1))
#print axioms firstPortValue19_1_3

theorem firstPortKey19_1_3 : decide (((19,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem60)
#print axioms firstPortKey19_1_3

theorem firstPortValue19_1_4 : firstRowOk ((19,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 19 firstBEntry68 firstPortBLookup68 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue19_1_0_batch).2).1).2))
#print axioms firstPortValue19_1_4

theorem firstPortKey19_1_4 : decide (((19,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem68)
#print axioms firstPortKey19_1_4

theorem firstPortValue19_1_5 : firstRowOk ((19,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 19 firstBEntry48 firstPortBLookup48 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue19_1_0_batch).2).2).1))
#print axioms firstPortValue19_1_5

theorem firstPortKey19_1_5 : decide (((19,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey19_1_5

theorem firstPortValue19_1_6 : firstRowOk ((19,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 19 firstBEntry51 firstPortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue19_1_0_batch).2).2).2))
#print axioms firstPortValue19_1_6

theorem firstPortKey19_1_6 : decide (((19,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem51)
#print axioms firstPortKey19_1_6

theorem firstPortValues19Part1 : firstR19Part1.all firstRowOk = true := by
  simp only [firstR19Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue19_1_0, firstPortValue19_1_1, firstPortValue19_1_2, firstPortValue19_1_3, firstPortValue19_1_4, firstPortValue19_1_5, firstPortValue19_1_6]
#print axioms firstPortValues19Part1

theorem firstPortKeys19Part1 : firstR19Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR19Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey19_1_0, firstPortKey19_1_1, firstPortKey19_1_2, firstPortKey19_1_3, firstPortKey19_1_4, firstPortKey19_1_5, firstPortKey19_1_6, True.intro⟩
#print axioms firstPortKeys19Part1

theorem firstPortValues19 : firstR19.all firstRowOk = true := by
  simp only [firstR19, List.all_append, Bool.true_and, firstPortValues19Part0, firstPortValues19Part1]
#print axioms firstPortValues19

theorem firstPortKeys19 : firstR19.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR19, List.all_append, Bool.true_and, firstPortKeys19Part0, firstPortKeys19Part1]
#print axioms firstPortKeys19

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue20_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 20) firstBEntry44.2) && (sparseRow (firstLookupBlock firstBlockCache 20) firstBEntry45.2)) && ((sparseRow (firstLookupBlock firstBlockCache 20) firstBEntry46.2) && (sparseRow (firstLookupBlock firstBlockCache 20) firstBEntry49.2))) && (((sparseRow (firstLookupBlock firstBlockCache 20) firstBEntry52.2) && (sparseRow (firstLookupBlock firstBlockCache 20) firstBEntry58.2)) && ((sparseRow (firstLookupBlock firstBlockCache 20) firstBEntry64.2) && (sparseRow (firstLookupBlock firstBlockCache 20) firstBEntry47.2)))) = true := by decide +kernel

theorem firstPortValue20_0_0 : firstRowOk ((20,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 20 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue20_0_0_batch).1).1).1))
#print axioms firstPortValue20_0_0

theorem firstPortKey20_0_0 : decide (((20,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey20_0_0

theorem firstPortValue20_0_1 : firstRowOk ((20,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 20 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue20_0_0_batch).1).1).2))
#print axioms firstPortValue20_0_1

theorem firstPortKey20_0_1 : decide (((20,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey20_0_1

theorem firstPortValue20_0_2 : firstRowOk ((20,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 20 firstBEntry46 firstPortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue20_0_0_batch).1).2).1))
#print axioms firstPortValue20_0_2

theorem firstPortKey20_0_2 : decide (((20,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey20_0_2

theorem firstPortValue20_0_3 : firstRowOk ((20,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 20 firstBEntry49 firstPortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue20_0_0_batch).1).2).2))
#print axioms firstPortValue20_0_3

theorem firstPortKey20_0_3 : decide (((20,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey20_0_3

theorem firstPortValue20_0_4 : firstRowOk ((20,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 20 firstBEntry52 firstPortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue20_0_0_batch).2).1).1))
#print axioms firstPortValue20_0_4

theorem firstPortKey20_0_4 : decide (((20,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey20_0_4

theorem firstPortValue20_0_5 : firstRowOk ((20,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 20 firstBEntry58 firstPortBLookup58 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue20_0_0_batch).2).1).2))
#print axioms firstPortValue20_0_5

theorem firstPortKey20_0_5 : decide (((20,⟨1,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem58)
#print axioms firstPortKey20_0_5

theorem firstPortValue20_0_6 : firstRowOk ((20,⟨1,1,1,1,6,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 20 firstBEntry64 firstPortBLookup64 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue20_0_0_batch).2).2).1))
#print axioms firstPortValue20_0_6

theorem firstPortKey20_0_6 : decide (((20,⟨1,1,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem64)
#print axioms firstPortKey20_0_6

theorem firstPortValue20_0_7 : firstRowOk ((20,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 20 firstBEntry47 firstPortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue20_0_0_batch).2).2).2))
#print axioms firstPortValue20_0_7

theorem firstPortKey20_0_7 : decide (((20,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey20_0_7

theorem firstPortValues20Part0 : firstR20Part0.all firstRowOk = true := by
  simp only [firstR20Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue20_0_0, firstPortValue20_0_1, firstPortValue20_0_2, firstPortValue20_0_3, firstPortValue20_0_4, firstPortValue20_0_5, firstPortValue20_0_6, firstPortValue20_0_7]
#print axioms firstPortValues20Part0

theorem firstPortKeys20Part0 : firstR20Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR20Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey20_0_0, firstPortKey20_0_1, firstPortKey20_0_2, firstPortKey20_0_3, firstPortKey20_0_4, firstPortKey20_0_5, firstPortKey20_0_6, firstPortKey20_0_7, True.intro⟩
#print axioms firstPortKeys20Part0

private theorem firstPortValue20_1_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 20) firstBEntry50.2) && (sparseRow (firstLookupBlock firstBlockCache 20) firstBEntry53.2)) && ((sparseRow (firstLookupBlock firstBlockCache 20) firstBEntry59.2) && (sparseRow (firstLookupBlock firstBlockCache 20) firstBEntry65.2))) && (((sparseRow (firstLookupBlock firstBlockCache 20) firstBEntry54.2) && (sparseRow (firstLookupBlock firstBlockCache 20) firstBEntry60.2)) && ((sparseRow (firstLookupBlock firstBlockCache 20) firstBEntry66.2) && (sparseRow (firstLookupBlock firstBlockCache 20) firstBEntry67.2)))) = true := by decide +kernel

theorem firstPortValue20_1_0 : firstRowOk ((20,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 20 firstBEntry50 firstPortBLookup50 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue20_1_0_batch).1).1).1))
#print axioms firstPortValue20_1_0

theorem firstPortKey20_1_0 : decide (((20,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey20_1_0

theorem firstPortValue20_1_1 : firstRowOk ((20,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 20 firstBEntry53 firstPortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue20_1_0_batch).1).1).2))
#print axioms firstPortValue20_1_1

theorem firstPortKey20_1_1 : decide (((20,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem53)
#print axioms firstPortKey20_1_1

theorem firstPortValue20_1_2 : firstRowOk ((20,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 20 firstBEntry59 firstPortBLookup59 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue20_1_0_batch).1).2).1))
#print axioms firstPortValue20_1_2

theorem firstPortKey20_1_2 : decide (((20,⟨1,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem59)
#print axioms firstPortKey20_1_2

theorem firstPortValue20_1_3 : firstRowOk ((20,⟨1,1,1,1,4,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 20 firstBEntry65 firstPortBLookup65 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue20_1_0_batch).1).2).2))
#print axioms firstPortValue20_1_3

theorem firstPortKey20_1_3 : decide (((20,⟨1,1,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem65)
#print axioms firstPortKey20_1_3

theorem firstPortValue20_1_4 : firstRowOk ((20,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 20 firstBEntry54 firstPortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue20_1_0_batch).2).1).1))
#print axioms firstPortValue20_1_4

theorem firstPortKey20_1_4 : decide (((20,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey20_1_4

theorem firstPortValue20_1_5 : firstRowOk ((20,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 20 firstBEntry60 firstPortBLookup60 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue20_1_0_batch).2).1).2))
#print axioms firstPortValue20_1_5

theorem firstPortKey20_1_5 : decide (((20,⟨1,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem60)
#print axioms firstPortKey20_1_5

theorem firstPortValue20_1_6 : firstRowOk ((20,⟨1,1,1,1,2,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 20 firstBEntry66 firstPortBLookup66 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue20_1_0_batch).2).2).1))
#print axioms firstPortValue20_1_6

theorem firstPortKey20_1_6 : decide (((20,⟨1,1,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem66)
#print axioms firstPortKey20_1_6

theorem firstPortValue20_1_7 : firstRowOk ((20,⟨1,1,1,1,0,3⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 20 firstBEntry67 firstPortBLookup67 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue20_1_0_batch).2).2).2))
#print axioms firstPortValue20_1_7

theorem firstPortKey20_1_7 : decide (((20,⟨1,1,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem67)
#print axioms firstPortKey20_1_7

theorem firstPortValues20Part1 : firstR20Part1.all firstRowOk = true := by
  simp only [firstR20Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue20_1_0, firstPortValue20_1_1, firstPortValue20_1_2, firstPortValue20_1_3, firstPortValue20_1_4, firstPortValue20_1_5, firstPortValue20_1_6, firstPortValue20_1_7]
#print axioms firstPortValues20Part1

theorem firstPortKeys20Part1 : firstR20Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR20Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey20_1_0, firstPortKey20_1_1, firstPortKey20_1_2, firstPortKey20_1_3, firstPortKey20_1_4, firstPortKey20_1_5, firstPortKey20_1_6, firstPortKey20_1_7, True.intro⟩
#print axioms firstPortKeys20Part1

private theorem firstPortValue20_2_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 20) firstBEntry68.2) && (sparseRow (firstLookupBlock firstBlockCache 20) firstBEntry79.2)) && ((sparseRow (firstLookupBlock firstBlockCache 20) firstBEntry80.2) && (sparseRow (firstLookupBlock firstBlockCache 20) firstBEntry81.2))) && (((sparseRow (firstLookupBlock firstBlockCache 20) firstBEntry48.2) && (sparseRow (firstLookupBlock firstBlockCache 20) firstBEntry51.2)) && ((sparseRow (firstLookupBlock firstBlockCache 20) firstBEntry55.2) && (sparseRow (firstLookupBlock firstBlockCache 20) firstBEntry56.2)))) = true := by decide +kernel

theorem firstPortValue20_2_0 : firstRowOk ((20,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 20 firstBEntry68 firstPortBLookup68 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue20_2_0_batch).1).1).1))
#print axioms firstPortValue20_2_0

theorem firstPortKey20_2_0 : decide (((20,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem68)
#print axioms firstPortKey20_2_0

theorem firstPortValue20_2_1 : firstRowOk ((20,⟨1,1,1,2,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 20 firstBEntry79 firstPortBLookup79 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue20_2_0_batch).1).1).2))
#print axioms firstPortValue20_2_1

theorem firstPortKey20_2_1 : decide (((20,⟨1,1,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem79)
#print axioms firstPortKey20_2_1

theorem firstPortValue20_2_2 : firstRowOk ((20,⟨1,1,1,2,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 20 firstBEntry80 firstPortBLookup80 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue20_2_0_batch).1).2).1))
#print axioms firstPortValue20_2_2

theorem firstPortKey20_2_2 : decide (((20,⟨1,1,1,2,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem80)
#print axioms firstPortKey20_2_2

theorem firstPortValue20_2_3 : firstRowOk ((20,⟨1,1,1,2,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 20 firstBEntry81 firstPortBLookup81 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue20_2_0_batch).1).2).2))
#print axioms firstPortValue20_2_3

theorem firstPortKey20_2_3 : decide (((20,⟨1,1,1,2,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem81)
#print axioms firstPortKey20_2_3

theorem firstPortValue20_2_4 : firstRowOk ((20,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 20 firstBEntry48 firstPortBLookup48 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue20_2_0_batch).2).1).1))
#print axioms firstPortValue20_2_4

theorem firstPortKey20_2_4 : decide (((20,⟨1,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem48)
#print axioms firstPortKey20_2_4

theorem firstPortValue20_2_5 : firstRowOk ((20,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 20 firstBEntry51 firstPortBLookup51 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue20_2_0_batch).2).1).2))
#print axioms firstPortValue20_2_5

theorem firstPortKey20_2_5 : decide (((20,⟨1,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem51)
#print axioms firstPortKey20_2_5

theorem firstPortValue20_2_6 : firstRowOk ((20,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 20 firstBEntry55 firstPortBLookup55 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue20_2_0_batch).2).2).1))
#print axioms firstPortValue20_2_6

theorem firstPortKey20_2_6 : decide (((20,⟨1,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem55)
#print axioms firstPortKey20_2_6

theorem firstPortValue20_2_7 : firstRowOk ((20,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 20 firstBEntry56 firstPortBLookup56 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue20_2_0_batch).2).2).2))
#print axioms firstPortValue20_2_7

theorem firstPortKey20_2_7 : decide (((20,⟨1,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem56)
#print axioms firstPortKey20_2_7

theorem firstPortValues20Part2 : firstR20Part2.all firstRowOk = true := by
  simp only [firstR20Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue20_2_0, firstPortValue20_2_1, firstPortValue20_2_2, firstPortValue20_2_3, firstPortValue20_2_4, firstPortValue20_2_5, firstPortValue20_2_6, firstPortValue20_2_7]
#print axioms firstPortValues20Part2

theorem firstPortKeys20Part2 : firstR20Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR20Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey20_2_0, firstPortKey20_2_1, firstPortKey20_2_2, firstPortKey20_2_3, firstPortKey20_2_4, firstPortKey20_2_5, firstPortKey20_2_6, firstPortKey20_2_7, True.intro⟩
#print axioms firstPortKeys20Part2

theorem firstPortValues20 : firstR20.all firstRowOk = true := by
  simp only [firstR20, List.all_append, Bool.true_and, firstPortValues20Part0, firstPortValues20Part1, firstPortValues20Part2]
#print axioms firstPortValues20

theorem firstPortKeys20 : firstR20.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR20, List.all_append, Bool.true_and, firstPortKeys20Part0, firstPortKeys20Part1, firstPortKeys20Part2]
#print axioms firstPortKeys20

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue21_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 21) firstBEntry0.2) && (sparseRow (firstLookupBlock firstBlockCache 21) firstBEntry1.2)) && ((sparseRow (firstLookupBlock firstBlockCache 21) firstBEntry2.2) && (sparseRow (firstLookupBlock firstBlockCache 21) firstBEntry3.2))) && (((sparseRow (firstLookupBlock firstBlockCache 21) firstBEntry4.2) && (sparseRow (firstLookupBlock firstBlockCache 21) firstBEntry8.2)) && ((sparseRow (firstLookupBlock firstBlockCache 21) firstBEntry9.2) && (sparseRow (firstLookupBlock firstBlockCache 21) firstBEntry10.2)))) = true := by decide +kernel

theorem firstPortValue21_0_0 : firstRowOk ((21,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 21 firstBEntry0 firstPortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue21_0_0_batch).1).1).1))
#print axioms firstPortValue21_0_0

theorem firstPortKey21_0_0 : decide (((21,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey21_0_0

theorem firstPortValue21_0_1 : firstRowOk ((21,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 21 firstBEntry1 firstPortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue21_0_0_batch).1).1).2))
#print axioms firstPortValue21_0_1

theorem firstPortKey21_0_1 : decide (((21,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey21_0_1

theorem firstPortValue21_0_2 : firstRowOk ((21,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 21 firstBEntry2 firstPortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue21_0_0_batch).1).2).1))
#print axioms firstPortValue21_0_2

theorem firstPortKey21_0_2 : decide (((21,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem2)
#print axioms firstPortKey21_0_2

theorem firstPortValue21_0_3 : firstRowOk ((21,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 21 firstBEntry3 firstPortBLookup3 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue21_0_0_batch).1).2).2))
#print axioms firstPortValue21_0_3

theorem firstPortKey21_0_3 : decide (((21,⟨1,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem3)
#print axioms firstPortKey21_0_3

theorem firstPortValue21_0_4 : firstRowOk ((21,⟨1,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 21 firstBEntry4 firstPortBLookup4 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue21_0_0_batch).2).1).1))
#print axioms firstPortValue21_0_4

theorem firstPortKey21_0_4 : decide (((21,⟨1,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem4)
#print axioms firstPortKey21_0_4

theorem firstPortValue21_0_5 : firstRowOk ((21,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 21 firstBEntry8 firstPortBLookup8 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue21_0_0_batch).2).1).2))
#print axioms firstPortValue21_0_5

theorem firstPortKey21_0_5 : decide (((21,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem8)
#print axioms firstPortKey21_0_5

theorem firstPortValue21_0_6 : firstRowOk ((21,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 21 firstBEntry9 firstPortBLookup9 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue21_0_0_batch).2).2).1))
#print axioms firstPortValue21_0_6

theorem firstPortKey21_0_6 : decide (((21,⟨1,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem9)
#print axioms firstPortKey21_0_6

theorem firstPortValue21_0_7 : firstRowOk ((21,⟨1,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 21 firstBEntry10 firstPortBLookup10 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue21_0_0_batch).2).2).2))
#print axioms firstPortValue21_0_7

theorem firstPortKey21_0_7 : decide (((21,⟨1,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem10)
#print axioms firstPortKey21_0_7

theorem firstPortValues21Part0 : firstR21Part0.all firstRowOk = true := by
  simp only [firstR21Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue21_0_0, firstPortValue21_0_1, firstPortValue21_0_2, firstPortValue21_0_3, firstPortValue21_0_4, firstPortValue21_0_5, firstPortValue21_0_6, firstPortValue21_0_7]
#print axioms firstPortValues21Part0

theorem firstPortKeys21Part0 : firstR21Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR21Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey21_0_0, firstPortKey21_0_1, firstPortKey21_0_2, firstPortKey21_0_3, firstPortKey21_0_4, firstPortKey21_0_5, firstPortKey21_0_6, firstPortKey21_0_7, True.intro⟩
#print axioms firstPortKeys21Part0

private theorem firstPortValue21_1_0_batch :
    (sparseRow (firstLookupBlock firstBlockCache 21) firstBEntry14.2) = true := by decide +kernel

theorem firstPortValue21_1_0 : firstRowOk ((21,⟨1,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 21 firstBEntry14 firstPortBLookup14 (decide_eq_true (sparseRow_zero firstPortValue21_1_0_batch))
#print axioms firstPortValue21_1_0

theorem firstPortKey21_1_0 : decide (((21,⟨1,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem14)
#print axioms firstPortKey21_1_0

theorem firstPortValues21Part1 : firstR21Part1.all firstRowOk = true := by
  simp only [firstR21Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue21_1_0]
#print axioms firstPortValues21Part1

theorem firstPortKeys21Part1 : firstR21Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR21Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey21_1_0, True.intro⟩
#print axioms firstPortKeys21Part1

theorem firstPortValues21 : firstR21.all firstRowOk = true := by
  simp only [firstR21, List.all_append, Bool.true_and, firstPortValues21Part0, firstPortValues21Part1]
#print axioms firstPortValues21

theorem firstPortKeys21 : firstR21.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR21, List.all_append, Bool.true_and, firstPortKeys21Part0, firstPortKeys21Part1]
#print axioms firstPortKeys21

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue22_0_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 22) firstBEntry0.2) && (sparseRow (firstLookupBlock firstBlockCache 22) firstBEntry1.2)) && ((sparseRow (firstLookupBlock firstBlockCache 22) firstBEntry2.2) && ((sparseRow (firstLookupBlock firstBlockCache 22) firstBEntry8.2) && (sparseRow (firstLookupBlock firstBlockCache 22) firstBEntry44.2)))) = true := by decide +kernel

theorem firstPortValue22_0_0 : firstRowOk ((22,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 22 firstBEntry0 firstPortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue22_0_0_batch).1).1))
#print axioms firstPortValue22_0_0

theorem firstPortKey22_0_0 : decide (((22,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey22_0_0

theorem firstPortValue22_0_1 : firstRowOk ((22,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 22 firstBEntry1 firstPortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue22_0_0_batch).1).2))
#print axioms firstPortValue22_0_1

theorem firstPortKey22_0_1 : decide (((22,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey22_0_1

theorem firstPortValue22_0_2 : firstRowOk ((22,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 22 firstBEntry2 firstPortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue22_0_0_batch).2).1))
#print axioms firstPortValue22_0_2

theorem firstPortKey22_0_2 : decide (((22,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem2)
#print axioms firstPortKey22_0_2

theorem firstPortValue22_0_3 : firstRowOk ((22,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 22 firstBEntry8 firstPortBLookup8 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue22_0_0_batch).2).2).1))
#print axioms firstPortValue22_0_3

theorem firstPortKey22_0_3 : decide (((22,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem8)
#print axioms firstPortKey22_0_3

theorem firstPortValue22_0_4 : firstRowOk ((22,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 22 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue22_0_0_batch).2).2).2))
#print axioms firstPortValue22_0_4

theorem firstPortKey22_0_4 : decide (((22,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey22_0_4

theorem firstPortValues22Part0 : firstR22Part0.all firstRowOk = true := by
  simp only [firstR22Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue22_0_0, firstPortValue22_0_1, firstPortValue22_0_2, firstPortValue22_0_3, firstPortValue22_0_4]
#print axioms firstPortValues22Part0

theorem firstPortKeys22Part0 : firstR22Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR22Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey22_0_0, firstPortKey22_0_1, firstPortKey22_0_2, firstPortKey22_0_3, firstPortKey22_0_4, True.intro⟩
#print axioms firstPortKeys22Part0

theorem firstPortValues22 : firstR22.all firstRowOk = true := firstPortValues22Part0
#print axioms firstPortValues22

theorem firstPortKeys22 : firstR22.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys22Part0
#print axioms firstPortKeys22

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue23_0_0_batch :
    ((sparseRow (firstLookupBlock firstBlockCache 23) firstBEntry0.2) && ((sparseRow (firstLookupBlock firstBlockCache 23) firstBEntry44.2) && (sparseRow (firstLookupBlock firstBlockCache 23) firstBEntry45.2))) = true := by decide +kernel

theorem firstPortValue23_0_0 : firstRowOk ((23,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 23 firstBEntry0 firstPortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue23_0_0_batch).1))
#print axioms firstPortValue23_0_0

theorem firstPortKey23_0_0 : decide (((23,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey23_0_0

theorem firstPortValue23_0_1 : firstRowOk ((23,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 23 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue23_0_0_batch).2).1))
#print axioms firstPortValue23_0_1

theorem firstPortKey23_0_1 : decide (((23,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey23_0_1

theorem firstPortValue23_0_2 : firstRowOk ((23,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 23 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue23_0_0_batch).2).2))
#print axioms firstPortValue23_0_2

theorem firstPortKey23_0_2 : decide (((23,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey23_0_2

theorem firstPortValues23Part0 : firstR23Part0.all firstRowOk = true := by
  simp only [firstR23Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue23_0_0, firstPortValue23_0_1, firstPortValue23_0_2]
#print axioms firstPortValues23Part0

theorem firstPortKeys23Part0 : firstR23Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR23Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey23_0_0, firstPortKey23_0_1, firstPortKey23_0_2, True.intro⟩
#print axioms firstPortKeys23Part0

theorem firstPortValues23 : firstR23.all firstRowOk = true := firstPortValues23Part0
#print axioms firstPortValues23

theorem firstPortKeys23 : firstR23.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys23Part0
#print axioms firstPortKeys23

end Conjectures.Erdos.P931.FourThree
