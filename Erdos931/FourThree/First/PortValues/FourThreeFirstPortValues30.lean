module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue30_0_0_batch :
    (sparseRow (firstLookupBlock firstBlockCache 30) firstBEntry44.2) = true := by decide +kernel

theorem firstPortValue30_0_0 : firstRowOk ((30,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 30 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero firstPortValue30_0_0_batch))
#print axioms firstPortValue30_0_0

theorem firstPortKey30_0_0 : decide (((30,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey30_0_0

theorem firstPortValues30Part0 : firstR30Part0.all firstRowOk = true := by
  simp only [firstR30Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue30_0_0]
#print axioms firstPortValues30Part0

theorem firstPortKeys30Part0 : firstR30Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR30Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey30_0_0, True.intro⟩
#print axioms firstPortKeys30Part0

theorem firstPortValues30 : firstR30.all firstRowOk = true := firstPortValues30Part0
#print axioms firstPortValues30

theorem firstPortKeys30 : firstR30.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys30Part0
#print axioms firstPortKeys30

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue31_0_0_batch :
    ((sparseRow (firstLookupBlock firstBlockCache 31) firstBEntry44.2) && (sparseRow (firstLookupBlock firstBlockCache 31) firstBEntry45.2)) = true := by decide +kernel

theorem firstPortValue31_0_0 : firstRowOk ((31,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 31 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue31_0_0_batch).1))
#print axioms firstPortValue31_0_0

theorem firstPortKey31_0_0 : decide (((31,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey31_0_0

theorem firstPortValue31_0_1 : firstRowOk ((31,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 31 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue31_0_0_batch).2))
#print axioms firstPortValue31_0_1

theorem firstPortKey31_0_1 : decide (((31,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey31_0_1

theorem firstPortValues31Part0 : firstR31Part0.all firstRowOk = true := by
  simp only [firstR31Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue31_0_0, firstPortValue31_0_1]
#print axioms firstPortValues31Part0

theorem firstPortKeys31Part0 : firstR31Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR31Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey31_0_0, firstPortKey31_0_1, True.intro⟩
#print axioms firstPortKeys31Part0

theorem firstPortValues31 : firstR31.all firstRowOk = true := firstPortValues31Part0
#print axioms firstPortValues31

theorem firstPortKeys31 : firstR31.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys31Part0
#print axioms firstPortKeys31

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue32_0_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 32) firstBEntry44.2) && (sparseRow (firstLookupBlock firstBlockCache 32) firstBEntry45.2)) && ((sparseRow (firstLookupBlock firstBlockCache 32) firstBEntry46.2) && (sparseRow (firstLookupBlock firstBlockCache 32) firstBEntry47.2))) = true := by decide +kernel

theorem firstPortValue32_0_0 : firstRowOk ((32,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 32 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue32_0_0_batch).1).1))
#print axioms firstPortValue32_0_0

theorem firstPortKey32_0_0 : decide (((32,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey32_0_0

theorem firstPortValue32_0_1 : firstRowOk ((32,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 32 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue32_0_0_batch).1).2))
#print axioms firstPortValue32_0_1

theorem firstPortKey32_0_1 : decide (((32,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey32_0_1

theorem firstPortValue32_0_2 : firstRowOk ((32,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 32 firstBEntry46 firstPortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue32_0_0_batch).2).1))
#print axioms firstPortValue32_0_2

theorem firstPortKey32_0_2 : decide (((32,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey32_0_2

theorem firstPortValue32_0_3 : firstRowOk ((32,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 32 firstBEntry47 firstPortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue32_0_0_batch).2).2))
#print axioms firstPortValue32_0_3

theorem firstPortKey32_0_3 : decide (((32,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey32_0_3

theorem firstPortValues32Part0 : firstR32Part0.all firstRowOk = true := by
  simp only [firstR32Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue32_0_0, firstPortValue32_0_1, firstPortValue32_0_2, firstPortValue32_0_3]
#print axioms firstPortValues32Part0

theorem firstPortKeys32Part0 : firstR32Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR32Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey32_0_0, firstPortKey32_0_1, firstPortKey32_0_2, firstPortKey32_0_3, True.intro⟩
#print axioms firstPortKeys32Part0

theorem firstPortValues32 : firstR32.all firstRowOk = true := firstPortValues32Part0
#print axioms firstPortValues32

theorem firstPortKeys32 : firstR32.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys32Part0
#print axioms firstPortKeys32

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue33_0_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 33) firstBEntry44.2) && ((sparseRow (firstLookupBlock firstBlockCache 33) firstBEntry45.2) && (sparseRow (firstLookupBlock firstBlockCache 33) firstBEntry46.2))) && ((sparseRow (firstLookupBlock firstBlockCache 33) firstBEntry49.2) && ((sparseRow (firstLookupBlock firstBlockCache 33) firstBEntry47.2) && (sparseRow (firstLookupBlock firstBlockCache 33) firstBEntry50.2)))) = true := by decide +kernel

theorem firstPortValue33_0_0 : firstRowOk ((33,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 33 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue33_0_0_batch).1).1))
#print axioms firstPortValue33_0_0

theorem firstPortKey33_0_0 : decide (((33,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey33_0_0

theorem firstPortValue33_0_1 : firstRowOk ((33,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 33 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue33_0_0_batch).1).2).1))
#print axioms firstPortValue33_0_1

theorem firstPortKey33_0_1 : decide (((33,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey33_0_1

theorem firstPortValue33_0_2 : firstRowOk ((33,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 33 firstBEntry46 firstPortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue33_0_0_batch).1).2).2))
#print axioms firstPortValue33_0_2

theorem firstPortKey33_0_2 : decide (((33,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey33_0_2

theorem firstPortValue33_0_3 : firstRowOk ((33,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 33 firstBEntry49 firstPortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue33_0_0_batch).2).1))
#print axioms firstPortValue33_0_3

theorem firstPortKey33_0_3 : decide (((33,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey33_0_3

theorem firstPortValue33_0_4 : firstRowOk ((33,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 33 firstBEntry47 firstPortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue33_0_0_batch).2).2).1))
#print axioms firstPortValue33_0_4

theorem firstPortKey33_0_4 : decide (((33,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey33_0_4

theorem firstPortValue33_0_5 : firstRowOk ((33,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 33 firstBEntry50 firstPortBLookup50 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue33_0_0_batch).2).2).2))
#print axioms firstPortValue33_0_5

theorem firstPortKey33_0_5 : decide (((33,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey33_0_5

theorem firstPortValues33Part0 : firstR33Part0.all firstRowOk = true := by
  simp only [firstR33Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue33_0_0, firstPortValue33_0_1, firstPortValue33_0_2, firstPortValue33_0_3, firstPortValue33_0_4, firstPortValue33_0_5]
#print axioms firstPortValues33Part0

theorem firstPortKeys33Part0 : firstR33Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR33Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey33_0_0, firstPortKey33_0_1, firstPortKey33_0_2, firstPortKey33_0_3, firstPortKey33_0_4, firstPortKey33_0_5, True.intro⟩
#print axioms firstPortKeys33Part0

theorem firstPortValues33 : firstR33.all firstRowOk = true := firstPortValues33Part0
#print axioms firstPortValues33

theorem firstPortKeys33 : firstR33.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys33Part0
#print axioms firstPortKeys33

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue34_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 34) firstBEntry44.2) && (sparseRow (firstLookupBlock firstBlockCache 34) firstBEntry45.2)) && ((sparseRow (firstLookupBlock firstBlockCache 34) firstBEntry46.2) && (sparseRow (firstLookupBlock firstBlockCache 34) firstBEntry49.2))) && (((sparseRow (firstLookupBlock firstBlockCache 34) firstBEntry52.2) && (sparseRow (firstLookupBlock firstBlockCache 34) firstBEntry47.2)) && ((sparseRow (firstLookupBlock firstBlockCache 34) firstBEntry50.2) && (sparseRow (firstLookupBlock firstBlockCache 34) firstBEntry53.2)))) = true := by decide +kernel

theorem firstPortValue34_0_0 : firstRowOk ((34,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 34 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue34_0_0_batch).1).1).1))
#print axioms firstPortValue34_0_0

theorem firstPortKey34_0_0 : decide (((34,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey34_0_0

theorem firstPortValue34_0_1 : firstRowOk ((34,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 34 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue34_0_0_batch).1).1).2))
#print axioms firstPortValue34_0_1

theorem firstPortKey34_0_1 : decide (((34,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey34_0_1

theorem firstPortValue34_0_2 : firstRowOk ((34,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 34 firstBEntry46 firstPortBLookup46 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue34_0_0_batch).1).2).1))
#print axioms firstPortValue34_0_2

theorem firstPortKey34_0_2 : decide (((34,⟨1,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem46)
#print axioms firstPortKey34_0_2

theorem firstPortValue34_0_3 : firstRowOk ((34,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 34 firstBEntry49 firstPortBLookup49 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue34_0_0_batch).1).2).2))
#print axioms firstPortValue34_0_3

theorem firstPortKey34_0_3 : decide (((34,⟨1,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem49)
#print axioms firstPortKey34_0_3

theorem firstPortValue34_0_4 : firstRowOk ((34,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 34 firstBEntry52 firstPortBLookup52 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue34_0_0_batch).2).1).1))
#print axioms firstPortValue34_0_4

theorem firstPortKey34_0_4 : decide (((34,⟨1,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem52)
#print axioms firstPortKey34_0_4

theorem firstPortValue34_0_5 : firstRowOk ((34,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 34 firstBEntry47 firstPortBLookup47 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue34_0_0_batch).2).1).2))
#print axioms firstPortValue34_0_5

theorem firstPortKey34_0_5 : decide (((34,⟨1,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem47)
#print axioms firstPortKey34_0_5

theorem firstPortValue34_0_6 : firstRowOk ((34,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 34 firstBEntry50 firstPortBLookup50 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue34_0_0_batch).2).2).1))
#print axioms firstPortValue34_0_6

theorem firstPortKey34_0_6 : decide (((34,⟨1,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem50)
#print axioms firstPortKey34_0_6

theorem firstPortValue34_0_7 : firstRowOk ((34,⟨1,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 34 firstBEntry53 firstPortBLookup53 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue34_0_0_batch).2).2).2))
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

private theorem firstPortValue34_1_0_batch :
    ((sparseRow (firstLookupBlock firstBlockCache 34) firstBEntry54.2) && (sparseRow (firstLookupBlock firstBlockCache 34) firstBEntry68.2)) = true := by decide +kernel

theorem firstPortValue34_1_0 : firstRowOk ((34,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 34 firstBEntry54 firstPortBLookup54 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue34_1_0_batch).1))
#print axioms firstPortValue34_1_0

theorem firstPortKey34_1_0 : decide (((34,⟨1,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem54)
#print axioms firstPortKey34_1_0

theorem firstPortValue34_1_1 : firstRowOk ((34,⟨1,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 34 firstBEntry68 firstPortBLookup68 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue34_1_0_batch).2))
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

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue35_0_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 35) firstBEntry0.2) && (sparseRow (firstLookupBlock firstBlockCache 35) firstBEntry1.2)) && ((sparseRow (firstLookupBlock firstBlockCache 35) firstBEntry2.2) && (sparseRow (firstLookupBlock firstBlockCache 35) firstBEntry8.2))) = true := by decide +kernel

theorem firstPortValue35_0_0 : firstRowOk ((35,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 35 firstBEntry0 firstPortBLookup0 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue35_0_0_batch).1).1))
#print axioms firstPortValue35_0_0

theorem firstPortKey35_0_0 : decide (((35,⟨1,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem0)
#print axioms firstPortKey35_0_0

theorem firstPortValue35_0_1 : firstRowOk ((35,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 35 firstBEntry1 firstPortBLookup1 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue35_0_0_batch).1).2))
#print axioms firstPortValue35_0_1

theorem firstPortKey35_0_1 : decide (((35,⟨1,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem1)
#print axioms firstPortKey35_0_1

theorem firstPortValue35_0_2 : firstRowOk ((35,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 35 firstBEntry2 firstPortBLookup2 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue35_0_0_batch).2).1))
#print axioms firstPortValue35_0_2

theorem firstPortKey35_0_2 : decide (((35,⟨1,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem2)
#print axioms firstPortKey35_0_2

theorem firstPortValue35_0_3 : firstRowOk ((35,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 35 firstBEntry8 firstPortBLookup8 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue35_0_0_batch).2).2))
#print axioms firstPortValue35_0_3

theorem firstPortKey35_0_3 : decide (((35,⟨1,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem8)
#print axioms firstPortKey35_0_3

theorem firstPortValues35Part0 : firstR35Part0.all firstRowOk = true := by
  simp only [firstR35Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue35_0_0, firstPortValue35_0_1, firstPortValue35_0_2, firstPortValue35_0_3]
#print axioms firstPortValues35Part0

theorem firstPortKeys35Part0 : firstR35Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR35Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey35_0_0, firstPortKey35_0_1, firstPortKey35_0_2, firstPortKey35_0_3, True.intro⟩
#print axioms firstPortKeys35Part0

theorem firstPortValues35 : firstR35.all firstRowOk = true := firstPortValues35Part0
#print axioms firstPortValues35

theorem firstPortKeys35 : firstR35.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys35Part0
#print axioms firstPortKeys35

end Conjectures.Erdos.P931.FourThree
