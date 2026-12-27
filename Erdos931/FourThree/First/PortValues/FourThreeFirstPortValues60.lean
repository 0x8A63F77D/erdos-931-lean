module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues60 : firstR60.all firstRowOk = true := rfl
#print axioms firstPortValues60

theorem firstPortKeys60 : firstR60.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys60

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues61 : firstR61.all firstRowOk = true := rfl
#print axioms firstPortValues61

theorem firstPortKeys61 : firstR61.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys61

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue62_0_0_batch :
    (sparseRow (firstLookupBlock firstBlockCache 62) firstBEntry44.2) = true := by decide +kernel

theorem firstPortValue62_0_0 : firstRowOk ((62,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 62 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero firstPortValue62_0_0_batch))
#print axioms firstPortValue62_0_0

theorem firstPortKey62_0_0 : decide (((62,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey62_0_0

theorem firstPortValues62Part0 : firstR62Part0.all firstRowOk = true := by
  simp only [firstR62Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue62_0_0]
#print axioms firstPortValues62Part0

theorem firstPortKeys62Part0 : firstR62Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR62Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey62_0_0, True.intro⟩
#print axioms firstPortKeys62Part0

theorem firstPortValues62 : firstR62.all firstRowOk = true := firstPortValues62Part0
#print axioms firstPortValues62

theorem firstPortKeys62 : firstR62.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys62Part0
#print axioms firstPortKeys62

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue63_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry110.2) && (sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry111.2)) && ((sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry112.2) && (sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry113.2))) && (((sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry114.2) && (sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry115.2)) && ((sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry116.2) && (sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry117.2)))) = true := by decide +kernel

theorem firstPortValue63_0_0 : firstRowOk ((63,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry110 firstPortBLookup110 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_0_0_batch).1).1).1))
#print axioms firstPortValue63_0_0

theorem firstPortKey63_0_0 : decide (((63,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey63_0_0

theorem firstPortValue63_0_1 : firstRowOk ((63,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry111 firstPortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_0_0_batch).1).1).2))
#print axioms firstPortValue63_0_1

theorem firstPortKey63_0_1 : decide (((63,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey63_0_1

theorem firstPortValue63_0_2 : firstRowOk ((63,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry112 firstPortBLookup112 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_0_0_batch).1).2).1))
#print axioms firstPortValue63_0_2

theorem firstPortKey63_0_2 : decide (((63,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey63_0_2

theorem firstPortValue63_0_3 : firstRowOk ((63,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry113 firstPortBLookup113 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_0_0_batch).1).2).2))
#print axioms firstPortValue63_0_3

theorem firstPortKey63_0_3 : decide (((63,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem113)
#print axioms firstPortKey63_0_3

theorem firstPortValue63_0_4 : firstRowOk ((63,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry114 firstPortBLookup114 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_0_0_batch).2).1).1))
#print axioms firstPortValue63_0_4

theorem firstPortKey63_0_4 : decide (((63,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem114)
#print axioms firstPortKey63_0_4

theorem firstPortValue63_0_5 : firstRowOk ((63,⟨3,0,1,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry115 firstPortBLookup115 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_0_0_batch).2).1).2))
#print axioms firstPortValue63_0_5

theorem firstPortKey63_0_5 : decide (((63,⟨3,0,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem115)
#print axioms firstPortKey63_0_5

theorem firstPortValue63_0_6 : firstRowOk ((63,⟨3,0,1,1,6,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry116 firstPortBLookup116 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_0_0_batch).2).2).1))
#print axioms firstPortValue63_0_6

theorem firstPortKey63_0_6 : decide (((63,⟨3,0,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem116)
#print axioms firstPortKey63_0_6

theorem firstPortValue63_0_7 : firstRowOk ((63,⟨3,0,1,1,7,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry117 firstPortBLookup117 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_0_0_batch).2).2).2))
#print axioms firstPortValue63_0_7

theorem firstPortKey63_0_7 : decide (((63,⟨3,0,1,1,7,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem117)
#print axioms firstPortKey63_0_7

theorem firstPortValues63Part0 : firstR63Part0.all firstRowOk = true := by
  simp only [firstR63Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue63_0_0, firstPortValue63_0_1, firstPortValue63_0_2, firstPortValue63_0_3, firstPortValue63_0_4, firstPortValue63_0_5, firstPortValue63_0_6, firstPortValue63_0_7]
#print axioms firstPortValues63Part0

theorem firstPortKeys63Part0 : firstR63Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR63Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey63_0_0, firstPortKey63_0_1, firstPortKey63_0_2, firstPortKey63_0_3, firstPortKey63_0_4, firstPortKey63_0_5, firstPortKey63_0_6, firstPortKey63_0_7, True.intro⟩
#print axioms firstPortKeys63Part0

private theorem firstPortValue63_1_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry118.2) && (sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry119.2)) && ((sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry120.2) && (sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry121.2))) && (((sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry122.2) && (sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry123.2)) && ((sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry124.2) && (sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry125.2)))) = true := by decide +kernel

theorem firstPortValue63_1_0 : firstRowOk ((63,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry118 firstPortBLookup118 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_1_0_batch).1).1).1))
#print axioms firstPortValue63_1_0

theorem firstPortKey63_1_0 : decide (((63,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey63_1_0

theorem firstPortValue63_1_1 : firstRowOk ((63,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry119 firstPortBLookup119 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_1_0_batch).1).1).2))
#print axioms firstPortValue63_1_1

theorem firstPortKey63_1_1 : decide (((63,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem119)
#print axioms firstPortKey63_1_1

theorem firstPortValue63_1_2 : firstRowOk ((63,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry120 firstPortBLookup120 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_1_0_batch).1).2).1))
#print axioms firstPortValue63_1_2

theorem firstPortKey63_1_2 : decide (((63,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem120)
#print axioms firstPortKey63_1_2

theorem firstPortValue63_1_3 : firstRowOk ((63,⟨3,0,1,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry121 firstPortBLookup121 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_1_0_batch).1).2).2))
#print axioms firstPortValue63_1_3

theorem firstPortKey63_1_3 : decide (((63,⟨3,0,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem121)
#print axioms firstPortKey63_1_3

theorem firstPortValue63_1_4 : firstRowOk ((63,⟨3,0,1,1,4,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry122 firstPortBLookup122 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_1_0_batch).2).1).1))
#print axioms firstPortValue63_1_4

theorem firstPortKey63_1_4 : decide (((63,⟨3,0,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem122)
#print axioms firstPortKey63_1_4

theorem firstPortValue63_1_5 : firstRowOk ((63,⟨3,0,1,1,5,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry123 firstPortBLookup123 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_1_0_batch).2).1).2))
#print axioms firstPortValue63_1_5

theorem firstPortKey63_1_5 : decide (((63,⟨3,0,1,1,5,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem123)
#print axioms firstPortKey63_1_5

theorem firstPortValue63_1_6 : firstRowOk ((63,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry124 firstPortBLookup124 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_1_0_batch).2).2).1))
#print axioms firstPortValue63_1_6

theorem firstPortKey63_1_6 : decide (((63,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem124)
#print axioms firstPortKey63_1_6

theorem firstPortValue63_1_7 : firstRowOk ((63,⟨3,0,1,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry125 firstPortBLookup125 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_1_0_batch).2).2).2))
#print axioms firstPortValue63_1_7

theorem firstPortKey63_1_7 : decide (((63,⟨3,0,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem125)
#print axioms firstPortKey63_1_7

theorem firstPortValues63Part1 : firstR63Part1.all firstRowOk = true := by
  simp only [firstR63Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue63_1_0, firstPortValue63_1_1, firstPortValue63_1_2, firstPortValue63_1_3, firstPortValue63_1_4, firstPortValue63_1_5, firstPortValue63_1_6, firstPortValue63_1_7]
#print axioms firstPortValues63Part1

theorem firstPortKeys63Part1 : firstR63Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR63Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey63_1_0, firstPortKey63_1_1, firstPortKey63_1_2, firstPortKey63_1_3, firstPortKey63_1_4, firstPortKey63_1_5, firstPortKey63_1_6, firstPortKey63_1_7, True.intro⟩
#print axioms firstPortKeys63Part1

private theorem firstPortValue63_2_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry126.2) && (sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry127.2)) && ((sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry128.2) && (sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry129.2))) && (((sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry130.2) && (sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry131.2)) && ((sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry132.2) && (sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry133.2)))) = true := by decide +kernel

theorem firstPortValue63_2_0 : firstRowOk ((63,⟨3,0,1,1,2,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry126 firstPortBLookup126 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_2_0_batch).1).1).1))
#print axioms firstPortValue63_2_0

theorem firstPortKey63_2_0 : decide (((63,⟨3,0,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem126)
#print axioms firstPortKey63_2_0

theorem firstPortValue63_2_1 : firstRowOk ((63,⟨3,0,1,1,3,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry127 firstPortBLookup127 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_2_0_batch).1).1).2))
#print axioms firstPortValue63_2_1

theorem firstPortKey63_2_1 : decide (((63,⟨3,0,1,1,3,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem127)
#print axioms firstPortKey63_2_1

theorem firstPortValue63_2_2 : firstRowOk ((63,⟨3,0,1,1,0,3⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry128 firstPortBLookup128 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_2_0_batch).1).2).1))
#print axioms firstPortValue63_2_2

theorem firstPortKey63_2_2 : decide (((63,⟨3,0,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem128)
#print axioms firstPortKey63_2_2

theorem firstPortValue63_2_3 : firstRowOk ((63,⟨3,0,1,1,1,3⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry129 firstPortBLookup129 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_2_0_batch).1).2).2))
#print axioms firstPortValue63_2_3

theorem firstPortKey63_2_3 : decide (((63,⟨3,0,1,1,1,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem129)
#print axioms firstPortKey63_2_3

theorem firstPortValue63_2_4 : firstRowOk ((63,⟨3,0,1,2,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry130 firstPortBLookup130 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_2_0_batch).2).1).1))
#print axioms firstPortValue63_2_4

theorem firstPortKey63_2_4 : decide (((63,⟨3,0,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem130)
#print axioms firstPortKey63_2_4

theorem firstPortValue63_2_5 : firstRowOk ((63,⟨3,0,1,2,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry131 firstPortBLookup131 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_2_0_batch).2).1).2))
#print axioms firstPortValue63_2_5

theorem firstPortKey63_2_5 : decide (((63,⟨3,0,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem131)
#print axioms firstPortKey63_2_5

theorem firstPortValue63_2_6 : firstRowOk ((63,⟨3,0,1,2,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry132 firstPortBLookup132 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_2_0_batch).2).2).1))
#print axioms firstPortValue63_2_6

theorem firstPortKey63_2_6 : decide (((63,⟨3,0,1,2,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem132)
#print axioms firstPortKey63_2_6

theorem firstPortValue63_2_7 : firstRowOk ((63,⟨3,0,1,2,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry133 firstPortBLookup133 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_2_0_batch).2).2).2))
#print axioms firstPortValue63_2_7

theorem firstPortKey63_2_7 : decide (((63,⟨3,0,1,2,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem133)
#print axioms firstPortKey63_2_7

theorem firstPortValues63Part2 : firstR63Part2.all firstRowOk = true := by
  simp only [firstR63Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue63_2_0, firstPortValue63_2_1, firstPortValue63_2_2, firstPortValue63_2_3, firstPortValue63_2_4, firstPortValue63_2_5, firstPortValue63_2_6, firstPortValue63_2_7]
#print axioms firstPortValues63Part2

theorem firstPortKeys63Part2 : firstR63Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR63Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey63_2_0, firstPortKey63_2_1, firstPortKey63_2_2, firstPortKey63_2_3, firstPortKey63_2_4, firstPortKey63_2_5, firstPortKey63_2_6, firstPortKey63_2_7, True.intro⟩
#print axioms firstPortKeys63Part2

private theorem firstPortValue63_3_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry134.2) && (sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry135.2)) && ((sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry136.2) && (sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry137.2))) && (((sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry138.2) && (sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry139.2)) && ((sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry140.2) && (sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry141.2)))) = true := by decide +kernel

theorem firstPortValue63_3_0 : firstRowOk ((63,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry134 firstPortBLookup134 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_3_0_batch).1).1).1))
#print axioms firstPortValue63_3_0

theorem firstPortKey63_3_0 : decide (((63,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem134)
#print axioms firstPortKey63_3_0

theorem firstPortValue63_3_1 : firstRowOk ((63,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry135 firstPortBLookup135 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_3_0_batch).1).1).2))
#print axioms firstPortValue63_3_1

theorem firstPortKey63_3_1 : decide (((63,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem135)
#print axioms firstPortKey63_3_1

theorem firstPortValue63_3_2 : firstRowOk ((63,⟨3,0,2,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry136 firstPortBLookup136 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_3_0_batch).1).2).1))
#print axioms firstPortValue63_3_2

theorem firstPortKey63_3_2 : decide (((63,⟨3,0,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem136)
#print axioms firstPortKey63_3_2

theorem firstPortValue63_3_3 : firstRowOk ((63,⟨3,0,2,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry137 firstPortBLookup137 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_3_0_batch).1).2).2))
#print axioms firstPortValue63_3_3

theorem firstPortKey63_3_3 : decide (((63,⟨3,0,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem137)
#print axioms firstPortKey63_3_3

theorem firstPortValue63_3_4 : firstRowOk ((63,⟨3,0,2,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry138 firstPortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_3_0_batch).2).1).1))
#print axioms firstPortValue63_3_4

theorem firstPortKey63_3_4 : decide (((63,⟨3,0,2,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem138)
#print axioms firstPortKey63_3_4

theorem firstPortValue63_3_5 : firstRowOk ((63,⟨3,0,2,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry139 firstPortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_3_0_batch).2).1).2))
#print axioms firstPortValue63_3_5

theorem firstPortKey63_3_5 : decide (((63,⟨3,0,2,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem139)
#print axioms firstPortKey63_3_5

theorem firstPortValue63_3_6 : firstRowOk ((63,⟨3,0,2,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry140 firstPortBLookup140 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_3_0_batch).2).2).1))
#print axioms firstPortValue63_3_6

theorem firstPortKey63_3_6 : decide (((63,⟨3,0,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem140)
#print axioms firstPortKey63_3_6

theorem firstPortValue63_3_7 : firstRowOk ((63,⟨3,0,2,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry141 firstPortBLookup141 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_3_0_batch).2).2).2))
#print axioms firstPortValue63_3_7

theorem firstPortKey63_3_7 : decide (((63,⟨3,0,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem141)
#print axioms firstPortKey63_3_7

theorem firstPortValues63Part3 : firstR63Part3.all firstRowOk = true := by
  simp only [firstR63Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue63_3_0, firstPortValue63_3_1, firstPortValue63_3_2, firstPortValue63_3_3, firstPortValue63_3_4, firstPortValue63_3_5, firstPortValue63_3_6, firstPortValue63_3_7]
#print axioms firstPortValues63Part3

theorem firstPortKeys63Part3 : firstR63Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR63Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey63_3_0, firstPortKey63_3_1, firstPortKey63_3_2, firstPortKey63_3_3, firstPortKey63_3_4, firstPortKey63_3_5, firstPortKey63_3_6, firstPortKey63_3_7, True.intro⟩
#print axioms firstPortKeys63Part3

private theorem firstPortValue63_4_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry142.2) && (sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry143.2)) && ((sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry144.2) && (sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry145.2))) && (((sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry146.2) && (sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry147.2)) && ((sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry148.2) && (sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry149.2)))) = true := by decide +kernel

theorem firstPortValue63_4_0 : firstRowOk ((63,⟨3,0,2,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry142 firstPortBLookup142 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_4_0_batch).1).1).1))
#print axioms firstPortValue63_4_0

theorem firstPortKey63_4_0 : decide (((63,⟨3,0,2,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem142)
#print axioms firstPortKey63_4_0

theorem firstPortValue63_4_1 : firstRowOk ((63,⟨3,0,2,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry143 firstPortBLookup143 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_4_0_batch).1).1).2))
#print axioms firstPortValue63_4_1

theorem firstPortKey63_4_1 : decide (((63,⟨3,0,2,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem143)
#print axioms firstPortKey63_4_1

theorem firstPortValue63_4_2 : firstRowOk ((63,⟨3,0,2,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry144 firstPortBLookup144 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_4_0_batch).1).2).1))
#print axioms firstPortValue63_4_2

theorem firstPortKey63_4_2 : decide (((63,⟨3,0,2,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem144)
#print axioms firstPortKey63_4_2

theorem firstPortValue63_4_3 : firstRowOk ((63,⟨3,0,2,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry145 firstPortBLookup145 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_4_0_batch).1).2).2))
#print axioms firstPortValue63_4_3

theorem firstPortKey63_4_3 : decide (((63,⟨3,0,2,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem145)
#print axioms firstPortKey63_4_3

theorem firstPortValue63_4_4 : firstRowOk ((63,⟨3,0,3,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry146 firstPortBLookup146 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_4_0_batch).2).1).1))
#print axioms firstPortValue63_4_4

theorem firstPortKey63_4_4 : decide (((63,⟨3,0,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem146)
#print axioms firstPortKey63_4_4

theorem firstPortValue63_4_5 : firstRowOk ((63,⟨3,0,3,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry147 firstPortBLookup147 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_4_0_batch).2).1).2))
#print axioms firstPortValue63_4_5

theorem firstPortKey63_4_5 : decide (((63,⟨3,0,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem147)
#print axioms firstPortKey63_4_5

theorem firstPortValue63_4_6 : firstRowOk ((63,⟨3,0,3,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry148 firstPortBLookup148 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_4_0_batch).2).2).1))
#print axioms firstPortValue63_4_6

theorem firstPortKey63_4_6 : decide (((63,⟨3,0,3,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem148)
#print axioms firstPortKey63_4_6

theorem firstPortValue63_4_7 : firstRowOk ((63,⟨3,0,3,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry149 firstPortBLookup149 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_4_0_batch).2).2).2))
#print axioms firstPortValue63_4_7

theorem firstPortKey63_4_7 : decide (((63,⟨3,0,3,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem149)
#print axioms firstPortKey63_4_7

theorem firstPortValues63Part4 : firstR63Part4.all firstRowOk = true := by
  simp only [firstR63Part4, List.all_cons, List.all_nil, Bool.true_and, firstPortValue63_4_0, firstPortValue63_4_1, firstPortValue63_4_2, firstPortValue63_4_3, firstPortValue63_4_4, firstPortValue63_4_5, firstPortValue63_4_6, firstPortValue63_4_7]
#print axioms firstPortValues63Part4

theorem firstPortKeys63Part4 : firstR63Part4.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR63Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey63_4_0, firstPortKey63_4_1, firstPortKey63_4_2, firstPortKey63_4_3, firstPortKey63_4_4, firstPortKey63_4_5, firstPortKey63_4_6, firstPortKey63_4_7, True.intro⟩
#print axioms firstPortKeys63Part4

private theorem firstPortValue63_5_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry150.2) && (sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry151.2)) && ((sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry152.2) && (sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry153.2))) && (((sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry154.2) && (sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry155.2)) && ((sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry156.2) && (sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry157.2)))) = true := by decide +kernel

theorem firstPortValue63_5_0 : firstRowOk ((63,⟨3,0,3,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry150 firstPortBLookup150 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_5_0_batch).1).1).1))
#print axioms firstPortValue63_5_0

theorem firstPortKey63_5_0 : decide (((63,⟨3,0,3,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem150)
#print axioms firstPortKey63_5_0

theorem firstPortValue63_5_1 : firstRowOk ((63,⟨3,0,3,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry151 firstPortBLookup151 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_5_0_batch).1).1).2))
#print axioms firstPortValue63_5_1

theorem firstPortKey63_5_1 : decide (((63,⟨3,0,3,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem151)
#print axioms firstPortKey63_5_1

theorem firstPortValue63_5_2 : firstRowOk ((63,⟨3,0,4,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry152 firstPortBLookup152 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_5_0_batch).1).2).1))
#print axioms firstPortValue63_5_2

theorem firstPortKey63_5_2 : decide (((63,⟨3,0,4,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem152)
#print axioms firstPortKey63_5_2

theorem firstPortValue63_5_3 : firstRowOk ((63,⟨3,0,4,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry153 firstPortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_5_0_batch).1).2).2))
#print axioms firstPortValue63_5_3

theorem firstPortKey63_5_3 : decide (((63,⟨3,0,4,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem153)
#print axioms firstPortKey63_5_3

theorem firstPortValue63_5_4 : firstRowOk ((63,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_5_0_batch).2).1).1))
#print axioms firstPortValue63_5_4

theorem firstPortKey63_5_4 : decide (((63,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey63_5_4

theorem firstPortValue63_5_5 : firstRowOk ((63,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_5_0_batch).2).1).2))
#print axioms firstPortValue63_5_5

theorem firstPortKey63_5_5 : decide (((63,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey63_5_5

theorem firstPortValue63_5_6 : firstRowOk ((63,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry156 firstPortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_5_0_batch).2).2).1))
#print axioms firstPortValue63_5_6

theorem firstPortKey63_5_6 : decide (((63,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey63_5_6

theorem firstPortValue63_5_7 : firstRowOk ((63,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry157 firstPortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue63_5_0_batch).2).2).2))
#print axioms firstPortValue63_5_7

theorem firstPortKey63_5_7 : decide (((63,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey63_5_7

theorem firstPortValues63Part5 : firstR63Part5.all firstRowOk = true := by
  simp only [firstR63Part5, List.all_cons, List.all_nil, Bool.true_and, firstPortValue63_5_0, firstPortValue63_5_1, firstPortValue63_5_2, firstPortValue63_5_3, firstPortValue63_5_4, firstPortValue63_5_5, firstPortValue63_5_6, firstPortValue63_5_7]
#print axioms firstPortValues63Part5

theorem firstPortKeys63Part5 : firstR63Part5.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR63Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey63_5_0, firstPortKey63_5_1, firstPortKey63_5_2, firstPortKey63_5_3, firstPortKey63_5_4, firstPortKey63_5_5, firstPortKey63_5_6, firstPortKey63_5_7, True.intro⟩
#print axioms firstPortKeys63Part5

private theorem firstPortValue63_6_0_batch :
    (sparseRow (firstLookupBlock firstBlockCache 63) firstBEntry158.2) = true := by decide +kernel

theorem firstPortValue63_6_0 : firstRowOk ((63,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 63 firstBEntry158 firstPortBLookup158 (decide_eq_true (sparseRow_zero firstPortValue63_6_0_batch))
#print axioms firstPortValue63_6_0

theorem firstPortKey63_6_0 : decide (((63,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey63_6_0

theorem firstPortValues63Part6 : firstR63Part6.all firstRowOk = true := by
  simp only [firstR63Part6, List.all_cons, List.all_nil, Bool.true_and, firstPortValue63_6_0]
#print axioms firstPortValues63Part6

theorem firstPortKeys63Part6 : firstR63Part6.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR63Part6, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey63_6_0, True.intro⟩
#print axioms firstPortKeys63Part6

theorem firstPortValues63 : firstR63.all firstRowOk = true := by
  simp only [firstR63, List.all_append, Bool.true_and, firstPortValues63Part0, firstPortValues63Part1, firstPortValues63Part2, firstPortValues63Part3, firstPortValues63Part4, firstPortValues63Part5, firstPortValues63Part6]
#print axioms firstPortValues63

theorem firstPortKeys63 : firstR63.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR63, List.all_append, Bool.true_and, firstPortKeys63Part0, firstPortKeys63Part1, firstPortKeys63Part2, firstPortKeys63Part3, firstPortKeys63Part4, firstPortKeys63Part5, firstPortKeys63Part6]
#print axioms firstPortKeys63

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue64_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry110.2) && (sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry111.2)) && ((sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry112.2) && (sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry113.2))) && (((sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry114.2) && (sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry115.2)) && ((sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry118.2) && (sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry119.2)))) = true := by decide +kernel

theorem firstPortValue64_0_0 : firstRowOk ((64,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry110 firstPortBLookup110 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue64_0_0_batch).1).1).1))
#print axioms firstPortValue64_0_0

theorem firstPortKey64_0_0 : decide (((64,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey64_0_0

theorem firstPortValue64_0_1 : firstRowOk ((64,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry111 firstPortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue64_0_0_batch).1).1).2))
#print axioms firstPortValue64_0_1

theorem firstPortKey64_0_1 : decide (((64,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey64_0_1

theorem firstPortValue64_0_2 : firstRowOk ((64,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry112 firstPortBLookup112 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue64_0_0_batch).1).2).1))
#print axioms firstPortValue64_0_2

theorem firstPortKey64_0_2 : decide (((64,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey64_0_2

theorem firstPortValue64_0_3 : firstRowOk ((64,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry113 firstPortBLookup113 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue64_0_0_batch).1).2).2))
#print axioms firstPortValue64_0_3

theorem firstPortKey64_0_3 : decide (((64,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem113)
#print axioms firstPortKey64_0_3

theorem firstPortValue64_0_4 : firstRowOk ((64,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry114 firstPortBLookup114 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue64_0_0_batch).2).1).1))
#print axioms firstPortValue64_0_4

theorem firstPortKey64_0_4 : decide (((64,⟨3,0,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem114)
#print axioms firstPortKey64_0_4

theorem firstPortValue64_0_5 : firstRowOk ((64,⟨3,0,1,1,5,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry115 firstPortBLookup115 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue64_0_0_batch).2).1).2))
#print axioms firstPortValue64_0_5

theorem firstPortKey64_0_5 : decide (((64,⟨3,0,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem115)
#print axioms firstPortKey64_0_5

theorem firstPortValue64_0_6 : firstRowOk ((64,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry118 firstPortBLookup118 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue64_0_0_batch).2).2).1))
#print axioms firstPortValue64_0_6

theorem firstPortKey64_0_6 : decide (((64,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey64_0_6

theorem firstPortValue64_0_7 : firstRowOk ((64,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry119 firstPortBLookup119 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue64_0_0_batch).2).2).2))
#print axioms firstPortValue64_0_7

theorem firstPortKey64_0_7 : decide (((64,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem119)
#print axioms firstPortKey64_0_7

theorem firstPortValues64Part0 : firstR64Part0.all firstRowOk = true := by
  simp only [firstR64Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue64_0_0, firstPortValue64_0_1, firstPortValue64_0_2, firstPortValue64_0_3, firstPortValue64_0_4, firstPortValue64_0_5, firstPortValue64_0_6, firstPortValue64_0_7]
#print axioms firstPortValues64Part0

theorem firstPortKeys64Part0 : firstR64Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR64Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey64_0_0, firstPortKey64_0_1, firstPortKey64_0_2, firstPortKey64_0_3, firstPortKey64_0_4, firstPortKey64_0_5, firstPortKey64_0_6, firstPortKey64_0_7, True.intro⟩
#print axioms firstPortKeys64Part0

private theorem firstPortValue64_1_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry120.2) && (sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry121.2)) && ((sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry124.2) && (sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry125.2))) && (((sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry134.2) && (sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry135.2)) && ((sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry136.2) && (sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry137.2)))) = true := by decide +kernel

theorem firstPortValue64_1_0 : firstRowOk ((64,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry120 firstPortBLookup120 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue64_1_0_batch).1).1).1))
#print axioms firstPortValue64_1_0

theorem firstPortKey64_1_0 : decide (((64,⟨3,0,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem120)
#print axioms firstPortKey64_1_0

theorem firstPortValue64_1_1 : firstRowOk ((64,⟨3,0,1,1,3,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry121 firstPortBLookup121 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue64_1_0_batch).1).1).2))
#print axioms firstPortValue64_1_1

theorem firstPortKey64_1_1 : decide (((64,⟨3,0,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem121)
#print axioms firstPortKey64_1_1

theorem firstPortValue64_1_2 : firstRowOk ((64,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry124 firstPortBLookup124 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue64_1_0_batch).1).2).1))
#print axioms firstPortValue64_1_2

theorem firstPortKey64_1_2 : decide (((64,⟨3,0,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem124)
#print axioms firstPortKey64_1_2

theorem firstPortValue64_1_3 : firstRowOk ((64,⟨3,0,1,1,1,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry125 firstPortBLookup125 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue64_1_0_batch).1).2).2))
#print axioms firstPortValue64_1_3

theorem firstPortKey64_1_3 : decide (((64,⟨3,0,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem125)
#print axioms firstPortKey64_1_3

theorem firstPortValue64_1_4 : firstRowOk ((64,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry134 firstPortBLookup134 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue64_1_0_batch).2).1).1))
#print axioms firstPortValue64_1_4

theorem firstPortKey64_1_4 : decide (((64,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem134)
#print axioms firstPortKey64_1_4

theorem firstPortValue64_1_5 : firstRowOk ((64,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry135 firstPortBLookup135 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue64_1_0_batch).2).1).2))
#print axioms firstPortValue64_1_5

theorem firstPortKey64_1_5 : decide (((64,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem135)
#print axioms firstPortKey64_1_5

theorem firstPortValue64_1_6 : firstRowOk ((64,⟨3,0,2,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry136 firstPortBLookup136 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue64_1_0_batch).2).2).1))
#print axioms firstPortValue64_1_6

theorem firstPortKey64_1_6 : decide (((64,⟨3,0,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem136)
#print axioms firstPortKey64_1_6

theorem firstPortValue64_1_7 : firstRowOk ((64,⟨3,0,2,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry137 firstPortBLookup137 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue64_1_0_batch).2).2).2))
#print axioms firstPortValue64_1_7

theorem firstPortKey64_1_7 : decide (((64,⟨3,0,2,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem137)
#print axioms firstPortKey64_1_7

theorem firstPortValues64Part1 : firstR64Part1.all firstRowOk = true := by
  simp only [firstR64Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue64_1_0, firstPortValue64_1_1, firstPortValue64_1_2, firstPortValue64_1_3, firstPortValue64_1_4, firstPortValue64_1_5, firstPortValue64_1_6, firstPortValue64_1_7]
#print axioms firstPortValues64Part1

theorem firstPortKeys64Part1 : firstR64Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR64Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey64_1_0, firstPortKey64_1_1, firstPortKey64_1_2, firstPortKey64_1_3, firstPortKey64_1_4, firstPortKey64_1_5, firstPortKey64_1_6, firstPortKey64_1_7, True.intro⟩
#print axioms firstPortKeys64Part1

private theorem firstPortValue64_2_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry140.2) && (sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry141.2)) && ((sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry146.2) && (sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry147.2))) && (((sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry154.2) && (sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry155.2)) && ((sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry156.2) && (sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry159.2)))) = true := by decide +kernel

theorem firstPortValue64_2_0 : firstRowOk ((64,⟨3,0,2,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry140 firstPortBLookup140 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue64_2_0_batch).1).1).1))
#print axioms firstPortValue64_2_0

theorem firstPortKey64_2_0 : decide (((64,⟨3,0,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem140)
#print axioms firstPortKey64_2_0

theorem firstPortValue64_2_1 : firstRowOk ((64,⟨3,0,2,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry141 firstPortBLookup141 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue64_2_0_batch).1).1).2))
#print axioms firstPortValue64_2_1

theorem firstPortKey64_2_1 : decide (((64,⟨3,0,2,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem141)
#print axioms firstPortKey64_2_1

theorem firstPortValue64_2_2 : firstRowOk ((64,⟨3,0,3,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry146 firstPortBLookup146 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue64_2_0_batch).1).2).1))
#print axioms firstPortValue64_2_2

theorem firstPortKey64_2_2 : decide (((64,⟨3,0,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem146)
#print axioms firstPortKey64_2_2

theorem firstPortValue64_2_3 : firstRowOk ((64,⟨3,0,3,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry147 firstPortBLookup147 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue64_2_0_batch).1).2).2))
#print axioms firstPortValue64_2_3

theorem firstPortKey64_2_3 : decide (((64,⟨3,0,3,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem147)
#print axioms firstPortKey64_2_3

theorem firstPortValue64_2_4 : firstRowOk ((64,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue64_2_0_batch).2).1).1))
#print axioms firstPortValue64_2_4

theorem firstPortKey64_2_4 : decide (((64,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey64_2_4

theorem firstPortValue64_2_5 : firstRowOk ((64,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue64_2_0_batch).2).1).2))
#print axioms firstPortValue64_2_5

theorem firstPortKey64_2_5 : decide (((64,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey64_2_5

theorem firstPortValue64_2_6 : firstRowOk ((64,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry156 firstPortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue64_2_0_batch).2).2).1))
#print axioms firstPortValue64_2_6

theorem firstPortKey64_2_6 : decide (((64,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey64_2_6

theorem firstPortValue64_2_7 : firstRowOk ((64,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry159 firstPortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue64_2_0_batch).2).2).2))
#print axioms firstPortValue64_2_7

theorem firstPortKey64_2_7 : decide (((64,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey64_2_7

theorem firstPortValues64Part2 : firstR64Part2.all firstRowOk = true := by
  simp only [firstR64Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue64_2_0, firstPortValue64_2_1, firstPortValue64_2_2, firstPortValue64_2_3, firstPortValue64_2_4, firstPortValue64_2_5, firstPortValue64_2_6, firstPortValue64_2_7]
#print axioms firstPortValues64Part2

theorem firstPortKeys64Part2 : firstR64Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR64Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey64_2_0, firstPortKey64_2_1, firstPortKey64_2_2, firstPortKey64_2_3, firstPortKey64_2_4, firstPortKey64_2_5, firstPortKey64_2_6, firstPortKey64_2_7, True.intro⟩
#print axioms firstPortKeys64Part2

private theorem firstPortValue64_3_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry157.2) && (sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry160.2)) && ((sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry158.2) && (sparseRow (firstLookupBlock firstBlockCache 64) firstBEntry161.2))) = true := by decide +kernel

theorem firstPortValue64_3_0 : firstRowOk ((64,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry157 firstPortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue64_3_0_batch).1).1))
#print axioms firstPortValue64_3_0

theorem firstPortKey64_3_0 : decide (((64,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey64_3_0

theorem firstPortValue64_3_1 : firstRowOk ((64,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry160 firstPortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue64_3_0_batch).1).2))
#print axioms firstPortValue64_3_1

theorem firstPortKey64_3_1 : decide (((64,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey64_3_1

theorem firstPortValue64_3_2 : firstRowOk ((64,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry158 firstPortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue64_3_0_batch).2).1))
#print axioms firstPortValue64_3_2

theorem firstPortKey64_3_2 : decide (((64,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey64_3_2

theorem firstPortValue64_3_3 : firstRowOk ((64,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 64 firstBEntry161 firstPortBLookup161 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue64_3_0_batch).2).2))
#print axioms firstPortValue64_3_3

theorem firstPortKey64_3_3 : decide (((64,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem161)
#print axioms firstPortKey64_3_3

theorem firstPortValues64Part3 : firstR64Part3.all firstRowOk = true := by
  simp only [firstR64Part3, List.all_cons, List.all_nil, Bool.true_and, firstPortValue64_3_0, firstPortValue64_3_1, firstPortValue64_3_2, firstPortValue64_3_3]
#print axioms firstPortValues64Part3

theorem firstPortKeys64Part3 : firstR64Part3.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR64Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey64_3_0, firstPortKey64_3_1, firstPortKey64_3_2, firstPortKey64_3_3, True.intro⟩
#print axioms firstPortKeys64Part3

theorem firstPortValues64 : firstR64.all firstRowOk = true := by
  simp only [firstR64, List.all_append, Bool.true_and, firstPortValues64Part0, firstPortValues64Part1, firstPortValues64Part2, firstPortValues64Part3]
#print axioms firstPortValues64

theorem firstPortKeys64 : firstR64.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR64, List.all_append, Bool.true_and, firstPortKeys64Part0, firstPortKeys64Part1, firstPortKeys64Part2, firstPortKeys64Part3]
#print axioms firstPortKeys64

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue65_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 65) firstBEntry110.2) && (sparseRow (firstLookupBlock firstBlockCache 65) firstBEntry111.2)) && ((sparseRow (firstLookupBlock firstBlockCache 65) firstBEntry112.2) && (sparseRow (firstLookupBlock firstBlockCache 65) firstBEntry113.2))) && (((sparseRow (firstLookupBlock firstBlockCache 65) firstBEntry118.2) && (sparseRow (firstLookupBlock firstBlockCache 65) firstBEntry119.2)) && ((sparseRow (firstLookupBlock firstBlockCache 65) firstBEntry134.2) && (sparseRow (firstLookupBlock firstBlockCache 65) firstBEntry135.2)))) = true := by decide +kernel

theorem firstPortValue65_0_0 : firstRowOk ((65,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 65 firstBEntry110 firstPortBLookup110 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue65_0_0_batch).1).1).1))
#print axioms firstPortValue65_0_0

theorem firstPortKey65_0_0 : decide (((65,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey65_0_0

theorem firstPortValue65_0_1 : firstRowOk ((65,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 65 firstBEntry111 firstPortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue65_0_0_batch).1).1).2))
#print axioms firstPortValue65_0_1

theorem firstPortKey65_0_1 : decide (((65,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey65_0_1

theorem firstPortValue65_0_2 : firstRowOk ((65,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 65 firstBEntry112 firstPortBLookup112 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue65_0_0_batch).1).2).1))
#print axioms firstPortValue65_0_2

theorem firstPortKey65_0_2 : decide (((65,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey65_0_2

theorem firstPortValue65_0_3 : firstRowOk ((65,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 65 firstBEntry113 firstPortBLookup113 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue65_0_0_batch).1).2).2))
#print axioms firstPortValue65_0_3

theorem firstPortKey65_0_3 : decide (((65,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem113)
#print axioms firstPortKey65_0_3

theorem firstPortValue65_0_4 : firstRowOk ((65,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 65 firstBEntry118 firstPortBLookup118 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue65_0_0_batch).2).1).1))
#print axioms firstPortValue65_0_4

theorem firstPortKey65_0_4 : decide (((65,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey65_0_4

theorem firstPortValue65_0_5 : firstRowOk ((65,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 65 firstBEntry119 firstPortBLookup119 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue65_0_0_batch).2).1).2))
#print axioms firstPortValue65_0_5

theorem firstPortKey65_0_5 : decide (((65,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem119)
#print axioms firstPortKey65_0_5

theorem firstPortValue65_0_6 : firstRowOk ((65,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 65 firstBEntry134 firstPortBLookup134 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue65_0_0_batch).2).2).1))
#print axioms firstPortValue65_0_6

theorem firstPortKey65_0_6 : decide (((65,⟨3,0,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem134)
#print axioms firstPortKey65_0_6

theorem firstPortValue65_0_7 : firstRowOk ((65,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 65 firstBEntry135 firstPortBLookup135 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue65_0_0_batch).2).2).2))
#print axioms firstPortValue65_0_7

theorem firstPortKey65_0_7 : decide (((65,⟨3,0,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem135)
#print axioms firstPortKey65_0_7

theorem firstPortValues65Part0 : firstR65Part0.all firstRowOk = true := by
  simp only [firstR65Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue65_0_0, firstPortValue65_0_1, firstPortValue65_0_2, firstPortValue65_0_3, firstPortValue65_0_4, firstPortValue65_0_5, firstPortValue65_0_6, firstPortValue65_0_7]
#print axioms firstPortValues65Part0

theorem firstPortKeys65Part0 : firstR65Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR65Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey65_0_0, firstPortKey65_0_1, firstPortKey65_0_2, firstPortKey65_0_3, firstPortKey65_0_4, firstPortKey65_0_5, firstPortKey65_0_6, firstPortKey65_0_7, True.intro⟩
#print axioms firstPortKeys65Part0

private theorem firstPortValue65_1_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 65) firstBEntry154.2) && (sparseRow (firstLookupBlock firstBlockCache 65) firstBEntry155.2)) && ((sparseRow (firstLookupBlock firstBlockCache 65) firstBEntry156.2) && (sparseRow (firstLookupBlock firstBlockCache 65) firstBEntry159.2))) && (((sparseRow (firstLookupBlock firstBlockCache 65) firstBEntry162.2) && (sparseRow (firstLookupBlock firstBlockCache 65) firstBEntry157.2)) && ((sparseRow (firstLookupBlock firstBlockCache 65) firstBEntry160.2) && (sparseRow (firstLookupBlock firstBlockCache 65) firstBEntry163.2)))) = true := by decide +kernel

theorem firstPortValue65_1_0 : firstRowOk ((65,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 65 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue65_1_0_batch).1).1).1))
#print axioms firstPortValue65_1_0

theorem firstPortKey65_1_0 : decide (((65,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey65_1_0

theorem firstPortValue65_1_1 : firstRowOk ((65,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 65 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue65_1_0_batch).1).1).2))
#print axioms firstPortValue65_1_1

theorem firstPortKey65_1_1 : decide (((65,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey65_1_1

theorem firstPortValue65_1_2 : firstRowOk ((65,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 65 firstBEntry156 firstPortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue65_1_0_batch).1).2).1))
#print axioms firstPortValue65_1_2

theorem firstPortKey65_1_2 : decide (((65,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey65_1_2

theorem firstPortValue65_1_3 : firstRowOk ((65,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 65 firstBEntry159 firstPortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue65_1_0_batch).1).2).2))
#print axioms firstPortValue65_1_3

theorem firstPortKey65_1_3 : decide (((65,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey65_1_3

theorem firstPortValue65_1_4 : firstRowOk ((65,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 65 firstBEntry162 firstPortBLookup162 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue65_1_0_batch).2).1).1))
#print axioms firstPortValue65_1_4

theorem firstPortKey65_1_4 : decide (((65,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey65_1_4

theorem firstPortValue65_1_5 : firstRowOk ((65,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 65 firstBEntry157 firstPortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue65_1_0_batch).2).1).2))
#print axioms firstPortValue65_1_5

theorem firstPortKey65_1_5 : decide (((65,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey65_1_5

theorem firstPortValue65_1_6 : firstRowOk ((65,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 65 firstBEntry160 firstPortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue65_1_0_batch).2).2).1))
#print axioms firstPortValue65_1_6

theorem firstPortKey65_1_6 : decide (((65,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey65_1_6

theorem firstPortValue65_1_7 : firstRowOk ((65,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 65 firstBEntry163 firstPortBLookup163 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue65_1_0_batch).2).2).2))
#print axioms firstPortValue65_1_7

theorem firstPortKey65_1_7 : decide (((65,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey65_1_7

theorem firstPortValues65Part1 : firstR65Part1.all firstRowOk = true := by
  simp only [firstR65Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue65_1_0, firstPortValue65_1_1, firstPortValue65_1_2, firstPortValue65_1_3, firstPortValue65_1_4, firstPortValue65_1_5, firstPortValue65_1_6, firstPortValue65_1_7]
#print axioms firstPortValues65Part1

theorem firstPortKeys65Part1 : firstR65Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR65Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey65_1_0, firstPortKey65_1_1, firstPortKey65_1_2, firstPortKey65_1_3, firstPortKey65_1_4, firstPortKey65_1_5, firstPortKey65_1_6, firstPortKey65_1_7, True.intro⟩
#print axioms firstPortKeys65Part1

private theorem firstPortValue65_2_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 65) firstBEntry164.2) && ((sparseRow (firstLookupBlock firstBlockCache 65) firstBEntry158.2) && (sparseRow (firstLookupBlock firstBlockCache 65) firstBEntry161.2))) && ((sparseRow (firstLookupBlock firstBlockCache 65) firstBEntry165.2) && ((sparseRow (firstLookupBlock firstBlockCache 65) firstBEntry166.2) && (sparseRow (firstLookupBlock firstBlockCache 65) firstBEntry167.2)))) = true := by decide +kernel

theorem firstPortValue65_2_0 : firstRowOk ((65,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 65 firstBEntry164 firstPortBLookup164 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue65_2_0_batch).1).1))
#print axioms firstPortValue65_2_0

theorem firstPortKey65_2_0 : decide (((65,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey65_2_0

theorem firstPortValue65_2_1 : firstRowOk ((65,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 65 firstBEntry158 firstPortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue65_2_0_batch).1).2).1))
#print axioms firstPortValue65_2_1

theorem firstPortKey65_2_1 : decide (((65,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey65_2_1

theorem firstPortValue65_2_2 : firstRowOk ((65,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 65 firstBEntry161 firstPortBLookup161 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue65_2_0_batch).1).2).2))
#print axioms firstPortValue65_2_2

theorem firstPortKey65_2_2 : decide (((65,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem161)
#print axioms firstPortKey65_2_2

theorem firstPortValue65_2_3 : firstRowOk ((65,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 65 firstBEntry165 firstPortBLookup165 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue65_2_0_batch).2).1))
#print axioms firstPortValue65_2_3

theorem firstPortKey65_2_3 : decide (((65,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem165)
#print axioms firstPortKey65_2_3

theorem firstPortValue65_2_4 : firstRowOk ((65,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 65 firstBEntry166 firstPortBLookup166 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue65_2_0_batch).2).2).1))
#print axioms firstPortValue65_2_4

theorem firstPortKey65_2_4 : decide (((65,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem166)
#print axioms firstPortKey65_2_4

theorem firstPortValue65_2_5 : firstRowOk ((65,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 65 firstBEntry167 firstPortBLookup167 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue65_2_0_batch).2).2).2))
#print axioms firstPortValue65_2_5

theorem firstPortKey65_2_5 : decide (((65,⟨3,1,3,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem167)
#print axioms firstPortKey65_2_5

theorem firstPortValues65Part2 : firstR65Part2.all firstRowOk = true := by
  simp only [firstR65Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue65_2_0, firstPortValue65_2_1, firstPortValue65_2_2, firstPortValue65_2_3, firstPortValue65_2_4, firstPortValue65_2_5]
#print axioms firstPortValues65Part2

theorem firstPortKeys65Part2 : firstR65Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR65Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey65_2_0, firstPortKey65_2_1, firstPortKey65_2_2, firstPortKey65_2_3, firstPortKey65_2_4, firstPortKey65_2_5, True.intro⟩
#print axioms firstPortKeys65Part2

theorem firstPortValues65 : firstR65.all firstRowOk = true := by
  simp only [firstR65, List.all_append, Bool.true_and, firstPortValues65Part0, firstPortValues65Part1, firstPortValues65Part2]
#print axioms firstPortValues65

theorem firstPortKeys65 : firstR65.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR65, List.all_append, Bool.true_and, firstPortKeys65Part0, firstPortKeys65Part1, firstPortKeys65Part2]
#print axioms firstPortKeys65

end Conjectures.Erdos.P931.FourThree
