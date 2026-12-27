module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues60 : case2R60.all case2RowOk = true := rfl
#print axioms case2PortValues60

theorem case2PortKeys60 : case2R60.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys60

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValues61 : case2R61.all case2RowOk = true := rfl
#print axioms case2PortValues61

theorem case2PortKeys61 : case2R61.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := rfl
#print axioms case2PortKeys61

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue62_0_0_batch :
    (sparseRow (case2LookupBlock case2BlockCache 62) case2BEntry51.2) = true := by decide +kernel

theorem case2PortValue62_0_0 : case2RowOk ((62,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 62 case2BEntry51 case2PortBLookup51 (decide_eq_true (sparseRow_zero case2PortValue62_0_0_batch))
#print axioms case2PortValue62_0_0

theorem case2PortKey62_0_0 : decide (((62,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey62_0_0

theorem case2PortValues62Part0 : case2R62Part0.all case2RowOk = true := by
  simp only [case2R62Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue62_0_0]
#print axioms case2PortValues62Part0

theorem case2PortKeys62Part0 : case2R62Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R62Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey62_0_0, True.intro⟩
#print axioms case2PortKeys62Part0

theorem case2PortValues62 : case2R62.all case2RowOk = true := case2PortValues62Part0
#print axioms case2PortValues62

theorem case2PortKeys62 : case2R62.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys62Part0
#print axioms case2PortKeys62

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue63_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry102.2) && (sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry103.2)) && ((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry104.2) && (sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry105.2))) && (((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry106.2) && (sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry107.2)) && ((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry108.2) && (sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry109.2)))) = true := by decide +kernel

theorem case2PortValue63_0_0 : case2RowOk ((63,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry102 case2PortBLookup102 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_0_0_batch).1).1).1))
#print axioms case2PortValue63_0_0

theorem case2PortKey63_0_0 : decide (((63,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey63_0_0

theorem case2PortValue63_0_1 : case2RowOk ((63,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry103 case2PortBLookup103 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_0_0_batch).1).1).2))
#print axioms case2PortValue63_0_1

theorem case2PortKey63_0_1 : decide (((63,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey63_0_1

theorem case2PortValue63_0_2 : case2RowOk ((63,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry104 case2PortBLookup104 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_0_0_batch).1).2).1))
#print axioms case2PortValue63_0_2

theorem case2PortKey63_0_2 : decide (((63,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey63_0_2

theorem case2PortValue63_0_3 : case2RowOk ((63,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry105 case2PortBLookup105 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_0_0_batch).1).2).2))
#print axioms case2PortValue63_0_3

theorem case2PortKey63_0_3 : decide (((63,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem105)
#print axioms case2PortKey63_0_3

theorem case2PortValue63_0_4 : case2RowOk ((63,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry106 case2PortBLookup106 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_0_0_batch).2).1).1))
#print axioms case2PortValue63_0_4

theorem case2PortKey63_0_4 : decide (((63,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem106)
#print axioms case2PortKey63_0_4

theorem case2PortValue63_0_5 : case2RowOk ((63,⟨3,0,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry107 case2PortBLookup107 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_0_0_batch).2).1).2))
#print axioms case2PortValue63_0_5

theorem case2PortKey63_0_5 : decide (((63,⟨3,0,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem107)
#print axioms case2PortKey63_0_5

theorem case2PortValue63_0_6 : case2RowOk ((63,⟨3,0,1,1,6,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry108 case2PortBLookup108 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_0_0_batch).2).2).1))
#print axioms case2PortValue63_0_6

theorem case2PortKey63_0_6 : decide (((63,⟨3,0,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem108)
#print axioms case2PortKey63_0_6

theorem case2PortValue63_0_7 : case2RowOk ((63,⟨3,0,1,1,7,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry109 case2PortBLookup109 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_0_0_batch).2).2).2))
#print axioms case2PortValue63_0_7

theorem case2PortKey63_0_7 : decide (((63,⟨3,0,1,1,7,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem109)
#print axioms case2PortKey63_0_7

theorem case2PortValues63Part0 : case2R63Part0.all case2RowOk = true := by
  simp only [case2R63Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue63_0_0, case2PortValue63_0_1, case2PortValue63_0_2, case2PortValue63_0_3, case2PortValue63_0_4, case2PortValue63_0_5, case2PortValue63_0_6, case2PortValue63_0_7]
#print axioms case2PortValues63Part0

theorem case2PortKeys63Part0 : case2R63Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R63Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey63_0_0, case2PortKey63_0_1, case2PortKey63_0_2, case2PortKey63_0_3, case2PortKey63_0_4, case2PortKey63_0_5, case2PortKey63_0_6, case2PortKey63_0_7, True.intro⟩
#print axioms case2PortKeys63Part0

private theorem case2PortValue63_1_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry110.2) && (sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry111.2)) && ((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry112.2) && (sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry113.2))) && (((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry114.2) && (sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry115.2)) && ((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry116.2) && (sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry117.2)))) = true := by decide +kernel

theorem case2PortValue63_1_0 : case2RowOk ((63,⟨3,0,1,1,8,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry110 case2PortBLookup110 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_1_0_batch).1).1).1))
#print axioms case2PortValue63_1_0

theorem case2PortKey63_1_0 : decide (((63,⟨3,0,1,1,8,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem110)
#print axioms case2PortKey63_1_0

theorem case2PortValue63_1_1 : case2RowOk ((63,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry111 case2PortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_1_0_batch).1).1).2))
#print axioms case2PortValue63_1_1

theorem case2PortKey63_1_1 : decide (((63,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem111)
#print axioms case2PortKey63_1_1

theorem case2PortValue63_1_2 : case2RowOk ((63,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry112 case2PortBLookup112 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_1_0_batch).1).2).1))
#print axioms case2PortValue63_1_2

theorem case2PortKey63_1_2 : decide (((63,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem112)
#print axioms case2PortKey63_1_2

theorem case2PortValue63_1_3 : case2RowOk ((63,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry113 case2PortBLookup113 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_1_0_batch).1).2).2))
#print axioms case2PortValue63_1_3

theorem case2PortKey63_1_3 : decide (((63,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem113)
#print axioms case2PortKey63_1_3

theorem case2PortValue63_1_4 : case2RowOk ((63,⟨3,0,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry114 case2PortBLookup114 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_1_0_batch).2).1).1))
#print axioms case2PortValue63_1_4

theorem case2PortKey63_1_4 : decide (((63,⟨3,0,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem114)
#print axioms case2PortKey63_1_4

theorem case2PortValue63_1_5 : case2RowOk ((63,⟨3,0,1,1,4,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry115 case2PortBLookup115 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_1_0_batch).2).1).2))
#print axioms case2PortValue63_1_5

theorem case2PortKey63_1_5 : decide (((63,⟨3,0,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem115)
#print axioms case2PortKey63_1_5

theorem case2PortValue63_1_6 : case2RowOk ((63,⟨3,0,1,1,5,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry116 case2PortBLookup116 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_1_0_batch).2).2).1))
#print axioms case2PortValue63_1_6

theorem case2PortKey63_1_6 : decide (((63,⟨3,0,1,1,5,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem116)
#print axioms case2PortKey63_1_6

theorem case2PortValue63_1_7 : case2RowOk ((63,⟨3,0,1,1,6,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry117 case2PortBLookup117 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_1_0_batch).2).2).2))
#print axioms case2PortValue63_1_7

theorem case2PortKey63_1_7 : decide (((63,⟨3,0,1,1,6,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem117)
#print axioms case2PortKey63_1_7

theorem case2PortValues63Part1 : case2R63Part1.all case2RowOk = true := by
  simp only [case2R63Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue63_1_0, case2PortValue63_1_1, case2PortValue63_1_2, case2PortValue63_1_3, case2PortValue63_1_4, case2PortValue63_1_5, case2PortValue63_1_6, case2PortValue63_1_7]
#print axioms case2PortValues63Part1

theorem case2PortKeys63Part1 : case2R63Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R63Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey63_1_0, case2PortKey63_1_1, case2PortKey63_1_2, case2PortKey63_1_3, case2PortKey63_1_4, case2PortKey63_1_5, case2PortKey63_1_6, case2PortKey63_1_7, True.intro⟩
#print axioms case2PortKeys63Part1

private theorem case2PortValue63_2_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry118.2) && (sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry119.2)) && ((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry120.2) && (sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry121.2))) && (((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry122.2) && (sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry123.2)) && ((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry124.2) && (sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry125.2)))) = true := by decide +kernel

theorem case2PortValue63_2_0 : case2RowOk ((63,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry118 case2PortBLookup118 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_2_0_batch).1).1).1))
#print axioms case2PortValue63_2_0

theorem case2PortKey63_2_0 : decide (((63,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem118)
#print axioms case2PortKey63_2_0

theorem case2PortValue63_2_1 : case2RowOk ((63,⟨3,0,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry119 case2PortBLookup119 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_2_0_batch).1).1).2))
#print axioms case2PortValue63_2_1

theorem case2PortKey63_2_1 : decide (((63,⟨3,0,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem119)
#print axioms case2PortKey63_2_1

theorem case2PortValue63_2_2 : case2RowOk ((63,⟨3,0,1,1,2,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry120 case2PortBLookup120 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_2_0_batch).1).2).1))
#print axioms case2PortValue63_2_2

theorem case2PortKey63_2_2 : decide (((63,⟨3,0,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem120)
#print axioms case2PortKey63_2_2

theorem case2PortValue63_2_3 : case2RowOk ((63,⟨3,0,1,1,3,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry121 case2PortBLookup121 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_2_0_batch).1).2).2))
#print axioms case2PortValue63_2_3

theorem case2PortKey63_2_3 : decide (((63,⟨3,0,1,1,3,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem121)
#print axioms case2PortKey63_2_3

theorem case2PortValue63_2_4 : case2RowOk ((63,⟨3,0,1,1,4,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry122 case2PortBLookup122 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_2_0_batch).2).1).1))
#print axioms case2PortValue63_2_4

theorem case2PortKey63_2_4 : decide (((63,⟨3,0,1,1,4,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem122)
#print axioms case2PortKey63_2_4

theorem case2PortValue63_2_5 : case2RowOk ((63,⟨3,0,1,1,0,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry123 case2PortBLookup123 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_2_0_batch).2).1).2))
#print axioms case2PortValue63_2_5

theorem case2PortKey63_2_5 : decide (((63,⟨3,0,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem123)
#print axioms case2PortKey63_2_5

theorem case2PortValue63_2_6 : case2RowOk ((63,⟨3,0,1,1,1,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry124 case2PortBLookup124 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_2_0_batch).2).2).1))
#print axioms case2PortValue63_2_6

theorem case2PortKey63_2_6 : decide (((63,⟨3,0,1,1,1,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem124)
#print axioms case2PortKey63_2_6

theorem case2PortValue63_2_7 : case2RowOk ((63,⟨3,0,1,1,2,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry125 case2PortBLookup125 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_2_0_batch).2).2).2))
#print axioms case2PortValue63_2_7

theorem case2PortKey63_2_7 : decide (((63,⟨3,0,1,1,2,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem125)
#print axioms case2PortKey63_2_7

theorem case2PortValues63Part2 : case2R63Part2.all case2RowOk = true := by
  simp only [case2R63Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue63_2_0, case2PortValue63_2_1, case2PortValue63_2_2, case2PortValue63_2_3, case2PortValue63_2_4, case2PortValue63_2_5, case2PortValue63_2_6, case2PortValue63_2_7]
#print axioms case2PortValues63Part2

theorem case2PortKeys63Part2 : case2R63Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R63Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey63_2_0, case2PortKey63_2_1, case2PortKey63_2_2, case2PortKey63_2_3, case2PortKey63_2_4, case2PortKey63_2_5, case2PortKey63_2_6, case2PortKey63_2_7, True.intro⟩
#print axioms case2PortKeys63Part2

private theorem case2PortValue63_3_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry126.2) && (sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry127.2)) && ((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry128.2) && (sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry129.2))) && (((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry130.2) && (sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry131.2)) && ((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry132.2) && (sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry133.2)))) = true := by decide +kernel

theorem case2PortValue63_3_0 : case2RowOk ((63,⟨3,0,1,1,0,4⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry126 case2PortBLookup126 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_3_0_batch).1).1).1))
#print axioms case2PortValue63_3_0

theorem case2PortKey63_3_0 : decide (((63,⟨3,0,1,1,0,4⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem126)
#print axioms case2PortKey63_3_0

theorem case2PortValue63_3_1 : case2RowOk ((63,⟨3,0,1,2,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry127 case2PortBLookup127 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_3_0_batch).1).1).2))
#print axioms case2PortValue63_3_1

theorem case2PortKey63_3_1 : decide (((63,⟨3,0,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem127)
#print axioms case2PortKey63_3_1

theorem case2PortValue63_3_2 : case2RowOk ((63,⟨3,0,1,2,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry128 case2PortBLookup128 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_3_0_batch).1).2).1))
#print axioms case2PortValue63_3_2

theorem case2PortKey63_3_2 : decide (((63,⟨3,0,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem128)
#print axioms case2PortKey63_3_2

theorem case2PortValue63_3_3 : case2RowOk ((63,⟨3,0,1,2,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry129 case2PortBLookup129 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_3_0_batch).1).2).2))
#print axioms case2PortValue63_3_3

theorem case2PortKey63_3_3 : decide (((63,⟨3,0,1,2,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem129)
#print axioms case2PortKey63_3_3

theorem case2PortValue63_3_4 : case2RowOk ((63,⟨3,0,1,2,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry130 case2PortBLookup130 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_3_0_batch).2).1).1))
#print axioms case2PortValue63_3_4

theorem case2PortKey63_3_4 : decide (((63,⟨3,0,1,2,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem130)
#print axioms case2PortKey63_3_4

theorem case2PortValue63_3_5 : case2RowOk ((63,⟨3,0,1,2,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry131 case2PortBLookup131 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_3_0_batch).2).1).2))
#print axioms case2PortValue63_3_5

theorem case2PortKey63_3_5 : decide (((63,⟨3,0,1,2,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem131)
#print axioms case2PortKey63_3_5

theorem case2PortValue63_3_6 : case2RowOk ((63,⟨3,0,1,2,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry132 case2PortBLookup132 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_3_0_batch).2).2).1))
#print axioms case2PortValue63_3_6

theorem case2PortKey63_3_6 : decide (((63,⟨3,0,1,2,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem132)
#print axioms case2PortKey63_3_6

theorem case2PortValue63_3_7 : case2RowOk ((63,⟨3,0,1,2,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry133 case2PortBLookup133 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_3_0_batch).2).2).2))
#print axioms case2PortValue63_3_7

theorem case2PortKey63_3_7 : decide (((63,⟨3,0,1,2,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem133)
#print axioms case2PortKey63_3_7

theorem case2PortValues63Part3 : case2R63Part3.all case2RowOk = true := by
  simp only [case2R63Part3, List.all_cons, List.all_nil, Bool.true_and, case2PortValue63_3_0, case2PortValue63_3_1, case2PortValue63_3_2, case2PortValue63_3_3, case2PortValue63_3_4, case2PortValue63_3_5, case2PortValue63_3_6, case2PortValue63_3_7]
#print axioms case2PortValues63Part3

theorem case2PortKeys63Part3 : case2R63Part3.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R63Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey63_3_0, case2PortKey63_3_1, case2PortKey63_3_2, case2PortKey63_3_3, case2PortKey63_3_4, case2PortKey63_3_5, case2PortKey63_3_6, case2PortKey63_3_7, True.intro⟩
#print axioms case2PortKeys63Part3

private theorem case2PortValue63_4_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry134.2) && (sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry135.2)) && ((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry136.2) && (sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry137.2))) && (((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry138.2) && (sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry139.2)) && ((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry140.2) && (sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry141.2)))) = true := by decide +kernel

theorem case2PortValue63_4_0 : case2RowOk ((63,⟨3,0,1,2,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry134 case2PortBLookup134 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_4_0_batch).1).1).1))
#print axioms case2PortValue63_4_0

theorem case2PortKey63_4_0 : decide (((63,⟨3,0,1,2,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem134)
#print axioms case2PortKey63_4_0

theorem case2PortValue63_4_1 : case2RowOk ((63,⟨3,0,1,2,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry135 case2PortBLookup135 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_4_0_batch).1).1).2))
#print axioms case2PortValue63_4_1

theorem case2PortKey63_4_1 : decide (((63,⟨3,0,1,2,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem135)
#print axioms case2PortKey63_4_1

theorem case2PortValue63_4_2 : case2RowOk ((63,⟨3,0,1,3,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry136 case2PortBLookup136 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_4_0_batch).1).2).1))
#print axioms case2PortValue63_4_2

theorem case2PortKey63_4_2 : decide (((63,⟨3,0,1,3,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem136)
#print axioms case2PortKey63_4_2

theorem case2PortValue63_4_3 : case2RowOk ((63,⟨3,0,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry137 case2PortBLookup137 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_4_0_batch).1).2).2))
#print axioms case2PortValue63_4_3

theorem case2PortKey63_4_3 : decide (((63,⟨3,0,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem137)
#print axioms case2PortKey63_4_3

theorem case2PortValue63_4_4 : case2RowOk ((63,⟨3,0,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry138 case2PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_4_0_batch).2).1).1))
#print axioms case2PortValue63_4_4

theorem case2PortKey63_4_4 : decide (((63,⟨3,0,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem138)
#print axioms case2PortKey63_4_4

theorem case2PortValue63_4_5 : case2RowOk ((63,⟨3,0,2,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry139 case2PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_4_0_batch).2).1).2))
#print axioms case2PortValue63_4_5

theorem case2PortKey63_4_5 : decide (((63,⟨3,0,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem139)
#print axioms case2PortKey63_4_5

theorem case2PortValue63_4_6 : case2RowOk ((63,⟨3,0,2,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry140 case2PortBLookup140 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_4_0_batch).2).2).1))
#print axioms case2PortValue63_4_6

theorem case2PortKey63_4_6 : decide (((63,⟨3,0,2,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem140)
#print axioms case2PortKey63_4_6

theorem case2PortValue63_4_7 : case2RowOk ((63,⟨3,0,2,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry141 case2PortBLookup141 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_4_0_batch).2).2).2))
#print axioms case2PortValue63_4_7

theorem case2PortKey63_4_7 : decide (((63,⟨3,0,2,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem141)
#print axioms case2PortKey63_4_7

theorem case2PortValues63Part4 : case2R63Part4.all case2RowOk = true := by
  simp only [case2R63Part4, List.all_cons, List.all_nil, Bool.true_and, case2PortValue63_4_0, case2PortValue63_4_1, case2PortValue63_4_2, case2PortValue63_4_3, case2PortValue63_4_4, case2PortValue63_4_5, case2PortValue63_4_6, case2PortValue63_4_7]
#print axioms case2PortValues63Part4

theorem case2PortKeys63Part4 : case2R63Part4.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R63Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey63_4_0, case2PortKey63_4_1, case2PortKey63_4_2, case2PortKey63_4_3, case2PortKey63_4_4, case2PortKey63_4_5, case2PortKey63_4_6, case2PortKey63_4_7, True.intro⟩
#print axioms case2PortKeys63Part4

private theorem case2PortValue63_5_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry142.2) && (sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry143.2)) && ((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry144.2) && (sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry145.2))) && (((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry146.2) && (sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry147.2)) && ((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry148.2) && (sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry149.2)))) = true := by decide +kernel

theorem case2PortValue63_5_0 : case2RowOk ((63,⟨3,0,2,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry142 case2PortBLookup142 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_5_0_batch).1).1).1))
#print axioms case2PortValue63_5_0

theorem case2PortKey63_5_0 : decide (((63,⟨3,0,2,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem142)
#print axioms case2PortKey63_5_0

theorem case2PortValue63_5_1 : case2RowOk ((63,⟨3,0,2,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry143 case2PortBLookup143 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_5_0_batch).1).1).2))
#print axioms case2PortValue63_5_1

theorem case2PortKey63_5_1 : decide (((63,⟨3,0,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem143)
#print axioms case2PortKey63_5_1

theorem case2PortValue63_5_2 : case2RowOk ((63,⟨3,0,2,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry144 case2PortBLookup144 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_5_0_batch).1).2).1))
#print axioms case2PortValue63_5_2

theorem case2PortKey63_5_2 : decide (((63,⟨3,0,2,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem144)
#print axioms case2PortKey63_5_2

theorem case2PortValue63_5_3 : case2RowOk ((63,⟨3,0,2,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry145 case2PortBLookup145 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_5_0_batch).1).2).2))
#print axioms case2PortValue63_5_3

theorem case2PortKey63_5_3 : decide (((63,⟨3,0,2,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem145)
#print axioms case2PortKey63_5_3

theorem case2PortValue63_5_4 : case2RowOk ((63,⟨3,0,2,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry146 case2PortBLookup146 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_5_0_batch).2).1).1))
#print axioms case2PortValue63_5_4

theorem case2PortKey63_5_4 : decide (((63,⟨3,0,2,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem146)
#print axioms case2PortKey63_5_4

theorem case2PortValue63_5_5 : case2RowOk ((63,⟨3,0,2,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry147 case2PortBLookup147 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_5_0_batch).2).1).2))
#print axioms case2PortValue63_5_5

theorem case2PortKey63_5_5 : decide (((63,⟨3,0,2,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem147)
#print axioms case2PortKey63_5_5

theorem case2PortValue63_5_6 : case2RowOk ((63,⟨3,0,2,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry148 case2PortBLookup148 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_5_0_batch).2).2).1))
#print axioms case2PortValue63_5_6

theorem case2PortKey63_5_6 : decide (((63,⟨3,0,2,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem148)
#print axioms case2PortKey63_5_6

theorem case2PortValue63_5_7 : case2RowOk ((63,⟨3,0,3,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry149 case2PortBLookup149 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_5_0_batch).2).2).2))
#print axioms case2PortValue63_5_7

theorem case2PortKey63_5_7 : decide (((63,⟨3,0,3,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem149)
#print axioms case2PortKey63_5_7

theorem case2PortValues63Part5 : case2R63Part5.all case2RowOk = true := by
  simp only [case2R63Part5, List.all_cons, List.all_nil, Bool.true_and, case2PortValue63_5_0, case2PortValue63_5_1, case2PortValue63_5_2, case2PortValue63_5_3, case2PortValue63_5_4, case2PortValue63_5_5, case2PortValue63_5_6, case2PortValue63_5_7]
#print axioms case2PortValues63Part5

theorem case2PortKeys63Part5 : case2R63Part5.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R63Part5, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey63_5_0, case2PortKey63_5_1, case2PortKey63_5_2, case2PortKey63_5_3, case2PortKey63_5_4, case2PortKey63_5_5, case2PortKey63_5_6, case2PortKey63_5_7, True.intro⟩
#print axioms case2PortKeys63Part5

private theorem case2PortValue63_6_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry150.2) && ((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry151.2) && (sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry152.2))) && (((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry153.2) && (sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry154.2)) && ((sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry155.2) && (sparseRow (case2LookupBlock case2BlockCache 63) case2BEntry156.2)))) = true := by decide +kernel

theorem case2PortValue63_6_0 : case2RowOk ((63,⟨3,0,3,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry150 case2PortBLookup150 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue63_6_0_batch).1).1))
#print axioms case2PortValue63_6_0

theorem case2PortKey63_6_0 : decide (((63,⟨3,0,3,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem150)
#print axioms case2PortKey63_6_0

theorem case2PortValue63_6_1 : case2RowOk ((63,⟨3,0,3,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry151 case2PortBLookup151 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_6_0_batch).1).2).1))
#print axioms case2PortValue63_6_1

theorem case2PortKey63_6_1 : decide (((63,⟨3,0,3,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem151)
#print axioms case2PortKey63_6_1

theorem case2PortValue63_6_2 : case2RowOk ((63,⟨3,0,3,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry152 case2PortBLookup152 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_6_0_batch).1).2).2))
#print axioms case2PortValue63_6_2

theorem case2PortKey63_6_2 : decide (((63,⟨3,0,3,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem152)
#print axioms case2PortKey63_6_2

theorem case2PortValue63_6_3 : case2RowOk ((63,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_6_0_batch).2).1).1))
#print axioms case2PortValue63_6_3

theorem case2PortKey63_6_3 : decide (((63,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey63_6_3

theorem case2PortValue63_6_4 : case2RowOk ((63,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_6_0_batch).2).1).2))
#print axioms case2PortValue63_6_4

theorem case2PortKey63_6_4 : decide (((63,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey63_6_4

theorem case2PortValue63_6_5 : case2RowOk ((63,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry155 case2PortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_6_0_batch).2).2).1))
#print axioms case2PortValue63_6_5

theorem case2PortKey63_6_5 : decide (((63,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey63_6_5

theorem case2PortValue63_6_6 : case2RowOk ((63,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 63 case2BEntry156 case2PortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue63_6_0_batch).2).2).2))
#print axioms case2PortValue63_6_6

theorem case2PortKey63_6_6 : decide (((63,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey63_6_6

theorem case2PortValues63Part6 : case2R63Part6.all case2RowOk = true := by
  simp only [case2R63Part6, List.all_cons, List.all_nil, Bool.true_and, case2PortValue63_6_0, case2PortValue63_6_1, case2PortValue63_6_2, case2PortValue63_6_3, case2PortValue63_6_4, case2PortValue63_6_5, case2PortValue63_6_6]
#print axioms case2PortValues63Part6

theorem case2PortKeys63Part6 : case2R63Part6.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R63Part6, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey63_6_0, case2PortKey63_6_1, case2PortKey63_6_2, case2PortKey63_6_3, case2PortKey63_6_4, case2PortKey63_6_5, case2PortKey63_6_6, True.intro⟩
#print axioms case2PortKeys63Part6

theorem case2PortValues63 : case2R63.all case2RowOk = true := by
  simp only [case2R63, List.all_append, Bool.true_and, case2PortValues63Part0, case2PortValues63Part1, case2PortValues63Part2, case2PortValues63Part3, case2PortValues63Part4, case2PortValues63Part5, case2PortValues63Part6]
#print axioms case2PortValues63

theorem case2PortKeys63 : case2R63.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R63, List.all_append, Bool.true_and, case2PortKeys63Part0, case2PortKeys63Part1, case2PortKeys63Part2, case2PortKeys63Part3, case2PortKeys63Part4, case2PortKeys63Part5, case2PortKeys63Part6]
#print axioms case2PortKeys63

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue64_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry102.2) && (sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry103.2)) && ((sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry104.2) && (sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry105.2))) && (((sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry106.2) && (sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry107.2)) && ((sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry108.2) && (sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry111.2)))) = true := by decide +kernel

theorem case2PortValue64_0_0 : case2RowOk ((64,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry102 case2PortBLookup102 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_0_0_batch).1).1).1))
#print axioms case2PortValue64_0_0

theorem case2PortKey64_0_0 : decide (((64,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey64_0_0

theorem case2PortValue64_0_1 : case2RowOk ((64,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry103 case2PortBLookup103 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_0_0_batch).1).1).2))
#print axioms case2PortValue64_0_1

theorem case2PortKey64_0_1 : decide (((64,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey64_0_1

theorem case2PortValue64_0_2 : case2RowOk ((64,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry104 case2PortBLookup104 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_0_0_batch).1).2).1))
#print axioms case2PortValue64_0_2

theorem case2PortKey64_0_2 : decide (((64,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey64_0_2

theorem case2PortValue64_0_3 : case2RowOk ((64,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry105 case2PortBLookup105 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_0_0_batch).1).2).2))
#print axioms case2PortValue64_0_3

theorem case2PortKey64_0_3 : decide (((64,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem105)
#print axioms case2PortKey64_0_3

theorem case2PortValue64_0_4 : case2RowOk ((64,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry106 case2PortBLookup106 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_0_0_batch).2).1).1))
#print axioms case2PortValue64_0_4

theorem case2PortKey64_0_4 : decide (((64,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem106)
#print axioms case2PortKey64_0_4

theorem case2PortValue64_0_5 : case2RowOk ((64,⟨3,0,1,1,5,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry107 case2PortBLookup107 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_0_0_batch).2).1).2))
#print axioms case2PortValue64_0_5

theorem case2PortKey64_0_5 : decide (((64,⟨3,0,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem107)
#print axioms case2PortKey64_0_5

theorem case2PortValue64_0_6 : case2RowOk ((64,⟨3,0,1,1,6,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry108 case2PortBLookup108 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_0_0_batch).2).2).1))
#print axioms case2PortValue64_0_6

theorem case2PortKey64_0_6 : decide (((64,⟨3,0,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem108)
#print axioms case2PortKey64_0_6

theorem case2PortValue64_0_7 : case2RowOk ((64,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry111 case2PortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_0_0_batch).2).2).2))
#print axioms case2PortValue64_0_7

theorem case2PortKey64_0_7 : decide (((64,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem111)
#print axioms case2PortKey64_0_7

theorem case2PortValues64Part0 : case2R64Part0.all case2RowOk = true := by
  simp only [case2R64Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue64_0_0, case2PortValue64_0_1, case2PortValue64_0_2, case2PortValue64_0_3, case2PortValue64_0_4, case2PortValue64_0_5, case2PortValue64_0_6, case2PortValue64_0_7]
#print axioms case2PortValues64Part0

theorem case2PortKeys64Part0 : case2R64Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R64Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey64_0_0, case2PortKey64_0_1, case2PortKey64_0_2, case2PortKey64_0_3, case2PortKey64_0_4, case2PortKey64_0_5, case2PortKey64_0_6, case2PortKey64_0_7, True.intro⟩
#print axioms case2PortKeys64Part0

private theorem case2PortValue64_1_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry112.2) && (sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry113.2)) && ((sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry114.2) && (sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry115.2))) && (((sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry118.2) && (sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry119.2)) && ((sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry120.2) && (sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry123.2)))) = true := by decide +kernel

theorem case2PortValue64_1_0 : case2RowOk ((64,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry112 case2PortBLookup112 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_1_0_batch).1).1).1))
#print axioms case2PortValue64_1_0

theorem case2PortKey64_1_0 : decide (((64,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem112)
#print axioms case2PortKey64_1_0

theorem case2PortValue64_1_1 : case2RowOk ((64,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry113 case2PortBLookup113 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_1_0_batch).1).1).2))
#print axioms case2PortValue64_1_1

theorem case2PortKey64_1_1 : decide (((64,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem113)
#print axioms case2PortKey64_1_1

theorem case2PortValue64_1_2 : case2RowOk ((64,⟨3,0,1,1,3,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry114 case2PortBLookup114 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_1_0_batch).1).2).1))
#print axioms case2PortValue64_1_2

theorem case2PortKey64_1_2 : decide (((64,⟨3,0,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem114)
#print axioms case2PortKey64_1_2

theorem case2PortValue64_1_3 : case2RowOk ((64,⟨3,0,1,1,4,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry115 case2PortBLookup115 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_1_0_batch).1).2).2))
#print axioms case2PortValue64_1_3

theorem case2PortKey64_1_3 : decide (((64,⟨3,0,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem115)
#print axioms case2PortKey64_1_3

theorem case2PortValue64_1_4 : case2RowOk ((64,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry118 case2PortBLookup118 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_1_0_batch).2).1).1))
#print axioms case2PortValue64_1_4

theorem case2PortKey64_1_4 : decide (((64,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem118)
#print axioms case2PortKey64_1_4

theorem case2PortValue64_1_5 : case2RowOk ((64,⟨3,0,1,1,1,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry119 case2PortBLookup119 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_1_0_batch).2).1).2))
#print axioms case2PortValue64_1_5

theorem case2PortKey64_1_5 : decide (((64,⟨3,0,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem119)
#print axioms case2PortKey64_1_5

theorem case2PortValue64_1_6 : case2RowOk ((64,⟨3,0,1,1,2,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry120 case2PortBLookup120 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_1_0_batch).2).2).1))
#print axioms case2PortValue64_1_6

theorem case2PortKey64_1_6 : decide (((64,⟨3,0,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem120)
#print axioms case2PortKey64_1_6

theorem case2PortValue64_1_7 : case2RowOk ((64,⟨3,0,1,1,0,3⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry123 case2PortBLookup123 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_1_0_batch).2).2).2))
#print axioms case2PortValue64_1_7

theorem case2PortKey64_1_7 : decide (((64,⟨3,0,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem123)
#print axioms case2PortKey64_1_7

theorem case2PortValues64Part1 : case2R64Part1.all case2RowOk = true := by
  simp only [case2R64Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue64_1_0, case2PortValue64_1_1, case2PortValue64_1_2, case2PortValue64_1_3, case2PortValue64_1_4, case2PortValue64_1_5, case2PortValue64_1_6, case2PortValue64_1_7]
#print axioms case2PortValues64Part1

theorem case2PortKeys64Part1 : case2R64Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R64Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey64_1_0, case2PortKey64_1_1, case2PortKey64_1_2, case2PortKey64_1_3, case2PortKey64_1_4, case2PortKey64_1_5, case2PortKey64_1_6, case2PortKey64_1_7, True.intro⟩
#print axioms case2PortKeys64Part1

private theorem case2PortValue64_2_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry127.2) && (sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry137.2)) && ((sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry138.2) && (sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry139.2))) && (((sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry140.2) && (sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry143.2)) && ((sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry144.2) && (sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry149.2)))) = true := by decide +kernel

theorem case2PortValue64_2_0 : case2RowOk ((64,⟨3,0,1,2,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry127 case2PortBLookup127 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_2_0_batch).1).1).1))
#print axioms case2PortValue64_2_0

theorem case2PortKey64_2_0 : decide (((64,⟨3,0,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem127)
#print axioms case2PortKey64_2_0

theorem case2PortValue64_2_1 : case2RowOk ((64,⟨3,0,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry137 case2PortBLookup137 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_2_0_batch).1).1).2))
#print axioms case2PortValue64_2_1

theorem case2PortKey64_2_1 : decide (((64,⟨3,0,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem137)
#print axioms case2PortKey64_2_1

theorem case2PortValue64_2_2 : case2RowOk ((64,⟨3,0,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry138 case2PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_2_0_batch).1).2).1))
#print axioms case2PortValue64_2_2

theorem case2PortKey64_2_2 : decide (((64,⟨3,0,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem138)
#print axioms case2PortKey64_2_2

theorem case2PortValue64_2_3 : case2RowOk ((64,⟨3,0,2,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry139 case2PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_2_0_batch).1).2).2))
#print axioms case2PortValue64_2_3

theorem case2PortKey64_2_3 : decide (((64,⟨3,0,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem139)
#print axioms case2PortKey64_2_3

theorem case2PortValue64_2_4 : case2RowOk ((64,⟨3,0,2,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry140 case2PortBLookup140 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_2_0_batch).2).1).1))
#print axioms case2PortValue64_2_4

theorem case2PortKey64_2_4 : decide (((64,⟨3,0,2,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem140)
#print axioms case2PortKey64_2_4

theorem case2PortValue64_2_5 : case2RowOk ((64,⟨3,0,2,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry143 case2PortBLookup143 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_2_0_batch).2).1).2))
#print axioms case2PortValue64_2_5

theorem case2PortKey64_2_5 : decide (((64,⟨3,0,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem143)
#print axioms case2PortKey64_2_5

theorem case2PortValue64_2_6 : case2RowOk ((64,⟨3,0,2,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry144 case2PortBLookup144 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_2_0_batch).2).2).1))
#print axioms case2PortValue64_2_6

theorem case2PortKey64_2_6 : decide (((64,⟨3,0,2,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem144)
#print axioms case2PortKey64_2_6

theorem case2PortValue64_2_7 : case2RowOk ((64,⟨3,0,3,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry149 case2PortBLookup149 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_2_0_batch).2).2).2))
#print axioms case2PortValue64_2_7

theorem case2PortKey64_2_7 : decide (((64,⟨3,0,3,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem149)
#print axioms case2PortKey64_2_7

theorem case2PortValues64Part2 : case2R64Part2.all case2RowOk = true := by
  simp only [case2R64Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue64_2_0, case2PortValue64_2_1, case2PortValue64_2_2, case2PortValue64_2_3, case2PortValue64_2_4, case2PortValue64_2_5, case2PortValue64_2_6, case2PortValue64_2_7]
#print axioms case2PortValues64Part2

theorem case2PortKeys64Part2 : case2R64Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R64Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey64_2_0, case2PortKey64_2_1, case2PortKey64_2_2, case2PortKey64_2_3, case2PortKey64_2_4, case2PortKey64_2_5, case2PortKey64_2_6, case2PortKey64_2_7, True.intro⟩
#print axioms case2PortKeys64Part2

private theorem case2PortValue64_3_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry153.2) && ((sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry154.2) && (sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry155.2))) && (((sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry157.2) && (sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry156.2)) && ((sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry158.2) && (sparseRow (case2LookupBlock case2BlockCache 64) case2BEntry159.2)))) = true := by decide +kernel

theorem case2PortValue64_3_0 : case2RowOk ((64,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue64_3_0_batch).1).1))
#print axioms case2PortValue64_3_0

theorem case2PortKey64_3_0 : decide (((64,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey64_3_0

theorem case2PortValue64_3_1 : case2RowOk ((64,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_3_0_batch).1).2).1))
#print axioms case2PortValue64_3_1

theorem case2PortKey64_3_1 : decide (((64,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey64_3_1

theorem case2PortValue64_3_2 : case2RowOk ((64,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry155 case2PortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_3_0_batch).1).2).2))
#print axioms case2PortValue64_3_2

theorem case2PortKey64_3_2 : decide (((64,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey64_3_2

theorem case2PortValue64_3_3 : case2RowOk ((64,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry157 case2PortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_3_0_batch).2).1).1))
#print axioms case2PortValue64_3_3

theorem case2PortKey64_3_3 : decide (((64,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey64_3_3

theorem case2PortValue64_3_4 : case2RowOk ((64,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry156 case2PortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_3_0_batch).2).1).2))
#print axioms case2PortValue64_3_4

theorem case2PortKey64_3_4 : decide (((64,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey64_3_4

theorem case2PortValue64_3_5 : case2RowOk ((64,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry158 case2PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_3_0_batch).2).2).1))
#print axioms case2PortValue64_3_5

theorem case2PortKey64_3_5 : decide (((64,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey64_3_5

theorem case2PortValue64_3_6 : case2RowOk ((64,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 64 case2BEntry159 case2PortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue64_3_0_batch).2).2).2))
#print axioms case2PortValue64_3_6

theorem case2PortKey64_3_6 : decide (((64,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem159)
#print axioms case2PortKey64_3_6

theorem case2PortValues64Part3 : case2R64Part3.all case2RowOk = true := by
  simp only [case2R64Part3, List.all_cons, List.all_nil, Bool.true_and, case2PortValue64_3_0, case2PortValue64_3_1, case2PortValue64_3_2, case2PortValue64_3_3, case2PortValue64_3_4, case2PortValue64_3_5, case2PortValue64_3_6]
#print axioms case2PortValues64Part3

theorem case2PortKeys64Part3 : case2R64Part3.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R64Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey64_3_0, case2PortKey64_3_1, case2PortKey64_3_2, case2PortKey64_3_3, case2PortKey64_3_4, case2PortKey64_3_5, case2PortKey64_3_6, True.intro⟩
#print axioms case2PortKeys64Part3

theorem case2PortValues64 : case2R64.all case2RowOk = true := by
  simp only [case2R64, List.all_append, Bool.true_and, case2PortValues64Part0, case2PortValues64Part1, case2PortValues64Part2, case2PortValues64Part3]
#print axioms case2PortValues64

theorem case2PortKeys64 : case2R64.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R64, List.all_append, Bool.true_and, case2PortKeys64Part0, case2PortKeys64Part1, case2PortKeys64Part2, case2PortKeys64Part3]
#print axioms case2PortKeys64

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case2PortValue65_0_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 65) case2BEntry102.2) && (sparseRow (case2LookupBlock case2BlockCache 65) case2BEntry103.2)) && ((sparseRow (case2LookupBlock case2BlockCache 65) case2BEntry104.2) && (sparseRow (case2LookupBlock case2BlockCache 65) case2BEntry105.2))) && (((sparseRow (case2LookupBlock case2BlockCache 65) case2BEntry106.2) && (sparseRow (case2LookupBlock case2BlockCache 65) case2BEntry111.2)) && ((sparseRow (case2LookupBlock case2BlockCache 65) case2BEntry112.2) && (sparseRow (case2LookupBlock case2BlockCache 65) case2BEntry113.2)))) = true := by decide +kernel

theorem case2PortValue65_0_0 : case2RowOk ((65,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 65 case2BEntry102 case2PortBLookup102 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue65_0_0_batch).1).1).1))
#print axioms case2PortValue65_0_0

theorem case2PortKey65_0_0 : decide (((65,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey65_0_0

theorem case2PortValue65_0_1 : case2RowOk ((65,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 65 case2BEntry103 case2PortBLookup103 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue65_0_0_batch).1).1).2))
#print axioms case2PortValue65_0_1

theorem case2PortKey65_0_1 : decide (((65,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey65_0_1

theorem case2PortValue65_0_2 : case2RowOk ((65,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 65 case2BEntry104 case2PortBLookup104 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue65_0_0_batch).1).2).1))
#print axioms case2PortValue65_0_2

theorem case2PortKey65_0_2 : decide (((65,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey65_0_2

theorem case2PortValue65_0_3 : case2RowOk ((65,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 65 case2BEntry105 case2PortBLookup105 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue65_0_0_batch).1).2).2))
#print axioms case2PortValue65_0_3

theorem case2PortKey65_0_3 : decide (((65,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem105)
#print axioms case2PortKey65_0_3

theorem case2PortValue65_0_4 : case2RowOk ((65,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 65 case2BEntry106 case2PortBLookup106 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue65_0_0_batch).2).1).1))
#print axioms case2PortValue65_0_4

theorem case2PortKey65_0_4 : decide (((65,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem106)
#print axioms case2PortKey65_0_4

theorem case2PortValue65_0_5 : case2RowOk ((65,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 65 case2BEntry111 case2PortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue65_0_0_batch).2).1).2))
#print axioms case2PortValue65_0_5

theorem case2PortKey65_0_5 : decide (((65,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem111)
#print axioms case2PortKey65_0_5

theorem case2PortValue65_0_6 : case2RowOk ((65,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 65 case2BEntry112 case2PortBLookup112 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue65_0_0_batch).2).2).1))
#print axioms case2PortValue65_0_6

theorem case2PortKey65_0_6 : decide (((65,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem112)
#print axioms case2PortKey65_0_6

theorem case2PortValue65_0_7 : case2RowOk ((65,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 65 case2BEntry113 case2PortBLookup113 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue65_0_0_batch).2).2).2))
#print axioms case2PortValue65_0_7

theorem case2PortKey65_0_7 : decide (((65,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem113)
#print axioms case2PortKey65_0_7

theorem case2PortValues65Part0 : case2R65Part0.all case2RowOk = true := by
  simp only [case2R65Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue65_0_0, case2PortValue65_0_1, case2PortValue65_0_2, case2PortValue65_0_3, case2PortValue65_0_4, case2PortValue65_0_5, case2PortValue65_0_6, case2PortValue65_0_7]
#print axioms case2PortValues65Part0

theorem case2PortKeys65Part0 : case2R65Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R65Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey65_0_0, case2PortKey65_0_1, case2PortKey65_0_2, case2PortKey65_0_3, case2PortKey65_0_4, case2PortKey65_0_5, case2PortKey65_0_6, case2PortKey65_0_7, True.intro⟩
#print axioms case2PortKeys65Part0

private theorem case2PortValue65_1_0_batch :
    ((((sparseRow (case2LookupBlock case2BlockCache 65) case2BEntry118.2) && (sparseRow (case2LookupBlock case2BlockCache 65) case2BEntry137.2)) && ((sparseRow (case2LookupBlock case2BlockCache 65) case2BEntry138.2) && (sparseRow (case2LookupBlock case2BlockCache 65) case2BEntry153.2))) && (((sparseRow (case2LookupBlock case2BlockCache 65) case2BEntry154.2) && (sparseRow (case2LookupBlock case2BlockCache 65) case2BEntry155.2)) && ((sparseRow (case2LookupBlock case2BlockCache 65) case2BEntry157.2) && (sparseRow (case2LookupBlock case2BlockCache 65) case2BEntry160.2)))) = true := by decide +kernel

theorem case2PortValue65_1_0 : case2RowOk ((65,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 65 case2BEntry118 case2PortBLookup118 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue65_1_0_batch).1).1).1))
#print axioms case2PortValue65_1_0

theorem case2PortKey65_1_0 : decide (((65,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem118)
#print axioms case2PortKey65_1_0

theorem case2PortValue65_1_1 : case2RowOk ((65,⟨3,0,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 65 case2BEntry137 case2PortBLookup137 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue65_1_0_batch).1).1).2))
#print axioms case2PortValue65_1_1

theorem case2PortKey65_1_1 : decide (((65,⟨3,0,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem137)
#print axioms case2PortKey65_1_1

theorem case2PortValue65_1_2 : case2RowOk ((65,⟨3,0,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 65 case2BEntry138 case2PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue65_1_0_batch).1).2).1))
#print axioms case2PortValue65_1_2

theorem case2PortKey65_1_2 : decide (((65,⟨3,0,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem138)
#print axioms case2PortKey65_1_2

theorem case2PortValue65_1_3 : case2RowOk ((65,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 65 case2BEntry153 case2PortBLookup153 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue65_1_0_batch).1).2).2))
#print axioms case2PortValue65_1_3

theorem case2PortKey65_1_3 : decide (((65,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey65_1_3

theorem case2PortValue65_1_4 : case2RowOk ((65,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 65 case2BEntry154 case2PortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue65_1_0_batch).2).1).1))
#print axioms case2PortValue65_1_4

theorem case2PortKey65_1_4 : decide (((65,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey65_1_4

theorem case2PortValue65_1_5 : case2RowOk ((65,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 65 case2BEntry155 case2PortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue65_1_0_batch).2).1).2))
#print axioms case2PortValue65_1_5

theorem case2PortKey65_1_5 : decide (((65,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey65_1_5

theorem case2PortValue65_1_6 : case2RowOk ((65,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 65 case2BEntry157 case2PortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue65_1_0_batch).2).2).1))
#print axioms case2PortValue65_1_6

theorem case2PortKey65_1_6 : decide (((65,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey65_1_6

theorem case2PortValue65_1_7 : case2RowOk ((65,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 65 case2BEntry160 case2PortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue65_1_0_batch).2).2).2))
#print axioms case2PortValue65_1_7

theorem case2PortKey65_1_7 : decide (((65,⟨3,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem160)
#print axioms case2PortKey65_1_7

theorem case2PortValues65Part1 : case2R65Part1.all case2RowOk = true := by
  simp only [case2R65Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue65_1_0, case2PortValue65_1_1, case2PortValue65_1_2, case2PortValue65_1_3, case2PortValue65_1_4, case2PortValue65_1_5, case2PortValue65_1_6, case2PortValue65_1_7]
#print axioms case2PortValues65Part1

theorem case2PortKeys65Part1 : case2R65Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R65Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey65_1_0, case2PortKey65_1_1, case2PortKey65_1_2, case2PortKey65_1_3, case2PortKey65_1_4, case2PortKey65_1_5, case2PortKey65_1_6, case2PortKey65_1_7, True.intro⟩
#print axioms case2PortKeys65Part1

private theorem case2PortValue65_2_0_batch :
    (((sparseRow (case2LookupBlock case2BlockCache 65) case2BEntry156.2) && ((sparseRow (case2LookupBlock case2BlockCache 65) case2BEntry158.2) && (sparseRow (case2LookupBlock case2BlockCache 65) case2BEntry161.2))) && ((sparseRow (case2LookupBlock case2BlockCache 65) case2BEntry162.2) && ((sparseRow (case2LookupBlock case2BlockCache 65) case2BEntry159.2) && (sparseRow (case2LookupBlock case2BlockCache 65) case2BEntry163.2)))) = true := by decide +kernel

theorem case2PortValue65_2_0 : case2RowOk ((65,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 65 case2BEntry156 case2PortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue65_2_0_batch).1).1))
#print axioms case2PortValue65_2_0

theorem case2PortKey65_2_0 : decide (((65,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey65_2_0

theorem case2PortValue65_2_1 : case2RowOk ((65,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 65 case2BEntry158 case2PortBLookup158 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue65_2_0_batch).1).2).1))
#print axioms case2PortValue65_2_1

theorem case2PortKey65_2_1 : decide (((65,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey65_2_1

theorem case2PortValue65_2_2 : case2RowOk ((65,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 65 case2BEntry161 case2PortBLookup161 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue65_2_0_batch).1).2).2))
#print axioms case2PortValue65_2_2

theorem case2PortKey65_2_2 : decide (((65,⟨3,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem161)
#print axioms case2PortKey65_2_2

theorem case2PortValue65_2_3 : case2RowOk ((65,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 65 case2BEntry162 case2PortBLookup162 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split case2PortValue65_2_0_batch).2).1))
#print axioms case2PortValue65_2_3

theorem case2PortKey65_2_3 : decide (((65,⟨3,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem162)
#print axioms case2PortKey65_2_3

theorem case2PortValue65_2_4 : case2RowOk ((65,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 65 case2BEntry159 case2PortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue65_2_0_batch).2).2).1))
#print axioms case2PortValue65_2_4

theorem case2PortKey65_2_4 : decide (((65,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem159)
#print axioms case2PortKey65_2_4

theorem case2PortValue65_2_5 : case2RowOk ((65,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey) = true :=
  case2PortEval 65 case2BEntry163 case2PortBLookup163 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split case2PortValue65_2_0_batch).2).2).2))
#print axioms case2PortValue65_2_5

theorem case2PortKey65_2_5 : decide (((65,⟨3,1,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem163)
#print axioms case2PortKey65_2_5

theorem case2PortValues65Part2 : case2R65Part2.all case2RowOk = true := by
  simp only [case2R65Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue65_2_0, case2PortValue65_2_1, case2PortValue65_2_2, case2PortValue65_2_3, case2PortValue65_2_4, case2PortValue65_2_5]
#print axioms case2PortValues65Part2

theorem case2PortKeys65Part2 : case2R65Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R65Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey65_2_0, case2PortKey65_2_1, case2PortKey65_2_2, case2PortKey65_2_3, case2PortKey65_2_4, case2PortKey65_2_5, True.intro⟩
#print axioms case2PortKeys65Part2

theorem case2PortValues65 : case2R65.all case2RowOk = true := by
  simp only [case2R65, List.all_append, Bool.true_and, case2PortValues65Part0, case2PortValues65Part1, case2PortValues65Part2]
#print axioms case2PortValues65

theorem case2PortKeys65 : case2R65.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R65, List.all_append, Bool.true_and, case2PortKeys65Part0, case2PortKeys65Part1, case2PortKeys65Part2]
#print axioms case2PortKeys65

end Conjectures.Erdos.P931.FourThree
