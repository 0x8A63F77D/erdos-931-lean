module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue63_0_0 : case2RowOk ((63,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry102.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup102]
  decide +kernel
#print axioms case2PortValue63_0_0

theorem case2PortKey63_0_0 : decide (((63,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey63_0_0

theorem case2PortValue63_0_1 : case2RowOk ((63,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry103.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup103]
  decide +kernel
#print axioms case2PortValue63_0_1

theorem case2PortKey63_0_1 : decide (((63,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey63_0_1

theorem case2PortValue63_0_2 : case2RowOk ((63,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry104.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup104]
  decide +kernel
#print axioms case2PortValue63_0_2

theorem case2PortKey63_0_2 : decide (((63,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey63_0_2

theorem case2PortValue63_0_3 : case2RowOk ((63,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry105.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup105]
  decide +kernel
#print axioms case2PortValue63_0_3

theorem case2PortKey63_0_3 : decide (((63,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem105)
#print axioms case2PortKey63_0_3

theorem case2PortValue63_0_4 : case2RowOk ((63,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry106.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup106]
  decide +kernel
#print axioms case2PortValue63_0_4

theorem case2PortKey63_0_4 : decide (((63,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem106)
#print axioms case2PortKey63_0_4

theorem case2PortValue63_0_5 : case2RowOk ((63,⟨3,0,1,1,5,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry107.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup107]
  decide +kernel
#print axioms case2PortValue63_0_5

theorem case2PortKey63_0_5 : decide (((63,⟨3,0,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem107)
#print axioms case2PortKey63_0_5

theorem case2PortValue63_0_6 : case2RowOk ((63,⟨3,0,1,1,6,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry108.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup108]
  decide +kernel
#print axioms case2PortValue63_0_6

theorem case2PortKey63_0_6 : decide (((63,⟨3,0,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem108)
#print axioms case2PortKey63_0_6

theorem case2PortValue63_0_7 : case2RowOk ((63,⟨3,0,1,1,7,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry109.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup109]
  decide +kernel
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

theorem case2PortValue63_1_0 : case2RowOk ((63,⟨3,0,1,1,8,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry110.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup110]
  decide +kernel
#print axioms case2PortValue63_1_0

theorem case2PortKey63_1_0 : decide (((63,⟨3,0,1,1,8,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem110)
#print axioms case2PortKey63_1_0

theorem case2PortValue63_1_1 : case2RowOk ((63,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry111.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup111]
  decide +kernel
#print axioms case2PortValue63_1_1

theorem case2PortKey63_1_1 : decide (((63,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem111)
#print axioms case2PortKey63_1_1

theorem case2PortValue63_1_2 : case2RowOk ((63,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry112.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup112]
  decide +kernel
#print axioms case2PortValue63_1_2

theorem case2PortKey63_1_2 : decide (((63,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem112)
#print axioms case2PortKey63_1_2

theorem case2PortValue63_1_3 : case2RowOk ((63,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry113.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup113]
  decide +kernel
#print axioms case2PortValue63_1_3

theorem case2PortKey63_1_3 : decide (((63,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem113)
#print axioms case2PortKey63_1_3

theorem case2PortValue63_1_4 : case2RowOk ((63,⟨3,0,1,1,3,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry114.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup114]
  decide +kernel
#print axioms case2PortValue63_1_4

theorem case2PortKey63_1_4 : decide (((63,⟨3,0,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem114)
#print axioms case2PortKey63_1_4

theorem case2PortValue63_1_5 : case2RowOk ((63,⟨3,0,1,1,4,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry115.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup115]
  decide +kernel
#print axioms case2PortValue63_1_5

theorem case2PortKey63_1_5 : decide (((63,⟨3,0,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem115)
#print axioms case2PortKey63_1_5

theorem case2PortValue63_1_6 : case2RowOk ((63,⟨3,0,1,1,5,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry116.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup116]
  decide +kernel
#print axioms case2PortValue63_1_6

theorem case2PortKey63_1_6 : decide (((63,⟨3,0,1,1,5,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem116)
#print axioms case2PortKey63_1_6

theorem case2PortValue63_1_7 : case2RowOk ((63,⟨3,0,1,1,6,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry117.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup117]
  decide +kernel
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

theorem case2PortValue63_2_0 : case2RowOk ((63,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry118.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup118]
  decide +kernel
#print axioms case2PortValue63_2_0

theorem case2PortKey63_2_0 : decide (((63,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem118)
#print axioms case2PortKey63_2_0

theorem case2PortValue63_2_1 : case2RowOk ((63,⟨3,0,1,1,1,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry119.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup119]
  decide +kernel
#print axioms case2PortValue63_2_1

theorem case2PortKey63_2_1 : decide (((63,⟨3,0,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem119)
#print axioms case2PortKey63_2_1

theorem case2PortValue63_2_2 : case2RowOk ((63,⟨3,0,1,1,2,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry120.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup120]
  decide +kernel
#print axioms case2PortValue63_2_2

theorem case2PortKey63_2_2 : decide (((63,⟨3,0,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem120)
#print axioms case2PortKey63_2_2

theorem case2PortValue63_2_3 : case2RowOk ((63,⟨3,0,1,1,3,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry121.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup121]
  decide +kernel
#print axioms case2PortValue63_2_3

theorem case2PortKey63_2_3 : decide (((63,⟨3,0,1,1,3,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem121)
#print axioms case2PortKey63_2_3

theorem case2PortValue63_2_4 : case2RowOk ((63,⟨3,0,1,1,4,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry122.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup122]
  decide +kernel
#print axioms case2PortValue63_2_4

theorem case2PortKey63_2_4 : decide (((63,⟨3,0,1,1,4,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem122)
#print axioms case2PortKey63_2_4

theorem case2PortValue63_2_5 : case2RowOk ((63,⟨3,0,1,1,0,3⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry123.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup123]
  decide +kernel
#print axioms case2PortValue63_2_5

theorem case2PortKey63_2_5 : decide (((63,⟨3,0,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem123)
#print axioms case2PortKey63_2_5

theorem case2PortValue63_2_6 : case2RowOk ((63,⟨3,0,1,1,1,3⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry124.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup124]
  decide +kernel
#print axioms case2PortValue63_2_6

theorem case2PortKey63_2_6 : decide (((63,⟨3,0,1,1,1,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem124)
#print axioms case2PortKey63_2_6

theorem case2PortValue63_2_7 : case2RowOk ((63,⟨3,0,1,1,2,3⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry125.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup125]
  decide +kernel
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

theorem case2PortValue63_3_0 : case2RowOk ((63,⟨3,0,1,1,0,4⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry126.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup126]
  decide +kernel
#print axioms case2PortValue63_3_0

theorem case2PortKey63_3_0 : decide (((63,⟨3,0,1,1,0,4⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem126)
#print axioms case2PortKey63_3_0

theorem case2PortValue63_3_1 : case2RowOk ((63,⟨3,0,1,2,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry127.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup127]
  decide +kernel
#print axioms case2PortValue63_3_1

theorem case2PortKey63_3_1 : decide (((63,⟨3,0,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem127)
#print axioms case2PortKey63_3_1

theorem case2PortValue63_3_2 : case2RowOk ((63,⟨3,0,1,2,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry128.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup128]
  decide +kernel
#print axioms case2PortValue63_3_2

theorem case2PortKey63_3_2 : decide (((63,⟨3,0,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem128)
#print axioms case2PortKey63_3_2

theorem case2PortValue63_3_3 : case2RowOk ((63,⟨3,0,1,2,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry129.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup129]
  decide +kernel
#print axioms case2PortValue63_3_3

theorem case2PortKey63_3_3 : decide (((63,⟨3,0,1,2,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem129)
#print axioms case2PortKey63_3_3

theorem case2PortValue63_3_4 : case2RowOk ((63,⟨3,0,1,2,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry130.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup130]
  decide +kernel
#print axioms case2PortValue63_3_4

theorem case2PortKey63_3_4 : decide (((63,⟨3,0,1,2,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem130)
#print axioms case2PortKey63_3_4

theorem case2PortValue63_3_5 : case2RowOk ((63,⟨3,0,1,2,4,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry131.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup131]
  decide +kernel
#print axioms case2PortValue63_3_5

theorem case2PortKey63_3_5 : decide (((63,⟨3,0,1,2,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem131)
#print axioms case2PortKey63_3_5

theorem case2PortValue63_3_6 : case2RowOk ((63,⟨3,0,1,2,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry132.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup132]
  decide +kernel
#print axioms case2PortValue63_3_6

theorem case2PortKey63_3_6 : decide (((63,⟨3,0,1,2,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem132)
#print axioms case2PortKey63_3_6

theorem case2PortValue63_3_7 : case2RowOk ((63,⟨3,0,1,2,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry133.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup133]
  decide +kernel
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

theorem case2PortValue63_4_0 : case2RowOk ((63,⟨3,0,1,2,2,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry134.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup134]
  decide +kernel
#print axioms case2PortValue63_4_0

theorem case2PortKey63_4_0 : decide (((63,⟨3,0,1,2,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem134)
#print axioms case2PortKey63_4_0

theorem case2PortValue63_4_1 : case2RowOk ((63,⟨3,0,1,2,0,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry135.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup135]
  decide +kernel
#print axioms case2PortValue63_4_1

theorem case2PortKey63_4_1 : decide (((63,⟨3,0,1,2,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem135)
#print axioms case2PortKey63_4_1

theorem case2PortValue63_4_2 : case2RowOk ((63,⟨3,0,1,3,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry136.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup136]
  decide +kernel
#print axioms case2PortValue63_4_2

theorem case2PortKey63_4_2 : decide (((63,⟨3,0,1,3,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem136)
#print axioms case2PortKey63_4_2

theorem case2PortValue63_4_3 : case2RowOk ((63,⟨3,0,2,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry137.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup137]
  decide +kernel
#print axioms case2PortValue63_4_3

theorem case2PortKey63_4_3 : decide (((63,⟨3,0,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem137)
#print axioms case2PortKey63_4_3

theorem case2PortValue63_4_4 : case2RowOk ((63,⟨3,0,2,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry138.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup138]
  decide +kernel
#print axioms case2PortValue63_4_4

theorem case2PortKey63_4_4 : decide (((63,⟨3,0,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem138)
#print axioms case2PortKey63_4_4

theorem case2PortValue63_4_5 : case2RowOk ((63,⟨3,0,2,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry139.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup139]
  decide +kernel
#print axioms case2PortValue63_4_5

theorem case2PortKey63_4_5 : decide (((63,⟨3,0,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem139)
#print axioms case2PortKey63_4_5

theorem case2PortValue63_4_6 : case2RowOk ((63,⟨3,0,2,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry140.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup140]
  decide +kernel
#print axioms case2PortValue63_4_6

theorem case2PortKey63_4_6 : decide (((63,⟨3,0,2,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem140)
#print axioms case2PortKey63_4_6

theorem case2PortValue63_4_7 : case2RowOk ((63,⟨3,0,2,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry141.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup141]
  decide +kernel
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

theorem case2PortValue63_5_0 : case2RowOk ((63,⟨3,0,2,1,5,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry142.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup142]
  decide +kernel
#print axioms case2PortValue63_5_0

theorem case2PortKey63_5_0 : decide (((63,⟨3,0,2,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem142)
#print axioms case2PortKey63_5_0

theorem case2PortValue63_5_1 : case2RowOk ((63,⟨3,0,2,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry143.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup143]
  decide +kernel
#print axioms case2PortValue63_5_1

theorem case2PortKey63_5_1 : decide (((63,⟨3,0,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem143)
#print axioms case2PortKey63_5_1

theorem case2PortValue63_5_2 : case2RowOk ((63,⟨3,0,2,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry144.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup144]
  decide +kernel
#print axioms case2PortValue63_5_2

theorem case2PortKey63_5_2 : decide (((63,⟨3,0,2,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem144)
#print axioms case2PortKey63_5_2

theorem case2PortValue63_5_3 : case2RowOk ((63,⟨3,0,2,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry145.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup145]
  decide +kernel
#print axioms case2PortValue63_5_3

theorem case2PortKey63_5_3 : decide (((63,⟨3,0,2,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem145)
#print axioms case2PortKey63_5_3

theorem case2PortValue63_5_4 : case2RowOk ((63,⟨3,0,2,1,3,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry146.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup146]
  decide +kernel
#print axioms case2PortValue63_5_4

theorem case2PortKey63_5_4 : decide (((63,⟨3,0,2,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem146)
#print axioms case2PortKey63_5_4

theorem case2PortValue63_5_5 : case2RowOk ((63,⟨3,0,2,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry147.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup147]
  decide +kernel
#print axioms case2PortValue63_5_5

theorem case2PortKey63_5_5 : decide (((63,⟨3,0,2,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem147)
#print axioms case2PortKey63_5_5

theorem case2PortValue63_5_6 : case2RowOk ((63,⟨3,0,2,1,1,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry148.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup148]
  decide +kernel
#print axioms case2PortValue63_5_6

theorem case2PortKey63_5_6 : decide (((63,⟨3,0,2,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem148)
#print axioms case2PortKey63_5_6

theorem case2PortValue63_5_7 : case2RowOk ((63,⟨3,0,3,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry149.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup149]
  decide +kernel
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

theorem case2PortValue63_6_0 : case2RowOk ((63,⟨3,0,3,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry150.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup150]
  decide +kernel
#print axioms case2PortValue63_6_0

theorem case2PortKey63_6_0 : decide (((63,⟨3,0,3,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem150)
#print axioms case2PortKey63_6_0

theorem case2PortValue63_6_1 : case2RowOk ((63,⟨3,0,3,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry151.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup151]
  decide +kernel
#print axioms case2PortValue63_6_1

theorem case2PortKey63_6_1 : decide (((63,⟨3,0,3,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem151)
#print axioms case2PortKey63_6_1

theorem case2PortValue63_6_2 : case2RowOk ((63,⟨3,0,3,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry152.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup152]
  decide +kernel
#print axioms case2PortValue63_6_2

theorem case2PortKey63_6_2 : decide (((63,⟨3,0,3,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem152)
#print axioms case2PortKey63_6_2

theorem case2PortValue63_6_3 : case2RowOk ((63,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry153.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue63_6_3

theorem case2PortKey63_6_3 : decide (((63,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey63_6_3

theorem case2PortValue63_6_4 : case2RowOk ((63,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry154.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue63_6_4

theorem case2PortKey63_6_4 : decide (((63,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey63_6_4

theorem case2PortValue63_6_5 : case2RowOk ((63,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry155.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup155]
  decide +kernel
#print axioms case2PortValue63_6_5

theorem case2PortKey63_6_5 : decide (((63,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey63_6_5

theorem case2PortValue63_6_6 : case2RowOk ((63,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry156.1)
    (case2LookupBlock case2BlockCache 63) = 0) = true
  rw [case2PortBLookup156]
  decide +kernel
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
