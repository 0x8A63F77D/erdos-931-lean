module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue70_0_0 : case2RowOk ((70,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry102.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup102]
  decide +kernel
#print axioms case2PortValue70_0_0

theorem case2PortKey70_0_0 : decide (((70,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey70_0_0

theorem case2PortValue70_0_1 : case2RowOk ((70,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry103.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup103]
  decide +kernel
#print axioms case2PortValue70_0_1

theorem case2PortKey70_0_1 : decide (((70,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey70_0_1

theorem case2PortValue70_0_2 : case2RowOk ((70,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry104.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup104]
  decide +kernel
#print axioms case2PortValue70_0_2

theorem case2PortKey70_0_2 : decide (((70,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey70_0_2

theorem case2PortValue70_0_3 : case2RowOk ((70,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry105.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup105]
  decide +kernel
#print axioms case2PortValue70_0_3

theorem case2PortKey70_0_3 : decide (((70,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem105)
#print axioms case2PortKey70_0_3

theorem case2PortValue70_0_4 : case2RowOk ((70,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry106.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup106]
  decide +kernel
#print axioms case2PortValue70_0_4

theorem case2PortKey70_0_4 : decide (((70,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem106)
#print axioms case2PortKey70_0_4

theorem case2PortValue70_0_5 : case2RowOk ((70,⟨3,0,1,1,5,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry107.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup107]
  decide +kernel
#print axioms case2PortValue70_0_5

theorem case2PortKey70_0_5 : decide (((70,⟨3,0,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem107)
#print axioms case2PortKey70_0_5

theorem case2PortValue70_0_6 : case2RowOk ((70,⟨3,0,1,1,6,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry108.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup108]
  decide +kernel
#print axioms case2PortValue70_0_6

theorem case2PortKey70_0_6 : decide (((70,⟨3,0,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem108)
#print axioms case2PortKey70_0_6

theorem case2PortValue70_0_7 : case2RowOk ((70,⟨3,0,1,1,7,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry109.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup109]
  decide +kernel
#print axioms case2PortValue70_0_7

theorem case2PortKey70_0_7 : decide (((70,⟨3,0,1,1,7,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem109)
#print axioms case2PortKey70_0_7

theorem case2PortValues70Part0 : case2R70Part0.all case2RowOk = true := by
  simp only [case2R70Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue70_0_0, case2PortValue70_0_1, case2PortValue70_0_2, case2PortValue70_0_3, case2PortValue70_0_4, case2PortValue70_0_5, case2PortValue70_0_6, case2PortValue70_0_7]
#print axioms case2PortValues70Part0

theorem case2PortKeys70Part0 : case2R70Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R70Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey70_0_0, case2PortKey70_0_1, case2PortKey70_0_2, case2PortKey70_0_3, case2PortKey70_0_4, case2PortKey70_0_5, case2PortKey70_0_6, case2PortKey70_0_7, True.intro⟩
#print axioms case2PortKeys70Part0

theorem case2PortValue70_1_0 : case2RowOk ((70,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry111.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup111]
  decide +kernel
#print axioms case2PortValue70_1_0

theorem case2PortKey70_1_0 : decide (((70,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem111)
#print axioms case2PortKey70_1_0

theorem case2PortValue70_1_1 : case2RowOk ((70,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry112.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup112]
  decide +kernel
#print axioms case2PortValue70_1_1

theorem case2PortKey70_1_1 : decide (((70,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem112)
#print axioms case2PortKey70_1_1

theorem case2PortValue70_1_2 : case2RowOk ((70,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry113.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup113]
  decide +kernel
#print axioms case2PortValue70_1_2

theorem case2PortKey70_1_2 : decide (((70,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem113)
#print axioms case2PortKey70_1_2

theorem case2PortValue70_1_3 : case2RowOk ((70,⟨3,0,1,1,3,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry114.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup114]
  decide +kernel
#print axioms case2PortValue70_1_3

theorem case2PortKey70_1_3 : decide (((70,⟨3,0,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem114)
#print axioms case2PortKey70_1_3

theorem case2PortValue70_1_4 : case2RowOk ((70,⟨3,0,1,1,4,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry115.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup115]
  decide +kernel
#print axioms case2PortValue70_1_4

theorem case2PortKey70_1_4 : decide (((70,⟨3,0,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem115)
#print axioms case2PortKey70_1_4

theorem case2PortValue70_1_5 : case2RowOk ((70,⟨3,0,1,1,5,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry116.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup116]
  decide +kernel
#print axioms case2PortValue70_1_5

theorem case2PortKey70_1_5 : decide (((70,⟨3,0,1,1,5,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem116)
#print axioms case2PortKey70_1_5

theorem case2PortValue70_1_6 : case2RowOk ((70,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry118.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup118]
  decide +kernel
#print axioms case2PortValue70_1_6

theorem case2PortKey70_1_6 : decide (((70,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem118)
#print axioms case2PortKey70_1_6

theorem case2PortValue70_1_7 : case2RowOk ((70,⟨3,0,1,1,1,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry119.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup119]
  decide +kernel
#print axioms case2PortValue70_1_7

theorem case2PortKey70_1_7 : decide (((70,⟨3,0,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem119)
#print axioms case2PortKey70_1_7

theorem case2PortValues70Part1 : case2R70Part1.all case2RowOk = true := by
  simp only [case2R70Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue70_1_0, case2PortValue70_1_1, case2PortValue70_1_2, case2PortValue70_1_3, case2PortValue70_1_4, case2PortValue70_1_5, case2PortValue70_1_6, case2PortValue70_1_7]
#print axioms case2PortValues70Part1

theorem case2PortKeys70Part1 : case2R70Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R70Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey70_1_0, case2PortKey70_1_1, case2PortKey70_1_2, case2PortKey70_1_3, case2PortKey70_1_4, case2PortKey70_1_5, case2PortKey70_1_6, case2PortKey70_1_7, True.intro⟩
#print axioms case2PortKeys70Part1

theorem case2PortValue70_2_0 : case2RowOk ((70,⟨3,0,1,1,2,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry120.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup120]
  decide +kernel
#print axioms case2PortValue70_2_0

theorem case2PortKey70_2_0 : decide (((70,⟨3,0,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem120)
#print axioms case2PortKey70_2_0

theorem case2PortValue70_2_1 : case2RowOk ((70,⟨3,0,1,1,3,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry121.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup121]
  decide +kernel
#print axioms case2PortValue70_2_1

theorem case2PortKey70_2_1 : decide (((70,⟨3,0,1,1,3,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem121)
#print axioms case2PortKey70_2_1

theorem case2PortValue70_2_2 : case2RowOk ((70,⟨3,0,1,1,0,3⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry123.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup123]
  decide +kernel
#print axioms case2PortValue70_2_2

theorem case2PortKey70_2_2 : decide (((70,⟨3,0,1,1,0,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem123)
#print axioms case2PortKey70_2_2

theorem case2PortValue70_2_3 : case2RowOk ((70,⟨3,0,1,1,1,3⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry124.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup124]
  decide +kernel
#print axioms case2PortValue70_2_3

theorem case2PortKey70_2_3 : decide (((70,⟨3,0,1,1,1,3⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem124)
#print axioms case2PortKey70_2_3

theorem case2PortValue70_2_4 : case2RowOk ((70,⟨3,0,1,2,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry127.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup127]
  decide +kernel
#print axioms case2PortValue70_2_4

theorem case2PortKey70_2_4 : decide (((70,⟨3,0,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem127)
#print axioms case2PortKey70_2_4

theorem case2PortValue70_2_5 : case2RowOk ((70,⟨3,0,1,2,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry128.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup128]
  decide +kernel
#print axioms case2PortValue70_2_5

theorem case2PortKey70_2_5 : decide (((70,⟨3,0,1,2,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem128)
#print axioms case2PortKey70_2_5

theorem case2PortValue70_2_6 : case2RowOk ((70,⟨3,0,1,2,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry129.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup129]
  decide +kernel
#print axioms case2PortValue70_2_6

theorem case2PortKey70_2_6 : decide (((70,⟨3,0,1,2,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem129)
#print axioms case2PortKey70_2_6

theorem case2PortValue70_2_7 : case2RowOk ((70,⟨3,0,1,2,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry130.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup130]
  decide +kernel
#print axioms case2PortValue70_2_7

theorem case2PortKey70_2_7 : decide (((70,⟨3,0,1,2,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem130)
#print axioms case2PortKey70_2_7

theorem case2PortValues70Part2 : case2R70Part2.all case2RowOk = true := by
  simp only [case2R70Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue70_2_0, case2PortValue70_2_1, case2PortValue70_2_2, case2PortValue70_2_3, case2PortValue70_2_4, case2PortValue70_2_5, case2PortValue70_2_6, case2PortValue70_2_7]
#print axioms case2PortValues70Part2

theorem case2PortKeys70Part2 : case2R70Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R70Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey70_2_0, case2PortKey70_2_1, case2PortKey70_2_2, case2PortKey70_2_3, case2PortKey70_2_4, case2PortKey70_2_5, case2PortKey70_2_6, case2PortKey70_2_7, True.intro⟩
#print axioms case2PortKeys70Part2

theorem case2PortValue70_3_0 : case2RowOk ((70,⟨3,0,1,2,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry132.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup132]
  decide +kernel
#print axioms case2PortValue70_3_0

theorem case2PortKey70_3_0 : decide (((70,⟨3,0,1,2,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem132)
#print axioms case2PortKey70_3_0

theorem case2PortValue70_3_1 : case2RowOk ((70,⟨3,0,1,2,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry133.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup133]
  decide +kernel
#print axioms case2PortValue70_3_1

theorem case2PortKey70_3_1 : decide (((70,⟨3,0,1,2,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem133)
#print axioms case2PortKey70_3_1

theorem case2PortValue70_3_2 : case2RowOk ((70,⟨3,0,2,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry137.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup137]
  decide +kernel
#print axioms case2PortValue70_3_2

theorem case2PortKey70_3_2 : decide (((70,⟨3,0,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem137)
#print axioms case2PortKey70_3_2

theorem case2PortValue70_3_3 : case2RowOk ((70,⟨3,0,2,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry138.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup138]
  decide +kernel
#print axioms case2PortValue70_3_3

theorem case2PortKey70_3_3 : decide (((70,⟨3,0,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem138)
#print axioms case2PortKey70_3_3

theorem case2PortValue70_3_4 : case2RowOk ((70,⟨3,0,2,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry139.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup139]
  decide +kernel
#print axioms case2PortValue70_3_4

theorem case2PortKey70_3_4 : decide (((70,⟨3,0,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem139)
#print axioms case2PortKey70_3_4

theorem case2PortValue70_3_5 : case2RowOk ((70,⟨3,0,2,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry140.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup140]
  decide +kernel
#print axioms case2PortValue70_3_5

theorem case2PortKey70_3_5 : decide (((70,⟨3,0,2,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem140)
#print axioms case2PortKey70_3_5

theorem case2PortValue70_3_6 : case2RowOk ((70,⟨3,0,2,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry143.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup143]
  decide +kernel
#print axioms case2PortValue70_3_6

theorem case2PortKey70_3_6 : decide (((70,⟨3,0,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem143)
#print axioms case2PortKey70_3_6

theorem case2PortValue70_3_7 : case2RowOk ((70,⟨3,0,2,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry144.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup144]
  decide +kernel
#print axioms case2PortValue70_3_7

theorem case2PortKey70_3_7 : decide (((70,⟨3,0,2,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem144)
#print axioms case2PortKey70_3_7

theorem case2PortValues70Part3 : case2R70Part3.all case2RowOk = true := by
  simp only [case2R70Part3, List.all_cons, List.all_nil, Bool.true_and, case2PortValue70_3_0, case2PortValue70_3_1, case2PortValue70_3_2, case2PortValue70_3_3, case2PortValue70_3_4, case2PortValue70_3_5, case2PortValue70_3_6, case2PortValue70_3_7]
#print axioms case2PortValues70Part3

theorem case2PortKeys70Part3 : case2R70Part3.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R70Part3, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey70_3_0, case2PortKey70_3_1, case2PortKey70_3_2, case2PortKey70_3_3, case2PortKey70_3_4, case2PortKey70_3_5, case2PortKey70_3_6, case2PortKey70_3_7, True.intro⟩
#print axioms case2PortKeys70Part3

theorem case2PortValue70_4_0 : case2RowOk ((70,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry153.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue70_4_0

theorem case2PortKey70_4_0 : decide (((70,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey70_4_0

theorem case2PortValue70_4_1 : case2RowOk ((70,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry154.1)
    (case2LookupBlock case2BlockCache 70) = 0) = true
  rw [case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue70_4_1

theorem case2PortKey70_4_1 : decide (((70,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey70_4_1

theorem case2PortValues70Part4 : case2R70Part4.all case2RowOk = true := by
  simp only [case2R70Part4, List.all_cons, List.all_nil, Bool.true_and, case2PortValue70_4_0, case2PortValue70_4_1]
#print axioms case2PortValues70Part4

theorem case2PortKeys70Part4 : case2R70Part4.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R70Part4, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey70_4_0, case2PortKey70_4_1, True.intro⟩
#print axioms case2PortKeys70Part4

theorem case2PortValues70 : case2R70.all case2RowOk = true := by
  simp only [case2R70, List.all_append, Bool.true_and, case2PortValues70Part0, case2PortValues70Part1, case2PortValues70Part2, case2PortValues70Part3, case2PortValues70Part4]
#print axioms case2PortValues70

theorem case2PortKeys70 : case2R70.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R70, List.all_append, Bool.true_and, case2PortKeys70Part0, case2PortKeys70Part1, case2PortKeys70Part2, case2PortKeys70Part3, case2PortKeys70Part4]
#print axioms case2PortKeys70

end Conjectures.Erdos.P931.FourThree
