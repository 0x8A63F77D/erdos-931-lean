module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue64_0_0 : case2RowOk ((64,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry102.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup102]
  decide +kernel
#print axioms case2PortValue64_0_0

theorem case2PortKey64_0_0 : decide (((64,⟨3,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem102)
#print axioms case2PortKey64_0_0

theorem case2PortValue64_0_1 : case2RowOk ((64,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry103.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup103]
  decide +kernel
#print axioms case2PortValue64_0_1

theorem case2PortKey64_0_1 : decide (((64,⟨3,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem103)
#print axioms case2PortKey64_0_1

theorem case2PortValue64_0_2 : case2RowOk ((64,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry104.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup104]
  decide +kernel
#print axioms case2PortValue64_0_2

theorem case2PortKey64_0_2 : decide (((64,⟨3,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem104)
#print axioms case2PortKey64_0_2

theorem case2PortValue64_0_3 : case2RowOk ((64,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry105.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup105]
  decide +kernel
#print axioms case2PortValue64_0_3

theorem case2PortKey64_0_3 : decide (((64,⟨3,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem105)
#print axioms case2PortKey64_0_3

theorem case2PortValue64_0_4 : case2RowOk ((64,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry106.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup106]
  decide +kernel
#print axioms case2PortValue64_0_4

theorem case2PortKey64_0_4 : decide (((64,⟨3,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem106)
#print axioms case2PortKey64_0_4

theorem case2PortValue64_0_5 : case2RowOk ((64,⟨3,0,1,1,5,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry107.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup107]
  decide +kernel
#print axioms case2PortValue64_0_5

theorem case2PortKey64_0_5 : decide (((64,⟨3,0,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem107)
#print axioms case2PortKey64_0_5

theorem case2PortValue64_0_6 : case2RowOk ((64,⟨3,0,1,1,6,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry108.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup108]
  decide +kernel
#print axioms case2PortValue64_0_6

theorem case2PortKey64_0_6 : decide (((64,⟨3,0,1,1,6,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem108)
#print axioms case2PortKey64_0_6

theorem case2PortValue64_0_7 : case2RowOk ((64,⟨3,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry111.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup111]
  decide +kernel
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

theorem case2PortValue64_1_0 : case2RowOk ((64,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry112.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup112]
  decide +kernel
#print axioms case2PortValue64_1_0

theorem case2PortKey64_1_0 : decide (((64,⟨3,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem112)
#print axioms case2PortKey64_1_0

theorem case2PortValue64_1_1 : case2RowOk ((64,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry113.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup113]
  decide +kernel
#print axioms case2PortValue64_1_1

theorem case2PortKey64_1_1 : decide (((64,⟨3,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem113)
#print axioms case2PortKey64_1_1

theorem case2PortValue64_1_2 : case2RowOk ((64,⟨3,0,1,1,3,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry114.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup114]
  decide +kernel
#print axioms case2PortValue64_1_2

theorem case2PortKey64_1_2 : decide (((64,⟨3,0,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem114)
#print axioms case2PortKey64_1_2

theorem case2PortValue64_1_3 : case2RowOk ((64,⟨3,0,1,1,4,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry115.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup115]
  decide +kernel
#print axioms case2PortValue64_1_3

theorem case2PortKey64_1_3 : decide (((64,⟨3,0,1,1,4,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem115)
#print axioms case2PortKey64_1_3

theorem case2PortValue64_1_4 : case2RowOk ((64,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry118.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup118]
  decide +kernel
#print axioms case2PortValue64_1_4

theorem case2PortKey64_1_4 : decide (((64,⟨3,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem118)
#print axioms case2PortKey64_1_4

theorem case2PortValue64_1_5 : case2RowOk ((64,⟨3,0,1,1,1,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry119.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup119]
  decide +kernel
#print axioms case2PortValue64_1_5

theorem case2PortKey64_1_5 : decide (((64,⟨3,0,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem119)
#print axioms case2PortKey64_1_5

theorem case2PortValue64_1_6 : case2RowOk ((64,⟨3,0,1,1,2,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry120.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup120]
  decide +kernel
#print axioms case2PortValue64_1_6

theorem case2PortKey64_1_6 : decide (((64,⟨3,0,1,1,2,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem120)
#print axioms case2PortKey64_1_6

theorem case2PortValue64_1_7 : case2RowOk ((64,⟨3,0,1,1,0,3⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry123.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup123]
  decide +kernel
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

theorem case2PortValue64_2_0 : case2RowOk ((64,⟨3,0,1,2,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry127.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup127]
  decide +kernel
#print axioms case2PortValue64_2_0

theorem case2PortKey64_2_0 : decide (((64,⟨3,0,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem127)
#print axioms case2PortKey64_2_0

theorem case2PortValue64_2_1 : case2RowOk ((64,⟨3,0,2,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry137.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup137]
  decide +kernel
#print axioms case2PortValue64_2_1

theorem case2PortKey64_2_1 : decide (((64,⟨3,0,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem137)
#print axioms case2PortKey64_2_1

theorem case2PortValue64_2_2 : case2RowOk ((64,⟨3,0,2,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry138.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup138]
  decide +kernel
#print axioms case2PortValue64_2_2

theorem case2PortKey64_2_2 : decide (((64,⟨3,0,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem138)
#print axioms case2PortKey64_2_2

theorem case2PortValue64_2_3 : case2RowOk ((64,⟨3,0,2,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry139.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup139]
  decide +kernel
#print axioms case2PortValue64_2_3

theorem case2PortKey64_2_3 : decide (((64,⟨3,0,2,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem139)
#print axioms case2PortKey64_2_3

theorem case2PortValue64_2_4 : case2RowOk ((64,⟨3,0,2,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry140.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup140]
  decide +kernel
#print axioms case2PortValue64_2_4

theorem case2PortKey64_2_4 : decide (((64,⟨3,0,2,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem140)
#print axioms case2PortKey64_2_4

theorem case2PortValue64_2_5 : case2RowOk ((64,⟨3,0,2,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry143.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup143]
  decide +kernel
#print axioms case2PortValue64_2_5

theorem case2PortKey64_2_5 : decide (((64,⟨3,0,2,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem143)
#print axioms case2PortKey64_2_5

theorem case2PortValue64_2_6 : case2RowOk ((64,⟨3,0,2,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry144.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup144]
  decide +kernel
#print axioms case2PortValue64_2_6

theorem case2PortKey64_2_6 : decide (((64,⟨3,0,2,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem144)
#print axioms case2PortKey64_2_6

theorem case2PortValue64_2_7 : case2RowOk ((64,⟨3,0,3,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry149.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup149]
  decide +kernel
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

theorem case2PortValue64_3_0 : case2RowOk ((64,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry153.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue64_3_0

theorem case2PortKey64_3_0 : decide (((64,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey64_3_0

theorem case2PortValue64_3_1 : case2RowOk ((64,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry154.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue64_3_1

theorem case2PortKey64_3_1 : decide (((64,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey64_3_1

theorem case2PortValue64_3_2 : case2RowOk ((64,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry155.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup155]
  decide +kernel
#print axioms case2PortValue64_3_2

theorem case2PortKey64_3_2 : decide (((64,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey64_3_2

theorem case2PortValue64_3_3 : case2RowOk ((64,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry157.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup157]
  decide +kernel
#print axioms case2PortValue64_3_3

theorem case2PortKey64_3_3 : decide (((64,⟨3,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem157)
#print axioms case2PortKey64_3_3

theorem case2PortValue64_3_4 : case2RowOk ((64,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry156.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup156]
  decide +kernel
#print axioms case2PortValue64_3_4

theorem case2PortKey64_3_4 : decide (((64,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey64_3_4

theorem case2PortValue64_3_5 : case2RowOk ((64,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry158.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup158]
  decide +kernel
#print axioms case2PortValue64_3_5

theorem case2PortKey64_3_5 : decide (((64,⟨3,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem158)
#print axioms case2PortKey64_3_5

theorem case2PortValue64_3_6 : case2RowOk ((64,⟨3,1,2,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry159.1)
    (case2LookupBlock case2BlockCache 64) = 0) = true
  rw [case2PortBLookup159]
  decide +kernel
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
