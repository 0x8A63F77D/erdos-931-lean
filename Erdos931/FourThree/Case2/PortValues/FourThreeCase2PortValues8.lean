module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue8_0_0 : case2RowOk ((8,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry0.1)
    (case2LookupBlock case2BlockCache 8) = 0) = true
  rw [case2PortBLookup0]
  decide +kernel
#print axioms case2PortValue8_0_0

theorem case2PortKey8_0_0 : decide (((8,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey8_0_0

theorem case2PortValue8_0_1 : case2RowOk ((8,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry1.1)
    (case2LookupBlock case2BlockCache 8) = 0) = true
  rw [case2PortBLookup1]
  decide +kernel
#print axioms case2PortValue8_0_1

theorem case2PortKey8_0_1 : decide (((8,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey8_0_1

theorem case2PortValue8_0_2 : case2RowOk ((8,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry2.1)
    (case2LookupBlock case2BlockCache 8) = 0) = true
  rw [case2PortBLookup2]
  decide +kernel
#print axioms case2PortValue8_0_2

theorem case2PortKey8_0_2 : decide (((8,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem2)
#print axioms case2PortKey8_0_2

theorem case2PortValue8_0_3 : case2RowOk ((8,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry3.1)
    (case2LookupBlock case2BlockCache 8) = 0) = true
  rw [case2PortBLookup3]
  decide +kernel
#print axioms case2PortValue8_0_3

theorem case2PortKey8_0_3 : decide (((8,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem3)
#print axioms case2PortKey8_0_3

theorem case2PortValue8_0_4 : case2RowOk ((8,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry4.1)
    (case2LookupBlock case2BlockCache 8) = 0) = true
  rw [case2PortBLookup4]
  decide +kernel
#print axioms case2PortValue8_0_4

theorem case2PortKey8_0_4 : decide (((8,⟨1,0,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem4)
#print axioms case2PortKey8_0_4

theorem case2PortValue8_0_5 : case2RowOk ((8,⟨1,0,1,1,5,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry5.1)
    (case2LookupBlock case2BlockCache 8) = 0) = true
  rw [case2PortBLookup5]
  decide +kernel
#print axioms case2PortValue8_0_5

theorem case2PortKey8_0_5 : decide (((8,⟨1,0,1,1,5,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem5)
#print axioms case2PortKey8_0_5

theorem case2PortValue8_0_6 : case2RowOk ((8,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry9.1)
    (case2LookupBlock case2BlockCache 8) = 0) = true
  rw [case2PortBLookup9]
  decide +kernel
#print axioms case2PortValue8_0_6

theorem case2PortKey8_0_6 : decide (((8,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem9)
#print axioms case2PortKey8_0_6

theorem case2PortValue8_0_7 : case2RowOk ((8,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry10.1)
    (case2LookupBlock case2BlockCache 8) = 0) = true
  rw [case2PortBLookup10]
  decide +kernel
#print axioms case2PortValue8_0_7

theorem case2PortKey8_0_7 : decide (((8,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem10)
#print axioms case2PortKey8_0_7

theorem case2PortValues8Part0 : case2R8Part0.all case2RowOk = true := by
  simp only [case2R8Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue8_0_0, case2PortValue8_0_1, case2PortValue8_0_2, case2PortValue8_0_3, case2PortValue8_0_4, case2PortValue8_0_5, case2PortValue8_0_6, case2PortValue8_0_7]
#print axioms case2PortValues8Part0

theorem case2PortKeys8Part0 : case2R8Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R8Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey8_0_0, case2PortKey8_0_1, case2PortKey8_0_2, case2PortKey8_0_3, case2PortKey8_0_4, case2PortKey8_0_5, case2PortKey8_0_6, case2PortKey8_0_7, True.intro⟩
#print axioms case2PortKeys8Part0

theorem case2PortValue8_1_0 : case2RowOk ((8,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry11.1)
    (case2LookupBlock case2BlockCache 8) = 0) = true
  rw [case2PortBLookup11]
  decide +kernel
#print axioms case2PortValue8_1_0

theorem case2PortKey8_1_0 : decide (((8,⟨1,0,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem11)
#print axioms case2PortKey8_1_0

theorem case2PortValue8_1_1 : case2RowOk ((8,⟨1,0,1,1,3,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry12.1)
    (case2LookupBlock case2BlockCache 8) = 0) = true
  rw [case2PortBLookup12]
  decide +kernel
#print axioms case2PortValue8_1_1

theorem case2PortKey8_1_1 : decide (((8,⟨1,0,1,1,3,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem12)
#print axioms case2PortKey8_1_1

theorem case2PortValue8_1_2 : case2RowOk ((8,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry16.1)
    (case2LookupBlock case2BlockCache 8) = 0) = true
  rw [case2PortBLookup16]
  decide +kernel
#print axioms case2PortValue8_1_2

theorem case2PortKey8_1_2 : decide (((8,⟨1,0,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem16)
#print axioms case2PortKey8_1_2

theorem case2PortValue8_1_3 : case2RowOk ((8,⟨1,0,1,1,1,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry17.1)
    (case2LookupBlock case2BlockCache 8) = 0) = true
  rw [case2PortBLookup17]
  decide +kernel
#print axioms case2PortValue8_1_3

theorem case2PortKey8_1_3 : decide (((8,⟨1,0,1,1,1,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem17)
#print axioms case2PortKey8_1_3

theorem case2PortValue8_1_4 : case2RowOk ((8,⟨1,0,2,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry35.1)
    (case2LookupBlock case2BlockCache 8) = 0) = true
  rw [case2PortBLookup35]
  decide +kernel
#print axioms case2PortValue8_1_4

theorem case2PortKey8_1_4 : decide (((8,⟨1,0,2,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem35)
#print axioms case2PortKey8_1_4

theorem case2PortValue8_1_5 : case2RowOk ((8,⟨1,0,2,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry36.1)
    (case2LookupBlock case2BlockCache 8) = 0) = true
  rw [case2PortBLookup36]
  decide +kernel
#print axioms case2PortValue8_1_5

theorem case2PortKey8_1_5 : decide (((8,⟨1,0,2,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem36)
#print axioms case2PortKey8_1_5

theorem case2PortValue8_1_6 : case2RowOk ((8,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry51.1)
    (case2LookupBlock case2BlockCache 8) = 0) = true
  rw [case2PortBLookup51]
  decide +kernel
#print axioms case2PortValue8_1_6

theorem case2PortKey8_1_6 : decide (((8,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey8_1_6

theorem case2PortValue8_1_7 : case2RowOk ((8,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry52.1)
    (case2LookupBlock case2BlockCache 8) = 0) = true
  rw [case2PortBLookup52]
  decide +kernel
#print axioms case2PortValue8_1_7

theorem case2PortKey8_1_7 : decide (((8,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey8_1_7

theorem case2PortValues8Part1 : case2R8Part1.all case2RowOk = true := by
  simp only [case2R8Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue8_1_0, case2PortValue8_1_1, case2PortValue8_1_2, case2PortValue8_1_3, case2PortValue8_1_4, case2PortValue8_1_5, case2PortValue8_1_6, case2PortValue8_1_7]
#print axioms case2PortValues8Part1

theorem case2PortKeys8Part1 : case2R8Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R8Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey8_1_0, case2PortKey8_1_1, case2PortKey8_1_2, case2PortKey8_1_3, case2PortKey8_1_4, case2PortKey8_1_5, case2PortKey8_1_6, case2PortKey8_1_7, True.intro⟩
#print axioms case2PortKeys8Part1

theorem case2PortValue8_2_0 : case2RowOk ((8,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry53.1)
    (case2LookupBlock case2BlockCache 8) = 0) = true
  rw [case2PortBLookup53]
  decide +kernel
#print axioms case2PortValue8_2_0

theorem case2PortKey8_2_0 : decide (((8,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey8_2_0

theorem case2PortValue8_2_1 : case2RowOk ((8,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry54.1)
    (case2LookupBlock case2BlockCache 8) = 0) = true
  rw [case2PortBLookup54]
  decide +kernel
#print axioms case2PortValue8_2_1

theorem case2PortKey8_2_1 : decide (((8,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey8_2_1

theorem case2PortValues8Part2 : case2R8Part2.all case2RowOk = true := by
  simp only [case2R8Part2, List.all_cons, List.all_nil, Bool.true_and, case2PortValue8_2_0, case2PortValue8_2_1]
#print axioms case2PortValues8Part2

theorem case2PortKeys8Part2 : case2R8Part2.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R8Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey8_2_0, case2PortKey8_2_1, True.intro⟩
#print axioms case2PortKeys8Part2

theorem case2PortValues8 : case2R8.all case2RowOk = true := by
  simp only [case2R8, List.all_append, Bool.true_and, case2PortValues8Part0, case2PortValues8Part1, case2PortValues8Part2]
#print axioms case2PortValues8

theorem case2PortKeys8 : case2R8.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R8, List.all_append, Bool.true_and, case2PortKeys8Part0, case2PortKeys8Part1, case2PortKeys8Part2]
#print axioms case2PortKeys8

end Conjectures.Erdos.P931.FourThree
