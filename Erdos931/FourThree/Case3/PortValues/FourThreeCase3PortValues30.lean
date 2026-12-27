module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue30_0_0 : case3RowOk ((30,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry0.1)
    (case3LookupBlock case3BlockCache 30) = 0) = true
  rw [case3PortBLookup0]
  decide +kernel
#print axioms case3PortValue30_0_0

theorem case3PortKey30_0_0 : decide (((30,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey30_0_0

theorem case3PortValue30_0_1 : case3RowOk ((30,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry1.1)
    (case3LookupBlock case3BlockCache 30) = 0) = true
  rw [case3PortBLookup1]
  decide +kernel
#print axioms case3PortValue30_0_1

theorem case3PortKey30_0_1 : decide (((30,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey30_0_1

theorem case3PortValue30_0_2 : case3RowOk ((30,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry2.1)
    (case3LookupBlock case3BlockCache 30) = 0) = true
  rw [case3PortBLookup2]
  decide +kernel
#print axioms case3PortValue30_0_2

theorem case3PortKey30_0_2 : decide (((30,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey30_0_2

theorem case3PortValue30_0_3 : case3RowOk ((30,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry3.1)
    (case3LookupBlock case3BlockCache 30) = 0) = true
  rw [case3PortBLookup3]
  decide +kernel
#print axioms case3PortValue30_0_3

theorem case3PortKey30_0_3 : decide (((30,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey30_0_3

theorem case3PortValue30_0_4 : case3RowOk ((30,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry4.1)
    (case3LookupBlock case3BlockCache 30) = 0) = true
  rw [case3PortBLookup4]
  decide +kernel
#print axioms case3PortValue30_0_4

theorem case3PortKey30_0_4 : decide (((30,⟨1,0,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem4)
#print axioms case3PortKey30_0_4

theorem case3PortValue30_0_5 : case3RowOk ((30,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry5.1)
    (case3LookupBlock case3BlockCache 30) = 0) = true
  rw [case3PortBLookup5]
  decide +kernel
#print axioms case3PortValue30_0_5

theorem case3PortKey30_0_5 : decide (((30,⟨1,0,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem5)
#print axioms case3PortKey30_0_5

theorem case3PortValue30_0_6 : case3RowOk ((30,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry11.1)
    (case3LookupBlock case3BlockCache 30) = 0) = true
  rw [case3PortBLookup11]
  decide +kernel
#print axioms case3PortValue30_0_6

theorem case3PortKey30_0_6 : decide (((30,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey30_0_6

theorem case3PortValue30_0_7 : case3RowOk ((30,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry12.1)
    (case3LookupBlock case3BlockCache 30) = 0) = true
  rw [case3PortBLookup12]
  decide +kernel
#print axioms case3PortValue30_0_7

theorem case3PortKey30_0_7 : decide (((30,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey30_0_7

theorem case3PortValues30Part0 : case3R30Part0.all case3RowOk = true := by
  simp only [case3R30Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue30_0_0, case3PortValue30_0_1, case3PortValue30_0_2, case3PortValue30_0_3, case3PortValue30_0_4, case3PortValue30_0_5, case3PortValue30_0_6, case3PortValue30_0_7]
#print axioms case3PortValues30Part0

theorem case3PortKeys30Part0 : case3R30Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R30Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey30_0_0, case3PortKey30_0_1, case3PortKey30_0_2, case3PortKey30_0_3, case3PortKey30_0_4, case3PortKey30_0_5, case3PortKey30_0_6, case3PortKey30_0_7, True.intro⟩
#print axioms case3PortKeys30Part0

theorem case3PortValue30_1_0 : case3RowOk ((30,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry13.1)
    (case3LookupBlock case3BlockCache 30) = 0) = true
  rw [case3PortBLookup13]
  decide +kernel
#print axioms case3PortValue30_1_0

theorem case3PortKey30_1_0 : decide (((30,⟨1,0,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem13)
#print axioms case3PortKey30_1_0

theorem case3PortValue30_1_1 : case3RowOk ((30,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry14.1)
    (case3LookupBlock case3BlockCache 30) = 0) = true
  rw [case3PortBLookup14]
  decide +kernel
#print axioms case3PortValue30_1_1

theorem case3PortKey30_1_1 : decide (((30,⟨1,0,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem14)
#print axioms case3PortKey30_1_1

theorem case3PortValue30_1_2 : case3RowOk ((30,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry20.1)
    (case3LookupBlock case3BlockCache 30) = 0) = true
  rw [case3PortBLookup20]
  decide +kernel
#print axioms case3PortValue30_1_2

theorem case3PortKey30_1_2 : decide (((30,⟨1,0,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem20)
#print axioms case3PortKey30_1_2

theorem case3PortValue30_1_3 : case3RowOk ((30,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry21.1)
    (case3LookupBlock case3BlockCache 30) = 0) = true
  rw [case3PortBLookup21]
  decide +kernel
#print axioms case3PortValue30_1_3

theorem case3PortKey30_1_3 : decide (((30,⟨1,0,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem21)
#print axioms case3PortKey30_1_3

theorem case3PortValue30_1_4 : case3RowOk ((30,⟨1,0,1,2,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry36.1)
    (case3LookupBlock case3BlockCache 30) = 0) = true
  rw [case3PortBLookup36]
  decide +kernel
#print axioms case3PortValue30_1_4

theorem case3PortKey30_1_4 : decide (((30,⟨1,0,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem36)
#print axioms case3PortKey30_1_4

theorem case3PortValue30_1_5 : case3RowOk ((30,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 30) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue30_1_5

theorem case3PortKey30_1_5 : decide (((30,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey30_1_5

theorem case3PortValues30Part1 : case3R30Part1.all case3RowOk = true := by
  simp only [case3R30Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue30_1_0, case3PortValue30_1_1, case3PortValue30_1_2, case3PortValue30_1_3, case3PortValue30_1_4, case3PortValue30_1_5]
#print axioms case3PortValues30Part1

theorem case3PortKeys30Part1 : case3R30Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R30Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey30_1_0, case3PortKey30_1_1, case3PortKey30_1_2, case3PortKey30_1_3, case3PortKey30_1_4, case3PortKey30_1_5, True.intro⟩
#print axioms case3PortKeys30Part1

theorem case3PortValues30 : case3R30.all case3RowOk = true := by
  simp only [case3R30, List.all_append, Bool.true_and, case3PortValues30Part0, case3PortValues30Part1]
#print axioms case3PortValues30

theorem case3PortKeys30 : case3R30.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R30, List.all_append, Bool.true_and, case3PortKeys30Part0, case3PortKeys30Part1]
#print axioms case3PortKeys30

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue31_0_0 : case3RowOk ((31,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry0.1)
    (case3LookupBlock case3BlockCache 31) = 0) = true
  rw [case3PortBLookup0]
  decide +kernel
#print axioms case3PortValue31_0_0

theorem case3PortKey31_0_0 : decide (((31,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey31_0_0

theorem case3PortValue31_0_1 : case3RowOk ((31,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry1.1)
    (case3LookupBlock case3BlockCache 31) = 0) = true
  rw [case3PortBLookup1]
  decide +kernel
#print axioms case3PortValue31_0_1

theorem case3PortKey31_0_1 : decide (((31,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey31_0_1

theorem case3PortValue31_0_2 : case3RowOk ((31,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry2.1)
    (case3LookupBlock case3BlockCache 31) = 0) = true
  rw [case3PortBLookup2]
  decide +kernel
#print axioms case3PortValue31_0_2

theorem case3PortKey31_0_2 : decide (((31,⟨1,0,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem2)
#print axioms case3PortKey31_0_2

theorem case3PortValue31_0_3 : case3RowOk ((31,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry3.1)
    (case3LookupBlock case3BlockCache 31) = 0) = true
  rw [case3PortBLookup3]
  decide +kernel
#print axioms case3PortValue31_0_3

theorem case3PortKey31_0_3 : decide (((31,⟨1,0,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem3)
#print axioms case3PortKey31_0_3

theorem case3PortValue31_0_4 : case3RowOk ((31,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry11.1)
    (case3LookupBlock case3BlockCache 31) = 0) = true
  rw [case3PortBLookup11]
  decide +kernel
#print axioms case3PortValue31_0_4

theorem case3PortKey31_0_4 : decide (((31,⟨1,0,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem11)
#print axioms case3PortKey31_0_4

theorem case3PortValue31_0_5 : case3RowOk ((31,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry12.1)
    (case3LookupBlock case3BlockCache 31) = 0) = true
  rw [case3PortBLookup12]
  decide +kernel
#print axioms case3PortValue31_0_5

theorem case3PortKey31_0_5 : decide (((31,⟨1,0,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem12)
#print axioms case3PortKey31_0_5

theorem case3PortValue31_0_6 : case3RowOk ((31,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 31) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue31_0_6

theorem case3PortKey31_0_6 : decide (((31,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey31_0_6

theorem case3PortValue31_0_7 : case3RowOk ((31,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry70.1)
    (case3LookupBlock case3BlockCache 31) = 0) = true
  rw [case3PortBLookup70]
  decide +kernel
#print axioms case3PortValue31_0_7

theorem case3PortKey31_0_7 : decide (((31,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey31_0_7

theorem case3PortValues31Part0 : case3R31Part0.all case3RowOk = true := by
  simp only [case3R31Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue31_0_0, case3PortValue31_0_1, case3PortValue31_0_2, case3PortValue31_0_3, case3PortValue31_0_4, case3PortValue31_0_5, case3PortValue31_0_6, case3PortValue31_0_7]
#print axioms case3PortValues31Part0

theorem case3PortKeys31Part0 : case3R31Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R31Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey31_0_0, case3PortKey31_0_1, case3PortKey31_0_2, case3PortKey31_0_3, case3PortKey31_0_4, case3PortKey31_0_5, case3PortKey31_0_6, case3PortKey31_0_7, True.intro⟩
#print axioms case3PortKeys31Part0

theorem case3PortValues31 : case3R31.all case3RowOk = true := case3PortValues31Part0
#print axioms case3PortValues31

theorem case3PortKeys31 : case3R31.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys31Part0
#print axioms case3PortKeys31

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue32_0_0 : case3RowOk ((32,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry0.1)
    (case3LookupBlock case3BlockCache 32) = 0) = true
  rw [case3PortBLookup0]
  decide +kernel
#print axioms case3PortValue32_0_0

theorem case3PortKey32_0_0 : decide (((32,⟨1,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem0)
#print axioms case3PortKey32_0_0

theorem case3PortValue32_0_1 : case3RowOk ((32,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry1.1)
    (case3LookupBlock case3BlockCache 32) = 0) = true
  rw [case3PortBLookup1]
  decide +kernel
#print axioms case3PortValue32_0_1

theorem case3PortKey32_0_1 : decide (((32,⟨1,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem1)
#print axioms case3PortKey32_0_1

theorem case3PortValue32_0_2 : case3RowOk ((32,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 32) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue32_0_2

theorem case3PortKey32_0_2 : decide (((32,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey32_0_2

theorem case3PortValue32_0_3 : case3RowOk ((32,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry70.1)
    (case3LookupBlock case3BlockCache 32) = 0) = true
  rw [case3PortBLookup70]
  decide +kernel
#print axioms case3PortValue32_0_3

theorem case3PortKey32_0_3 : decide (((32,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey32_0_3

theorem case3PortValue32_0_4 : case3RowOk ((32,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry71.1)
    (case3LookupBlock case3BlockCache 32) = 0) = true
  rw [case3PortBLookup71]
  decide +kernel
#print axioms case3PortValue32_0_4

theorem case3PortKey32_0_4 : decide (((32,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey32_0_4

theorem case3PortValue32_0_5 : case3RowOk ((32,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry75.1)
    (case3LookupBlock case3BlockCache 32) = 0) = true
  rw [case3PortBLookup75]
  decide +kernel
#print axioms case3PortValue32_0_5

theorem case3PortKey32_0_5 : decide (((32,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey32_0_5

theorem case3PortValues32Part0 : case3R32Part0.all case3RowOk = true := by
  simp only [case3R32Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue32_0_0, case3PortValue32_0_1, case3PortValue32_0_2, case3PortValue32_0_3, case3PortValue32_0_4, case3PortValue32_0_5]
#print axioms case3PortValues32Part0

theorem case3PortKeys32Part0 : case3R32Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R32Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey32_0_0, case3PortKey32_0_1, case3PortKey32_0_2, case3PortKey32_0_3, case3PortKey32_0_4, case3PortKey32_0_5, True.intro⟩
#print axioms case3PortKeys32Part0

theorem case3PortValues32 : case3R32.all case3RowOk = true := case3PortValues32Part0
#print axioms case3PortValues32

theorem case3PortKeys32 : case3R32.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys32Part0
#print axioms case3PortKeys32

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue33_0_0 : case3RowOk ((33,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 33) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue33_0_0

theorem case3PortKey33_0_0 : decide (((33,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey33_0_0

theorem case3PortValue33_0_1 : case3RowOk ((33,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry70.1)
    (case3LookupBlock case3BlockCache 33) = 0) = true
  rw [case3PortBLookup70]
  decide +kernel
#print axioms case3PortValue33_0_1

theorem case3PortKey33_0_1 : decide (((33,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey33_0_1

theorem case3PortValue33_0_2 : case3RowOk ((33,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry71.1)
    (case3LookupBlock case3BlockCache 33) = 0) = true
  rw [case3PortBLookup71]
  decide +kernel
#print axioms case3PortValue33_0_2

theorem case3PortKey33_0_2 : decide (((33,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey33_0_2

theorem case3PortValue33_0_3 : case3RowOk ((33,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry72.1)
    (case3LookupBlock case3BlockCache 33) = 0) = true
  rw [case3PortBLookup72]
  decide +kernel
#print axioms case3PortValue33_0_3

theorem case3PortKey33_0_3 : decide (((33,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey33_0_3

theorem case3PortValue33_0_4 : case3RowOk ((33,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry75.1)
    (case3LookupBlock case3BlockCache 33) = 0) = true
  rw [case3PortBLookup75]
  decide +kernel
#print axioms case3PortValue33_0_4

theorem case3PortKey33_0_4 : decide (((33,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey33_0_4

theorem case3PortValue33_0_5 : case3RowOk ((33,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry76.1)
    (case3LookupBlock case3BlockCache 33) = 0) = true
  rw [case3PortBLookup76]
  decide +kernel
#print axioms case3PortValue33_0_5

theorem case3PortKey33_0_5 : decide (((33,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey33_0_5

theorem case3PortValues33Part0 : case3R33Part0.all case3RowOk = true := by
  simp only [case3R33Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue33_0_0, case3PortValue33_0_1, case3PortValue33_0_2, case3PortValue33_0_3, case3PortValue33_0_4, case3PortValue33_0_5]
#print axioms case3PortValues33Part0

theorem case3PortKeys33Part0 : case3R33Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R33Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey33_0_0, case3PortKey33_0_1, case3PortKey33_0_2, case3PortKey33_0_3, case3PortKey33_0_4, case3PortKey33_0_5, True.intro⟩
#print axioms case3PortKeys33Part0

theorem case3PortValues33 : case3R33.all case3RowOk = true := case3PortValues33Part0
#print axioms case3PortValues33

theorem case3PortKeys33 : case3R33.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys33Part0
#print axioms case3PortKeys33

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue34_0_0 : case3RowOk ((34,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 34) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue34_0_0

theorem case3PortKey34_0_0 : decide (((34,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey34_0_0

theorem case3PortValue34_0_1 : case3RowOk ((34,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry70.1)
    (case3LookupBlock case3BlockCache 34) = 0) = true
  rw [case3PortBLookup70]
  decide +kernel
#print axioms case3PortValue34_0_1

theorem case3PortKey34_0_1 : decide (((34,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey34_0_1

theorem case3PortValue34_0_2 : case3RowOk ((34,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry71.1)
    (case3LookupBlock case3BlockCache 34) = 0) = true
  rw [case3PortBLookup71]
  decide +kernel
#print axioms case3PortValue34_0_2

theorem case3PortKey34_0_2 : decide (((34,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey34_0_2

theorem case3PortValue34_0_3 : case3RowOk ((34,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry72.1)
    (case3LookupBlock case3BlockCache 34) = 0) = true
  rw [case3PortBLookup72]
  decide +kernel
#print axioms case3PortValue34_0_3

theorem case3PortKey34_0_3 : decide (((34,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey34_0_3

theorem case3PortValue34_0_4 : case3RowOk ((34,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry73.1)
    (case3LookupBlock case3BlockCache 34) = 0) = true
  rw [case3PortBLookup73]
  decide +kernel
#print axioms case3PortValue34_0_4

theorem case3PortKey34_0_4 : decide (((34,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey34_0_4

theorem case3PortValue34_0_5 : case3RowOk ((34,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry75.1)
    (case3LookupBlock case3BlockCache 34) = 0) = true
  rw [case3PortBLookup75]
  decide +kernel
#print axioms case3PortValue34_0_5

theorem case3PortKey34_0_5 : decide (((34,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey34_0_5

theorem case3PortValue34_0_6 : case3RowOk ((34,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry76.1)
    (case3LookupBlock case3BlockCache 34) = 0) = true
  rw [case3PortBLookup76]
  decide +kernel
#print axioms case3PortValue34_0_6

theorem case3PortKey34_0_6 : decide (((34,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey34_0_6

theorem case3PortValue34_0_7 : case3RowOk ((34,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry77.1)
    (case3LookupBlock case3BlockCache 34) = 0) = true
  rw [case3PortBLookup77]
  decide +kernel
#print axioms case3PortValue34_0_7

theorem case3PortKey34_0_7 : decide (((34,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey34_0_7

theorem case3PortValues34Part0 : case3R34Part0.all case3RowOk = true := by
  simp only [case3R34Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue34_0_0, case3PortValue34_0_1, case3PortValue34_0_2, case3PortValue34_0_3, case3PortValue34_0_4, case3PortValue34_0_5, case3PortValue34_0_6, case3PortValue34_0_7]
#print axioms case3PortValues34Part0

theorem case3PortKeys34Part0 : case3R34Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R34Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey34_0_0, case3PortKey34_0_1, case3PortKey34_0_2, case3PortKey34_0_3, case3PortKey34_0_4, case3PortKey34_0_5, case3PortKey34_0_6, case3PortKey34_0_7, True.intro⟩
#print axioms case3PortKeys34Part0

theorem case3PortValue34_1_0 : case3RowOk ((34,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry79.1)
    (case3LookupBlock case3BlockCache 34) = 0) = true
  rw [case3PortBLookup79]
  decide +kernel
#print axioms case3PortValue34_1_0

theorem case3PortKey34_1_0 : decide (((34,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey34_1_0

theorem case3PortValues34Part1 : case3R34Part1.all case3RowOk = true := by
  simp only [case3R34Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue34_1_0]
#print axioms case3PortValues34Part1

theorem case3PortKeys34Part1 : case3R34Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R34Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey34_1_0, True.intro⟩
#print axioms case3PortKeys34Part1

theorem case3PortValues34 : case3R34.all case3RowOk = true := by
  simp only [case3R34, List.all_append, Bool.true_and, case3PortValues34Part0, case3PortValues34Part1]
#print axioms case3PortValues34

theorem case3PortKeys34 : case3R34.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R34, List.all_append, Bool.true_and, case3PortKeys34Part0, case3PortKeys34Part1]
#print axioms case3PortKeys34

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValue35_0_0 : case3RowOk ((35,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry69.1)
    (case3LookupBlock case3BlockCache 35) = 0) = true
  rw [case3PortBLookup69]
  decide +kernel
#print axioms case3PortValue35_0_0

theorem case3PortKey35_0_0 : decide (((35,⟨1,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem69)
#print axioms case3PortKey35_0_0

theorem case3PortValue35_0_1 : case3RowOk ((35,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry70.1)
    (case3LookupBlock case3BlockCache 35) = 0) = true
  rw [case3PortBLookup70]
  decide +kernel
#print axioms case3PortValue35_0_1

theorem case3PortKey35_0_1 : decide (((35,⟨1,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem70)
#print axioms case3PortKey35_0_1

theorem case3PortValue35_0_2 : case3RowOk ((35,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry71.1)
    (case3LookupBlock case3BlockCache 35) = 0) = true
  rw [case3PortBLookup71]
  decide +kernel
#print axioms case3PortValue35_0_2

theorem case3PortKey35_0_2 : decide (((35,⟨1,1,1,1,2,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem71)
#print axioms case3PortKey35_0_2

theorem case3PortValue35_0_3 : case3RowOk ((35,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry72.1)
    (case3LookupBlock case3BlockCache 35) = 0) = true
  rw [case3PortBLookup72]
  decide +kernel
#print axioms case3PortValue35_0_3

theorem case3PortKey35_0_3 : decide (((35,⟨1,1,1,1,3,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem72)
#print axioms case3PortKey35_0_3

theorem case3PortValue35_0_4 : case3RowOk ((35,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry73.1)
    (case3LookupBlock case3BlockCache 35) = 0) = true
  rw [case3PortBLookup73]
  decide +kernel
#print axioms case3PortValue35_0_4

theorem case3PortKey35_0_4 : decide (((35,⟨1,1,1,1,4,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem73)
#print axioms case3PortKey35_0_4

theorem case3PortValue35_0_5 : case3RowOk ((35,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry74.1)
    (case3LookupBlock case3BlockCache 35) = 0) = true
  rw [case3PortBLookup74]
  decide +kernel
#print axioms case3PortValue35_0_5

theorem case3PortKey35_0_5 : decide (((35,⟨1,1,1,1,5,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem74)
#print axioms case3PortKey35_0_5

theorem case3PortValue35_0_6 : case3RowOk ((35,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry75.1)
    (case3LookupBlock case3BlockCache 35) = 0) = true
  rw [case3PortBLookup75]
  decide +kernel
#print axioms case3PortValue35_0_6

theorem case3PortKey35_0_6 : decide (((35,⟨1,1,1,1,0,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem75)
#print axioms case3PortKey35_0_6

theorem case3PortValue35_0_7 : case3RowOk ((35,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry76.1)
    (case3LookupBlock case3BlockCache 35) = 0) = true
  rw [case3PortBLookup76]
  decide +kernel
#print axioms case3PortValue35_0_7

theorem case3PortKey35_0_7 : decide (((35,⟨1,1,1,1,1,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem76)
#print axioms case3PortKey35_0_7

theorem case3PortValues35Part0 : case3R35Part0.all case3RowOk = true := by
  simp only [case3R35Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue35_0_0, case3PortValue35_0_1, case3PortValue35_0_2, case3PortValue35_0_3, case3PortValue35_0_4, case3PortValue35_0_5, case3PortValue35_0_6, case3PortValue35_0_7]
#print axioms case3PortValues35Part0

theorem case3PortKeys35Part0 : case3R35Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R35Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey35_0_0, case3PortKey35_0_1, case3PortKey35_0_2, case3PortKey35_0_3, case3PortKey35_0_4, case3PortKey35_0_5, case3PortKey35_0_6, case3PortKey35_0_7, True.intro⟩
#print axioms case3PortKeys35Part0

theorem case3PortValue35_1_0 : case3RowOk ((35,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry77.1)
    (case3LookupBlock case3BlockCache 35) = 0) = true
  rw [case3PortBLookup77]
  decide +kernel
#print axioms case3PortValue35_1_0

theorem case3PortKey35_1_0 : decide (((35,⟨1,1,1,1,2,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem77)
#print axioms case3PortKey35_1_0

theorem case3PortValue35_1_1 : case3RowOk ((35,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry78.1)
    (case3LookupBlock case3BlockCache 35) = 0) = true
  rw [case3PortBLookup78]
  decide +kernel
#print axioms case3PortValue35_1_1

theorem case3PortKey35_1_1 : decide (((35,⟨1,1,1,1,3,1⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem78)
#print axioms case3PortKey35_1_1

theorem case3PortValue35_1_2 : case3RowOk ((35,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry79.1)
    (case3LookupBlock case3BlockCache 35) = 0) = true
  rw [case3PortBLookup79]
  decide +kernel
#print axioms case3PortValue35_1_2

theorem case3PortKey35_1_2 : decide (((35,⟨1,1,1,1,0,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem79)
#print axioms case3PortKey35_1_2

theorem case3PortValue35_1_3 : case3RowOk ((35,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry80.1)
    (case3LookupBlock case3BlockCache 35) = 0) = true
  rw [case3PortBLookup80]
  decide +kernel
#print axioms case3PortValue35_1_3

theorem case3PortKey35_1_3 : decide (((35,⟨1,1,1,1,1,2⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem80)
#print axioms case3PortKey35_1_3

theorem case3PortValue35_1_4 : case3RowOk ((35,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey) = true := by
  change decide (case3BValue (case3LookupB case3BTable case3BEntry100.1)
    (case3LookupBlock case3BlockCache 35) = 0) = true
  rw [case3PortBLookup100]
  decide +kernel
#print axioms case3PortValue35_1_4

theorem case3PortKey35_1_4 : decide (((35,⟨1,1,1,2,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem100)
#print axioms case3PortKey35_1_4

theorem case3PortValues35Part1 : case3R35Part1.all case3RowOk = true := by
  simp only [case3R35Part1, List.all_cons, List.all_nil, Bool.true_and, case3PortValue35_1_0, case3PortValue35_1_1, case3PortValue35_1_2, case3PortValue35_1_3, case3PortValue35_1_4]
#print axioms case3PortValues35Part1

theorem case3PortKeys35Part1 : case3R35Part1.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R35Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey35_1_0, case3PortKey35_1_1, case3PortKey35_1_2, case3PortKey35_1_3, case3PortKey35_1_4, True.intro⟩
#print axioms case3PortKeys35Part1

theorem case3PortValues35 : case3R35.all case3RowOk = true := by
  simp only [case3R35, List.all_append, Bool.true_and, case3PortValues35Part0, case3PortValues35Part1]
#print axioms case3PortValues35

theorem case3PortKeys35 : case3R35.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R35, List.all_append, Bool.true_and, case3PortKeys35Part0, case3PortKeys35Part1]
#print axioms case3PortKeys35

end Conjectures.Erdos.P931.FourThree
