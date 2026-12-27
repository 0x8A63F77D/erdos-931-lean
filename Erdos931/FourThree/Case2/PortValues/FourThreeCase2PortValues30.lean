module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue30_0_0 : case2RowOk ((30,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry0.1)
    (case2LookupBlock case2BlockCache 30) = 0) = true
  rw [case2PortBLookup0]
  decide +kernel
#print axioms case2PortValue30_0_0

theorem case2PortKey30_0_0 : decide (((30,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey30_0_0

theorem case2PortValue30_0_1 : case2RowOk ((30,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry51.1)
    (case2LookupBlock case2BlockCache 30) = 0) = true
  rw [case2PortBLookup51]
  decide +kernel
#print axioms case2PortValue30_0_1

theorem case2PortKey30_0_1 : decide (((30,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey30_0_1

theorem case2PortValues30Part0 : case2R30Part0.all case2RowOk = true := by
  simp only [case2R30Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue30_0_0, case2PortValue30_0_1]
#print axioms case2PortValues30Part0

theorem case2PortKeys30Part0 : case2R30Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R30Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey30_0_0, case2PortKey30_0_1, True.intro⟩
#print axioms case2PortKeys30Part0

theorem case2PortValues30 : case2R30.all case2RowOk = true := case2PortValues30Part0
#print axioms case2PortValues30

theorem case2PortKeys30 : case2R30.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys30Part0
#print axioms case2PortKeys30

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue31_0_0 : case2RowOk ((31,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry51.1)
    (case2LookupBlock case2BlockCache 31) = 0) = true
  rw [case2PortBLookup51]
  decide +kernel
#print axioms case2PortValue31_0_0

theorem case2PortKey31_0_0 : decide (((31,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey31_0_0

theorem case2PortValue31_0_1 : case2RowOk ((31,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry52.1)
    (case2LookupBlock case2BlockCache 31) = 0) = true
  rw [case2PortBLookup52]
  decide +kernel
#print axioms case2PortValue31_0_1

theorem case2PortKey31_0_1 : decide (((31,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey31_0_1

theorem case2PortValues31Part0 : case2R31Part0.all case2RowOk = true := by
  simp only [case2R31Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue31_0_0, case2PortValue31_0_1]
#print axioms case2PortValues31Part0

theorem case2PortKeys31Part0 : case2R31Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R31Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey31_0_0, case2PortKey31_0_1, True.intro⟩
#print axioms case2PortKeys31Part0

theorem case2PortValues31 : case2R31.all case2RowOk = true := case2PortValues31Part0
#print axioms case2PortValues31

theorem case2PortKeys31 : case2R31.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys31Part0
#print axioms case2PortKeys31

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue32_0_0 : case2RowOk ((32,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry51.1)
    (case2LookupBlock case2BlockCache 32) = 0) = true
  rw [case2PortBLookup51]
  decide +kernel
#print axioms case2PortValue32_0_0

theorem case2PortKey32_0_0 : decide (((32,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey32_0_0

theorem case2PortValue32_0_1 : case2RowOk ((32,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry52.1)
    (case2LookupBlock case2BlockCache 32) = 0) = true
  rw [case2PortBLookup52]
  decide +kernel
#print axioms case2PortValue32_0_1

theorem case2PortKey32_0_1 : decide (((32,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey32_0_1

theorem case2PortValue32_0_2 : case2RowOk ((32,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry53.1)
    (case2LookupBlock case2BlockCache 32) = 0) = true
  rw [case2PortBLookup53]
  decide +kernel
#print axioms case2PortValue32_0_2

theorem case2PortKey32_0_2 : decide (((32,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey32_0_2

theorem case2PortValue32_0_3 : case2RowOk ((32,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry54.1)
    (case2LookupBlock case2BlockCache 32) = 0) = true
  rw [case2PortBLookup54]
  decide +kernel
#print axioms case2PortValue32_0_3

theorem case2PortKey32_0_3 : decide (((32,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey32_0_3

theorem case2PortValues32Part0 : case2R32Part0.all case2RowOk = true := by
  simp only [case2R32Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue32_0_0, case2PortValue32_0_1, case2PortValue32_0_2, case2PortValue32_0_3]
#print axioms case2PortValues32Part0

theorem case2PortKeys32Part0 : case2R32Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R32Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey32_0_0, case2PortKey32_0_1, case2PortKey32_0_2, case2PortKey32_0_3, True.intro⟩
#print axioms case2PortKeys32Part0

theorem case2PortValues32 : case2R32.all case2RowOk = true := case2PortValues32Part0
#print axioms case2PortValues32

theorem case2PortKeys32 : case2R32.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys32Part0
#print axioms case2PortKeys32

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue33_0_0 : case2RowOk ((33,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry51.1)
    (case2LookupBlock case2BlockCache 33) = 0) = true
  rw [case2PortBLookup51]
  decide +kernel
#print axioms case2PortValue33_0_0

theorem case2PortKey33_0_0 : decide (((33,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey33_0_0

theorem case2PortValue33_0_1 : case2RowOk ((33,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry52.1)
    (case2LookupBlock case2BlockCache 33) = 0) = true
  rw [case2PortBLookup52]
  decide +kernel
#print axioms case2PortValue33_0_1

theorem case2PortKey33_0_1 : decide (((33,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey33_0_1

theorem case2PortValue33_0_2 : case2RowOk ((33,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry53.1)
    (case2LookupBlock case2BlockCache 33) = 0) = true
  rw [case2PortBLookup53]
  decide +kernel
#print axioms case2PortValue33_0_2

theorem case2PortKey33_0_2 : decide (((33,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey33_0_2

theorem case2PortValue33_0_3 : case2RowOk ((33,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry55.1)
    (case2LookupBlock case2BlockCache 33) = 0) = true
  rw [case2PortBLookup55]
  decide +kernel
#print axioms case2PortValue33_0_3

theorem case2PortKey33_0_3 : decide (((33,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem55)
#print axioms case2PortKey33_0_3

theorem case2PortValue33_0_4 : case2RowOk ((33,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry54.1)
    (case2LookupBlock case2BlockCache 33) = 0) = true
  rw [case2PortBLookup54]
  decide +kernel
#print axioms case2PortValue33_0_4

theorem case2PortKey33_0_4 : decide (((33,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey33_0_4

theorem case2PortValue33_0_5 : case2RowOk ((33,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry56.1)
    (case2LookupBlock case2BlockCache 33) = 0) = true
  rw [case2PortBLookup56]
  decide +kernel
#print axioms case2PortValue33_0_5

theorem case2PortKey33_0_5 : decide (((33,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem56)
#print axioms case2PortKey33_0_5

theorem case2PortValues33Part0 : case2R33Part0.all case2RowOk = true := by
  simp only [case2R33Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue33_0_0, case2PortValue33_0_1, case2PortValue33_0_2, case2PortValue33_0_3, case2PortValue33_0_4, case2PortValue33_0_5]
#print axioms case2PortValues33Part0

theorem case2PortKeys33Part0 : case2R33Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R33Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey33_0_0, case2PortKey33_0_1, case2PortKey33_0_2, case2PortKey33_0_3, case2PortKey33_0_4, case2PortKey33_0_5, True.intro⟩
#print axioms case2PortKeys33Part0

theorem case2PortValues33 : case2R33.all case2RowOk = true := case2PortValues33Part0
#print axioms case2PortValues33

theorem case2PortKeys33 : case2R33.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys33Part0
#print axioms case2PortKeys33

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue34_0_0 : case2RowOk ((34,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry51.1)
    (case2LookupBlock case2BlockCache 34) = 0) = true
  rw [case2PortBLookup51]
  decide +kernel
#print axioms case2PortValue34_0_0

theorem case2PortKey34_0_0 : decide (((34,⟨1,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem51)
#print axioms case2PortKey34_0_0

theorem case2PortValue34_0_1 : case2RowOk ((34,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry52.1)
    (case2LookupBlock case2BlockCache 34) = 0) = true
  rw [case2PortBLookup52]
  decide +kernel
#print axioms case2PortValue34_0_1

theorem case2PortKey34_0_1 : decide (((34,⟨1,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem52)
#print axioms case2PortKey34_0_1

theorem case2PortValue34_0_2 : case2RowOk ((34,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry53.1)
    (case2LookupBlock case2BlockCache 34) = 0) = true
  rw [case2PortBLookup53]
  decide +kernel
#print axioms case2PortValue34_0_2

theorem case2PortKey34_0_2 : decide (((34,⟨1,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem53)
#print axioms case2PortKey34_0_2

theorem case2PortValue34_0_3 : case2RowOk ((34,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry55.1)
    (case2LookupBlock case2BlockCache 34) = 0) = true
  rw [case2PortBLookup55]
  decide +kernel
#print axioms case2PortValue34_0_3

theorem case2PortKey34_0_3 : decide (((34,⟨1,1,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem55)
#print axioms case2PortKey34_0_3

theorem case2PortValue34_0_4 : case2RowOk ((34,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry58.1)
    (case2LookupBlock case2BlockCache 34) = 0) = true
  rw [case2PortBLookup58]
  decide +kernel
#print axioms case2PortValue34_0_4

theorem case2PortKey34_0_4 : decide (((34,⟨1,1,1,1,4,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem58)
#print axioms case2PortKey34_0_4

theorem case2PortValue34_0_5 : case2RowOk ((34,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry54.1)
    (case2LookupBlock case2BlockCache 34) = 0) = true
  rw [case2PortBLookup54]
  decide +kernel
#print axioms case2PortValue34_0_5

theorem case2PortKey34_0_5 : decide (((34,⟨1,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem54)
#print axioms case2PortKey34_0_5

theorem case2PortValue34_0_6 : case2RowOk ((34,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry56.1)
    (case2LookupBlock case2BlockCache 34) = 0) = true
  rw [case2PortBLookup56]
  decide +kernel
#print axioms case2PortValue34_0_6

theorem case2PortKey34_0_6 : decide (((34,⟨1,1,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem56)
#print axioms case2PortKey34_0_6

theorem case2PortValue34_0_7 : case2RowOk ((34,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry59.1)
    (case2LookupBlock case2BlockCache 34) = 0) = true
  rw [case2PortBLookup59]
  decide +kernel
#print axioms case2PortValue34_0_7

theorem case2PortKey34_0_7 : decide (((34,⟨1,1,1,1,2,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem59)
#print axioms case2PortKey34_0_7

theorem case2PortValues34Part0 : case2R34Part0.all case2RowOk = true := by
  simp only [case2R34Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue34_0_0, case2PortValue34_0_1, case2PortValue34_0_2, case2PortValue34_0_3, case2PortValue34_0_4, case2PortValue34_0_5, case2PortValue34_0_6, case2PortValue34_0_7]
#print axioms case2PortValues34Part0

theorem case2PortKeys34Part0 : case2R34Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R34Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey34_0_0, case2PortKey34_0_1, case2PortKey34_0_2, case2PortKey34_0_3, case2PortKey34_0_4, case2PortKey34_0_5, case2PortKey34_0_6, case2PortKey34_0_7, True.intro⟩
#print axioms case2PortKeys34Part0

theorem case2PortValue34_1_0 : case2RowOk ((34,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry60.1)
    (case2LookupBlock case2BlockCache 34) = 0) = true
  rw [case2PortBLookup60]
  decide +kernel
#print axioms case2PortValue34_1_0

theorem case2PortKey34_1_0 : decide (((34,⟨1,1,1,1,0,2⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem60)
#print axioms case2PortKey34_1_0

theorem case2PortValue34_1_1 : case2RowOk ((34,⟨1,1,1,2,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry71.1)
    (case2LookupBlock case2BlockCache 34) = 0) = true
  rw [case2PortBLookup71]
  decide +kernel
#print axioms case2PortValue34_1_1

theorem case2PortKey34_1_1 : decide (((34,⟨1,1,1,2,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem71)
#print axioms case2PortKey34_1_1

theorem case2PortValues34Part1 : case2R34Part1.all case2RowOk = true := by
  simp only [case2R34Part1, List.all_cons, List.all_nil, Bool.true_and, case2PortValue34_1_0, case2PortValue34_1_1]
#print axioms case2PortValues34Part1

theorem case2PortKeys34Part1 : case2R34Part1.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R34Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey34_1_0, case2PortKey34_1_1, True.intro⟩
#print axioms case2PortKeys34Part1

theorem case2PortValues34 : case2R34.all case2RowOk = true := by
  simp only [case2R34, List.all_append, Bool.true_and, case2PortValues34Part0, case2PortValues34Part1]
#print axioms case2PortValues34

theorem case2PortKeys34 : case2R34.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R34, List.all_append, Bool.true_and, case2PortKeys34Part0, case2PortKeys34Part1]
#print axioms case2PortKeys34

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue35_0_0 : case2RowOk ((35,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry0.1)
    (case2LookupBlock case2BlockCache 35) = 0) = true
  rw [case2PortBLookup0]
  decide +kernel
#print axioms case2PortValue35_0_0

theorem case2PortKey35_0_0 : decide (((35,⟨1,0,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem0)
#print axioms case2PortKey35_0_0

theorem case2PortValue35_0_1 : case2RowOk ((35,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry1.1)
    (case2LookupBlock case2BlockCache 35) = 0) = true
  rw [case2PortBLookup1]
  decide +kernel
#print axioms case2PortValue35_0_1

theorem case2PortKey35_0_1 : decide (((35,⟨1,0,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem1)
#print axioms case2PortKey35_0_1

theorem case2PortValue35_0_2 : case2RowOk ((35,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry2.1)
    (case2LookupBlock case2BlockCache 35) = 0) = true
  rw [case2PortBLookup2]
  decide +kernel
#print axioms case2PortValue35_0_2

theorem case2PortKey35_0_2 : decide (((35,⟨1,0,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem2)
#print axioms case2PortKey35_0_2

theorem case2PortValue35_0_3 : case2RowOk ((35,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry3.1)
    (case2LookupBlock case2BlockCache 35) = 0) = true
  rw [case2PortBLookup3]
  decide +kernel
#print axioms case2PortValue35_0_3

theorem case2PortKey35_0_3 : decide (((35,⟨1,0,1,1,3,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem3)
#print axioms case2PortKey35_0_3

theorem case2PortValue35_0_4 : case2RowOk ((35,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry9.1)
    (case2LookupBlock case2BlockCache 35) = 0) = true
  rw [case2PortBLookup9]
  decide +kernel
#print axioms case2PortValue35_0_4

theorem case2PortKey35_0_4 : decide (((35,⟨1,0,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem9)
#print axioms case2PortKey35_0_4

theorem case2PortValue35_0_5 : case2RowOk ((35,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry10.1)
    (case2LookupBlock case2BlockCache 35) = 0) = true
  rw [case2PortBLookup10]
  decide +kernel
#print axioms case2PortValue35_0_5

theorem case2PortKey35_0_5 : decide (((35,⟨1,0,1,1,1,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem10)
#print axioms case2PortKey35_0_5

theorem case2PortValues35Part0 : case2R35Part0.all case2RowOk = true := by
  simp only [case2R35Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue35_0_0, case2PortValue35_0_1, case2PortValue35_0_2, case2PortValue35_0_3, case2PortValue35_0_4, case2PortValue35_0_5]
#print axioms case2PortValues35Part0

theorem case2PortKeys35Part0 : case2R35Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R35Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey35_0_0, case2PortKey35_0_1, case2PortKey35_0_2, case2PortKey35_0_3, case2PortKey35_0_4, case2PortKey35_0_5, True.intro⟩
#print axioms case2PortKeys35Part0

theorem case2PortValues35 : case2R35.all case2RowOk = true := case2PortValues35Part0
#print axioms case2PortValues35

theorem case2PortKeys35 : case2R35.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys35Part0
#print axioms case2PortKeys35

end Conjectures.Erdos.P931.FourThree
