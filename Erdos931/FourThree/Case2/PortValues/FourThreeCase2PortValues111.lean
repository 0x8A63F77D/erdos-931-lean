module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortValue111_0_0 : case2RowOk ((111,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry153.1)
    (case2LookupBlock case2BlockCache 111) = 0) = true
  rw [case2PortBLookup153]
  decide +kernel
#print axioms case2PortValue111_0_0

theorem case2PortKey111_0_0 : decide (((111,⟨3,1,1,1,0,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem153)
#print axioms case2PortKey111_0_0

theorem case2PortValue111_0_1 : case2RowOk ((111,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry154.1)
    (case2LookupBlock case2BlockCache 111) = 0) = true
  rw [case2PortBLookup154]
  decide +kernel
#print axioms case2PortValue111_0_1

theorem case2PortKey111_0_1 : decide (((111,⟨3,1,1,1,1,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem154)
#print axioms case2PortKey111_0_1

theorem case2PortValue111_0_2 : case2RowOk ((111,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry155.1)
    (case2LookupBlock case2BlockCache 111) = 0) = true
  rw [case2PortBLookup155]
  decide +kernel
#print axioms case2PortValue111_0_2

theorem case2PortKey111_0_2 : decide (((111,⟨3,1,1,1,2,0⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem155)
#print axioms case2PortKey111_0_2

theorem case2PortValue111_0_3 : case2RowOk ((111,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey) = true := by
  change decide (case2BValue (case2LookupB case2BTable case2BEntry156.1)
    (case2LookupBlock case2BlockCache 111) = 0) = true
  rw [case2PortBLookup156]
  decide +kernel
#print axioms case2PortValue111_0_3

theorem case2PortKey111_0_3 : decide (((111,⟨3,1,1,1,0,1⟩) : ℕ × Case2RowKey).2 ∈ case2BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case2PortBMem156)
#print axioms case2PortKey111_0_3

theorem case2PortValues111Part0 : case2R111Part0.all case2RowOk = true := by
  simp only [case2R111Part0, List.all_cons, List.all_nil, Bool.true_and, case2PortValue111_0_0, case2PortValue111_0_1, case2PortValue111_0_2, case2PortValue111_0_3]
#print axioms case2PortValues111Part0

theorem case2PortKeys111Part0 : case2R111Part0.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := by
  simp only [case2R111Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case2PortKey111_0_0, case2PortKey111_0_1, case2PortKey111_0_2, case2PortKey111_0_3, True.intro⟩
#print axioms case2PortKeys111Part0

theorem case2PortValues111 : case2R111.all case2RowOk = true := case2PortValues111Part0
#print axioms case2PortValues111

theorem case2PortKeys111 : case2R111.all (fun p => decide (p.2 ∈ case2BTable.map Prod.fst)) = true := case2PortKeys111Part0
#print axioms case2PortKeys111

end Conjectures.Erdos.P931.FourThree
