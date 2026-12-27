module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue78_0_0 : firstRowOk ((78,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry110.1)
    (firstLookupBlock firstBlockCache 78) = 0) = true
  rw [firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue78_0_0

theorem firstPortKey78_0_0 : decide (((78,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey78_0_0

theorem firstPortValue78_0_1 : firstRowOk ((78,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry111.1)
    (firstLookupBlock firstBlockCache 78) = 0) = true
  rw [firstPortBLookup111]
  decide +kernel
#print axioms firstPortValue78_0_1

theorem firstPortKey78_0_1 : decide (((78,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey78_0_1

theorem firstPortValue78_0_2 : firstRowOk ((78,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry112.1)
    (firstLookupBlock firstBlockCache 78) = 0) = true
  rw [firstPortBLookup112]
  decide +kernel
#print axioms firstPortValue78_0_2

theorem firstPortKey78_0_2 : decide (((78,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey78_0_2

theorem firstPortValue78_0_3 : firstRowOk ((78,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry113.1)
    (firstLookupBlock firstBlockCache 78) = 0) = true
  rw [firstPortBLookup113]
  decide +kernel
#print axioms firstPortValue78_0_3

theorem firstPortKey78_0_3 : decide (((78,⟨3,0,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem113)
#print axioms firstPortKey78_0_3

theorem firstPortValue78_0_4 : firstRowOk ((78,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry118.1)
    (firstLookupBlock firstBlockCache 78) = 0) = true
  rw [firstPortBLookup118]
  decide +kernel
#print axioms firstPortValue78_0_4

theorem firstPortKey78_0_4 : decide (((78,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey78_0_4

theorem firstPortValue78_0_5 : firstRowOk ((78,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry119.1)
    (firstLookupBlock firstBlockCache 78) = 0) = true
  rw [firstPortBLookup119]
  decide +kernel
#print axioms firstPortValue78_0_5

theorem firstPortKey78_0_5 : decide (((78,⟨3,0,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem119)
#print axioms firstPortKey78_0_5

theorem firstPortValue78_0_6 : firstRowOk ((78,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 78) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue78_0_6

theorem firstPortKey78_0_6 : decide (((78,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey78_0_6

theorem firstPortValue78_0_7 : firstRowOk ((78,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry155.1)
    (firstLookupBlock firstBlockCache 78) = 0) = true
  rw [firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue78_0_7

theorem firstPortKey78_0_7 : decide (((78,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey78_0_7

theorem firstPortValues78Part0 : firstR78Part0.all firstRowOk = true := by
  simp only [firstR78Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue78_0_0, firstPortValue78_0_1, firstPortValue78_0_2, firstPortValue78_0_3, firstPortValue78_0_4, firstPortValue78_0_5, firstPortValue78_0_6, firstPortValue78_0_7]
#print axioms firstPortValues78Part0

theorem firstPortKeys78Part0 : firstR78Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR78Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey78_0_0, firstPortKey78_0_1, firstPortKey78_0_2, firstPortKey78_0_3, firstPortKey78_0_4, firstPortKey78_0_5, firstPortKey78_0_6, firstPortKey78_0_7, True.intro⟩
#print axioms firstPortKeys78Part0

theorem firstPortValues78 : firstR78.all firstRowOk = true := firstPortValues78Part0
#print axioms firstPortValues78

theorem firstPortKeys78 : firstR78.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys78Part0
#print axioms firstPortKeys78

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue79_0_0 : firstRowOk ((79,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry110.1)
    (firstLookupBlock firstBlockCache 79) = 0) = true
  rw [firstPortBLookup110]
  decide +kernel
#print axioms firstPortValue79_0_0

theorem firstPortKey79_0_0 : decide (((79,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey79_0_0

theorem firstPortValue79_0_1 : firstRowOk ((79,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry111.1)
    (firstLookupBlock firstBlockCache 79) = 0) = true
  rw [firstPortBLookup111]
  decide +kernel
#print axioms firstPortValue79_0_1

theorem firstPortKey79_0_1 : decide (((79,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey79_0_1

theorem firstPortValue79_0_2 : firstRowOk ((79,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 79) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue79_0_2

theorem firstPortKey79_0_2 : decide (((79,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey79_0_2

theorem firstPortValue79_0_3 : firstRowOk ((79,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry155.1)
    (firstLookupBlock firstBlockCache 79) = 0) = true
  rw [firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue79_0_3

theorem firstPortKey79_0_3 : decide (((79,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey79_0_3

theorem firstPortValue79_0_4 : firstRowOk ((79,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry156.1)
    (firstLookupBlock firstBlockCache 79) = 0) = true
  rw [firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue79_0_4

theorem firstPortKey79_0_4 : decide (((79,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey79_0_4

theorem firstPortValue79_0_5 : firstRowOk ((79,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry157.1)
    (firstLookupBlock firstBlockCache 79) = 0) = true
  rw [firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue79_0_5

theorem firstPortKey79_0_5 : decide (((79,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey79_0_5

theorem firstPortValues79Part0 : firstR79Part0.all firstRowOk = true := by
  simp only [firstR79Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue79_0_0, firstPortValue79_0_1, firstPortValue79_0_2, firstPortValue79_0_3, firstPortValue79_0_4, firstPortValue79_0_5]
#print axioms firstPortValues79Part0

theorem firstPortKeys79Part0 : firstR79Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR79Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey79_0_0, firstPortKey79_0_1, firstPortKey79_0_2, firstPortKey79_0_3, firstPortKey79_0_4, firstPortKey79_0_5, True.intro⟩
#print axioms firstPortKeys79Part0

theorem firstPortValues79 : firstR79.all firstRowOk = true := firstPortValues79Part0
#print axioms firstPortValues79

theorem firstPortKeys79 : firstR79.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys79Part0
#print axioms firstPortKeys79

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue80_0_0 : firstRowOk ((80,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry154.1)
    (firstLookupBlock firstBlockCache 80) = 0) = true
  rw [firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue80_0_0

theorem firstPortKey80_0_0 : decide (((80,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey80_0_0

theorem firstPortValue80_0_1 : firstRowOk ((80,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry155.1)
    (firstLookupBlock firstBlockCache 80) = 0) = true
  rw [firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue80_0_1

theorem firstPortKey80_0_1 : decide (((80,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey80_0_1

theorem firstPortValue80_0_2 : firstRowOk ((80,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry156.1)
    (firstLookupBlock firstBlockCache 80) = 0) = true
  rw [firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue80_0_2

theorem firstPortKey80_0_2 : decide (((80,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey80_0_2

theorem firstPortValue80_0_3 : firstRowOk ((80,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry159.1)
    (firstLookupBlock firstBlockCache 80) = 0) = true
  rw [firstPortBLookup159]
  decide +kernel
#print axioms firstPortValue80_0_3

theorem firstPortKey80_0_3 : decide (((80,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey80_0_3

theorem firstPortValue80_0_4 : firstRowOk ((80,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry157.1)
    (firstLookupBlock firstBlockCache 80) = 0) = true
  rw [firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue80_0_4

theorem firstPortKey80_0_4 : decide (((80,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey80_0_4

theorem firstPortValue80_0_5 : firstRowOk ((80,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  change decide (firstBValue (firstLookupB firstBTable firstBEntry160.1)
    (firstLookupBlock firstBlockCache 80) = 0) = true
  rw [firstPortBLookup160]
  decide +kernel
#print axioms firstPortValue80_0_5

theorem firstPortKey80_0_5 : decide (((80,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey80_0_5

theorem firstPortValues80Part0 : firstR80Part0.all firstRowOk = true := by
  simp only [firstR80Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue80_0_0, firstPortValue80_0_1, firstPortValue80_0_2, firstPortValue80_0_3, firstPortValue80_0_4, firstPortValue80_0_5]
#print axioms firstPortValues80Part0

theorem firstPortKeys80Part0 : firstR80Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR80Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey80_0_0, firstPortKey80_0_1, firstPortKey80_0_2, firstPortKey80_0_3, firstPortKey80_0_4, firstPortKey80_0_5, True.intro⟩
#print axioms firstPortKeys80Part0

theorem firstPortValues80 : firstR80.all firstRowOk = true := firstPortValues80Part0
#print axioms firstPortValues80

theorem firstPortKeys80 : firstR80.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys80Part0
#print axioms firstPortKeys80

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue81_0_0 : firstRowOk ((81,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : FirstRowKey) = firstBEntry154.1 from rfl, firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue81_0_0

theorem firstPortKey81_0_0 : decide (((81,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey81_0_0

theorem firstPortValue81_0_1 : firstRowOk ((81,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : FirstRowKey) = firstBEntry155.1 from rfl, firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue81_0_1

theorem firstPortKey81_0_1 : decide (((81,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey81_0_1

theorem firstPortValue81_0_2 : firstRowOk ((81,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : FirstRowKey) = firstBEntry156.1 from rfl, firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue81_0_2

theorem firstPortKey81_0_2 : decide (((81,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey81_0_2

theorem firstPortValue81_0_3 : firstRowOk ((81,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : FirstRowKey) = firstBEntry159.1 from rfl, firstPortBLookup159]
  decide +kernel
#print axioms firstPortValue81_0_3

theorem firstPortKey81_0_3 : decide (((81,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey81_0_3

theorem firstPortValue81_0_4 : firstRowOk ((81,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : FirstRowKey) = firstBEntry162.1 from rfl, firstPortBLookup162]
  decide +kernel
#print axioms firstPortValue81_0_4

theorem firstPortKey81_0_4 : decide (((81,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey81_0_4

theorem firstPortValue81_0_5 : firstRowOk ((81,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : FirstRowKey) = firstBEntry157.1 from rfl, firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue81_0_5

theorem firstPortKey81_0_5 : decide (((81,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey81_0_5

theorem firstPortValue81_0_6 : firstRowOk ((81,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : FirstRowKey) = firstBEntry160.1 from rfl, firstPortBLookup160]
  decide +kernel
#print axioms firstPortValue81_0_6

theorem firstPortKey81_0_6 : decide (((81,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey81_0_6

theorem firstPortValue81_0_7 : firstRowOk ((81,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : FirstRowKey) = firstBEntry163.1 from rfl, firstPortBLookup163]
  decide +kernel
#print axioms firstPortValue81_0_7

theorem firstPortKey81_0_7 : decide (((81,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey81_0_7

theorem firstPortValues81Part0 : firstR81Part0.all firstRowOk = true := by
  simp only [firstR81Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue81_0_0, firstPortValue81_0_1, firstPortValue81_0_2, firstPortValue81_0_3, firstPortValue81_0_4, firstPortValue81_0_5, firstPortValue81_0_6, firstPortValue81_0_7]
#print axioms firstPortValues81Part0

theorem firstPortKeys81Part0 : firstR81Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR81Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey81_0_0, firstPortKey81_0_1, firstPortKey81_0_2, firstPortKey81_0_3, firstPortKey81_0_4, firstPortKey81_0_5, firstPortKey81_0_6, firstPortKey81_0_7, True.intro⟩
#print axioms firstPortKeys81Part0

theorem firstPortValue81_1_0 : firstRowOk ((81,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : FirstRowKey) = firstBEntry164.1 from rfl, firstPortBLookup164]
  decide +kernel
#print axioms firstPortValue81_1_0

theorem firstPortKey81_1_0 : decide (((81,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey81_1_0

theorem firstPortValue81_1_1 : firstRowOk ((81,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : FirstRowKey) = firstBEntry158.1 from rfl, firstPortBLookup158]
  decide +kernel
#print axioms firstPortValue81_1_1

theorem firstPortKey81_1_1 : decide (((81,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey81_1_1

theorem firstPortValues81Part1 : firstR81Part1.all firstRowOk = true := by
  simp only [firstR81Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue81_1_0, firstPortValue81_1_1]
#print axioms firstPortValues81Part1

theorem firstPortKeys81Part1 : firstR81Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR81Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey81_1_0, firstPortKey81_1_1, True.intro⟩
#print axioms firstPortKeys81Part1

theorem firstPortValues81 : firstR81.all firstRowOk = true := by
  simp only [firstR81, List.all_append, Bool.true_and, firstPortValues81Part0, firstPortValues81Part1]
#print axioms firstPortValues81

theorem firstPortKeys81 : firstR81.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR81, List.all_append, Bool.true_and, firstPortKeys81Part0, firstPortKeys81Part1]
#print axioms firstPortKeys81

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue82_0_0 : firstRowOk ((82,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : FirstRowKey) = firstBEntry154.1 from rfl, firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue82_0_0

theorem firstPortKey82_0_0 : decide (((82,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey82_0_0

theorem firstPortValue82_0_1 : firstRowOk ((82,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : FirstRowKey) = firstBEntry155.1 from rfl, firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue82_0_1

theorem firstPortKey82_0_1 : decide (((82,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey82_0_1

theorem firstPortValue82_0_2 : firstRowOk ((82,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : FirstRowKey) = firstBEntry156.1 from rfl, firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue82_0_2

theorem firstPortKey82_0_2 : decide (((82,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey82_0_2

theorem firstPortValue82_0_3 : firstRowOk ((82,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : FirstRowKey) = firstBEntry159.1 from rfl, firstPortBLookup159]
  decide +kernel
#print axioms firstPortValue82_0_3

theorem firstPortKey82_0_3 : decide (((82,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey82_0_3

theorem firstPortValue82_0_4 : firstRowOk ((82,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : FirstRowKey) = firstBEntry162.1 from rfl, firstPortBLookup162]
  decide +kernel
#print axioms firstPortValue82_0_4

theorem firstPortKey82_0_4 : decide (((82,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey82_0_4

theorem firstPortValue82_0_5 : firstRowOk ((82,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,0⟩ : FirstRowKey) = firstBEntry168.1 from rfl, firstPortBLookup168]
  decide +kernel
#print axioms firstPortValue82_0_5

theorem firstPortKey82_0_5 : decide (((82,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem168)
#print axioms firstPortKey82_0_5

theorem firstPortValue82_0_6 : firstRowOk ((82,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : FirstRowKey) = firstBEntry157.1 from rfl, firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue82_0_6

theorem firstPortKey82_0_6 : decide (((82,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey82_0_6

theorem firstPortValue82_0_7 : firstRowOk ((82,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : FirstRowKey) = firstBEntry160.1 from rfl, firstPortBLookup160]
  decide +kernel
#print axioms firstPortValue82_0_7

theorem firstPortKey82_0_7 : decide (((82,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey82_0_7

theorem firstPortValues82Part0 : firstR82Part0.all firstRowOk = true := by
  simp only [firstR82Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue82_0_0, firstPortValue82_0_1, firstPortValue82_0_2, firstPortValue82_0_3, firstPortValue82_0_4, firstPortValue82_0_5, firstPortValue82_0_6, firstPortValue82_0_7]
#print axioms firstPortValues82Part0

theorem firstPortKeys82Part0 : firstR82Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR82Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey82_0_0, firstPortKey82_0_1, firstPortKey82_0_2, firstPortKey82_0_3, firstPortKey82_0_4, firstPortKey82_0_5, firstPortKey82_0_6, firstPortKey82_0_7, True.intro⟩
#print axioms firstPortKeys82Part0

theorem firstPortValue82_1_0 : firstRowOk ((82,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : FirstRowKey) = firstBEntry163.1 from rfl, firstPortBLookup163]
  decide +kernel
#print axioms firstPortValue82_1_0

theorem firstPortKey82_1_0 : decide (((82,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey82_1_0

theorem firstPortValue82_1_1 : firstRowOk ((82,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,1⟩ : FirstRowKey) = firstBEntry169.1 from rfl, firstPortBLookup169]
  decide +kernel
#print axioms firstPortValue82_1_1

theorem firstPortKey82_1_1 : decide (((82,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem169)
#print axioms firstPortKey82_1_1

theorem firstPortValue82_1_2 : firstRowOk ((82,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : FirstRowKey) = firstBEntry164.1 from rfl, firstPortBLookup164]
  decide +kernel
#print axioms firstPortValue82_1_2

theorem firstPortKey82_1_2 : decide (((82,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey82_1_2

theorem firstPortValue82_1_3 : firstRowOk ((82,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,2⟩ : FirstRowKey) = firstBEntry170.1 from rfl, firstPortBLookup170]
  decide +kernel
#print axioms firstPortValue82_1_3

theorem firstPortKey82_1_3 : decide (((82,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem170)
#print axioms firstPortKey82_1_3

theorem firstPortValue82_1_4 : firstRowOk ((82,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,0⟩ : FirstRowKey) = firstBEntry178.1 from rfl, firstPortBLookup178]
  decide +kernel
#print axioms firstPortValue82_1_4

theorem firstPortKey82_1_4 : decide (((82,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem178)
#print axioms firstPortKey82_1_4

theorem firstPortValue82_1_5 : firstRowOk ((82,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : FirstRowKey) = firstBEntry158.1 from rfl, firstPortBLookup158]
  decide +kernel
#print axioms firstPortValue82_1_5

theorem firstPortKey82_1_5 : decide (((82,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey82_1_5

theorem firstPortValue82_1_6 : firstRowOk ((82,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,0⟩ : FirstRowKey) = firstBEntry161.1 from rfl, firstPortBLookup161]
  decide +kernel
#print axioms firstPortValue82_1_6

theorem firstPortKey82_1_6 : decide (((82,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem161)
#print axioms firstPortKey82_1_6

theorem firstPortValues82Part1 : firstR82Part1.all firstRowOk = true := by
  simp only [firstR82Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue82_1_0, firstPortValue82_1_1, firstPortValue82_1_2, firstPortValue82_1_3, firstPortValue82_1_4, firstPortValue82_1_5, firstPortValue82_1_6]
#print axioms firstPortValues82Part1

theorem firstPortKeys82Part1 : firstR82Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR82Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey82_1_0, firstPortKey82_1_1, firstPortKey82_1_2, firstPortKey82_1_3, firstPortKey82_1_4, firstPortKey82_1_5, firstPortKey82_1_6, True.intro⟩
#print axioms firstPortKeys82Part1

theorem firstPortValues82 : firstR82.all firstRowOk = true := by
  simp only [firstR82, List.all_append, Bool.true_and, firstPortValues82Part0, firstPortValues82Part1]
#print axioms firstPortValues82

theorem firstPortKeys82 : firstR82.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR82, List.all_append, Bool.true_and, firstPortKeys82Part0, firstPortKeys82Part1]
#print axioms firstPortKeys82

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValue83_0_0 : firstRowOk ((83,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,0⟩ : FirstRowKey) = firstBEntry154.1 from rfl, firstPortBLookup154]
  decide +kernel
#print axioms firstPortValue83_0_0

theorem firstPortKey83_0_0 : decide (((83,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey83_0_0

theorem firstPortValue83_0_1 : firstRowOk ((83,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,0⟩ : FirstRowKey) = firstBEntry155.1 from rfl, firstPortBLookup155]
  decide +kernel
#print axioms firstPortValue83_0_1

theorem firstPortKey83_0_1 : decide (((83,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey83_0_1

theorem firstPortValue83_0_2 : firstRowOk ((83,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,0⟩ : FirstRowKey) = firstBEntry156.1 from rfl, firstPortBLookup156]
  decide +kernel
#print axioms firstPortValue83_0_2

theorem firstPortKey83_0_2 : decide (((83,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey83_0_2

theorem firstPortValue83_0_3 : firstRowOk ((83,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,0⟩ : FirstRowKey) = firstBEntry159.1 from rfl, firstPortBLookup159]
  decide +kernel
#print axioms firstPortValue83_0_3

theorem firstPortKey83_0_3 : decide (((83,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey83_0_3

theorem firstPortValue83_0_4 : firstRowOk ((83,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,0⟩ : FirstRowKey) = firstBEntry162.1 from rfl, firstPortBLookup162]
  decide +kernel
#print axioms firstPortValue83_0_4

theorem firstPortKey83_0_4 : decide (((83,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey83_0_4

theorem firstPortValue83_0_5 : firstRowOk ((83,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,5,0⟩ : FirstRowKey) = firstBEntry168.1 from rfl, firstPortBLookup168]
  decide +kernel
#print axioms firstPortValue83_0_5

theorem firstPortKey83_0_5 : decide (((83,⟨3,1,1,1,5,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem168)
#print axioms firstPortKey83_0_5

theorem firstPortValue83_0_6 : firstRowOk ((83,⟨3,1,1,1,6,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,6,0⟩ : FirstRowKey) = firstBEntry174.1 from rfl, firstPortBLookup174]
  decide +kernel
#print axioms firstPortValue83_0_6

theorem firstPortKey83_0_6 : decide (((83,⟨3,1,1,1,6,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem174)
#print axioms firstPortKey83_0_6

theorem firstPortValue83_0_7 : firstRowOk ((83,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,1⟩ : FirstRowKey) = firstBEntry157.1 from rfl, firstPortBLookup157]
  decide +kernel
#print axioms firstPortValue83_0_7

theorem firstPortKey83_0_7 : decide (((83,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey83_0_7

theorem firstPortValues83Part0 : firstR83Part0.all firstRowOk = true := by
  simp only [firstR83Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue83_0_0, firstPortValue83_0_1, firstPortValue83_0_2, firstPortValue83_0_3, firstPortValue83_0_4, firstPortValue83_0_5, firstPortValue83_0_6, firstPortValue83_0_7]
#print axioms firstPortValues83Part0

theorem firstPortKeys83Part0 : firstR83Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR83Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey83_0_0, firstPortKey83_0_1, firstPortKey83_0_2, firstPortKey83_0_3, firstPortKey83_0_4, firstPortKey83_0_5, firstPortKey83_0_6, firstPortKey83_0_7, True.intro⟩
#print axioms firstPortKeys83Part0

theorem firstPortValue83_1_0 : firstRowOk ((83,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,1⟩ : FirstRowKey) = firstBEntry160.1 from rfl, firstPortBLookup160]
  decide +kernel
#print axioms firstPortValue83_1_0

theorem firstPortKey83_1_0 : decide (((83,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey83_1_0

theorem firstPortValue83_1_1 : firstRowOk ((83,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,1⟩ : FirstRowKey) = firstBEntry163.1 from rfl, firstPortBLookup163]
  decide +kernel
#print axioms firstPortValue83_1_1

theorem firstPortKey83_1_1 : decide (((83,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey83_1_1

theorem firstPortValue83_1_2 : firstRowOk ((83,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,3,1⟩ : FirstRowKey) = firstBEntry169.1 from rfl, firstPortBLookup169]
  decide +kernel
#print axioms firstPortValue83_1_2

theorem firstPortKey83_1_2 : decide (((83,⟨3,1,1,1,3,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem169)
#print axioms firstPortKey83_1_2

theorem firstPortValue83_1_3 : firstRowOk ((83,⟨3,1,1,1,4,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,4,1⟩ : FirstRowKey) = firstBEntry175.1 from rfl, firstPortBLookup175]
  decide +kernel
#print axioms firstPortValue83_1_3

theorem firstPortKey83_1_3 : decide (((83,⟨3,1,1,1,4,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem175)
#print axioms firstPortKey83_1_3

theorem firstPortValue83_1_4 : firstRowOk ((83,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,2⟩ : FirstRowKey) = firstBEntry164.1 from rfl, firstPortBLookup164]
  decide +kernel
#print axioms firstPortValue83_1_4

theorem firstPortKey83_1_4 : decide (((83,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey83_1_4

theorem firstPortValue83_1_5 : firstRowOk ((83,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,1,2⟩ : FirstRowKey) = firstBEntry170.1 from rfl, firstPortBLookup170]
  decide +kernel
#print axioms firstPortValue83_1_5

theorem firstPortKey83_1_5 : decide (((83,⟨3,1,1,1,1,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem170)
#print axioms firstPortKey83_1_5

theorem firstPortValue83_1_6 : firstRowOk ((83,⟨3,1,1,1,2,2⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,2,2⟩ : FirstRowKey) = firstBEntry176.1 from rfl, firstPortBLookup176]
  decide +kernel
#print axioms firstPortValue83_1_6

theorem firstPortKey83_1_6 : decide (((83,⟨3,1,1,1,2,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem176)
#print axioms firstPortKey83_1_6

theorem firstPortValue83_1_7 : firstRowOk ((83,⟨3,1,1,1,0,3⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,1,0,3⟩ : FirstRowKey) = firstBEntry177.1 from rfl, firstPortBLookup177]
  decide +kernel
#print axioms firstPortValue83_1_7

theorem firstPortKey83_1_7 : decide (((83,⟨3,1,1,1,0,3⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem177)
#print axioms firstPortKey83_1_7

theorem firstPortValues83Part1 : firstR83Part1.all firstRowOk = true := by
  simp only [firstR83Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue83_1_0, firstPortValue83_1_1, firstPortValue83_1_2, firstPortValue83_1_3, firstPortValue83_1_4, firstPortValue83_1_5, firstPortValue83_1_6, firstPortValue83_1_7]
#print axioms firstPortValues83Part1

theorem firstPortKeys83Part1 : firstR83Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR83Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey83_1_0, firstPortKey83_1_1, firstPortKey83_1_2, firstPortKey83_1_3, firstPortKey83_1_4, firstPortKey83_1_5, firstPortKey83_1_6, firstPortKey83_1_7, True.intro⟩
#print axioms firstPortKeys83Part1

theorem firstPortValue83_2_0 : firstRowOk ((83,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,0⟩ : FirstRowKey) = firstBEntry178.1 from rfl, firstPortBLookup178]
  decide +kernel
#print axioms firstPortValue83_2_0

theorem firstPortKey83_2_0 : decide (((83,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem178)
#print axioms firstPortKey83_2_0

theorem firstPortValue83_2_1 : firstRowOk ((83,⟨3,1,1,2,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,1,0⟩ : FirstRowKey) = firstBEntry189.1 from rfl, firstPortBLookup189]
  decide +kernel
#print axioms firstPortValue83_2_1

theorem firstPortKey83_2_1 : decide (((83,⟨3,1,1,2,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem189)
#print axioms firstPortKey83_2_1

theorem firstPortValue83_2_2 : firstRowOk ((83,⟨3,1,1,2,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,2,0⟩ : FirstRowKey) = firstBEntry190.1 from rfl, firstPortBLookup190]
  decide +kernel
#print axioms firstPortValue83_2_2

theorem firstPortKey83_2_2 : decide (((83,⟨3,1,1,2,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem190)
#print axioms firstPortKey83_2_2

theorem firstPortValue83_2_3 : firstRowOk ((83,⟨3,1,1,2,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,1,2,0,1⟩ : FirstRowKey) = firstBEntry191.1 from rfl, firstPortBLookup191]
  decide +kernel
#print axioms firstPortValue83_2_3

theorem firstPortKey83_2_3 : decide (((83,⟨3,1,1,2,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem191)
#print axioms firstPortKey83_2_3

theorem firstPortValue83_2_4 : firstRowOk ((83,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,0⟩ : FirstRowKey) = firstBEntry158.1 from rfl, firstPortBLookup158]
  decide +kernel
#print axioms firstPortValue83_2_4

theorem firstPortKey83_2_4 : decide (((83,⟨3,1,2,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem158)
#print axioms firstPortKey83_2_4

theorem firstPortValue83_2_5 : firstRowOk ((83,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,1,0⟩ : FirstRowKey) = firstBEntry161.1 from rfl, firstPortBLookup161]
  decide +kernel
#print axioms firstPortValue83_2_5

theorem firstPortKey83_2_5 : decide (((83,⟨3,1,2,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem161)
#print axioms firstPortKey83_2_5

theorem firstPortValue83_2_6 : firstRowOk ((83,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,2,0⟩ : FirstRowKey) = firstBEntry165.1 from rfl, firstPortBLookup165]
  decide +kernel
#print axioms firstPortValue83_2_6

theorem firstPortKey83_2_6 : decide (((83,⟨3,1,2,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem165)
#print axioms firstPortKey83_2_6

theorem firstPortValue83_2_7 : firstRowOk ((83,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey) = true := by
  unfold firstRowOk firstRowValue
  apply decide_eq_true
  rw [show (⟨3,1,2,1,0,1⟩ : FirstRowKey) = firstBEntry166.1 from rfl, firstPortBLookup166]
  decide +kernel
#print axioms firstPortValue83_2_7

theorem firstPortKey83_2_7 : decide (((83,⟨3,1,2,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem166)
#print axioms firstPortKey83_2_7

theorem firstPortValues83Part2 : firstR83Part2.all firstRowOk = true := by
  simp only [firstR83Part2, List.all_cons, List.all_nil, Bool.true_and, firstPortValue83_2_0, firstPortValue83_2_1, firstPortValue83_2_2, firstPortValue83_2_3, firstPortValue83_2_4, firstPortValue83_2_5, firstPortValue83_2_6, firstPortValue83_2_7]
#print axioms firstPortValues83Part2

theorem firstPortKeys83Part2 : firstR83Part2.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR83Part2, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey83_2_0, firstPortKey83_2_1, firstPortKey83_2_2, firstPortKey83_2_3, firstPortKey83_2_4, firstPortKey83_2_5, firstPortKey83_2_6, firstPortKey83_2_7, True.intro⟩
#print axioms firstPortKeys83Part2

theorem firstPortValues83 : firstR83.all firstRowOk = true := by
  simp only [firstR83, List.all_append, Bool.true_and, firstPortValues83Part0, firstPortValues83Part1, firstPortValues83Part2]
#print axioms firstPortValues83

theorem firstPortKeys83 : firstR83.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR83, List.all_append, Bool.true_and, firstPortKeys83Part0, firstPortKeys83Part1, firstPortKeys83Part2]
#print axioms firstPortKeys83

end Conjectures.Erdos.P931.FourThree
