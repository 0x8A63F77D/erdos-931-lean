module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue54_0_0_batch :
    (sparseRow (firstLookupBlock firstBlockCache 54) firstBEntry44.2) = true := by decide +kernel

theorem firstPortValue54_0_0 : firstRowOk ((54,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 54 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero firstPortValue54_0_0_batch))
#print axioms firstPortValue54_0_0

theorem firstPortKey54_0_0 : decide (((54,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey54_0_0

theorem firstPortValues54Part0 : firstR54Part0.all firstRowOk = true := by
  simp only [firstR54Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue54_0_0]
#print axioms firstPortValues54Part0

theorem firstPortKeys54Part0 : firstR54Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR54Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey54_0_0, True.intro⟩
#print axioms firstPortKeys54Part0

theorem firstPortValues54 : firstR54.all firstRowOk = true := firstPortValues54Part0
#print axioms firstPortValues54

theorem firstPortKeys54 : firstR54.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys54Part0
#print axioms firstPortKeys54

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue55_0_0_batch :
    ((sparseRow (firstLookupBlock firstBlockCache 55) firstBEntry44.2) && (sparseRow (firstLookupBlock firstBlockCache 55) firstBEntry45.2)) = true := by decide +kernel

theorem firstPortValue55_0_0 : firstRowOk ((55,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 55 firstBEntry44 firstPortBLookup44 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue55_0_0_batch).1))
#print axioms firstPortValue55_0_0

theorem firstPortKey55_0_0 : decide (((55,⟨1,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem44)
#print axioms firstPortKey55_0_0

theorem firstPortValue55_0_1 : firstRowOk ((55,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 55 firstBEntry45 firstPortBLookup45 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue55_0_0_batch).2))
#print axioms firstPortValue55_0_1

theorem firstPortKey55_0_1 : decide (((55,⟨1,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem45)
#print axioms firstPortKey55_0_1

theorem firstPortValues55Part0 : firstR55Part0.all firstRowOk = true := by
  simp only [firstR55Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue55_0_0, firstPortValue55_0_1]
#print axioms firstPortValues55Part0

theorem firstPortKeys55Part0 : firstR55Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR55Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey55_0_0, firstPortKey55_0_1, True.intro⟩
#print axioms firstPortKeys55Part0

theorem firstPortValues55 : firstR55.all firstRowOk = true := firstPortValues55Part0
#print axioms firstPortValues55

theorem firstPortKeys55 : firstR55.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys55Part0
#print axioms firstPortKeys55

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues56 : firstR56.all firstRowOk = true := rfl
#print axioms firstPortValues56

theorem firstPortKeys56 : firstR56.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys56

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues57 : firstR57.all firstRowOk = true := rfl
#print axioms firstPortValues57

theorem firstPortKeys57 : firstR57.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys57

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues58 : firstR58.all firstRowOk = true := rfl
#print axioms firstPortValues58

theorem firstPortKeys58 : firstR58.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys58

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues59 : firstR59.all firstRowOk = true := rfl
#print axioms firstPortValues59

theorem firstPortKeys59 : firstR59.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys59

end Conjectures.Erdos.P931.FourThree
