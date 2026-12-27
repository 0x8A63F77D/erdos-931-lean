module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues120 : firstR120.all firstRowOk = true := rfl
#print axioms firstPortValues120

theorem firstPortKeys120 : firstR120.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys120

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues121 : firstR121.all firstRowOk = true := rfl
#print axioms firstPortValues121

theorem firstPortKeys121 : firstR121.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys121

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues122 : firstR122.all firstRowOk = true := rfl
#print axioms firstPortValues122

theorem firstPortKeys122 : firstR122.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys122

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues123 : firstR123.all firstRowOk = true := rfl
#print axioms firstPortValues123

theorem firstPortKeys123 : firstR123.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys123

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues124 : firstR124.all firstRowOk = true := rfl
#print axioms firstPortValues124

theorem firstPortKeys124 : firstR124.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys124

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue125_0_0_batch :
    (sparseRow (firstLookupBlock firstBlockCache 125) firstBEntry154.2) = true := by decide +kernel

theorem firstPortValue125_0_0 : firstRowOk ((125,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 125 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero firstPortValue125_0_0_batch))
#print axioms firstPortValue125_0_0

theorem firstPortKey125_0_0 : decide (((125,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey125_0_0

theorem firstPortValues125Part0 : firstR125Part0.all firstRowOk = true := by
  simp only [firstR125Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue125_0_0]
#print axioms firstPortValues125Part0

theorem firstPortKeys125Part0 : firstR125Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR125Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey125_0_0, True.intro⟩
#print axioms firstPortKeys125Part0

theorem firstPortValues125 : firstR125.all firstRowOk = true := firstPortValues125Part0
#print axioms firstPortValues125

theorem firstPortKeys125 : firstR125.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys125Part0
#print axioms firstPortKeys125

end Conjectures.Erdos.P931.FourThree
