module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue120_0_0_batch :
    ((sparseRow (case3LookupBlock case3BlockCache 120) case3BEntry138.2) && (sparseRow (case3LookupBlock case3BlockCache 120) case3BEntry139.2)) = true := by decide +kernel

theorem case3PortValue120_0_0 : case3RowOk ((120,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 120 case3BEntry138 case3PortBLookup138 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue120_0_0_batch).1))
#print axioms case3PortValue120_0_0

theorem case3PortKey120_0_0 : decide (((120,⟨3,0,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem138)
#print axioms case3PortKey120_0_0

theorem case3PortValue120_0_1 : case3RowOk ((120,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 120 case3BEntry139 case3PortBLookup139 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue120_0_0_batch).2))
#print axioms case3PortValue120_0_1

theorem case3PortKey120_0_1 : decide (((120,⟨3,0,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem139)
#print axioms case3PortKey120_0_1

theorem case3PortValues120Part0 : case3R120Part0.all case3RowOk = true := by
  simp only [case3R120Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue120_0_0, case3PortValue120_0_1]
#print axioms case3PortValues120Part0

theorem case3PortKeys120Part0 : case3R120Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R120Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey120_0_0, case3PortKey120_0_1, True.intro⟩
#print axioms case3PortKeys120Part0

theorem case3PortValues120 : case3R120.all case3RowOk = true := case3PortValues120Part0
#print axioms case3PortValues120

theorem case3PortKeys120 : case3R120.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys120Part0
#print axioms case3PortKeys120

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValues121 : case3R121.all case3RowOk = true := rfl
#print axioms case3PortValues121

theorem case3PortKeys121 : case3R121.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := rfl
#print axioms case3PortKeys121

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValues122 : case3R122.all case3RowOk = true := rfl
#print axioms case3PortValues122

theorem case3PortKeys122 : case3R122.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := rfl
#print axioms case3PortKeys122

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortValues123 : case3R123.all case3RowOk = true := rfl
#print axioms case3PortValues123

theorem case3PortKeys123 : case3R123.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := rfl
#print axioms case3PortKeys123

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue124_0_0_batch :
    (sparseRow (case3LookupBlock case3BlockCache 124) case3BEntry207.2) = true := by decide +kernel

theorem case3PortValue124_0_0 : case3RowOk ((124,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 124 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero case3PortValue124_0_0_batch))
#print axioms case3PortValue124_0_0

theorem case3PortKey124_0_0 : decide (((124,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey124_0_0

theorem case3PortValues124Part0 : case3R124Part0.all case3RowOk = true := by
  simp only [case3R124Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue124_0_0]
#print axioms case3PortValues124Part0

theorem case3PortKeys124Part0 : case3R124Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R124Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey124_0_0, True.intro⟩
#print axioms case3PortKeys124Part0

theorem case3PortValues124 : case3R124.all case3RowOk = true := case3PortValues124Part0
#print axioms case3PortValues124

theorem case3PortKeys124 : case3R124.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys124Part0
#print axioms case3PortKeys124

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem case3PortValue125_0_0_batch :
    ((sparseRow (case3LookupBlock case3BlockCache 125) case3BEntry207.2) && (sparseRow (case3LookupBlock case3BlockCache 125) case3BEntry208.2)) = true := by decide +kernel

theorem case3PortValue125_0_0 : case3RowOk ((125,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 125 case3BEntry207 case3PortBLookup207 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue125_0_0_batch).1))
#print axioms case3PortValue125_0_0

theorem case3PortKey125_0_0 : decide (((125,⟨3,1,1,1,0,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem207)
#print axioms case3PortKey125_0_0

theorem case3PortValue125_0_1 : case3RowOk ((125,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey) = true :=
  case3PortEval 125 case3BEntry208 case3PortBLookup208 (decide_eq_true (sparseRow_zero (sparseRow_split case3PortValue125_0_0_batch).2))
#print axioms case3PortValue125_0_1

theorem case3PortKey125_0_1 : decide (((125,⟨3,1,1,1,1,0⟩) : ℕ × Case3RowKey).2 ∈ case3BTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) case3PortBMem208)
#print axioms case3PortKey125_0_1

theorem case3PortValues125Part0 : case3R125Part0.all case3RowOk = true := by
  simp only [case3R125Part0, List.all_cons, List.all_nil, Bool.true_and, case3PortValue125_0_0, case3PortValue125_0_1]
#print axioms case3PortValues125Part0

theorem case3PortKeys125Part0 : case3R125Part0.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := by
  simp only [case3R125Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨case3PortKey125_0_0, case3PortKey125_0_1, True.intro⟩
#print axioms case3PortKeys125Part0

theorem case3PortValues125 : case3R125.all case3RowOk = true := case3PortValues125Part0
#print axioms case3PortValues125

theorem case3PortKeys125 : case3R125.all (fun p => decide (p.2 ∈ case3BTable.map Prod.fst)) = true := case3PortKeys125Part0
#print axioms case3PortKeys125

end Conjectures.Erdos.P931.FourThree
