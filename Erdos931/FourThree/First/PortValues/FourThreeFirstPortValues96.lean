module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortBJoin

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue96_0_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 96) firstBEntry154.2) && ((sparseRow (firstLookupBlock firstBlockCache 96) firstBEntry155.2) && (sparseRow (firstLookupBlock firstBlockCache 96) firstBEntry156.2))) && ((sparseRow (firstLookupBlock firstBlockCache 96) firstBEntry159.2) && ((sparseRow (firstLookupBlock firstBlockCache 96) firstBEntry157.2) && (sparseRow (firstLookupBlock firstBlockCache 96) firstBEntry160.2)))) = true := by decide +kernel

theorem firstPortValue96_0_0 : firstRowOk ((96,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 96 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue96_0_0_batch).1).1))
#print axioms firstPortValue96_0_0

theorem firstPortKey96_0_0 : decide (((96,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey96_0_0

theorem firstPortValue96_0_1 : firstRowOk ((96,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 96 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue96_0_0_batch).1).2).1))
#print axioms firstPortValue96_0_1

theorem firstPortKey96_0_1 : decide (((96,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey96_0_1

theorem firstPortValue96_0_2 : firstRowOk ((96,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 96 firstBEntry156 firstPortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue96_0_0_batch).1).2).2))
#print axioms firstPortValue96_0_2

theorem firstPortKey96_0_2 : decide (((96,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey96_0_2

theorem firstPortValue96_0_3 : firstRowOk ((96,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 96 firstBEntry159 firstPortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue96_0_0_batch).2).1))
#print axioms firstPortValue96_0_3

theorem firstPortKey96_0_3 : decide (((96,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey96_0_3

theorem firstPortValue96_0_4 : firstRowOk ((96,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 96 firstBEntry157 firstPortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue96_0_0_batch).2).2).1))
#print axioms firstPortValue96_0_4

theorem firstPortKey96_0_4 : decide (((96,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey96_0_4

theorem firstPortValue96_0_5 : firstRowOk ((96,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 96 firstBEntry160 firstPortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue96_0_0_batch).2).2).2))
#print axioms firstPortValue96_0_5

theorem firstPortKey96_0_5 : decide (((96,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey96_0_5

theorem firstPortValues96Part0 : firstR96Part0.all firstRowOk = true := by
  simp only [firstR96Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue96_0_0, firstPortValue96_0_1, firstPortValue96_0_2, firstPortValue96_0_3, firstPortValue96_0_4, firstPortValue96_0_5]
#print axioms firstPortValues96Part0

theorem firstPortKeys96Part0 : firstR96Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR96Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey96_0_0, firstPortKey96_0_1, firstPortKey96_0_2, firstPortKey96_0_3, firstPortKey96_0_4, firstPortKey96_0_5, True.intro⟩
#print axioms firstPortKeys96Part0

theorem firstPortValues96 : firstR96.all firstRowOk = true := firstPortValues96Part0
#print axioms firstPortValues96

theorem firstPortKeys96 : firstR96.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys96Part0
#print axioms firstPortKeys96

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue97_0_0_batch :
    ((((sparseRow (firstLookupBlock firstBlockCache 97) firstBEntry154.2) && (sparseRow (firstLookupBlock firstBlockCache 97) firstBEntry155.2)) && ((sparseRow (firstLookupBlock firstBlockCache 97) firstBEntry156.2) && (sparseRow (firstLookupBlock firstBlockCache 97) firstBEntry159.2))) && (((sparseRow (firstLookupBlock firstBlockCache 97) firstBEntry162.2) && (sparseRow (firstLookupBlock firstBlockCache 97) firstBEntry157.2)) && ((sparseRow (firstLookupBlock firstBlockCache 97) firstBEntry160.2) && (sparseRow (firstLookupBlock firstBlockCache 97) firstBEntry163.2)))) = true := by decide +kernel

theorem firstPortValue97_0_0 : firstRowOk ((97,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 97 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue97_0_0_batch).1).1).1))
#print axioms firstPortValue97_0_0

theorem firstPortKey97_0_0 : decide (((97,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey97_0_0

theorem firstPortValue97_0_1 : firstRowOk ((97,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 97 firstBEntry155 firstPortBLookup155 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue97_0_0_batch).1).1).2))
#print axioms firstPortValue97_0_1

theorem firstPortKey97_0_1 : decide (((97,⟨3,1,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem155)
#print axioms firstPortKey97_0_1

theorem firstPortValue97_0_2 : firstRowOk ((97,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 97 firstBEntry156 firstPortBLookup156 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue97_0_0_batch).1).2).1))
#print axioms firstPortValue97_0_2

theorem firstPortKey97_0_2 : decide (((97,⟨3,1,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem156)
#print axioms firstPortKey97_0_2

theorem firstPortValue97_0_3 : firstRowOk ((97,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 97 firstBEntry159 firstPortBLookup159 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue97_0_0_batch).1).2).2))
#print axioms firstPortValue97_0_3

theorem firstPortKey97_0_3 : decide (((97,⟨3,1,1,1,3,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem159)
#print axioms firstPortKey97_0_3

theorem firstPortValue97_0_4 : firstRowOk ((97,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 97 firstBEntry162 firstPortBLookup162 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue97_0_0_batch).2).1).1))
#print axioms firstPortValue97_0_4

theorem firstPortKey97_0_4 : decide (((97,⟨3,1,1,1,4,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem162)
#print axioms firstPortKey97_0_4

theorem firstPortValue97_0_5 : firstRowOk ((97,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 97 firstBEntry157 firstPortBLookup157 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue97_0_0_batch).2).1).2))
#print axioms firstPortValue97_0_5

theorem firstPortKey97_0_5 : decide (((97,⟨3,1,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem157)
#print axioms firstPortKey97_0_5

theorem firstPortValue97_0_6 : firstRowOk ((97,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 97 firstBEntry160 firstPortBLookup160 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue97_0_0_batch).2).2).1))
#print axioms firstPortValue97_0_6

theorem firstPortKey97_0_6 : decide (((97,⟨3,1,1,1,1,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem160)
#print axioms firstPortKey97_0_6

theorem firstPortValue97_0_7 : firstRowOk ((97,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 97 firstBEntry163 firstPortBLookup163 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split (sparseRow_split firstPortValue97_0_0_batch).2).2).2))
#print axioms firstPortValue97_0_7

theorem firstPortKey97_0_7 : decide (((97,⟨3,1,1,1,2,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem163)
#print axioms firstPortKey97_0_7

theorem firstPortValues97Part0 : firstR97Part0.all firstRowOk = true := by
  simp only [firstR97Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue97_0_0, firstPortValue97_0_1, firstPortValue97_0_2, firstPortValue97_0_3, firstPortValue97_0_4, firstPortValue97_0_5, firstPortValue97_0_6, firstPortValue97_0_7]
#print axioms firstPortValues97Part0

theorem firstPortKeys97Part0 : firstR97Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR97Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey97_0_0, firstPortKey97_0_1, firstPortKey97_0_2, firstPortKey97_0_3, firstPortKey97_0_4, firstPortKey97_0_5, firstPortKey97_0_6, firstPortKey97_0_7, True.intro⟩
#print axioms firstPortKeys97Part0

private theorem firstPortValue97_1_0_batch :
    ((sparseRow (firstLookupBlock firstBlockCache 97) firstBEntry164.2) && (sparseRow (firstLookupBlock firstBlockCache 97) firstBEntry178.2)) = true := by decide +kernel

theorem firstPortValue97_1_0 : firstRowOk ((97,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 97 firstBEntry164 firstPortBLookup164 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue97_1_0_batch).1))
#print axioms firstPortValue97_1_0

theorem firstPortKey97_1_0 : decide (((97,⟨3,1,1,1,0,2⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem164)
#print axioms firstPortKey97_1_0

theorem firstPortValue97_1_1 : firstRowOk ((97,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 97 firstBEntry178 firstPortBLookup178 (decide_eq_true (sparseRow_zero (sparseRow_split firstPortValue97_1_0_batch).2))
#print axioms firstPortValue97_1_1

theorem firstPortKey97_1_1 : decide (((97,⟨3,1,1,2,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem178)
#print axioms firstPortKey97_1_1

theorem firstPortValues97Part1 : firstR97Part1.all firstRowOk = true := by
  simp only [firstR97Part1, List.all_cons, List.all_nil, Bool.true_and, firstPortValue97_1_0, firstPortValue97_1_1]
#print axioms firstPortValues97Part1

theorem firstPortKeys97Part1 : firstR97Part1.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR97Part1, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey97_1_0, firstPortKey97_1_1, True.intro⟩
#print axioms firstPortKeys97Part1

theorem firstPortValues97 : firstR97.all firstRowOk = true := by
  simp only [firstR97, List.all_append, Bool.true_and, firstPortValues97Part0, firstPortValues97Part1]
#print axioms firstPortValues97

theorem firstPortKeys97 : firstR97.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR97, List.all_append, Bool.true_and, firstPortKeys97Part0, firstPortKeys97Part1]
#print axioms firstPortKeys97

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue98_0_0_batch :
    (((sparseRow (firstLookupBlock firstBlockCache 98) firstBEntry110.2) && (sparseRow (firstLookupBlock firstBlockCache 98) firstBEntry111.2)) && ((sparseRow (firstLookupBlock firstBlockCache 98) firstBEntry112.2) && (sparseRow (firstLookupBlock firstBlockCache 98) firstBEntry118.2))) = true := by decide +kernel

theorem firstPortValue98_0_0 : firstRowOk ((98,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 98 firstBEntry110 firstPortBLookup110 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue98_0_0_batch).1).1))
#print axioms firstPortValue98_0_0

theorem firstPortKey98_0_0 : decide (((98,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey98_0_0

theorem firstPortValue98_0_1 : firstRowOk ((98,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 98 firstBEntry111 firstPortBLookup111 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue98_0_0_batch).1).2))
#print axioms firstPortValue98_0_1

theorem firstPortKey98_0_1 : decide (((98,⟨3,0,1,1,1,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem111)
#print axioms firstPortKey98_0_1

theorem firstPortValue98_0_2 : firstRowOk ((98,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 98 firstBEntry112 firstPortBLookup112 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue98_0_0_batch).2).1))
#print axioms firstPortValue98_0_2

theorem firstPortKey98_0_2 : decide (((98,⟨3,0,1,1,2,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem112)
#print axioms firstPortKey98_0_2

theorem firstPortValue98_0_3 : firstRowOk ((98,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 98 firstBEntry118 firstPortBLookup118 (decide_eq_true (sparseRow_zero (sparseRow_split (sparseRow_split firstPortValue98_0_0_batch).2).2))
#print axioms firstPortValue98_0_3

theorem firstPortKey98_0_3 : decide (((98,⟨3,0,1,1,0,1⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem118)
#print axioms firstPortKey98_0_3

theorem firstPortValues98Part0 : firstR98Part0.all firstRowOk = true := by
  simp only [firstR98Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue98_0_0, firstPortValue98_0_1, firstPortValue98_0_2, firstPortValue98_0_3]
#print axioms firstPortValues98Part0

theorem firstPortKeys98Part0 : firstR98Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR98Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey98_0_0, firstPortKey98_0_1, firstPortKey98_0_2, firstPortKey98_0_3, True.intro⟩
#print axioms firstPortKeys98Part0

theorem firstPortValues98 : firstR98.all firstRowOk = true := firstPortValues98Part0
#print axioms firstPortValues98

theorem firstPortKeys98 : firstR98.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys98Part0
#print axioms firstPortKeys98

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue99_0_0_batch :
    (sparseRow (firstLookupBlock firstBlockCache 99) firstBEntry110.2) = true := by decide +kernel

theorem firstPortValue99_0_0 : firstRowOk ((99,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 99 firstBEntry110 firstPortBLookup110 (decide_eq_true (sparseRow_zero firstPortValue99_0_0_batch))
#print axioms firstPortValue99_0_0

theorem firstPortKey99_0_0 : decide (((99,⟨3,0,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem110)
#print axioms firstPortKey99_0_0

theorem firstPortValues99Part0 : firstR99Part0.all firstRowOk = true := by
  simp only [firstR99Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue99_0_0]
#print axioms firstPortValues99Part0

theorem firstPortKeys99Part0 : firstR99Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR99Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey99_0_0, True.intro⟩
#print axioms firstPortKeys99Part0

theorem firstPortValues99 : firstR99.all firstRowOk = true := firstPortValues99Part0
#print axioms firstPortValues99

theorem firstPortKeys99 : firstR99.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys99Part0
#print axioms firstPortKeys99

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortValues100 : firstR100.all firstRowOk = true := rfl
#print axioms firstPortValues100

theorem firstPortKeys100 : firstR100.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := rfl
#print axioms firstPortKeys100

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree

private theorem firstPortValue101_0_0_batch :
    (sparseRow (firstLookupBlock firstBlockCache 101) firstBEntry154.2) = true := by decide +kernel

theorem firstPortValue101_0_0 : firstRowOk ((101,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey) = true :=
  firstPortEval 101 firstBEntry154 firstPortBLookup154 (decide_eq_true (sparseRow_zero firstPortValue101_0_0_batch))
#print axioms firstPortValue101_0_0

theorem firstPortKey101_0_0 : decide (((101,⟨3,1,1,1,0,0⟩) : ℕ × FirstRowKey).2 ∈ firstBTable.map Prod.fst) = true := decide_eq_true (List.mem_map_of_mem (f := Prod.fst) firstPortBMem154)
#print axioms firstPortKey101_0_0

theorem firstPortValues101Part0 : firstR101Part0.all firstRowOk = true := by
  simp only [firstR101Part0, List.all_cons, List.all_nil, Bool.true_and, firstPortValue101_0_0]
#print axioms firstPortValues101Part0

theorem firstPortKeys101Part0 : firstR101Part0.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := by
  simp only [firstR101Part0, List.all_cons, List.all_nil, Bool.and_eq_true]
  exact ⟨firstPortKey101_0_0, True.intro⟩
#print axioms firstPortKeys101Part0

theorem firstPortValues101 : firstR101.all firstRowOk = true := firstPortValues101Part0
#print axioms firstPortValues101

theorem firstPortKeys101 : firstR101.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeys101Part0
#print axioms firstPortKeys101

end Conjectures.Erdos.P931.FourThree
