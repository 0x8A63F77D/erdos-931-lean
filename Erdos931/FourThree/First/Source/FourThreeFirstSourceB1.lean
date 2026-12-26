module
public import Erdos931.FourThree.First.Core.FourThreeFirstOffsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortBatch1 : firstBBatch 1 = firstBPart1 := by
  change (firstBTable.drop 28).take 28 = firstBPart1
  rw [firstBPartDrop1]
  exact List.take_left' (l₂ := firstBPartTail2) firstBPartLen1
#print axioms firstPortBatch1

theorem firstPortBValid28 : firstBEntryCheck firstBEntry28 = true := by decide +kernel
#print axioms firstPortBValid28

theorem firstPortBLocal28 : firstBEntry28 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 0) (by decide)
  exact h
#print axioms firstPortBLocal28

theorem firstPortBValid29 : firstBEntryCheck firstBEntry29 = true := by decide +kernel
#print axioms firstPortBValid29

theorem firstPortBLocal29 : firstBEntry29 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 1) (by decide)
  exact h
#print axioms firstPortBLocal29

theorem firstPortBValid30 : firstBEntryCheck firstBEntry30 = true := by decide +kernel
#print axioms firstPortBValid30

theorem firstPortBLocal30 : firstBEntry30 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 2) (by decide)
  exact h
#print axioms firstPortBLocal30

theorem firstPortBValid31 : firstBEntryCheck firstBEntry31 = true := by decide +kernel
#print axioms firstPortBValid31

theorem firstPortBLocal31 : firstBEntry31 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 3) (by decide)
  exact h
#print axioms firstPortBLocal31

theorem firstPortBValid32 : firstBEntryCheck firstBEntry32 = true := by decide +kernel
#print axioms firstPortBValid32

theorem firstPortBLocal32 : firstBEntry32 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 4) (by decide)
  exact h
#print axioms firstPortBLocal32

theorem firstPortBValid33 : firstBEntryCheck firstBEntry33 = true := by decide +kernel
#print axioms firstPortBValid33

theorem firstPortBLocal33 : firstBEntry33 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 5) (by decide)
  exact h
#print axioms firstPortBLocal33

theorem firstPortBValid34 : firstBEntryCheck firstBEntry34 = true := by decide +kernel
#print axioms firstPortBValid34

theorem firstPortBLocal34 : firstBEntry34 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 6) (by decide)
  exact h
#print axioms firstPortBLocal34

theorem firstPortBValid35 : firstBEntryCheck firstBEntry35 = true := by decide +kernel
#print axioms firstPortBValid35

theorem firstPortBLocal35 : firstBEntry35 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 7) (by decide)
  exact h
#print axioms firstPortBLocal35

theorem firstPortBValid36 : firstBEntryCheck firstBEntry36 = true := by decide +kernel
#print axioms firstPortBValid36

theorem firstPortBLocal36 : firstBEntry36 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 8) (by decide)
  exact h
#print axioms firstPortBLocal36

theorem firstPortBValid37 : firstBEntryCheck firstBEntry37 = true := by decide +kernel
#print axioms firstPortBValid37

theorem firstPortBLocal37 : firstBEntry37 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 9) (by decide)
  exact h
#print axioms firstPortBLocal37

theorem firstPortBValid38 : firstBEntryCheck firstBEntry38 = true := by decide +kernel
#print axioms firstPortBValid38

theorem firstPortBLocal38 : firstBEntry38 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 10) (by decide)
  exact h
#print axioms firstPortBLocal38

theorem firstPortBValid39 : firstBEntryCheck firstBEntry39 = true := by decide +kernel
#print axioms firstPortBValid39

theorem firstPortBLocal39 : firstBEntry39 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 11) (by decide)
  exact h
#print axioms firstPortBLocal39

theorem firstPortBValid40 : firstBEntryCheck firstBEntry40 = true := by decide +kernel
#print axioms firstPortBValid40

theorem firstPortBLocal40 : firstBEntry40 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 12) (by decide)
  exact h
#print axioms firstPortBLocal40

theorem firstPortBValid41 : firstBEntryCheck firstBEntry41 = true := by decide +kernel
#print axioms firstPortBValid41

theorem firstPortBLocal41 : firstBEntry41 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 13) (by decide)
  exact h
#print axioms firstPortBLocal41

theorem firstPortBValid42 : firstBEntryCheck firstBEntry42 = true := by decide +kernel
#print axioms firstPortBValid42

theorem firstPortBLocal42 : firstBEntry42 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 14) (by decide)
  exact h
#print axioms firstPortBLocal42

theorem firstPortBValid43 : firstBEntryCheck firstBEntry43 = true := by decide +kernel
#print axioms firstPortBValid43

theorem firstPortBLocal43 : firstBEntry43 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 15) (by decide)
  exact h
#print axioms firstPortBLocal43

theorem firstPortBValid44 : firstBEntryCheck firstBEntry44 = true := by decide +kernel
#print axioms firstPortBValid44

theorem firstPortBLocal44 : firstBEntry44 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 16) (by decide)
  exact h
#print axioms firstPortBLocal44

theorem firstPortBValid45 : firstBEntryCheck firstBEntry45 = true := by decide +kernel
#print axioms firstPortBValid45

theorem firstPortBLocal45 : firstBEntry45 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 17) (by decide)
  exact h
#print axioms firstPortBLocal45

theorem firstPortBValid46 : firstBEntryCheck firstBEntry46 = true := by decide +kernel
#print axioms firstPortBValid46

theorem firstPortBLocal46 : firstBEntry46 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 18) (by decide)
  exact h
#print axioms firstPortBLocal46

theorem firstPortBValid47 : firstBEntryCheck firstBEntry47 = true := by decide +kernel
#print axioms firstPortBValid47

theorem firstPortBLocal47 : firstBEntry47 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 19) (by decide)
  exact h
#print axioms firstPortBLocal47

theorem firstPortBValid48 : firstBEntryCheck firstBEntry48 = true := by decide +kernel
#print axioms firstPortBValid48

theorem firstPortBLocal48 : firstBEntry48 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 20) (by decide)
  exact h
#print axioms firstPortBLocal48

theorem firstPortBValid49 : firstBEntryCheck firstBEntry49 = true := by decide +kernel
#print axioms firstPortBValid49

theorem firstPortBLocal49 : firstBEntry49 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 21) (by decide)
  exact h
#print axioms firstPortBLocal49

theorem firstPortBValid50 : firstBEntryCheck firstBEntry50 = true := by decide +kernel
#print axioms firstPortBValid50

theorem firstPortBLocal50 : firstBEntry50 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 22) (by decide)
  exact h
#print axioms firstPortBLocal50

theorem firstPortBValid51 : firstBEntryCheck firstBEntry51 = true := by decide +kernel
#print axioms firstPortBValid51

theorem firstPortBLocal51 : firstBEntry51 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 23) (by decide)
  exact h
#print axioms firstPortBLocal51

theorem firstPortBValid52 : firstBEntryCheck firstBEntry52 = true := by decide +kernel
#print axioms firstPortBValid52

theorem firstPortBLocal52 : firstBEntry52 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 24) (by decide)
  exact h
#print axioms firstPortBLocal52

theorem firstPortBValid53 : firstBEntryCheck firstBEntry53 = true := by decide +kernel
#print axioms firstPortBValid53

theorem firstPortBLocal53 : firstBEntry53 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 25) (by decide)
  exact h
#print axioms firstPortBLocal53

theorem firstPortBValid54 : firstBEntryCheck firstBEntry54 = true := by decide +kernel
#print axioms firstPortBValid54

theorem firstPortBLocal54 : firstBEntry54 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 26) (by decide)
  exact h
#print axioms firstPortBLocal54

theorem firstPortBValid55 : firstBEntryCheck firstBEntry55 = true := by decide +kernel
#print axioms firstPortBValid55

theorem firstPortBLocal55 : firstBEntry55 ∈ firstBPart1 := by
  have h := List.getElem_mem (l := firstBPart1) (n := 27) (by decide)
  exact h
#print axioms firstPortBLocal55

theorem firstBBatchValid1 : (firstBBatch 1).all firstBEntryCheck = true := by
  rw [firstPortBatch1]
  simp only [firstBPart1, List.all_cons, List.all_nil, Bool.true_and, firstPortBValid28, firstPortBValid29, firstPortBValid30, firstPortBValid31, firstPortBValid32, firstPortBValid33, firstPortBValid34, firstPortBValid35, firstPortBValid36, firstPortBValid37, firstPortBValid38, firstPortBValid39, firstPortBValid40, firstPortBValid41, firstPortBValid42, firstPortBValid43, firstPortBValid44, firstPortBValid45, firstPortBValid46, firstPortBValid47, firstPortBValid48, firstPortBValid49, firstPortBValid50, firstPortBValid51, firstPortBValid52, firstPortBValid53, firstPortBValid54, firstPortBValid55]
#print axioms firstBBatchValid1

theorem firstBKeyBatchNodup1 : (firstBKeyBatch 1).Nodup := by
  unfold firstBKeyBatch
  rw [firstPortBatch1]
  decide +kernel
#print axioms firstBKeyBatchNodup1

theorem firstPortBCross1_2 : ∀ a ∈ (firstBPart1.map Prod.fst), ∀ b ∈ (firstBPart2.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross1_2

theorem firstPortBCross1_3 : ∀ a ∈ (firstBPart1.map Prod.fst), ∀ b ∈ (firstBPart3.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross1_3

theorem firstPortBCross1_4 : ∀ a ∈ (firstBPart1.map Prod.fst), ∀ b ∈ (firstBPart4.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross1_4

theorem firstPortBCross1_5 : ∀ a ∈ (firstBPart1.map Prod.fst), ∀ b ∈ (firstBPart5.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross1_5

theorem firstPortBCross1_6 : ∀ a ∈ (firstBPart1.map Prod.fst), ∀ b ∈ (firstBPart6.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross1_6

theorem firstPortBCross1_7 : ∀ a ∈ (firstBPart1.map Prod.fst), ∀ b ∈ (firstBPart7.map Prod.fst), a ≠ b := firstPortDisjoint _ _ (by decide +kernel)
#print axioms firstPortBCross1_7

end Conjectures.Erdos.P931.FourThree
