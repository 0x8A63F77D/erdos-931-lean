module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3Offsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBatch1 : case3BBatch 1 = case3BPart1 := by
  change (case3BTable.drop 28).take 28 = case3BPart1
  rw [case3BPartDrop1]
  exact List.take_left' (l₂ := case3BPartTail2) case3BPartLen1
#print axioms case3PortBatch1

theorem case3PortBValid28 : case3BEntryCheck case3BEntry28 = true := by decide +kernel
#print axioms case3PortBValid28

theorem case3PortBLocal28 : case3BEntry28 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 0) (by decide)
  exact h
#print axioms case3PortBLocal28

theorem case3PortBValid29 : case3BEntryCheck case3BEntry29 = true := by decide +kernel
#print axioms case3PortBValid29

theorem case3PortBLocal29 : case3BEntry29 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 1) (by decide)
  exact h
#print axioms case3PortBLocal29

theorem case3PortBValid30 : case3BEntryCheck case3BEntry30 = true := by decide +kernel
#print axioms case3PortBValid30

theorem case3PortBLocal30 : case3BEntry30 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 2) (by decide)
  exact h
#print axioms case3PortBLocal30

theorem case3PortBValid31 : case3BEntryCheck case3BEntry31 = true := by decide +kernel
#print axioms case3PortBValid31

theorem case3PortBLocal31 : case3BEntry31 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 3) (by decide)
  exact h
#print axioms case3PortBLocal31

theorem case3PortBValid32 : case3BEntryCheck case3BEntry32 = true := by decide +kernel
#print axioms case3PortBValid32

theorem case3PortBLocal32 : case3BEntry32 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 4) (by decide)
  exact h
#print axioms case3PortBLocal32

theorem case3PortBValid33 : case3BEntryCheck case3BEntry33 = true := by decide +kernel
#print axioms case3PortBValid33

theorem case3PortBLocal33 : case3BEntry33 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 5) (by decide)
  exact h
#print axioms case3PortBLocal33

theorem case3PortBValid34 : case3BEntryCheck case3BEntry34 = true := by decide +kernel
#print axioms case3PortBValid34

theorem case3PortBLocal34 : case3BEntry34 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 6) (by decide)
  exact h
#print axioms case3PortBLocal34

theorem case3PortBValid35 : case3BEntryCheck case3BEntry35 = true := by decide +kernel
#print axioms case3PortBValid35

theorem case3PortBLocal35 : case3BEntry35 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 7) (by decide)
  exact h
#print axioms case3PortBLocal35

theorem case3PortBValid36 : case3BEntryCheck case3BEntry36 = true := by decide +kernel
#print axioms case3PortBValid36

theorem case3PortBLocal36 : case3BEntry36 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 8) (by decide)
  exact h
#print axioms case3PortBLocal36

theorem case3PortBValid37 : case3BEntryCheck case3BEntry37 = true := by decide +kernel
#print axioms case3PortBValid37

theorem case3PortBLocal37 : case3BEntry37 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 9) (by decide)
  exact h
#print axioms case3PortBLocal37

theorem case3PortBValid38 : case3BEntryCheck case3BEntry38 = true := by decide +kernel
#print axioms case3PortBValid38

theorem case3PortBLocal38 : case3BEntry38 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 10) (by decide)
  exact h
#print axioms case3PortBLocal38

theorem case3PortBValid39 : case3BEntryCheck case3BEntry39 = true := by decide +kernel
#print axioms case3PortBValid39

theorem case3PortBLocal39 : case3BEntry39 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 11) (by decide)
  exact h
#print axioms case3PortBLocal39

theorem case3PortBValid40 : case3BEntryCheck case3BEntry40 = true := by decide +kernel
#print axioms case3PortBValid40

theorem case3PortBLocal40 : case3BEntry40 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 12) (by decide)
  exact h
#print axioms case3PortBLocal40

theorem case3PortBValid41 : case3BEntryCheck case3BEntry41 = true := by decide +kernel
#print axioms case3PortBValid41

theorem case3PortBLocal41 : case3BEntry41 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 13) (by decide)
  exact h
#print axioms case3PortBLocal41

theorem case3PortBValid42 : case3BEntryCheck case3BEntry42 = true := by decide +kernel
#print axioms case3PortBValid42

theorem case3PortBLocal42 : case3BEntry42 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 14) (by decide)
  exact h
#print axioms case3PortBLocal42

theorem case3PortBValid43 : case3BEntryCheck case3BEntry43 = true := by decide +kernel
#print axioms case3PortBValid43

theorem case3PortBLocal43 : case3BEntry43 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 15) (by decide)
  exact h
#print axioms case3PortBLocal43

theorem case3PortBValid44 : case3BEntryCheck case3BEntry44 = true := by decide +kernel
#print axioms case3PortBValid44

theorem case3PortBLocal44 : case3BEntry44 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 16) (by decide)
  exact h
#print axioms case3PortBLocal44

theorem case3PortBValid45 : case3BEntryCheck case3BEntry45 = true := by decide +kernel
#print axioms case3PortBValid45

theorem case3PortBLocal45 : case3BEntry45 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 17) (by decide)
  exact h
#print axioms case3PortBLocal45

theorem case3PortBValid46 : case3BEntryCheck case3BEntry46 = true := by decide +kernel
#print axioms case3PortBValid46

theorem case3PortBLocal46 : case3BEntry46 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 18) (by decide)
  exact h
#print axioms case3PortBLocal46

theorem case3PortBValid47 : case3BEntryCheck case3BEntry47 = true := by decide +kernel
#print axioms case3PortBValid47

theorem case3PortBLocal47 : case3BEntry47 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 19) (by decide)
  exact h
#print axioms case3PortBLocal47

theorem case3PortBValid48 : case3BEntryCheck case3BEntry48 = true := by decide +kernel
#print axioms case3PortBValid48

theorem case3PortBLocal48 : case3BEntry48 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 20) (by decide)
  exact h
#print axioms case3PortBLocal48

theorem case3PortBValid49 : case3BEntryCheck case3BEntry49 = true := by decide +kernel
#print axioms case3PortBValid49

theorem case3PortBLocal49 : case3BEntry49 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 21) (by decide)
  exact h
#print axioms case3PortBLocal49

theorem case3PortBValid50 : case3BEntryCheck case3BEntry50 = true := by decide +kernel
#print axioms case3PortBValid50

theorem case3PortBLocal50 : case3BEntry50 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 22) (by decide)
  exact h
#print axioms case3PortBLocal50

theorem case3PortBValid51 : case3BEntryCheck case3BEntry51 = true := by decide +kernel
#print axioms case3PortBValid51

theorem case3PortBLocal51 : case3BEntry51 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 23) (by decide)
  exact h
#print axioms case3PortBLocal51

theorem case3PortBValid52 : case3BEntryCheck case3BEntry52 = true := by decide +kernel
#print axioms case3PortBValid52

theorem case3PortBLocal52 : case3BEntry52 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 24) (by decide)
  exact h
#print axioms case3PortBLocal52

theorem case3PortBValid53 : case3BEntryCheck case3BEntry53 = true := by decide +kernel
#print axioms case3PortBValid53

theorem case3PortBLocal53 : case3BEntry53 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 25) (by decide)
  exact h
#print axioms case3PortBLocal53

theorem case3PortBValid54 : case3BEntryCheck case3BEntry54 = true := by decide +kernel
#print axioms case3PortBValid54

theorem case3PortBLocal54 : case3BEntry54 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 26) (by decide)
  exact h
#print axioms case3PortBLocal54

theorem case3PortBValid55 : case3BEntryCheck case3BEntry55 = true := by decide +kernel
#print axioms case3PortBValid55

theorem case3PortBLocal55 : case3BEntry55 ∈ case3BPart1 := by
  have h := List.getElem_mem (l := case3BPart1) (n := 27) (by decide)
  exact h
#print axioms case3PortBLocal55

theorem case3BBatchValid1 : (case3BBatch 1).all case3BEntryCheck = true := by
  rw [case3PortBatch1]
  simp only [case3BPart1, List.all_cons, List.all_nil, Bool.true_and, case3PortBValid28, case3PortBValid29, case3PortBValid30, case3PortBValid31, case3PortBValid32, case3PortBValid33, case3PortBValid34, case3PortBValid35, case3PortBValid36, case3PortBValid37, case3PortBValid38, case3PortBValid39, case3PortBValid40, case3PortBValid41, case3PortBValid42, case3PortBValid43, case3PortBValid44, case3PortBValid45, case3PortBValid46, case3PortBValid47, case3PortBValid48, case3PortBValid49, case3PortBValid50, case3PortBValid51, case3PortBValid52, case3PortBValid53, case3PortBValid54, case3PortBValid55]
#print axioms case3BBatchValid1

theorem case3BKeyBatchNodup1 : (case3BKeyBatch 1).Nodup := by
  unfold case3BKeyBatch
  rw [case3PortBatch1]
  decide +kernel
#print axioms case3BKeyBatchNodup1

theorem case3PortBCross1_2 : ∀ a ∈ (case3BPart1.map Prod.fst), ∀ b ∈ (case3BPart2.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross1_2

theorem case3PortBCross1_3 : ∀ a ∈ (case3BPart1.map Prod.fst), ∀ b ∈ (case3BPart3.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross1_3

theorem case3PortBCross1_4 : ∀ a ∈ (case3BPart1.map Prod.fst), ∀ b ∈ (case3BPart4.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross1_4

theorem case3PortBCross1_5 : ∀ a ∈ (case3BPart1.map Prod.fst), ∀ b ∈ (case3BPart5.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross1_5

theorem case3PortBCross1_6 : ∀ a ∈ (case3BPart1.map Prod.fst), ∀ b ∈ (case3BPart6.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross1_6

theorem case3PortBCross1_7 : ∀ a ∈ (case3BPart1.map Prod.fst), ∀ b ∈ (case3BPart7.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross1_7

theorem case3PortBCross1_8 : ∀ a ∈ (case3BPart1.map Prod.fst), ∀ b ∈ (case3BPart8.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross1_8

theorem case3PortBCross1_9 : ∀ a ∈ (case3BPart1.map Prod.fst), ∀ b ∈ (case3BPart9.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross1_9

end Conjectures.Erdos.P931.FourThree
