module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2Offsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBatch1 : case2BBatch 1 = case2BPart1 := by
  change (case2BTable.drop 28).take 28 = case2BPart1
  rw [case2BPartDrop1]
  exact List.take_left' (l₂ := case2BPartTail2) case2BPartLen1
#print axioms case2PortBatch1

theorem case2PortBValid28 : case2BEntryCheck case2BEntry28 = true := by decide +kernel
#print axioms case2PortBValid28

theorem case2PortBLocal28 : case2BEntry28 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 0) (by decide)
  exact h
#print axioms case2PortBLocal28

theorem case2PortBValid29 : case2BEntryCheck case2BEntry29 = true := by decide +kernel
#print axioms case2PortBValid29

theorem case2PortBLocal29 : case2BEntry29 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 1) (by decide)
  exact h
#print axioms case2PortBLocal29

theorem case2PortBValid30 : case2BEntryCheck case2BEntry30 = true := by decide +kernel
#print axioms case2PortBValid30

theorem case2PortBLocal30 : case2BEntry30 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 2) (by decide)
  exact h
#print axioms case2PortBLocal30

theorem case2PortBValid31 : case2BEntryCheck case2BEntry31 = true := by decide +kernel
#print axioms case2PortBValid31

theorem case2PortBLocal31 : case2BEntry31 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 3) (by decide)
  exact h
#print axioms case2PortBLocal31

theorem case2PortBValid32 : case2BEntryCheck case2BEntry32 = true := by decide +kernel
#print axioms case2PortBValid32

theorem case2PortBLocal32 : case2BEntry32 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 4) (by decide)
  exact h
#print axioms case2PortBLocal32

theorem case2PortBValid33 : case2BEntryCheck case2BEntry33 = true := by decide +kernel
#print axioms case2PortBValid33

theorem case2PortBLocal33 : case2BEntry33 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 5) (by decide)
  exact h
#print axioms case2PortBLocal33

theorem case2PortBValid34 : case2BEntryCheck case2BEntry34 = true := by decide +kernel
#print axioms case2PortBValid34

theorem case2PortBLocal34 : case2BEntry34 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 6) (by decide)
  exact h
#print axioms case2PortBLocal34

theorem case2PortBValid35 : case2BEntryCheck case2BEntry35 = true := by decide +kernel
#print axioms case2PortBValid35

theorem case2PortBLocal35 : case2BEntry35 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 7) (by decide)
  exact h
#print axioms case2PortBLocal35

theorem case2PortBValid36 : case2BEntryCheck case2BEntry36 = true := by decide +kernel
#print axioms case2PortBValid36

theorem case2PortBLocal36 : case2BEntry36 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 8) (by decide)
  exact h
#print axioms case2PortBLocal36

theorem case2PortBValid37 : case2BEntryCheck case2BEntry37 = true := by decide +kernel
#print axioms case2PortBValid37

theorem case2PortBLocal37 : case2BEntry37 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 9) (by decide)
  exact h
#print axioms case2PortBLocal37

theorem case2PortBValid38 : case2BEntryCheck case2BEntry38 = true := by decide +kernel
#print axioms case2PortBValid38

theorem case2PortBLocal38 : case2BEntry38 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 10) (by decide)
  exact h
#print axioms case2PortBLocal38

theorem case2PortBValid39 : case2BEntryCheck case2BEntry39 = true := by decide +kernel
#print axioms case2PortBValid39

theorem case2PortBLocal39 : case2BEntry39 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 11) (by decide)
  exact h
#print axioms case2PortBLocal39

theorem case2PortBValid40 : case2BEntryCheck case2BEntry40 = true := by decide +kernel
#print axioms case2PortBValid40

theorem case2PortBLocal40 : case2BEntry40 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 12) (by decide)
  exact h
#print axioms case2PortBLocal40

theorem case2PortBValid41 : case2BEntryCheck case2BEntry41 = true := by decide +kernel
#print axioms case2PortBValid41

theorem case2PortBLocal41 : case2BEntry41 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 13) (by decide)
  exact h
#print axioms case2PortBLocal41

theorem case2PortBValid42 : case2BEntryCheck case2BEntry42 = true := by decide +kernel
#print axioms case2PortBValid42

theorem case2PortBLocal42 : case2BEntry42 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 14) (by decide)
  exact h
#print axioms case2PortBLocal42

theorem case2PortBValid43 : case2BEntryCheck case2BEntry43 = true := by decide +kernel
#print axioms case2PortBValid43

theorem case2PortBLocal43 : case2BEntry43 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 15) (by decide)
  exact h
#print axioms case2PortBLocal43

theorem case2PortBValid44 : case2BEntryCheck case2BEntry44 = true := by decide +kernel
#print axioms case2PortBValid44

theorem case2PortBLocal44 : case2BEntry44 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 16) (by decide)
  exact h
#print axioms case2PortBLocal44

theorem case2PortBValid45 : case2BEntryCheck case2BEntry45 = true := by decide +kernel
#print axioms case2PortBValid45

theorem case2PortBLocal45 : case2BEntry45 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 17) (by decide)
  exact h
#print axioms case2PortBLocal45

theorem case2PortBValid46 : case2BEntryCheck case2BEntry46 = true := by decide +kernel
#print axioms case2PortBValid46

theorem case2PortBLocal46 : case2BEntry46 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 18) (by decide)
  exact h
#print axioms case2PortBLocal46

theorem case2PortBValid47 : case2BEntryCheck case2BEntry47 = true := by decide +kernel
#print axioms case2PortBValid47

theorem case2PortBLocal47 : case2BEntry47 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 19) (by decide)
  exact h
#print axioms case2PortBLocal47

theorem case2PortBValid48 : case2BEntryCheck case2BEntry48 = true := by decide +kernel
#print axioms case2PortBValid48

theorem case2PortBLocal48 : case2BEntry48 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 20) (by decide)
  exact h
#print axioms case2PortBLocal48

theorem case2PortBValid49 : case2BEntryCheck case2BEntry49 = true := by decide +kernel
#print axioms case2PortBValid49

theorem case2PortBLocal49 : case2BEntry49 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 21) (by decide)
  exact h
#print axioms case2PortBLocal49

theorem case2PortBValid50 : case2BEntryCheck case2BEntry50 = true := by decide +kernel
#print axioms case2PortBValid50

theorem case2PortBLocal50 : case2BEntry50 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 22) (by decide)
  exact h
#print axioms case2PortBLocal50

theorem case2PortBValid51 : case2BEntryCheck case2BEntry51 = true := by decide +kernel
#print axioms case2PortBValid51

theorem case2PortBLocal51 : case2BEntry51 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 23) (by decide)
  exact h
#print axioms case2PortBLocal51

theorem case2PortBValid52 : case2BEntryCheck case2BEntry52 = true := by decide +kernel
#print axioms case2PortBValid52

theorem case2PortBLocal52 : case2BEntry52 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 24) (by decide)
  exact h
#print axioms case2PortBLocal52

theorem case2PortBValid53 : case2BEntryCheck case2BEntry53 = true := by decide +kernel
#print axioms case2PortBValid53

theorem case2PortBLocal53 : case2BEntry53 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 25) (by decide)
  exact h
#print axioms case2PortBLocal53

theorem case2PortBValid54 : case2BEntryCheck case2BEntry54 = true := by decide +kernel
#print axioms case2PortBValid54

theorem case2PortBLocal54 : case2BEntry54 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 26) (by decide)
  exact h
#print axioms case2PortBLocal54

theorem case2PortBValid55 : case2BEntryCheck case2BEntry55 = true := by decide +kernel
#print axioms case2PortBValid55

theorem case2PortBLocal55 : case2BEntry55 ∈ case2BPart1 := by
  have h := List.getElem_mem (l := case2BPart1) (n := 27) (by decide)
  exact h
#print axioms case2PortBLocal55

theorem case2BBatchValid1 : (case2BBatch 1).all case2BEntryCheck = true := by
  rw [case2PortBatch1]
  simp only [case2BPart1, List.all_cons, List.all_nil, Bool.true_and, case2PortBValid28, case2PortBValid29, case2PortBValid30, case2PortBValid31, case2PortBValid32, case2PortBValid33, case2PortBValid34, case2PortBValid35, case2PortBValid36, case2PortBValid37, case2PortBValid38, case2PortBValid39, case2PortBValid40, case2PortBValid41, case2PortBValid42, case2PortBValid43, case2PortBValid44, case2PortBValid45, case2PortBValid46, case2PortBValid47, case2PortBValid48, case2PortBValid49, case2PortBValid50, case2PortBValid51, case2PortBValid52, case2PortBValid53, case2PortBValid54, case2PortBValid55]
#print axioms case2BBatchValid1

theorem case2BKeyBatchNodup1 : (case2BKeyBatch 1).Nodup := by
  unfold case2BKeyBatch
  rw [case2PortBatch1]
  decide +kernel
#print axioms case2BKeyBatchNodup1

theorem case2PortBCross1_2 : ∀ a ∈ (case2BPart1.map Prod.fst), ∀ b ∈ (case2BPart2.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross1_2

theorem case2PortBCross1_3 : ∀ a ∈ (case2BPart1.map Prod.fst), ∀ b ∈ (case2BPart3.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross1_3

theorem case2PortBCross1_4 : ∀ a ∈ (case2BPart1.map Prod.fst), ∀ b ∈ (case2BPart4.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross1_4

theorem case2PortBCross1_5 : ∀ a ∈ (case2BPart1.map Prod.fst), ∀ b ∈ (case2BPart5.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross1_5

theorem case2PortBCross1_6 : ∀ a ∈ (case2BPart1.map Prod.fst), ∀ b ∈ (case2BPart6.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross1_6

theorem case2PortBCross1_7 : ∀ a ∈ (case2BPart1.map Prod.fst), ∀ b ∈ (case2BPart7.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross1_7

end Conjectures.Erdos.P931.FourThree
