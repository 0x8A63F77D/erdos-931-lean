module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2Offsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBatch0 : case2BBatch 0 = case2BPart0 := by
  change (case2BTable.drop 0).take 28 = case2BPart0
  rw [case2BPartDrop0]
  exact List.take_left' (l₂ := case2BPartTail1) case2BPartLen0
#print axioms case2PortBatch0

theorem case2PortBValid0 : case2BEntryCheck case2BEntry0 = true := by decide +kernel
#print axioms case2PortBValid0

theorem case2PortBLocal0 : case2BEntry0 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 0) (by decide)
  exact h
#print axioms case2PortBLocal0

theorem case2PortBValid1 : case2BEntryCheck case2BEntry1 = true := by decide +kernel
#print axioms case2PortBValid1

theorem case2PortBLocal1 : case2BEntry1 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 1) (by decide)
  exact h
#print axioms case2PortBLocal1

theorem case2PortBValid2 : case2BEntryCheck case2BEntry2 = true := by decide +kernel
#print axioms case2PortBValid2

theorem case2PortBLocal2 : case2BEntry2 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 2) (by decide)
  exact h
#print axioms case2PortBLocal2

theorem case2PortBValid3 : case2BEntryCheck case2BEntry3 = true := by decide +kernel
#print axioms case2PortBValid3

theorem case2PortBLocal3 : case2BEntry3 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 3) (by decide)
  exact h
#print axioms case2PortBLocal3

theorem case2PortBValid4 : case2BEntryCheck case2BEntry4 = true := by decide +kernel
#print axioms case2PortBValid4

theorem case2PortBLocal4 : case2BEntry4 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 4) (by decide)
  exact h
#print axioms case2PortBLocal4

theorem case2PortBValid5 : case2BEntryCheck case2BEntry5 = true := by decide +kernel
#print axioms case2PortBValid5

theorem case2PortBLocal5 : case2BEntry5 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 5) (by decide)
  exact h
#print axioms case2PortBLocal5

theorem case2PortBValid6 : case2BEntryCheck case2BEntry6 = true := by decide +kernel
#print axioms case2PortBValid6

theorem case2PortBLocal6 : case2BEntry6 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 6) (by decide)
  exact h
#print axioms case2PortBLocal6

theorem case2PortBValid7 : case2BEntryCheck case2BEntry7 = true := by decide +kernel
#print axioms case2PortBValid7

theorem case2PortBLocal7 : case2BEntry7 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 7) (by decide)
  exact h
#print axioms case2PortBLocal7

theorem case2PortBValid8 : case2BEntryCheck case2BEntry8 = true := by decide +kernel
#print axioms case2PortBValid8

theorem case2PortBLocal8 : case2BEntry8 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 8) (by decide)
  exact h
#print axioms case2PortBLocal8

theorem case2PortBValid9 : case2BEntryCheck case2BEntry9 = true := by decide +kernel
#print axioms case2PortBValid9

theorem case2PortBLocal9 : case2BEntry9 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 9) (by decide)
  exact h
#print axioms case2PortBLocal9

theorem case2PortBValid10 : case2BEntryCheck case2BEntry10 = true := by decide +kernel
#print axioms case2PortBValid10

theorem case2PortBLocal10 : case2BEntry10 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 10) (by decide)
  exact h
#print axioms case2PortBLocal10

theorem case2PortBValid11 : case2BEntryCheck case2BEntry11 = true := by decide +kernel
#print axioms case2PortBValid11

theorem case2PortBLocal11 : case2BEntry11 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 11) (by decide)
  exact h
#print axioms case2PortBLocal11

theorem case2PortBValid12 : case2BEntryCheck case2BEntry12 = true := by decide +kernel
#print axioms case2PortBValid12

theorem case2PortBLocal12 : case2BEntry12 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 12) (by decide)
  exact h
#print axioms case2PortBLocal12

theorem case2PortBValid13 : case2BEntryCheck case2BEntry13 = true := by decide +kernel
#print axioms case2PortBValid13

theorem case2PortBLocal13 : case2BEntry13 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 13) (by decide)
  exact h
#print axioms case2PortBLocal13

theorem case2PortBValid14 : case2BEntryCheck case2BEntry14 = true := by decide +kernel
#print axioms case2PortBValid14

theorem case2PortBLocal14 : case2BEntry14 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 14) (by decide)
  exact h
#print axioms case2PortBLocal14

theorem case2PortBValid15 : case2BEntryCheck case2BEntry15 = true := by decide +kernel
#print axioms case2PortBValid15

theorem case2PortBLocal15 : case2BEntry15 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 15) (by decide)
  exact h
#print axioms case2PortBLocal15

theorem case2PortBValid16 : case2BEntryCheck case2BEntry16 = true := by decide +kernel
#print axioms case2PortBValid16

theorem case2PortBLocal16 : case2BEntry16 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 16) (by decide)
  exact h
#print axioms case2PortBLocal16

theorem case2PortBValid17 : case2BEntryCheck case2BEntry17 = true := by decide +kernel
#print axioms case2PortBValid17

theorem case2PortBLocal17 : case2BEntry17 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 17) (by decide)
  exact h
#print axioms case2PortBLocal17

theorem case2PortBValid18 : case2BEntryCheck case2BEntry18 = true := by decide +kernel
#print axioms case2PortBValid18

theorem case2PortBLocal18 : case2BEntry18 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 18) (by decide)
  exact h
#print axioms case2PortBLocal18

theorem case2PortBValid19 : case2BEntryCheck case2BEntry19 = true := by decide +kernel
#print axioms case2PortBValid19

theorem case2PortBLocal19 : case2BEntry19 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 19) (by decide)
  exact h
#print axioms case2PortBLocal19

theorem case2PortBValid20 : case2BEntryCheck case2BEntry20 = true := by decide +kernel
#print axioms case2PortBValid20

theorem case2PortBLocal20 : case2BEntry20 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 20) (by decide)
  exact h
#print axioms case2PortBLocal20

theorem case2PortBValid21 : case2BEntryCheck case2BEntry21 = true := by decide +kernel
#print axioms case2PortBValid21

theorem case2PortBLocal21 : case2BEntry21 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 21) (by decide)
  exact h
#print axioms case2PortBLocal21

theorem case2PortBValid22 : case2BEntryCheck case2BEntry22 = true := by decide +kernel
#print axioms case2PortBValid22

theorem case2PortBLocal22 : case2BEntry22 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 22) (by decide)
  exact h
#print axioms case2PortBLocal22

theorem case2PortBValid23 : case2BEntryCheck case2BEntry23 = true := by decide +kernel
#print axioms case2PortBValid23

theorem case2PortBLocal23 : case2BEntry23 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 23) (by decide)
  exact h
#print axioms case2PortBLocal23

theorem case2PortBValid24 : case2BEntryCheck case2BEntry24 = true := by decide +kernel
#print axioms case2PortBValid24

theorem case2PortBLocal24 : case2BEntry24 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 24) (by decide)
  exact h
#print axioms case2PortBLocal24

theorem case2PortBValid25 : case2BEntryCheck case2BEntry25 = true := by decide +kernel
#print axioms case2PortBValid25

theorem case2PortBLocal25 : case2BEntry25 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 25) (by decide)
  exact h
#print axioms case2PortBLocal25

theorem case2PortBValid26 : case2BEntryCheck case2BEntry26 = true := by decide +kernel
#print axioms case2PortBValid26

theorem case2PortBLocal26 : case2BEntry26 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 26) (by decide)
  exact h
#print axioms case2PortBLocal26

theorem case2PortBValid27 : case2BEntryCheck case2BEntry27 = true := by decide +kernel
#print axioms case2PortBValid27

theorem case2PortBLocal27 : case2BEntry27 ∈ case2BPart0 := by
  have h := List.getElem_mem (l := case2BPart0) (n := 27) (by decide)
  exact h
#print axioms case2PortBLocal27

theorem case2BBatchValid0 : (case2BBatch 0).all case2BEntryCheck = true := by
  rw [case2PortBatch0]
  simp only [case2BPart0, List.all_cons, List.all_nil, Bool.true_and, case2PortBValid0, case2PortBValid1, case2PortBValid2, case2PortBValid3, case2PortBValid4, case2PortBValid5, case2PortBValid6, case2PortBValid7, case2PortBValid8, case2PortBValid9, case2PortBValid10, case2PortBValid11, case2PortBValid12, case2PortBValid13, case2PortBValid14, case2PortBValid15, case2PortBValid16, case2PortBValid17, case2PortBValid18, case2PortBValid19, case2PortBValid20, case2PortBValid21, case2PortBValid22, case2PortBValid23, case2PortBValid24, case2PortBValid25, case2PortBValid26, case2PortBValid27]
#print axioms case2BBatchValid0

theorem case2BKeyBatchNodup0 : (case2BKeyBatch 0).Nodup := by
  unfold case2BKeyBatch
  rw [case2PortBatch0]
  decide +kernel
#print axioms case2BKeyBatchNodup0

theorem case2PortBCross0_1 : ∀ a ∈ (case2BPart0.map Prod.fst), ∀ b ∈ (case2BPart1.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross0_1

theorem case2PortBCross0_2 : ∀ a ∈ (case2BPart0.map Prod.fst), ∀ b ∈ (case2BPart2.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross0_2

theorem case2PortBCross0_3 : ∀ a ∈ (case2BPart0.map Prod.fst), ∀ b ∈ (case2BPart3.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross0_3

theorem case2PortBCross0_4 : ∀ a ∈ (case2BPart0.map Prod.fst), ∀ b ∈ (case2BPart4.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross0_4

theorem case2PortBCross0_5 : ∀ a ∈ (case2BPart0.map Prod.fst), ∀ b ∈ (case2BPart5.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross0_5

theorem case2PortBCross0_6 : ∀ a ∈ (case2BPart0.map Prod.fst), ∀ b ∈ (case2BPart6.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross0_6

theorem case2PortBCross0_7 : ∀ a ∈ (case2BPart0.map Prod.fst), ∀ b ∈ (case2BPart7.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross0_7

end Conjectures.Erdos.P931.FourThree
