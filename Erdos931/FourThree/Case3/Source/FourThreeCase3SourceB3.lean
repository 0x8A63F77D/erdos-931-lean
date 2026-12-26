module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3Offsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBatch3 : case3BBatch 3 = case3BPart3 := by
  change (case3BTable.drop 84).take 28 = case3BPart3
  rw [case3BPartDrop3]
  exact List.take_left' (l₂ := case3BPartTail4) case3BPartLen3
#print axioms case3PortBatch3

theorem case3PortBValid84 : case3BEntryCheck case3BEntry84 = true := by decide +kernel
#print axioms case3PortBValid84

theorem case3PortBLocal84 : case3BEntry84 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 0) (by decide)
  exact h
#print axioms case3PortBLocal84

theorem case3PortBValid85 : case3BEntryCheck case3BEntry85 = true := by decide +kernel
#print axioms case3PortBValid85

theorem case3PortBLocal85 : case3BEntry85 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 1) (by decide)
  exact h
#print axioms case3PortBLocal85

theorem case3PortBValid86 : case3BEntryCheck case3BEntry86 = true := by decide +kernel
#print axioms case3PortBValid86

theorem case3PortBLocal86 : case3BEntry86 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 2) (by decide)
  exact h
#print axioms case3PortBLocal86

theorem case3PortBValid87 : case3BEntryCheck case3BEntry87 = true := by decide +kernel
#print axioms case3PortBValid87

theorem case3PortBLocal87 : case3BEntry87 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 3) (by decide)
  exact h
#print axioms case3PortBLocal87

theorem case3PortBValid88 : case3BEntryCheck case3BEntry88 = true := by decide +kernel
#print axioms case3PortBValid88

theorem case3PortBLocal88 : case3BEntry88 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 4) (by decide)
  exact h
#print axioms case3PortBLocal88

theorem case3PortBValid89 : case3BEntryCheck case3BEntry89 = true := by decide +kernel
#print axioms case3PortBValid89

theorem case3PortBLocal89 : case3BEntry89 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 5) (by decide)
  exact h
#print axioms case3PortBLocal89

theorem case3PortBValid90 : case3BEntryCheck case3BEntry90 = true := by decide +kernel
#print axioms case3PortBValid90

theorem case3PortBLocal90 : case3BEntry90 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 6) (by decide)
  exact h
#print axioms case3PortBLocal90

theorem case3PortBValid91 : case3BEntryCheck case3BEntry91 = true := by decide +kernel
#print axioms case3PortBValid91

theorem case3PortBLocal91 : case3BEntry91 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 7) (by decide)
  exact h
#print axioms case3PortBLocal91

theorem case3PortBValid92 : case3BEntryCheck case3BEntry92 = true := by decide +kernel
#print axioms case3PortBValid92

theorem case3PortBLocal92 : case3BEntry92 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 8) (by decide)
  exact h
#print axioms case3PortBLocal92

theorem case3PortBValid93 : case3BEntryCheck case3BEntry93 = true := by decide +kernel
#print axioms case3PortBValid93

theorem case3PortBLocal93 : case3BEntry93 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 9) (by decide)
  exact h
#print axioms case3PortBLocal93

theorem case3PortBValid94 : case3BEntryCheck case3BEntry94 = true := by decide +kernel
#print axioms case3PortBValid94

theorem case3PortBLocal94 : case3BEntry94 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 10) (by decide)
  exact h
#print axioms case3PortBLocal94

theorem case3PortBValid95 : case3BEntryCheck case3BEntry95 = true := by decide +kernel
#print axioms case3PortBValid95

theorem case3PortBLocal95 : case3BEntry95 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 11) (by decide)
  exact h
#print axioms case3PortBLocal95

theorem case3PortBValid96 : case3BEntryCheck case3BEntry96 = true := by decide +kernel
#print axioms case3PortBValid96

theorem case3PortBLocal96 : case3BEntry96 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 12) (by decide)
  exact h
#print axioms case3PortBLocal96

theorem case3PortBValid97 : case3BEntryCheck case3BEntry97 = true := by decide +kernel
#print axioms case3PortBValid97

theorem case3PortBLocal97 : case3BEntry97 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 13) (by decide)
  exact h
#print axioms case3PortBLocal97

theorem case3PortBValid98 : case3BEntryCheck case3BEntry98 = true := by decide +kernel
#print axioms case3PortBValid98

theorem case3PortBLocal98 : case3BEntry98 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 14) (by decide)
  exact h
#print axioms case3PortBLocal98

theorem case3PortBValid99 : case3BEntryCheck case3BEntry99 = true := by decide +kernel
#print axioms case3PortBValid99

theorem case3PortBLocal99 : case3BEntry99 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 15) (by decide)
  exact h
#print axioms case3PortBLocal99

theorem case3PortBValid100 : case3BEntryCheck case3BEntry100 = true := by decide +kernel
#print axioms case3PortBValid100

theorem case3PortBLocal100 : case3BEntry100 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 16) (by decide)
  exact h
#print axioms case3PortBLocal100

theorem case3PortBValid101 : case3BEntryCheck case3BEntry101 = true := by decide +kernel
#print axioms case3PortBValid101

theorem case3PortBLocal101 : case3BEntry101 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 17) (by decide)
  exact h
#print axioms case3PortBLocal101

theorem case3PortBValid102 : case3BEntryCheck case3BEntry102 = true := by decide +kernel
#print axioms case3PortBValid102

theorem case3PortBLocal102 : case3BEntry102 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 18) (by decide)
  exact h
#print axioms case3PortBLocal102

theorem case3PortBValid103 : case3BEntryCheck case3BEntry103 = true := by decide +kernel
#print axioms case3PortBValid103

theorem case3PortBLocal103 : case3BEntry103 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 19) (by decide)
  exact h
#print axioms case3PortBLocal103

theorem case3PortBValid104 : case3BEntryCheck case3BEntry104 = true := by decide +kernel
#print axioms case3PortBValid104

theorem case3PortBLocal104 : case3BEntry104 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 20) (by decide)
  exact h
#print axioms case3PortBLocal104

theorem case3PortBValid105 : case3BEntryCheck case3BEntry105 = true := by decide +kernel
#print axioms case3PortBValid105

theorem case3PortBLocal105 : case3BEntry105 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 21) (by decide)
  exact h
#print axioms case3PortBLocal105

theorem case3PortBValid106 : case3BEntryCheck case3BEntry106 = true := by decide +kernel
#print axioms case3PortBValid106

theorem case3PortBLocal106 : case3BEntry106 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 22) (by decide)
  exact h
#print axioms case3PortBLocal106

theorem case3PortBValid107 : case3BEntryCheck case3BEntry107 = true := by decide +kernel
#print axioms case3PortBValid107

theorem case3PortBLocal107 : case3BEntry107 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 23) (by decide)
  exact h
#print axioms case3PortBLocal107

theorem case3PortBValid108 : case3BEntryCheck case3BEntry108 = true := by decide +kernel
#print axioms case3PortBValid108

theorem case3PortBLocal108 : case3BEntry108 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 24) (by decide)
  exact h
#print axioms case3PortBLocal108

theorem case3PortBValid109 : case3BEntryCheck case3BEntry109 = true := by decide +kernel
#print axioms case3PortBValid109

theorem case3PortBLocal109 : case3BEntry109 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 25) (by decide)
  exact h
#print axioms case3PortBLocal109

theorem case3PortBValid110 : case3BEntryCheck case3BEntry110 = true := by decide +kernel
#print axioms case3PortBValid110

theorem case3PortBLocal110 : case3BEntry110 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 26) (by decide)
  exact h
#print axioms case3PortBLocal110

theorem case3PortBValid111 : case3BEntryCheck case3BEntry111 = true := by decide +kernel
#print axioms case3PortBValid111

theorem case3PortBLocal111 : case3BEntry111 ∈ case3BPart3 := by
  have h := List.getElem_mem (l := case3BPart3) (n := 27) (by decide)
  exact h
#print axioms case3PortBLocal111

theorem case3BBatchValid3 : (case3BBatch 3).all case3BEntryCheck = true := by
  rw [case3PortBatch3]
  simp only [case3BPart3, List.all_cons, List.all_nil, Bool.true_and, case3PortBValid84, case3PortBValid85, case3PortBValid86, case3PortBValid87, case3PortBValid88, case3PortBValid89, case3PortBValid90, case3PortBValid91, case3PortBValid92, case3PortBValid93, case3PortBValid94, case3PortBValid95, case3PortBValid96, case3PortBValid97, case3PortBValid98, case3PortBValid99, case3PortBValid100, case3PortBValid101, case3PortBValid102, case3PortBValid103, case3PortBValid104, case3PortBValid105, case3PortBValid106, case3PortBValid107, case3PortBValid108, case3PortBValid109, case3PortBValid110, case3PortBValid111]
#print axioms case3BBatchValid3

theorem case3BKeyBatchNodup3 : (case3BKeyBatch 3).Nodup := by
  unfold case3BKeyBatch
  rw [case3PortBatch3]
  decide +kernel
#print axioms case3BKeyBatchNodup3

theorem case3PortBCross3_4 : ∀ a ∈ (case3BPart3.map Prod.fst), ∀ b ∈ (case3BPart4.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross3_4

theorem case3PortBCross3_5 : ∀ a ∈ (case3BPart3.map Prod.fst), ∀ b ∈ (case3BPart5.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross3_5

theorem case3PortBCross3_6 : ∀ a ∈ (case3BPart3.map Prod.fst), ∀ b ∈ (case3BPart6.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross3_6

theorem case3PortBCross3_7 : ∀ a ∈ (case3BPart3.map Prod.fst), ∀ b ∈ (case3BPart7.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross3_7

theorem case3PortBCross3_8 : ∀ a ∈ (case3BPart3.map Prod.fst), ∀ b ∈ (case3BPart8.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross3_8

theorem case3PortBCross3_9 : ∀ a ∈ (case3BPart3.map Prod.fst), ∀ b ∈ (case3BPart9.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross3_9

end Conjectures.Erdos.P931.FourThree
