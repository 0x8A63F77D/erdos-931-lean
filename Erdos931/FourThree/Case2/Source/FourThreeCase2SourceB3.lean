module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2Offsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBatch3 : case2BBatch 3 = case2BPart3 := by
  change (case2BTable.drop 84).take 28 = case2BPart3
  rw [case2BPartDrop3]
  exact List.take_left' (l₂ := case2BPartTail4) case2BPartLen3
#print axioms case2PortBatch3

theorem case2PortBValid84 : case2BEntryCheck case2BEntry84 = true := by decide +kernel
#print axioms case2PortBValid84

theorem case2PortBLocal84 : case2BEntry84 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 0) (by decide)
  exact h
#print axioms case2PortBLocal84

theorem case2PortBValid85 : case2BEntryCheck case2BEntry85 = true := by decide +kernel
#print axioms case2PortBValid85

theorem case2PortBLocal85 : case2BEntry85 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 1) (by decide)
  exact h
#print axioms case2PortBLocal85

theorem case2PortBValid86 : case2BEntryCheck case2BEntry86 = true := by decide +kernel
#print axioms case2PortBValid86

theorem case2PortBLocal86 : case2BEntry86 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 2) (by decide)
  exact h
#print axioms case2PortBLocal86

theorem case2PortBValid87 : case2BEntryCheck case2BEntry87 = true := by decide +kernel
#print axioms case2PortBValid87

theorem case2PortBLocal87 : case2BEntry87 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 3) (by decide)
  exact h
#print axioms case2PortBLocal87

theorem case2PortBValid88 : case2BEntryCheck case2BEntry88 = true := by decide +kernel
#print axioms case2PortBValid88

theorem case2PortBLocal88 : case2BEntry88 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 4) (by decide)
  exact h
#print axioms case2PortBLocal88

theorem case2PortBValid89 : case2BEntryCheck case2BEntry89 = true := by decide +kernel
#print axioms case2PortBValid89

theorem case2PortBLocal89 : case2BEntry89 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 5) (by decide)
  exact h
#print axioms case2PortBLocal89

theorem case2PortBValid90 : case2BEntryCheck case2BEntry90 = true := by decide +kernel
#print axioms case2PortBValid90

theorem case2PortBLocal90 : case2BEntry90 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 6) (by decide)
  exact h
#print axioms case2PortBLocal90

theorem case2PortBValid91 : case2BEntryCheck case2BEntry91 = true := by decide +kernel
#print axioms case2PortBValid91

theorem case2PortBLocal91 : case2BEntry91 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 7) (by decide)
  exact h
#print axioms case2PortBLocal91

theorem case2PortBValid92 : case2BEntryCheck case2BEntry92 = true := by decide +kernel
#print axioms case2PortBValid92

theorem case2PortBLocal92 : case2BEntry92 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 8) (by decide)
  exact h
#print axioms case2PortBLocal92

theorem case2PortBValid93 : case2BEntryCheck case2BEntry93 = true := by decide +kernel
#print axioms case2PortBValid93

theorem case2PortBLocal93 : case2BEntry93 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 9) (by decide)
  exact h
#print axioms case2PortBLocal93

theorem case2PortBValid94 : case2BEntryCheck case2BEntry94 = true := by decide +kernel
#print axioms case2PortBValid94

theorem case2PortBLocal94 : case2BEntry94 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 10) (by decide)
  exact h
#print axioms case2PortBLocal94

theorem case2PortBValid95 : case2BEntryCheck case2BEntry95 = true := by decide +kernel
#print axioms case2PortBValid95

theorem case2PortBLocal95 : case2BEntry95 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 11) (by decide)
  exact h
#print axioms case2PortBLocal95

theorem case2PortBValid96 : case2BEntryCheck case2BEntry96 = true := by decide +kernel
#print axioms case2PortBValid96

theorem case2PortBLocal96 : case2BEntry96 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 12) (by decide)
  exact h
#print axioms case2PortBLocal96

theorem case2PortBValid97 : case2BEntryCheck case2BEntry97 = true := by decide +kernel
#print axioms case2PortBValid97

theorem case2PortBLocal97 : case2BEntry97 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 13) (by decide)
  exact h
#print axioms case2PortBLocal97

theorem case2PortBValid98 : case2BEntryCheck case2BEntry98 = true := by decide +kernel
#print axioms case2PortBValid98

theorem case2PortBLocal98 : case2BEntry98 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 14) (by decide)
  exact h
#print axioms case2PortBLocal98

theorem case2PortBValid99 : case2BEntryCheck case2BEntry99 = true := by decide +kernel
#print axioms case2PortBValid99

theorem case2PortBLocal99 : case2BEntry99 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 15) (by decide)
  exact h
#print axioms case2PortBLocal99

theorem case2PortBValid100 : case2BEntryCheck case2BEntry100 = true := by decide +kernel
#print axioms case2PortBValid100

theorem case2PortBLocal100 : case2BEntry100 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 16) (by decide)
  exact h
#print axioms case2PortBLocal100

theorem case2PortBValid101 : case2BEntryCheck case2BEntry101 = true := by decide +kernel
#print axioms case2PortBValid101

theorem case2PortBLocal101 : case2BEntry101 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 17) (by decide)
  exact h
#print axioms case2PortBLocal101

theorem case2PortBValid102 : case2BEntryCheck case2BEntry102 = true := by decide +kernel
#print axioms case2PortBValid102

theorem case2PortBLocal102 : case2BEntry102 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 18) (by decide)
  exact h
#print axioms case2PortBLocal102

theorem case2PortBValid103 : case2BEntryCheck case2BEntry103 = true := by decide +kernel
#print axioms case2PortBValid103

theorem case2PortBLocal103 : case2BEntry103 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 19) (by decide)
  exact h
#print axioms case2PortBLocal103

theorem case2PortBValid104 : case2BEntryCheck case2BEntry104 = true := by decide +kernel
#print axioms case2PortBValid104

theorem case2PortBLocal104 : case2BEntry104 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 20) (by decide)
  exact h
#print axioms case2PortBLocal104

theorem case2PortBValid105 : case2BEntryCheck case2BEntry105 = true := by decide +kernel
#print axioms case2PortBValid105

theorem case2PortBLocal105 : case2BEntry105 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 21) (by decide)
  exact h
#print axioms case2PortBLocal105

theorem case2PortBValid106 : case2BEntryCheck case2BEntry106 = true := by decide +kernel
#print axioms case2PortBValid106

theorem case2PortBLocal106 : case2BEntry106 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 22) (by decide)
  exact h
#print axioms case2PortBLocal106

theorem case2PortBValid107 : case2BEntryCheck case2BEntry107 = true := by decide +kernel
#print axioms case2PortBValid107

theorem case2PortBLocal107 : case2BEntry107 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 23) (by decide)
  exact h
#print axioms case2PortBLocal107

theorem case2PortBValid108 : case2BEntryCheck case2BEntry108 = true := by decide +kernel
#print axioms case2PortBValid108

theorem case2PortBLocal108 : case2BEntry108 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 24) (by decide)
  exact h
#print axioms case2PortBLocal108

theorem case2PortBValid109 : case2BEntryCheck case2BEntry109 = true := by decide +kernel
#print axioms case2PortBValid109

theorem case2PortBLocal109 : case2BEntry109 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 25) (by decide)
  exact h
#print axioms case2PortBLocal109

theorem case2PortBValid110 : case2BEntryCheck case2BEntry110 = true := by decide +kernel
#print axioms case2PortBValid110

theorem case2PortBLocal110 : case2BEntry110 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 26) (by decide)
  exact h
#print axioms case2PortBLocal110

theorem case2PortBValid111 : case2BEntryCheck case2BEntry111 = true := by decide +kernel
#print axioms case2PortBValid111

theorem case2PortBLocal111 : case2BEntry111 ∈ case2BPart3 := by
  have h := List.getElem_mem (l := case2BPart3) (n := 27) (by decide)
  exact h
#print axioms case2PortBLocal111

theorem case2BBatchValid3 : (case2BBatch 3).all case2BEntryCheck = true := by
  rw [case2PortBatch3]
  simp only [case2BPart3, List.all_cons, List.all_nil, Bool.true_and, case2PortBValid84, case2PortBValid85, case2PortBValid86, case2PortBValid87, case2PortBValid88, case2PortBValid89, case2PortBValid90, case2PortBValid91, case2PortBValid92, case2PortBValid93, case2PortBValid94, case2PortBValid95, case2PortBValid96, case2PortBValid97, case2PortBValid98, case2PortBValid99, case2PortBValid100, case2PortBValid101, case2PortBValid102, case2PortBValid103, case2PortBValid104, case2PortBValid105, case2PortBValid106, case2PortBValid107, case2PortBValid108, case2PortBValid109, case2PortBValid110, case2PortBValid111]
#print axioms case2BBatchValid3

theorem case2BKeyBatchNodup3 : (case2BKeyBatch 3).Nodup := by
  unfold case2BKeyBatch
  rw [case2PortBatch3]
  decide +kernel
#print axioms case2BKeyBatchNodup3

theorem case2PortBCross3_4 : ∀ a ∈ (case2BPart3.map Prod.fst), ∀ b ∈ (case2BPart4.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross3_4

theorem case2PortBCross3_5 : ∀ a ∈ (case2BPart3.map Prod.fst), ∀ b ∈ (case2BPart5.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross3_5

theorem case2PortBCross3_6 : ∀ a ∈ (case2BPart3.map Prod.fst), ∀ b ∈ (case2BPart6.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross3_6

theorem case2PortBCross3_7 : ∀ a ∈ (case2BPart3.map Prod.fst), ∀ b ∈ (case2BPart7.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross3_7

end Conjectures.Erdos.P931.FourThree
