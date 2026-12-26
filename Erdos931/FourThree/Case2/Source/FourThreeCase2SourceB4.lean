module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2Offsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBatch4 : case2BBatch 4 = case2BPart4 := by
  change (case2BTable.drop 112).take 28 = case2BPart4
  rw [case2BPartDrop4]
  exact List.take_left' (l₂ := case2BPartTail5) case2BPartLen4
#print axioms case2PortBatch4

theorem case2PortBValid112 : case2BEntryCheck case2BEntry112 = true := by decide +kernel
#print axioms case2PortBValid112

theorem case2PortBLocal112 : case2BEntry112 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 0) (by decide)
  exact h
#print axioms case2PortBLocal112

theorem case2PortBValid113 : case2BEntryCheck case2BEntry113 = true := by decide +kernel
#print axioms case2PortBValid113

theorem case2PortBLocal113 : case2BEntry113 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 1) (by decide)
  exact h
#print axioms case2PortBLocal113

theorem case2PortBValid114 : case2BEntryCheck case2BEntry114 = true := by decide +kernel
#print axioms case2PortBValid114

theorem case2PortBLocal114 : case2BEntry114 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 2) (by decide)
  exact h
#print axioms case2PortBLocal114

theorem case2PortBValid115 : case2BEntryCheck case2BEntry115 = true := by decide +kernel
#print axioms case2PortBValid115

theorem case2PortBLocal115 : case2BEntry115 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 3) (by decide)
  exact h
#print axioms case2PortBLocal115

theorem case2PortBValid116 : case2BEntryCheck case2BEntry116 = true := by decide +kernel
#print axioms case2PortBValid116

theorem case2PortBLocal116 : case2BEntry116 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 4) (by decide)
  exact h
#print axioms case2PortBLocal116

theorem case2PortBValid117 : case2BEntryCheck case2BEntry117 = true := by decide +kernel
#print axioms case2PortBValid117

theorem case2PortBLocal117 : case2BEntry117 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 5) (by decide)
  exact h
#print axioms case2PortBLocal117

theorem case2PortBValid118 : case2BEntryCheck case2BEntry118 = true := by decide +kernel
#print axioms case2PortBValid118

theorem case2PortBLocal118 : case2BEntry118 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 6) (by decide)
  exact h
#print axioms case2PortBLocal118

theorem case2PortBValid119 : case2BEntryCheck case2BEntry119 = true := by decide +kernel
#print axioms case2PortBValid119

theorem case2PortBLocal119 : case2BEntry119 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 7) (by decide)
  exact h
#print axioms case2PortBLocal119

theorem case2PortBValid120 : case2BEntryCheck case2BEntry120 = true := by decide +kernel
#print axioms case2PortBValid120

theorem case2PortBLocal120 : case2BEntry120 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 8) (by decide)
  exact h
#print axioms case2PortBLocal120

theorem case2PortBValid121 : case2BEntryCheck case2BEntry121 = true := by decide +kernel
#print axioms case2PortBValid121

theorem case2PortBLocal121 : case2BEntry121 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 9) (by decide)
  exact h
#print axioms case2PortBLocal121

theorem case2PortBValid122 : case2BEntryCheck case2BEntry122 = true := by decide +kernel
#print axioms case2PortBValid122

theorem case2PortBLocal122 : case2BEntry122 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 10) (by decide)
  exact h
#print axioms case2PortBLocal122

theorem case2PortBValid123 : case2BEntryCheck case2BEntry123 = true := by decide +kernel
#print axioms case2PortBValid123

theorem case2PortBLocal123 : case2BEntry123 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 11) (by decide)
  exact h
#print axioms case2PortBLocal123

theorem case2PortBValid124 : case2BEntryCheck case2BEntry124 = true := by decide +kernel
#print axioms case2PortBValid124

theorem case2PortBLocal124 : case2BEntry124 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 12) (by decide)
  exact h
#print axioms case2PortBLocal124

theorem case2PortBValid125 : case2BEntryCheck case2BEntry125 = true := by decide +kernel
#print axioms case2PortBValid125

theorem case2PortBLocal125 : case2BEntry125 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 13) (by decide)
  exact h
#print axioms case2PortBLocal125

theorem case2PortBValid126 : case2BEntryCheck case2BEntry126 = true := by decide +kernel
#print axioms case2PortBValid126

theorem case2PortBLocal126 : case2BEntry126 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 14) (by decide)
  exact h
#print axioms case2PortBLocal126

theorem case2PortBValid127 : case2BEntryCheck case2BEntry127 = true := by decide +kernel
#print axioms case2PortBValid127

theorem case2PortBLocal127 : case2BEntry127 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 15) (by decide)
  exact h
#print axioms case2PortBLocal127

theorem case2PortBValid128 : case2BEntryCheck case2BEntry128 = true := by decide +kernel
#print axioms case2PortBValid128

theorem case2PortBLocal128 : case2BEntry128 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 16) (by decide)
  exact h
#print axioms case2PortBLocal128

theorem case2PortBValid129 : case2BEntryCheck case2BEntry129 = true := by decide +kernel
#print axioms case2PortBValid129

theorem case2PortBLocal129 : case2BEntry129 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 17) (by decide)
  exact h
#print axioms case2PortBLocal129

theorem case2PortBValid130 : case2BEntryCheck case2BEntry130 = true := by decide +kernel
#print axioms case2PortBValid130

theorem case2PortBLocal130 : case2BEntry130 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 18) (by decide)
  exact h
#print axioms case2PortBLocal130

theorem case2PortBValid131 : case2BEntryCheck case2BEntry131 = true := by decide +kernel
#print axioms case2PortBValid131

theorem case2PortBLocal131 : case2BEntry131 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 19) (by decide)
  exact h
#print axioms case2PortBLocal131

theorem case2PortBValid132 : case2BEntryCheck case2BEntry132 = true := by decide +kernel
#print axioms case2PortBValid132

theorem case2PortBLocal132 : case2BEntry132 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 20) (by decide)
  exact h
#print axioms case2PortBLocal132

theorem case2PortBValid133 : case2BEntryCheck case2BEntry133 = true := by decide +kernel
#print axioms case2PortBValid133

theorem case2PortBLocal133 : case2BEntry133 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 21) (by decide)
  exact h
#print axioms case2PortBLocal133

theorem case2PortBValid134 : case2BEntryCheck case2BEntry134 = true := by decide +kernel
#print axioms case2PortBValid134

theorem case2PortBLocal134 : case2BEntry134 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 22) (by decide)
  exact h
#print axioms case2PortBLocal134

theorem case2PortBValid135 : case2BEntryCheck case2BEntry135 = true := by decide +kernel
#print axioms case2PortBValid135

theorem case2PortBLocal135 : case2BEntry135 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 23) (by decide)
  exact h
#print axioms case2PortBLocal135

theorem case2PortBValid136 : case2BEntryCheck case2BEntry136 = true := by decide +kernel
#print axioms case2PortBValid136

theorem case2PortBLocal136 : case2BEntry136 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 24) (by decide)
  exact h
#print axioms case2PortBLocal136

theorem case2PortBValid137 : case2BEntryCheck case2BEntry137 = true := by decide +kernel
#print axioms case2PortBValid137

theorem case2PortBLocal137 : case2BEntry137 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 25) (by decide)
  exact h
#print axioms case2PortBLocal137

theorem case2PortBValid138 : case2BEntryCheck case2BEntry138 = true := by decide +kernel
#print axioms case2PortBValid138

theorem case2PortBLocal138 : case2BEntry138 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 26) (by decide)
  exact h
#print axioms case2PortBLocal138

theorem case2PortBValid139 : case2BEntryCheck case2BEntry139 = true := by decide +kernel
#print axioms case2PortBValid139

theorem case2PortBLocal139 : case2BEntry139 ∈ case2BPart4 := by
  have h := List.getElem_mem (l := case2BPart4) (n := 27) (by decide)
  exact h
#print axioms case2PortBLocal139

theorem case2BBatchValid4 : (case2BBatch 4).all case2BEntryCheck = true := by
  rw [case2PortBatch4]
  simp only [case2BPart4, List.all_cons, List.all_nil, Bool.true_and, case2PortBValid112, case2PortBValid113, case2PortBValid114, case2PortBValid115, case2PortBValid116, case2PortBValid117, case2PortBValid118, case2PortBValid119, case2PortBValid120, case2PortBValid121, case2PortBValid122, case2PortBValid123, case2PortBValid124, case2PortBValid125, case2PortBValid126, case2PortBValid127, case2PortBValid128, case2PortBValid129, case2PortBValid130, case2PortBValid131, case2PortBValid132, case2PortBValid133, case2PortBValid134, case2PortBValid135, case2PortBValid136, case2PortBValid137, case2PortBValid138, case2PortBValid139]
#print axioms case2BBatchValid4

theorem case2BKeyBatchNodup4 : (case2BKeyBatch 4).Nodup := by
  unfold case2BKeyBatch
  rw [case2PortBatch4]
  decide +kernel
#print axioms case2BKeyBatchNodup4

theorem case2PortBCross4_5 : ∀ a ∈ (case2BPart4.map Prod.fst), ∀ b ∈ (case2BPart5.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross4_5

theorem case2PortBCross4_6 : ∀ a ∈ (case2BPart4.map Prod.fst), ∀ b ∈ (case2BPart6.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross4_6

theorem case2PortBCross4_7 : ∀ a ∈ (case2BPart4.map Prod.fst), ∀ b ∈ (case2BPart7.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross4_7

end Conjectures.Erdos.P931.FourThree
