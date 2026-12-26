module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3Offsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBatch5 : case3BBatch 5 = case3BPart5 := by
  change (case3BTable.drop 140).take 28 = case3BPart5
  rw [case3BPartDrop5]
  exact List.take_left' (l₂ := case3BPartTail6) case3BPartLen5
#print axioms case3PortBatch5

theorem case3PortBValid140 : case3BEntryCheck case3BEntry140 = true := by decide +kernel
#print axioms case3PortBValid140

theorem case3PortBLocal140 : case3BEntry140 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 0) (by decide)
  exact h
#print axioms case3PortBLocal140

theorem case3PortBValid141 : case3BEntryCheck case3BEntry141 = true := by decide +kernel
#print axioms case3PortBValid141

theorem case3PortBLocal141 : case3BEntry141 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 1) (by decide)
  exact h
#print axioms case3PortBLocal141

theorem case3PortBValid142 : case3BEntryCheck case3BEntry142 = true := by decide +kernel
#print axioms case3PortBValid142

theorem case3PortBLocal142 : case3BEntry142 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 2) (by decide)
  exact h
#print axioms case3PortBLocal142

theorem case3PortBValid143 : case3BEntryCheck case3BEntry143 = true := by decide +kernel
#print axioms case3PortBValid143

theorem case3PortBLocal143 : case3BEntry143 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 3) (by decide)
  exact h
#print axioms case3PortBLocal143

theorem case3PortBValid144 : case3BEntryCheck case3BEntry144 = true := by decide +kernel
#print axioms case3PortBValid144

theorem case3PortBLocal144 : case3BEntry144 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 4) (by decide)
  exact h
#print axioms case3PortBLocal144

theorem case3PortBValid145 : case3BEntryCheck case3BEntry145 = true := by decide +kernel
#print axioms case3PortBValid145

theorem case3PortBLocal145 : case3BEntry145 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 5) (by decide)
  exact h
#print axioms case3PortBLocal145

theorem case3PortBValid146 : case3BEntryCheck case3BEntry146 = true := by decide +kernel
#print axioms case3PortBValid146

theorem case3PortBLocal146 : case3BEntry146 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 6) (by decide)
  exact h
#print axioms case3PortBLocal146

theorem case3PortBValid147 : case3BEntryCheck case3BEntry147 = true := by decide +kernel
#print axioms case3PortBValid147

theorem case3PortBLocal147 : case3BEntry147 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 7) (by decide)
  exact h
#print axioms case3PortBLocal147

theorem case3PortBValid148 : case3BEntryCheck case3BEntry148 = true := by decide +kernel
#print axioms case3PortBValid148

theorem case3PortBLocal148 : case3BEntry148 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 8) (by decide)
  exact h
#print axioms case3PortBLocal148

theorem case3PortBValid149 : case3BEntryCheck case3BEntry149 = true := by decide +kernel
#print axioms case3PortBValid149

theorem case3PortBLocal149 : case3BEntry149 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 9) (by decide)
  exact h
#print axioms case3PortBLocal149

theorem case3PortBValid150 : case3BEntryCheck case3BEntry150 = true := by decide +kernel
#print axioms case3PortBValid150

theorem case3PortBLocal150 : case3BEntry150 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 10) (by decide)
  exact h
#print axioms case3PortBLocal150

theorem case3PortBValid151 : case3BEntryCheck case3BEntry151 = true := by decide +kernel
#print axioms case3PortBValid151

theorem case3PortBLocal151 : case3BEntry151 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 11) (by decide)
  exact h
#print axioms case3PortBLocal151

theorem case3PortBValid152 : case3BEntryCheck case3BEntry152 = true := by decide +kernel
#print axioms case3PortBValid152

theorem case3PortBLocal152 : case3BEntry152 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 12) (by decide)
  exact h
#print axioms case3PortBLocal152

theorem case3PortBValid153 : case3BEntryCheck case3BEntry153 = true := by decide +kernel
#print axioms case3PortBValid153

theorem case3PortBLocal153 : case3BEntry153 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 13) (by decide)
  exact h
#print axioms case3PortBLocal153

theorem case3PortBValid154 : case3BEntryCheck case3BEntry154 = true := by decide +kernel
#print axioms case3PortBValid154

theorem case3PortBLocal154 : case3BEntry154 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 14) (by decide)
  exact h
#print axioms case3PortBLocal154

theorem case3PortBValid155 : case3BEntryCheck case3BEntry155 = true := by decide +kernel
#print axioms case3PortBValid155

theorem case3PortBLocal155 : case3BEntry155 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 15) (by decide)
  exact h
#print axioms case3PortBLocal155

theorem case3PortBValid156 : case3BEntryCheck case3BEntry156 = true := by decide +kernel
#print axioms case3PortBValid156

theorem case3PortBLocal156 : case3BEntry156 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 16) (by decide)
  exact h
#print axioms case3PortBLocal156

theorem case3PortBValid157 : case3BEntryCheck case3BEntry157 = true := by decide +kernel
#print axioms case3PortBValid157

theorem case3PortBLocal157 : case3BEntry157 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 17) (by decide)
  exact h
#print axioms case3PortBLocal157

theorem case3PortBValid158 : case3BEntryCheck case3BEntry158 = true := by decide +kernel
#print axioms case3PortBValid158

theorem case3PortBLocal158 : case3BEntry158 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 18) (by decide)
  exact h
#print axioms case3PortBLocal158

theorem case3PortBValid159 : case3BEntryCheck case3BEntry159 = true := by decide +kernel
#print axioms case3PortBValid159

theorem case3PortBLocal159 : case3BEntry159 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 19) (by decide)
  exact h
#print axioms case3PortBLocal159

theorem case3PortBValid160 : case3BEntryCheck case3BEntry160 = true := by decide +kernel
#print axioms case3PortBValid160

theorem case3PortBLocal160 : case3BEntry160 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 20) (by decide)
  exact h
#print axioms case3PortBLocal160

theorem case3PortBValid161 : case3BEntryCheck case3BEntry161 = true := by decide +kernel
#print axioms case3PortBValid161

theorem case3PortBLocal161 : case3BEntry161 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 21) (by decide)
  exact h
#print axioms case3PortBLocal161

theorem case3PortBValid162 : case3BEntryCheck case3BEntry162 = true := by decide +kernel
#print axioms case3PortBValid162

theorem case3PortBLocal162 : case3BEntry162 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 22) (by decide)
  exact h
#print axioms case3PortBLocal162

theorem case3PortBValid163 : case3BEntryCheck case3BEntry163 = true := by decide +kernel
#print axioms case3PortBValid163

theorem case3PortBLocal163 : case3BEntry163 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 23) (by decide)
  exact h
#print axioms case3PortBLocal163

theorem case3PortBValid164 : case3BEntryCheck case3BEntry164 = true := by decide +kernel
#print axioms case3PortBValid164

theorem case3PortBLocal164 : case3BEntry164 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 24) (by decide)
  exact h
#print axioms case3PortBLocal164

theorem case3PortBValid165 : case3BEntryCheck case3BEntry165 = true := by decide +kernel
#print axioms case3PortBValid165

theorem case3PortBLocal165 : case3BEntry165 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 25) (by decide)
  exact h
#print axioms case3PortBLocal165

theorem case3PortBValid166 : case3BEntryCheck case3BEntry166 = true := by decide +kernel
#print axioms case3PortBValid166

theorem case3PortBLocal166 : case3BEntry166 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 26) (by decide)
  exact h
#print axioms case3PortBLocal166

theorem case3PortBValid167 : case3BEntryCheck case3BEntry167 = true := by decide +kernel
#print axioms case3PortBValid167

theorem case3PortBLocal167 : case3BEntry167 ∈ case3BPart5 := by
  have h := List.getElem_mem (l := case3BPart5) (n := 27) (by decide)
  exact h
#print axioms case3PortBLocal167

theorem case3BBatchValid5 : (case3BBatch 5).all case3BEntryCheck = true := by
  rw [case3PortBatch5]
  simp only [case3BPart5, List.all_cons, List.all_nil, Bool.true_and, case3PortBValid140, case3PortBValid141, case3PortBValid142, case3PortBValid143, case3PortBValid144, case3PortBValid145, case3PortBValid146, case3PortBValid147, case3PortBValid148, case3PortBValid149, case3PortBValid150, case3PortBValid151, case3PortBValid152, case3PortBValid153, case3PortBValid154, case3PortBValid155, case3PortBValid156, case3PortBValid157, case3PortBValid158, case3PortBValid159, case3PortBValid160, case3PortBValid161, case3PortBValid162, case3PortBValid163, case3PortBValid164, case3PortBValid165, case3PortBValid166, case3PortBValid167]
#print axioms case3BBatchValid5

theorem case3BKeyBatchNodup5 : (case3BKeyBatch 5).Nodup := by
  unfold case3BKeyBatch
  rw [case3PortBatch5]
  decide +kernel
#print axioms case3BKeyBatchNodup5

theorem case3PortBCross5_6 : ∀ a ∈ (case3BPart5.map Prod.fst), ∀ b ∈ (case3BPart6.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross5_6

theorem case3PortBCross5_7 : ∀ a ∈ (case3BPart5.map Prod.fst), ∀ b ∈ (case3BPart7.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross5_7

theorem case3PortBCross5_8 : ∀ a ∈ (case3BPart5.map Prod.fst), ∀ b ∈ (case3BPart8.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross5_8

theorem case3PortBCross5_9 : ∀ a ∈ (case3BPart5.map Prod.fst), ∀ b ∈ (case3BPart9.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross5_9

end Conjectures.Erdos.P931.FourThree
