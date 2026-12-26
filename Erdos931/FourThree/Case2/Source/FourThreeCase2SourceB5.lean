module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2Offsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBatch5 : case2BBatch 5 = case2BPart5 := by
  change (case2BTable.drop 140).take 28 = case2BPart5
  rw [case2BPartDrop5]
  exact List.take_left' (l₂ := case2BPartTail6) case2BPartLen5
#print axioms case2PortBatch5

theorem case2PortBValid140 : case2BEntryCheck case2BEntry140 = true := by decide +kernel
#print axioms case2PortBValid140

theorem case2PortBLocal140 : case2BEntry140 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 0) (by decide)
  exact h
#print axioms case2PortBLocal140

theorem case2PortBValid141 : case2BEntryCheck case2BEntry141 = true := by decide +kernel
#print axioms case2PortBValid141

theorem case2PortBLocal141 : case2BEntry141 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 1) (by decide)
  exact h
#print axioms case2PortBLocal141

theorem case2PortBValid142 : case2BEntryCheck case2BEntry142 = true := by decide +kernel
#print axioms case2PortBValid142

theorem case2PortBLocal142 : case2BEntry142 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 2) (by decide)
  exact h
#print axioms case2PortBLocal142

theorem case2PortBValid143 : case2BEntryCheck case2BEntry143 = true := by decide +kernel
#print axioms case2PortBValid143

theorem case2PortBLocal143 : case2BEntry143 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 3) (by decide)
  exact h
#print axioms case2PortBLocal143

theorem case2PortBValid144 : case2BEntryCheck case2BEntry144 = true := by decide +kernel
#print axioms case2PortBValid144

theorem case2PortBLocal144 : case2BEntry144 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 4) (by decide)
  exact h
#print axioms case2PortBLocal144

theorem case2PortBValid145 : case2BEntryCheck case2BEntry145 = true := by decide +kernel
#print axioms case2PortBValid145

theorem case2PortBLocal145 : case2BEntry145 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 5) (by decide)
  exact h
#print axioms case2PortBLocal145

theorem case2PortBValid146 : case2BEntryCheck case2BEntry146 = true := by decide +kernel
#print axioms case2PortBValid146

theorem case2PortBLocal146 : case2BEntry146 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 6) (by decide)
  exact h
#print axioms case2PortBLocal146

theorem case2PortBValid147 : case2BEntryCheck case2BEntry147 = true := by decide +kernel
#print axioms case2PortBValid147

theorem case2PortBLocal147 : case2BEntry147 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 7) (by decide)
  exact h
#print axioms case2PortBLocal147

theorem case2PortBValid148 : case2BEntryCheck case2BEntry148 = true := by decide +kernel
#print axioms case2PortBValid148

theorem case2PortBLocal148 : case2BEntry148 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 8) (by decide)
  exact h
#print axioms case2PortBLocal148

theorem case2PortBValid149 : case2BEntryCheck case2BEntry149 = true := by decide +kernel
#print axioms case2PortBValid149

theorem case2PortBLocal149 : case2BEntry149 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 9) (by decide)
  exact h
#print axioms case2PortBLocal149

theorem case2PortBValid150 : case2BEntryCheck case2BEntry150 = true := by decide +kernel
#print axioms case2PortBValid150

theorem case2PortBLocal150 : case2BEntry150 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 10) (by decide)
  exact h
#print axioms case2PortBLocal150

theorem case2PortBValid151 : case2BEntryCheck case2BEntry151 = true := by decide +kernel
#print axioms case2PortBValid151

theorem case2PortBLocal151 : case2BEntry151 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 11) (by decide)
  exact h
#print axioms case2PortBLocal151

theorem case2PortBValid152 : case2BEntryCheck case2BEntry152 = true := by decide +kernel
#print axioms case2PortBValid152

theorem case2PortBLocal152 : case2BEntry152 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 12) (by decide)
  exact h
#print axioms case2PortBLocal152

theorem case2PortBValid153 : case2BEntryCheck case2BEntry153 = true := by decide +kernel
#print axioms case2PortBValid153

theorem case2PortBLocal153 : case2BEntry153 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 13) (by decide)
  exact h
#print axioms case2PortBLocal153

theorem case2PortBValid154 : case2BEntryCheck case2BEntry154 = true := by decide +kernel
#print axioms case2PortBValid154

theorem case2PortBLocal154 : case2BEntry154 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 14) (by decide)
  exact h
#print axioms case2PortBLocal154

theorem case2PortBValid155 : case2BEntryCheck case2BEntry155 = true := by decide +kernel
#print axioms case2PortBValid155

theorem case2PortBLocal155 : case2BEntry155 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 15) (by decide)
  exact h
#print axioms case2PortBLocal155

theorem case2PortBValid156 : case2BEntryCheck case2BEntry156 = true := by decide +kernel
#print axioms case2PortBValid156

theorem case2PortBLocal156 : case2BEntry156 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 16) (by decide)
  exact h
#print axioms case2PortBLocal156

theorem case2PortBValid157 : case2BEntryCheck case2BEntry157 = true := by decide +kernel
#print axioms case2PortBValid157

theorem case2PortBLocal157 : case2BEntry157 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 17) (by decide)
  exact h
#print axioms case2PortBLocal157

theorem case2PortBValid158 : case2BEntryCheck case2BEntry158 = true := by decide +kernel
#print axioms case2PortBValid158

theorem case2PortBLocal158 : case2BEntry158 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 18) (by decide)
  exact h
#print axioms case2PortBLocal158

theorem case2PortBValid159 : case2BEntryCheck case2BEntry159 = true := by decide +kernel
#print axioms case2PortBValid159

theorem case2PortBLocal159 : case2BEntry159 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 19) (by decide)
  exact h
#print axioms case2PortBLocal159

theorem case2PortBValid160 : case2BEntryCheck case2BEntry160 = true := by decide +kernel
#print axioms case2PortBValid160

theorem case2PortBLocal160 : case2BEntry160 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 20) (by decide)
  exact h
#print axioms case2PortBLocal160

theorem case2PortBValid161 : case2BEntryCheck case2BEntry161 = true := by decide +kernel
#print axioms case2PortBValid161

theorem case2PortBLocal161 : case2BEntry161 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 21) (by decide)
  exact h
#print axioms case2PortBLocal161

theorem case2PortBValid162 : case2BEntryCheck case2BEntry162 = true := by decide +kernel
#print axioms case2PortBValid162

theorem case2PortBLocal162 : case2BEntry162 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 22) (by decide)
  exact h
#print axioms case2PortBLocal162

theorem case2PortBValid163 : case2BEntryCheck case2BEntry163 = true := by decide +kernel
#print axioms case2PortBValid163

theorem case2PortBLocal163 : case2BEntry163 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 23) (by decide)
  exact h
#print axioms case2PortBLocal163

theorem case2PortBValid164 : case2BEntryCheck case2BEntry164 = true := by decide +kernel
#print axioms case2PortBValid164

theorem case2PortBLocal164 : case2BEntry164 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 24) (by decide)
  exact h
#print axioms case2PortBLocal164

theorem case2PortBValid165 : case2BEntryCheck case2BEntry165 = true := by decide +kernel
#print axioms case2PortBValid165

theorem case2PortBLocal165 : case2BEntry165 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 25) (by decide)
  exact h
#print axioms case2PortBLocal165

theorem case2PortBValid166 : case2BEntryCheck case2BEntry166 = true := by decide +kernel
#print axioms case2PortBValid166

theorem case2PortBLocal166 : case2BEntry166 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 26) (by decide)
  exact h
#print axioms case2PortBLocal166

theorem case2PortBValid167 : case2BEntryCheck case2BEntry167 = true := by decide +kernel
#print axioms case2PortBValid167

theorem case2PortBLocal167 : case2BEntry167 ∈ case2BPart5 := by
  have h := List.getElem_mem (l := case2BPart5) (n := 27) (by decide)
  exact h
#print axioms case2PortBLocal167

theorem case2BBatchValid5 : (case2BBatch 5).all case2BEntryCheck = true := by
  rw [case2PortBatch5]
  simp only [case2BPart5, List.all_cons, List.all_nil, Bool.true_and, case2PortBValid140, case2PortBValid141, case2PortBValid142, case2PortBValid143, case2PortBValid144, case2PortBValid145, case2PortBValid146, case2PortBValid147, case2PortBValid148, case2PortBValid149, case2PortBValid150, case2PortBValid151, case2PortBValid152, case2PortBValid153, case2PortBValid154, case2PortBValid155, case2PortBValid156, case2PortBValid157, case2PortBValid158, case2PortBValid159, case2PortBValid160, case2PortBValid161, case2PortBValid162, case2PortBValid163, case2PortBValid164, case2PortBValid165, case2PortBValid166, case2PortBValid167]
#print axioms case2BBatchValid5

theorem case2BKeyBatchNodup5 : (case2BKeyBatch 5).Nodup := by
  unfold case2BKeyBatch
  rw [case2PortBatch5]
  decide +kernel
#print axioms case2BKeyBatchNodup5

theorem case2PortBCross5_6 : ∀ a ∈ (case2BPart5.map Prod.fst), ∀ b ∈ (case2BPart6.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross5_6

theorem case2PortBCross5_7 : ∀ a ∈ (case2BPart5.map Prod.fst), ∀ b ∈ (case2BPart7.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross5_7

end Conjectures.Erdos.P931.FourThree
