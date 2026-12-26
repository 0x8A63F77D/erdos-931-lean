module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3Offsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBatch7 : case3BBatch 7 = case3BPart7 := by
  change (case3BTable.drop 196).take 28 = case3BPart7
  rw [case3BPartDrop7]
  exact List.take_left' (l₂ := case3BPartTail8) case3BPartLen7
#print axioms case3PortBatch7

theorem case3PortBValid196 : case3BEntryCheck case3BEntry196 = true := by decide +kernel
#print axioms case3PortBValid196

theorem case3PortBLocal196 : case3BEntry196 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 0) (by decide)
  exact h
#print axioms case3PortBLocal196

theorem case3PortBValid197 : case3BEntryCheck case3BEntry197 = true := by decide +kernel
#print axioms case3PortBValid197

theorem case3PortBLocal197 : case3BEntry197 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 1) (by decide)
  exact h
#print axioms case3PortBLocal197

theorem case3PortBValid198 : case3BEntryCheck case3BEntry198 = true := by decide +kernel
#print axioms case3PortBValid198

theorem case3PortBLocal198 : case3BEntry198 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 2) (by decide)
  exact h
#print axioms case3PortBLocal198

theorem case3PortBValid199 : case3BEntryCheck case3BEntry199 = true := by decide +kernel
#print axioms case3PortBValid199

theorem case3PortBLocal199 : case3BEntry199 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 3) (by decide)
  exact h
#print axioms case3PortBLocal199

theorem case3PortBValid200 : case3BEntryCheck case3BEntry200 = true := by decide +kernel
#print axioms case3PortBValid200

theorem case3PortBLocal200 : case3BEntry200 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 4) (by decide)
  exact h
#print axioms case3PortBLocal200

theorem case3PortBValid201 : case3BEntryCheck case3BEntry201 = true := by decide +kernel
#print axioms case3PortBValid201

theorem case3PortBLocal201 : case3BEntry201 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 5) (by decide)
  exact h
#print axioms case3PortBLocal201

theorem case3PortBValid202 : case3BEntryCheck case3BEntry202 = true := by decide +kernel
#print axioms case3PortBValid202

theorem case3PortBLocal202 : case3BEntry202 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 6) (by decide)
  exact h
#print axioms case3PortBLocal202

theorem case3PortBValid203 : case3BEntryCheck case3BEntry203 = true := by decide +kernel
#print axioms case3PortBValid203

theorem case3PortBLocal203 : case3BEntry203 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 7) (by decide)
  exact h
#print axioms case3PortBLocal203

theorem case3PortBValid204 : case3BEntryCheck case3BEntry204 = true := by decide +kernel
#print axioms case3PortBValid204

theorem case3PortBLocal204 : case3BEntry204 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 8) (by decide)
  exact h
#print axioms case3PortBLocal204

theorem case3PortBValid205 : case3BEntryCheck case3BEntry205 = true := by decide +kernel
#print axioms case3PortBValid205

theorem case3PortBLocal205 : case3BEntry205 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 9) (by decide)
  exact h
#print axioms case3PortBLocal205

theorem case3PortBValid206 : case3BEntryCheck case3BEntry206 = true := by decide +kernel
#print axioms case3PortBValid206

theorem case3PortBLocal206 : case3BEntry206 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 10) (by decide)
  exact h
#print axioms case3PortBLocal206

theorem case3PortBValid207 : case3BEntryCheck case3BEntry207 = true := by decide +kernel
#print axioms case3PortBValid207

theorem case3PortBLocal207 : case3BEntry207 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 11) (by decide)
  exact h
#print axioms case3PortBLocal207

theorem case3PortBValid208 : case3BEntryCheck case3BEntry208 = true := by decide +kernel
#print axioms case3PortBValid208

theorem case3PortBLocal208 : case3BEntry208 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 12) (by decide)
  exact h
#print axioms case3PortBLocal208

theorem case3PortBValid209 : case3BEntryCheck case3BEntry209 = true := by decide +kernel
#print axioms case3PortBValid209

theorem case3PortBLocal209 : case3BEntry209 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 13) (by decide)
  exact h
#print axioms case3PortBLocal209

theorem case3PortBValid210 : case3BEntryCheck case3BEntry210 = true := by decide +kernel
#print axioms case3PortBValid210

theorem case3PortBLocal210 : case3BEntry210 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 14) (by decide)
  exact h
#print axioms case3PortBLocal210

theorem case3PortBValid211 : case3BEntryCheck case3BEntry211 = true := by decide +kernel
#print axioms case3PortBValid211

theorem case3PortBLocal211 : case3BEntry211 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 15) (by decide)
  exact h
#print axioms case3PortBLocal211

theorem case3PortBValid212 : case3BEntryCheck case3BEntry212 = true := by decide +kernel
#print axioms case3PortBValid212

theorem case3PortBLocal212 : case3BEntry212 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 16) (by decide)
  exact h
#print axioms case3PortBLocal212

theorem case3PortBValid213 : case3BEntryCheck case3BEntry213 = true := by decide +kernel
#print axioms case3PortBValid213

theorem case3PortBLocal213 : case3BEntry213 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 17) (by decide)
  exact h
#print axioms case3PortBLocal213

theorem case3PortBValid214 : case3BEntryCheck case3BEntry214 = true := by decide +kernel
#print axioms case3PortBValid214

theorem case3PortBLocal214 : case3BEntry214 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 18) (by decide)
  exact h
#print axioms case3PortBLocal214

theorem case3PortBValid215 : case3BEntryCheck case3BEntry215 = true := by decide +kernel
#print axioms case3PortBValid215

theorem case3PortBLocal215 : case3BEntry215 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 19) (by decide)
  exact h
#print axioms case3PortBLocal215

theorem case3PortBValid216 : case3BEntryCheck case3BEntry216 = true := by decide +kernel
#print axioms case3PortBValid216

theorem case3PortBLocal216 : case3BEntry216 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 20) (by decide)
  exact h
#print axioms case3PortBLocal216

theorem case3PortBValid217 : case3BEntryCheck case3BEntry217 = true := by decide +kernel
#print axioms case3PortBValid217

theorem case3PortBLocal217 : case3BEntry217 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 21) (by decide)
  exact h
#print axioms case3PortBLocal217

theorem case3PortBValid218 : case3BEntryCheck case3BEntry218 = true := by decide +kernel
#print axioms case3PortBValid218

theorem case3PortBLocal218 : case3BEntry218 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 22) (by decide)
  exact h
#print axioms case3PortBLocal218

theorem case3PortBValid219 : case3BEntryCheck case3BEntry219 = true := by decide +kernel
#print axioms case3PortBValid219

theorem case3PortBLocal219 : case3BEntry219 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 23) (by decide)
  exact h
#print axioms case3PortBLocal219

theorem case3PortBValid220 : case3BEntryCheck case3BEntry220 = true := by decide +kernel
#print axioms case3PortBValid220

theorem case3PortBLocal220 : case3BEntry220 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 24) (by decide)
  exact h
#print axioms case3PortBLocal220

theorem case3PortBValid221 : case3BEntryCheck case3BEntry221 = true := by decide +kernel
#print axioms case3PortBValid221

theorem case3PortBLocal221 : case3BEntry221 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 25) (by decide)
  exact h
#print axioms case3PortBLocal221

theorem case3PortBValid222 : case3BEntryCheck case3BEntry222 = true := by decide +kernel
#print axioms case3PortBValid222

theorem case3PortBLocal222 : case3BEntry222 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 26) (by decide)
  exact h
#print axioms case3PortBLocal222

theorem case3PortBValid223 : case3BEntryCheck case3BEntry223 = true := by decide +kernel
#print axioms case3PortBValid223

theorem case3PortBLocal223 : case3BEntry223 ∈ case3BPart7 := by
  have h := List.getElem_mem (l := case3BPart7) (n := 27) (by decide)
  exact h
#print axioms case3PortBLocal223

theorem case3BBatchValid7 : (case3BBatch 7).all case3BEntryCheck = true := by
  rw [case3PortBatch7]
  simp only [case3BPart7, List.all_cons, List.all_nil, Bool.true_and, case3PortBValid196, case3PortBValid197, case3PortBValid198, case3PortBValid199, case3PortBValid200, case3PortBValid201, case3PortBValid202, case3PortBValid203, case3PortBValid204, case3PortBValid205, case3PortBValid206, case3PortBValid207, case3PortBValid208, case3PortBValid209, case3PortBValid210, case3PortBValid211, case3PortBValid212, case3PortBValid213, case3PortBValid214, case3PortBValid215, case3PortBValid216, case3PortBValid217, case3PortBValid218, case3PortBValid219, case3PortBValid220, case3PortBValid221, case3PortBValid222, case3PortBValid223]
#print axioms case3BBatchValid7

theorem case3BKeyBatchNodup7 : (case3BKeyBatch 7).Nodup := by
  unfold case3BKeyBatch
  rw [case3PortBatch7]
  decide +kernel
#print axioms case3BKeyBatchNodup7

theorem case3PortBCross7_8 : ∀ a ∈ (case3BPart7.map Prod.fst), ∀ b ∈ (case3BPart8.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross7_8

theorem case3PortBCross7_9 : ∀ a ∈ (case3BPart7.map Prod.fst), ∀ b ∈ (case3BPart9.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross7_9

end Conjectures.Erdos.P931.FourThree
