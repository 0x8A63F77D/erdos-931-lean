module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3Offsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBatch8 : case3BBatch 8 = case3BPart8 := by
  change (case3BTable.drop 224).take 28 = case3BPart8
  rw [case3BPartDrop8]
  exact List.take_left' (l₂ := case3BPartTail9) case3BPartLen8
#print axioms case3PortBatch8

theorem case3PortBValid224 : case3BEntryCheck case3BEntry224 = true := by decide +kernel
#print axioms case3PortBValid224

theorem case3PortBLocal224 : case3BEntry224 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 0) (by decide)
  exact h
#print axioms case3PortBLocal224

theorem case3PortBValid225 : case3BEntryCheck case3BEntry225 = true := by decide +kernel
#print axioms case3PortBValid225

theorem case3PortBLocal225 : case3BEntry225 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 1) (by decide)
  exact h
#print axioms case3PortBLocal225

theorem case3PortBValid226 : case3BEntryCheck case3BEntry226 = true := by decide +kernel
#print axioms case3PortBValid226

theorem case3PortBLocal226 : case3BEntry226 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 2) (by decide)
  exact h
#print axioms case3PortBLocal226

theorem case3PortBValid227 : case3BEntryCheck case3BEntry227 = true := by decide +kernel
#print axioms case3PortBValid227

theorem case3PortBLocal227 : case3BEntry227 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 3) (by decide)
  exact h
#print axioms case3PortBLocal227

theorem case3PortBValid228 : case3BEntryCheck case3BEntry228 = true := by decide +kernel
#print axioms case3PortBValid228

theorem case3PortBLocal228 : case3BEntry228 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 4) (by decide)
  exact h
#print axioms case3PortBLocal228

theorem case3PortBValid229 : case3BEntryCheck case3BEntry229 = true := by decide +kernel
#print axioms case3PortBValid229

theorem case3PortBLocal229 : case3BEntry229 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 5) (by decide)
  exact h
#print axioms case3PortBLocal229

theorem case3PortBValid230 : case3BEntryCheck case3BEntry230 = true := by decide +kernel
#print axioms case3PortBValid230

theorem case3PortBLocal230 : case3BEntry230 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 6) (by decide)
  exact h
#print axioms case3PortBLocal230

theorem case3PortBValid231 : case3BEntryCheck case3BEntry231 = true := by decide +kernel
#print axioms case3PortBValid231

theorem case3PortBLocal231 : case3BEntry231 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 7) (by decide)
  exact h
#print axioms case3PortBLocal231

theorem case3PortBValid232 : case3BEntryCheck case3BEntry232 = true := by decide +kernel
#print axioms case3PortBValid232

theorem case3PortBLocal232 : case3BEntry232 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 8) (by decide)
  exact h
#print axioms case3PortBLocal232

theorem case3PortBValid233 : case3BEntryCheck case3BEntry233 = true := by decide +kernel
#print axioms case3PortBValid233

theorem case3PortBLocal233 : case3BEntry233 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 9) (by decide)
  exact h
#print axioms case3PortBLocal233

theorem case3PortBValid234 : case3BEntryCheck case3BEntry234 = true := by decide +kernel
#print axioms case3PortBValid234

theorem case3PortBLocal234 : case3BEntry234 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 10) (by decide)
  exact h
#print axioms case3PortBLocal234

theorem case3PortBValid235 : case3BEntryCheck case3BEntry235 = true := by decide +kernel
#print axioms case3PortBValid235

theorem case3PortBLocal235 : case3BEntry235 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 11) (by decide)
  exact h
#print axioms case3PortBLocal235

theorem case3PortBValid236 : case3BEntryCheck case3BEntry236 = true := by decide +kernel
#print axioms case3PortBValid236

theorem case3PortBLocal236 : case3BEntry236 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 12) (by decide)
  exact h
#print axioms case3PortBLocal236

theorem case3PortBValid237 : case3BEntryCheck case3BEntry237 = true := by decide +kernel
#print axioms case3PortBValid237

theorem case3PortBLocal237 : case3BEntry237 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 13) (by decide)
  exact h
#print axioms case3PortBLocal237

theorem case3PortBValid238 : case3BEntryCheck case3BEntry238 = true := by decide +kernel
#print axioms case3PortBValid238

theorem case3PortBLocal238 : case3BEntry238 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 14) (by decide)
  exact h
#print axioms case3PortBLocal238

theorem case3PortBValid239 : case3BEntryCheck case3BEntry239 = true := by decide +kernel
#print axioms case3PortBValid239

theorem case3PortBLocal239 : case3BEntry239 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 15) (by decide)
  exact h
#print axioms case3PortBLocal239

theorem case3PortBValid240 : case3BEntryCheck case3BEntry240 = true := by decide +kernel
#print axioms case3PortBValid240

theorem case3PortBLocal240 : case3BEntry240 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 16) (by decide)
  exact h
#print axioms case3PortBLocal240

theorem case3PortBValid241 : case3BEntryCheck case3BEntry241 = true := by decide +kernel
#print axioms case3PortBValid241

theorem case3PortBLocal241 : case3BEntry241 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 17) (by decide)
  exact h
#print axioms case3PortBLocal241

theorem case3PortBValid242 : case3BEntryCheck case3BEntry242 = true := by decide +kernel
#print axioms case3PortBValid242

theorem case3PortBLocal242 : case3BEntry242 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 18) (by decide)
  exact h
#print axioms case3PortBLocal242

theorem case3PortBValid243 : case3BEntryCheck case3BEntry243 = true := by decide +kernel
#print axioms case3PortBValid243

theorem case3PortBLocal243 : case3BEntry243 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 19) (by decide)
  exact h
#print axioms case3PortBLocal243

theorem case3PortBValid244 : case3BEntryCheck case3BEntry244 = true := by decide +kernel
#print axioms case3PortBValid244

theorem case3PortBLocal244 : case3BEntry244 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 20) (by decide)
  exact h
#print axioms case3PortBLocal244

theorem case3PortBValid245 : case3BEntryCheck case3BEntry245 = true := by decide +kernel
#print axioms case3PortBValid245

theorem case3PortBLocal245 : case3BEntry245 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 21) (by decide)
  exact h
#print axioms case3PortBLocal245

theorem case3PortBValid246 : case3BEntryCheck case3BEntry246 = true := by decide +kernel
#print axioms case3PortBValid246

theorem case3PortBLocal246 : case3BEntry246 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 22) (by decide)
  exact h
#print axioms case3PortBLocal246

theorem case3PortBValid247 : case3BEntryCheck case3BEntry247 = true := by decide +kernel
#print axioms case3PortBValid247

theorem case3PortBLocal247 : case3BEntry247 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 23) (by decide)
  exact h
#print axioms case3PortBLocal247

theorem case3PortBValid248 : case3BEntryCheck case3BEntry248 = true := by decide +kernel
#print axioms case3PortBValid248

theorem case3PortBLocal248 : case3BEntry248 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 24) (by decide)
  exact h
#print axioms case3PortBLocal248

theorem case3PortBValid249 : case3BEntryCheck case3BEntry249 = true := by decide +kernel
#print axioms case3PortBValid249

theorem case3PortBLocal249 : case3BEntry249 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 25) (by decide)
  exact h
#print axioms case3PortBLocal249

theorem case3PortBValid250 : case3BEntryCheck case3BEntry250 = true := by decide +kernel
#print axioms case3PortBValid250

theorem case3PortBLocal250 : case3BEntry250 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 26) (by decide)
  exact h
#print axioms case3PortBLocal250

theorem case3PortBValid251 : case3BEntryCheck case3BEntry251 = true := by decide +kernel
#print axioms case3PortBValid251

theorem case3PortBLocal251 : case3BEntry251 ∈ case3BPart8 := by
  have h := List.getElem_mem (l := case3BPart8) (n := 27) (by decide)
  exact h
#print axioms case3PortBLocal251

theorem case3BBatchValid8 : (case3BBatch 8).all case3BEntryCheck = true := by
  rw [case3PortBatch8]
  simp only [case3BPart8, List.all_cons, List.all_nil, Bool.true_and, case3PortBValid224, case3PortBValid225, case3PortBValid226, case3PortBValid227, case3PortBValid228, case3PortBValid229, case3PortBValid230, case3PortBValid231, case3PortBValid232, case3PortBValid233, case3PortBValid234, case3PortBValid235, case3PortBValid236, case3PortBValid237, case3PortBValid238, case3PortBValid239, case3PortBValid240, case3PortBValid241, case3PortBValid242, case3PortBValid243, case3PortBValid244, case3PortBValid245, case3PortBValid246, case3PortBValid247, case3PortBValid248, case3PortBValid249, case3PortBValid250, case3PortBValid251]
#print axioms case3BBatchValid8

theorem case3BKeyBatchNodup8 : (case3BKeyBatch 8).Nodup := by
  unfold case3BKeyBatch
  rw [case3PortBatch8]
  decide +kernel
#print axioms case3BKeyBatchNodup8

theorem case3PortBCross8_9 : ∀ a ∈ (case3BPart8.map Prod.fst), ∀ b ∈ (case3BPart9.map Prod.fst), a ≠ b := case3PortDisjoint _ _ (by decide +kernel)
#print axioms case3PortBCross8_9

end Conjectures.Erdos.P931.FourThree
