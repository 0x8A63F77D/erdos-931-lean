module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2Offsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBatch6 : case2BBatch 6 = case2BPart6 := by
  change (case2BTable.drop 168).take 28 = case2BPart6
  rw [case2BPartDrop6]
  exact List.take_left' (l₂ := case2BPartTail7) case2BPartLen6
#print axioms case2PortBatch6

theorem case2PortBValid168 : case2BEntryCheck case2BEntry168 = true := by decide +kernel
#print axioms case2PortBValid168

theorem case2PortBLocal168 : case2BEntry168 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 0) (by decide)
  exact h
#print axioms case2PortBLocal168

theorem case2PortBValid169 : case2BEntryCheck case2BEntry169 = true := by decide +kernel
#print axioms case2PortBValid169

theorem case2PortBLocal169 : case2BEntry169 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 1) (by decide)
  exact h
#print axioms case2PortBLocal169

theorem case2PortBValid170 : case2BEntryCheck case2BEntry170 = true := by decide +kernel
#print axioms case2PortBValid170

theorem case2PortBLocal170 : case2BEntry170 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 2) (by decide)
  exact h
#print axioms case2PortBLocal170

theorem case2PortBValid171 : case2BEntryCheck case2BEntry171 = true := by decide +kernel
#print axioms case2PortBValid171

theorem case2PortBLocal171 : case2BEntry171 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 3) (by decide)
  exact h
#print axioms case2PortBLocal171

theorem case2PortBValid172 : case2BEntryCheck case2BEntry172 = true := by decide +kernel
#print axioms case2PortBValid172

theorem case2PortBLocal172 : case2BEntry172 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 4) (by decide)
  exact h
#print axioms case2PortBLocal172

theorem case2PortBValid173 : case2BEntryCheck case2BEntry173 = true := by decide +kernel
#print axioms case2PortBValid173

theorem case2PortBLocal173 : case2BEntry173 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 5) (by decide)
  exact h
#print axioms case2PortBLocal173

theorem case2PortBValid174 : case2BEntryCheck case2BEntry174 = true := by decide +kernel
#print axioms case2PortBValid174

theorem case2PortBLocal174 : case2BEntry174 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 6) (by decide)
  exact h
#print axioms case2PortBLocal174

theorem case2PortBValid175 : case2BEntryCheck case2BEntry175 = true := by decide +kernel
#print axioms case2PortBValid175

theorem case2PortBLocal175 : case2BEntry175 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 7) (by decide)
  exact h
#print axioms case2PortBLocal175

theorem case2PortBValid176 : case2BEntryCheck case2BEntry176 = true := by decide +kernel
#print axioms case2PortBValid176

theorem case2PortBLocal176 : case2BEntry176 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 8) (by decide)
  exact h
#print axioms case2PortBLocal176

theorem case2PortBValid177 : case2BEntryCheck case2BEntry177 = true := by decide +kernel
#print axioms case2PortBValid177

theorem case2PortBLocal177 : case2BEntry177 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 9) (by decide)
  exact h
#print axioms case2PortBLocal177

theorem case2PortBValid178 : case2BEntryCheck case2BEntry178 = true := by decide +kernel
#print axioms case2PortBValid178

theorem case2PortBLocal178 : case2BEntry178 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 10) (by decide)
  exact h
#print axioms case2PortBLocal178

theorem case2PortBValid179 : case2BEntryCheck case2BEntry179 = true := by decide +kernel
#print axioms case2PortBValid179

theorem case2PortBLocal179 : case2BEntry179 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 11) (by decide)
  exact h
#print axioms case2PortBLocal179

theorem case2PortBValid180 : case2BEntryCheck case2BEntry180 = true := by decide +kernel
#print axioms case2PortBValid180

theorem case2PortBLocal180 : case2BEntry180 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 12) (by decide)
  exact h
#print axioms case2PortBLocal180

theorem case2PortBValid181 : case2BEntryCheck case2BEntry181 = true := by decide +kernel
#print axioms case2PortBValid181

theorem case2PortBLocal181 : case2BEntry181 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 13) (by decide)
  exact h
#print axioms case2PortBLocal181

theorem case2PortBValid182 : case2BEntryCheck case2BEntry182 = true := by decide +kernel
#print axioms case2PortBValid182

theorem case2PortBLocal182 : case2BEntry182 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 14) (by decide)
  exact h
#print axioms case2PortBLocal182

theorem case2PortBValid183 : case2BEntryCheck case2BEntry183 = true := by decide +kernel
#print axioms case2PortBValid183

theorem case2PortBLocal183 : case2BEntry183 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 15) (by decide)
  exact h
#print axioms case2PortBLocal183

theorem case2PortBValid184 : case2BEntryCheck case2BEntry184 = true := by decide +kernel
#print axioms case2PortBValid184

theorem case2PortBLocal184 : case2BEntry184 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 16) (by decide)
  exact h
#print axioms case2PortBLocal184

theorem case2PortBValid185 : case2BEntryCheck case2BEntry185 = true := by decide +kernel
#print axioms case2PortBValid185

theorem case2PortBLocal185 : case2BEntry185 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 17) (by decide)
  exact h
#print axioms case2PortBLocal185

theorem case2PortBValid186 : case2BEntryCheck case2BEntry186 = true := by decide +kernel
#print axioms case2PortBValid186

theorem case2PortBLocal186 : case2BEntry186 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 18) (by decide)
  exact h
#print axioms case2PortBLocal186

theorem case2PortBValid187 : case2BEntryCheck case2BEntry187 = true := by decide +kernel
#print axioms case2PortBValid187

theorem case2PortBLocal187 : case2BEntry187 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 19) (by decide)
  exact h
#print axioms case2PortBLocal187

theorem case2PortBValid188 : case2BEntryCheck case2BEntry188 = true := by decide +kernel
#print axioms case2PortBValid188

theorem case2PortBLocal188 : case2BEntry188 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 20) (by decide)
  exact h
#print axioms case2PortBLocal188

theorem case2PortBValid189 : case2BEntryCheck case2BEntry189 = true := by decide +kernel
#print axioms case2PortBValid189

theorem case2PortBLocal189 : case2BEntry189 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 21) (by decide)
  exact h
#print axioms case2PortBLocal189

theorem case2PortBValid190 : case2BEntryCheck case2BEntry190 = true := by decide +kernel
#print axioms case2PortBValid190

theorem case2PortBLocal190 : case2BEntry190 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 22) (by decide)
  exact h
#print axioms case2PortBLocal190

theorem case2PortBValid191 : case2BEntryCheck case2BEntry191 = true := by decide +kernel
#print axioms case2PortBValid191

theorem case2PortBLocal191 : case2BEntry191 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 23) (by decide)
  exact h
#print axioms case2PortBLocal191

theorem case2PortBValid192 : case2BEntryCheck case2BEntry192 = true := by decide +kernel
#print axioms case2PortBValid192

theorem case2PortBLocal192 : case2BEntry192 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 24) (by decide)
  exact h
#print axioms case2PortBLocal192

theorem case2PortBValid193 : case2BEntryCheck case2BEntry193 = true := by decide +kernel
#print axioms case2PortBValid193

theorem case2PortBLocal193 : case2BEntry193 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 25) (by decide)
  exact h
#print axioms case2PortBLocal193

theorem case2PortBValid194 : case2BEntryCheck case2BEntry194 = true := by decide +kernel
#print axioms case2PortBValid194

theorem case2PortBLocal194 : case2BEntry194 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 26) (by decide)
  exact h
#print axioms case2PortBLocal194

theorem case2PortBValid195 : case2BEntryCheck case2BEntry195 = true := by decide +kernel
#print axioms case2PortBValid195

theorem case2PortBLocal195 : case2BEntry195 ∈ case2BPart6 := by
  have h := List.getElem_mem (l := case2BPart6) (n := 27) (by decide)
  exact h
#print axioms case2PortBLocal195

theorem case2BBatchValid6 : (case2BBatch 6).all case2BEntryCheck = true := by
  rw [case2PortBatch6]
  simp only [case2BPart6, List.all_cons, List.all_nil, Bool.true_and, case2PortBValid168, case2PortBValid169, case2PortBValid170, case2PortBValid171, case2PortBValid172, case2PortBValid173, case2PortBValid174, case2PortBValid175, case2PortBValid176, case2PortBValid177, case2PortBValid178, case2PortBValid179, case2PortBValid180, case2PortBValid181, case2PortBValid182, case2PortBValid183, case2PortBValid184, case2PortBValid185, case2PortBValid186, case2PortBValid187, case2PortBValid188, case2PortBValid189, case2PortBValid190, case2PortBValid191, case2PortBValid192, case2PortBValid193, case2PortBValid194, case2PortBValid195]
#print axioms case2BBatchValid6

theorem case2BKeyBatchNodup6 : (case2BKeyBatch 6).Nodup := by
  unfold case2BKeyBatch
  rw [case2PortBatch6]
  decide +kernel
#print axioms case2BKeyBatchNodup6

theorem case2PortBCross6_7 : ∀ a ∈ (case2BPart6.map Prod.fst), ∀ b ∈ (case2BPart7.map Prod.fst), a ≠ b := case2PortDisjoint _ _ (by decide +kernel)
#print axioms case2PortBCross6_7

end Conjectures.Erdos.P931.FourThree
