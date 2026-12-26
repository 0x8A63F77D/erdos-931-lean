module
public import Conjectures.Erdos.P931.FrozenGridCoverageData
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Conjectures.Erdos.P931
noncomputable section

def FrozenGridCheckFor (k : ℕ) : Prop :=
    (frozenGridRows k).all (fun c=>decide (c.k=k))=true ∧
    ∀ l : Fin 25, 3≤l.val → l.val≤k → (l.val≠3 ∨ 6≤k) →
       frozenGridCheck k l.val=true

theorem frozenGridCheckFor4 : FrozenGridCheckFor 4 := by
  unfold FrozenGridCheckFor
  decide +kernel

theorem frozenGridCheckFor5 : FrozenGridCheckFor 5 := by
  unfold FrozenGridCheckFor
  decide +kernel

theorem frozenGridCheckFor6 : FrozenGridCheckFor 6 := by
  unfold FrozenGridCheckFor
  decide +kernel

theorem frozenGridCheckFor7 : FrozenGridCheckFor 7 := by
  unfold FrozenGridCheckFor
  decide +kernel

theorem frozenGridCheckFor8 : FrozenGridCheckFor 8 := by
  unfold FrozenGridCheckFor
  decide +kernel

theorem frozenGridCheckFor9 : FrozenGridCheckFor 9 := by
  unfold FrozenGridCheckFor
  decide +kernel

theorem frozenGridCheckFor10 : FrozenGridCheckFor 10 := by
  unfold FrozenGridCheckFor
  decide +kernel

theorem frozenGridCheckFor11 : FrozenGridCheckFor 11 := by
  unfold FrozenGridCheckFor
  decide +kernel

theorem frozenGridCheckFor12 : FrozenGridCheckFor 12 := by
  unfold FrozenGridCheckFor
  decide +kernel

theorem frozenGridCheckFor13 : FrozenGridCheckFor 13 := by
  unfold FrozenGridCheckFor
  decide +kernel

theorem frozenGridCheckFor14 : FrozenGridCheckFor 14 := by
  unfold FrozenGridCheckFor
  decide +kernel

theorem frozenGridCheckFor15 : FrozenGridCheckFor 15 := by
  unfold FrozenGridCheckFor
  decide +kernel

theorem frozenGridCheckFor16 : FrozenGridCheckFor 16 := by
  unfold FrozenGridCheckFor
  decide +kernel

theorem frozenGridCheckFor17 : FrozenGridCheckFor 17 := by
  unfold FrozenGridCheckFor
  decide +kernel

theorem frozenGridCheckFor18 : FrozenGridCheckFor 18 := by
  unfold FrozenGridCheckFor
  decide +kernel

theorem frozenGridCheckFor19 : FrozenGridCheckFor 19 := by
  unfold FrozenGridCheckFor
  decide +kernel

theorem frozenGridCheckFor20 : FrozenGridCheckFor 20 := by
  unfold FrozenGridCheckFor
  decide +kernel

theorem frozenGridCheckFor21 : FrozenGridCheckFor 21 := by
  unfold FrozenGridCheckFor
  decide +kernel

theorem frozenGridCheckFor22 : FrozenGridCheckFor 22 := by
  unfold FrozenGridCheckFor
  decide +kernel

theorem frozenGridCheckFor23 : FrozenGridCheckFor 23 := by
  unfold FrozenGridCheckFor
  decide +kernel

theorem frozenGridCheckFor24 : FrozenGridCheckFor 24 := by
  unfold FrozenGridCheckFor
  decide +kernel

theorem frozenGridCheckFor_sound (k : ℕ) (hk : 4≤k) (hk24 : k≤24) : FrozenGridCheckFor k := by
  interval_cases k
  all_goals first | exact frozenGridCheckFor4 | exact frozenGridCheckFor5 | exact frozenGridCheckFor6 | exact frozenGridCheckFor7 | exact frozenGridCheckFor8 | exact frozenGridCheckFor9 | exact frozenGridCheckFor10 | exact frozenGridCheckFor11 | exact frozenGridCheckFor12 | exact frozenGridCheckFor13 | exact frozenGridCheckFor14 | exact frozenGridCheckFor15 | exact frozenGridCheckFor16 | exact frozenGridCheckFor17 | exact frozenGridCheckFor18 | exact frozenGridCheckFor19 | exact frozenGridCheckFor20 | exact frozenGridCheckFor21 | exact frozenGridCheckFor22 | exact frozenGridCheckFor23 | exact frozenGridCheckFor24

theorem frozenGridCoverage (k l : ℕ) (hk : 4≤k) (hk24 : k≤24)
    (hl : 3≤l) (hlk : l≤k) (hs : l≠3 ∨ 6≤k)
    (z : ℚ) (hzlo : frozenGridLower k l<z) (hzhi : z<frozenGridUpper k l)
    (hnint : z.den≠1) :
    ∃ c∈frozenGridCells k l, c.k=k ∧ c.l=l ∧ InSlopeCell c.left c.right z := by
  have hf := frozenGridCheckFor_sound k hk hk24
  obtain ⟨hkeys,hcheck⟩ := hf
  have hc := hcheck ⟨l,by omega⟩ hl hlk hs
  unfold frozenGridCheck at hc
  obtain ⟨c,hm,hz⟩ := gridChainCheck_sound (frozenGridCells k l) (frozenGridUpper k l)
    (frozenGridLower k l) z ((frozenGridCells k l).filter (fun c => decide (c.left<c.right)))
    (fun d hd => (List.mem_filter.mp hd).1) hc hzlo hzhi hnint
  have hh := List.mem_filter.mp hm
  exact ⟨c,hm,of_decide_eq_true (List.all_eq_true.mp hkeys c hh.1),of_decide_eq_true hh.2,hz⟩

#print axioms frozenGridCheckFor_sound
#print axioms frozenGridCoverage
end
end Conjectures.Erdos.P931
