module
public import Mathlib.Tactic.IntervalCases
public import Erdos931.Grid.P931FrozenGridWitnessRows4
public import Erdos931.Grid.P931FrozenGridWitnessRows5
public import Erdos931.Grid.P931FrozenGridWitnessRows6
public import Erdos931.Grid.P931FrozenGridWitnessRows7
public import Erdos931.Grid.P931FrozenGridWitnessRows8
public import Erdos931.Grid.P931FrozenGridWitnessRows9
public import Erdos931.Grid.P931FrozenGridWitnessRows10
public import Erdos931.Grid.P931FrozenGridWitnessRows11
public import Erdos931.Grid.P931FrozenGridWitnessRows12
public import Erdos931.Grid.P931FrozenGridWitnessRows13
public import Erdos931.Grid.P931FrozenGridWitnessRows14
public import Erdos931.Grid.P931FrozenGridWitnessRows15
public import Erdos931.Grid.P931FrozenGridWitnessRows16
public import Erdos931.Grid.P931FrozenGridWitnessRows17
public import Erdos931.Grid.P931FrozenGridWitnessRows18
public import Erdos931.Grid.P931FrozenGridWitnessRows19
public import Erdos931.Grid.P931FrozenGridWitnessRows20
public import Erdos931.Grid.P931FrozenGridWitnessRows21
public import Erdos931.Grid.P931FrozenGridWitnessRows22
public import Erdos931.Grid.P931FrozenGridWitnessRows23
public import Erdos931.Grid.P931FrozenGridWitnessRows24

@[expose] public section

namespace P931.UpstreamCurve
open Conjectures.Erdos.P931

theorem frozenGridWitness_all (k l : ℕ) (c : FrozenGridCell)
    (hc : c ∈ frozenGridCells k l) : FrozenGridWitness c := by
  have hr : c ∈ frozenGridRows k := (List.mem_filter.mp hc).1
  by_cases hk : 4 ≤ k ∧ k ≤ 24
  · obtain ⟨hlo, hhi⟩ := hk
    interval_cases k
    · exact frozenGridWitnessRows4 c hr
    · exact frozenGridWitnessRows5 c hr
    · exact frozenGridWitnessRows6 c hr
    · exact frozenGridWitnessRows7 c hr
    · exact frozenGridWitnessRows8 c hr
    · exact frozenGridWitnessRows9 c hr
    · exact frozenGridWitnessRows10 c hr
    · exact frozenGridWitnessRows11 c hr
    · exact frozenGridWitnessRows12 c hr
    · exact frozenGridWitnessRows13 c hr
    · exact frozenGridWitnessRows14 c hr
    · exact frozenGridWitnessRows15 c hr
    · exact frozenGridWitnessRows16 c hr
    · exact frozenGridWitnessRows17 c hr
    · exact frozenGridWitnessRows18 c hr
    · exact frozenGridWitnessRows19 c hr
    · exact frozenGridWitnessRows20 c hr
    · exact frozenGridWitnessRows21 c hr
    · exact frozenGridWitnessRows22 c hr
    · exact frozenGridWitnessRows23 c hr
    · exact frozenGridWitnessRows24 c hr
  · have hempty : frozenGridRows k = [] := by
      unfold frozenGridRows
      split <;> first | rfl | omega
    rw [hempty] at hr
    exact (List.not_mem_nil hr).elim

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.frozenGridWitness_all
