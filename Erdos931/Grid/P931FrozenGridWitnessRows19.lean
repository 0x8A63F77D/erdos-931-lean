module
public import Erdos931.Grid.P931FrozenGridWitness
public import Erdos931.Grid.Cells.C161To170.GFO170
public import Erdos931.Grid.Cells.C171To180.GFO171
public import Erdos931.Grid.Cells.C171To180.GFO172
public import Erdos931.Grid.Cells.C171To180.GFO173
public import Erdos931.Grid.Cells.C171To180.GFO174
public import Erdos931.Grid.Cells.C171To180.GFO175
public import Erdos931.Grid.Cells.C171To180.GFO176
public import Erdos931.Grid.Cells.C171To180.GFO177
public import Erdos931.Grid.Cells.C171To180.GFO178
public import Erdos931.Grid.Cells.C171To180.GFO179
public import Erdos931.Grid.Cells.C171To180.GFO180
public import Erdos931.Grid.Cells.C181To190.GFO181
public import Erdos931.Grid.Cells.C181To190.GFO182
public import Erdos931.Grid.Cells.C181To190.GFO183
public import Erdos931.Grid.Cells.C181To190.GFO184
public import Erdos931.Grid.Cells.C181To190.GFO185
public import Erdos931.Grid.Cells.C181To190.GFO186
public import Erdos931.Grid.Cells.C181To190.GFO187

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Conjectures.Erdos.P931

theorem frozenGridRow170 : FrozenGridWitness ⟨19, 3, 6, 8, 10, 4, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO170.certified

theorem frozenGridRow171 : FrozenGridWitness ⟨19, 3, 8, 19/2, 8, 4, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO171.certified

theorem frozenGridRow172 : FrozenGridWitness ⟨19, 4, 9/2, 19/3, 8, 3, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO172.certified

theorem frozenGridRow173 : FrozenGridWitness ⟨19, 5, 18/5, 19/4, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO173.certified

theorem frozenGridRow174 : FrozenGridWitness ⟨19, 6, 3, 19/5, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO174.certified

theorem frozenGridRow175 : FrozenGridWitness ⟨19, 7, 18/7, 19/6, 4, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO175.certified

theorem frozenGridRow176 : FrozenGridWitness ⟨19, 8, 9/4, 19/7, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO176.certified

theorem frozenGridRow177 : FrozenGridWitness ⟨19, 9, 2, 19/8, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO177.certified

theorem frozenGridRow178 : FrozenGridWitness ⟨19, 10, 9/5, 19/9, 4, 2, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO178.certified

theorem frozenGridRow179 : FrozenGridWitness ⟨19, 11, 18/11, 19/10, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO179.certified

theorem frozenGridRow180 : FrozenGridWitness ⟨19, 12, 3/2, 19/11, 4, 2, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO180.certified

theorem frozenGridRow181 : FrozenGridWitness ⟨19, 13, 18/13, 19/12, 4, 1, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO181.certified

theorem frozenGridRow182 : FrozenGridWitness ⟨19, 14, 9/7, 19/13, 4, 2, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO182.certified

theorem frozenGridRow183 : FrozenGridWitness ⟨19, 15, 6/5, 19/14, 4, 2, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO183.certified

theorem frozenGridRow184 : FrozenGridWitness ⟨19, 16, 9/8, 19/15, 4, 1, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO184.certified

theorem frozenGridRow185 : FrozenGridWitness ⟨19, 17, 18/17, 19/16, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO185.certified

theorem frozenGridRow186 : FrozenGridWitness ⟨19, 18, 1, 19/17, 4, 1, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO186.certified

theorem frozenGridRow187 : FrozenGridWitness ⟨19, 19, 1, 19/18, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO187.certified

theorem frozenGridWitnessRows19 (c : FrozenGridCell)
    (hc : c ∈ frozenGridRows19) : FrozenGridWitness c := by
  simp only [frozenGridRows19, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frozenGridRow170
  · exact frozenGridRow171
  · exact frozenGridRow172
  · exact frozenGridRow173
  · exact frozenGridRow174
  · exact frozenGridRow175
  · exact frozenGridRow176
  · exact frozenGridRow177
  · exact frozenGridRow178
  · exact frozenGridRow179
  · exact frozenGridRow180
  · exact frozenGridRow181
  · exact frozenGridRow182
  · exact frozenGridRow183
  · exact frozenGridRow184
  · exact frozenGridRow185
  · exact frozenGridRow186
  · exact frozenGridRow187

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.frozenGridWitnessRows19
