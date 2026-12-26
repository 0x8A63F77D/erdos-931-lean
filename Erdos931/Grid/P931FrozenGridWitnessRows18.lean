module
public import Erdos931.Grid.P931FrozenGridWitness
public import Erdos931.Grid.Cells.C151To160.GFO153
public import Erdos931.Grid.Cells.C151To160.GFO154
public import Erdos931.Grid.Cells.C151To160.GFO155
public import Erdos931.Grid.Cells.C151To160.GFO156
public import Erdos931.Grid.Cells.C151To160.GFO157
public import Erdos931.Grid.Cells.C151To160.GFO158
public import Erdos931.Grid.Cells.C151To160.GFO159
public import Erdos931.Grid.Cells.C151To160.GFO160
public import Erdos931.Grid.Cells.C161To170.GFO161
public import Erdos931.Grid.Cells.C161To170.GFO162
public import Erdos931.Grid.Cells.C161To170.GFO163
public import Erdos931.Grid.Cells.C161To170.GFO164
public import Erdos931.Grid.Cells.C161To170.GFO165
public import Erdos931.Grid.Cells.C161To170.GFO166
public import Erdos931.Grid.Cells.C161To170.GFO167
public import Erdos931.Grid.Cells.C161To170.GFO168
public import Erdos931.Grid.Cells.C161To170.GFO169

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Conjectures.Erdos.P931

theorem frozenGridRow153 : FrozenGridWitness ⟨18, 3, 17/3, 7, 8, 3, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO153.certified

theorem frozenGridRow154 : FrozenGridWitness ⟨18, 3, 7, 9, 8, 3, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO154.certified

theorem frozenGridRow155 : FrozenGridWitness ⟨18, 4, 17/4, 6, 8, 3, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO155.certified

theorem frozenGridRow156 : FrozenGridWitness ⟨18, 5, 17/5, 9/2, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO156.certified

theorem frozenGridRow157 : FrozenGridWitness ⟨18, 6, 17/6, 18/5, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO157.certified

theorem frozenGridRow158 : FrozenGridWitness ⟨18, 7, 17/7, 3, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO158.certified

theorem frozenGridRow159 : FrozenGridWitness ⟨18, 8, 17/8, 18/7, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO159.certified

theorem frozenGridRow160 : FrozenGridWitness ⟨18, 9, 17/9, 9/4, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO160.certified

theorem frozenGridRow161 : FrozenGridWitness ⟨18, 10, 17/10, 2, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO161.certified

theorem frozenGridRow162 : FrozenGridWitness ⟨18, 11, 17/11, 9/5, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO162.certified

theorem frozenGridRow163 : FrozenGridWitness ⟨18, 12, 17/12, 18/11, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO163.certified

theorem frozenGridRow164 : FrozenGridWitness ⟨18, 13, 17/13, 3/2, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO164.certified

theorem frozenGridRow165 : FrozenGridWitness ⟨18, 14, 17/14, 18/13, 4, 2, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO165.certified

theorem frozenGridRow166 : FrozenGridWitness ⟨18, 15, 17/15, 9/7, 4, 2, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO166.certified

theorem frozenGridRow167 : FrozenGridWitness ⟨18, 16, 17/16, 6/5, 4, 2, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO167.certified

theorem frozenGridRow168 : FrozenGridWitness ⟨18, 17, 1, 9/8, 4, 2, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO168.certified

theorem frozenGridRow169 : FrozenGridWitness ⟨18, 18, 1, 18/17, 4, 2, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO169.certified

theorem frozenGridWitnessRows18 (c : FrozenGridCell)
    (hc : c ∈ frozenGridRows18) : FrozenGridWitness c := by
  simp only [frozenGridRows18, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frozenGridRow153
  · exact frozenGridRow154
  · exact frozenGridRow155
  · exact frozenGridRow156
  · exact frozenGridRow157
  · exact frozenGridRow158
  · exact frozenGridRow159
  · exact frozenGridRow160
  · exact frozenGridRow161
  · exact frozenGridRow162
  · exact frozenGridRow163
  · exact frozenGridRow164
  · exact frozenGridRow165
  · exact frozenGridRow166
  · exact frozenGridRow167
  · exact frozenGridRow168
  · exact frozenGridRow169

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.frozenGridWitnessRows18
