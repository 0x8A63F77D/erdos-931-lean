module
public import Erdos931.Grid.P931FrozenGridWitness
public import Erdos931.Grid.Cells.C181To190.GFO188
public import Erdos931.Grid.Cells.C181To190.GFO189
public import Erdos931.Grid.Cells.C181To190.GFO190
public import Erdos931.Grid.Cells.C191To200.GFO191
public import Erdos931.Grid.Cells.C191To200.GFO192
public import Erdos931.Grid.Cells.C191To200.GFO193
public import Erdos931.Grid.Cells.C191To200.GFO194
public import Erdos931.Grid.Cells.C191To200.GFO195
public import Erdos931.Grid.Cells.C191To200.GFO196
public import Erdos931.Grid.Cells.C191To200.GFO197
public import Erdos931.Grid.Cells.C191To200.GFO198
public import Erdos931.Grid.Cells.C191To200.GFO199
public import Erdos931.Grid.Cells.C191To200.GFO200
public import Erdos931.Grid.Cells.C201To210.GFO201
public import Erdos931.Grid.Cells.C201To210.GFO202
public import Erdos931.Grid.Cells.C201To210.GFO203
public import Erdos931.Grid.Cells.C201To210.GFO204
public import Erdos931.Grid.Cells.C201To210.GFO205
public import Erdos931.Grid.Cells.C201To210.GFO206

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Conjectures.Erdos.P931

theorem frozenGridRow188 : FrozenGridWitness ⟨20, 3, 19/3, 8, 8, 3, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO188.certified

theorem frozenGridRow189 : FrozenGridWitness ⟨20, 3, 8, 10, 7, 3, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO189.certified

theorem frozenGridRow190 : FrozenGridWitness ⟨20, 4, 19/4, 20/3, 8, 3, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO190.certified

theorem frozenGridRow191 : FrozenGridWitness ⟨20, 5, 19/5, 5, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO191.certified

theorem frozenGridRow192 : FrozenGridWitness ⟨20, 6, 19/6, 4, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO192.certified

theorem frozenGridRow193 : FrozenGridWitness ⟨20, 7, 19/7, 10/3, 4, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO193.certified

theorem frozenGridRow194 : FrozenGridWitness ⟨20, 8, 19/8, 20/7, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO194.certified

theorem frozenGridRow195 : FrozenGridWitness ⟨20, 9, 19/9, 5/2, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO195.certified

theorem frozenGridRow196 : FrozenGridWitness ⟨20, 10, 19/10, 20/9, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO196.certified

theorem frozenGridRow197 : FrozenGridWitness ⟨20, 11, 19/11, 2, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO197.certified

theorem frozenGridRow198 : FrozenGridWitness ⟨20, 12, 19/12, 20/11, 4, 2, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO198.certified

theorem frozenGridRow199 : FrozenGridWitness ⟨20, 13, 19/13, 5/3, 4, 1, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO199.certified

theorem frozenGridRow200 : FrozenGridWitness ⟨20, 14, 19/14, 20/13, 4, 2, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO200.certified

theorem frozenGridRow201 : FrozenGridWitness ⟨20, 15, 19/15, 10/7, 4, 2, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO201.certified

theorem frozenGridRow202 : FrozenGridWitness ⟨20, 16, 19/16, 4/3, 4, 2, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO202.certified

theorem frozenGridRow203 : FrozenGridWitness ⟨20, 17, 19/17, 5/4, 4, 2, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO203.certified

theorem frozenGridRow204 : FrozenGridWitness ⟨20, 18, 19/18, 20/17, 4, 2, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO204.certified

theorem frozenGridRow205 : FrozenGridWitness ⟨20, 19, 1, 10/9, 4, 2, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO205.certified

theorem frozenGridRow206 : FrozenGridWitness ⟨20, 20, 1, 20/19, 4, 2, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO206.certified

theorem frozenGridWitnessRows20 (c : FrozenGridCell)
    (hc : c ∈ frozenGridRows20) : FrozenGridWitness c := by
  simp only [frozenGridRows20, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frozenGridRow188
  · exact frozenGridRow189
  · exact frozenGridRow190
  · exact frozenGridRow191
  · exact frozenGridRow192
  · exact frozenGridRow193
  · exact frozenGridRow194
  · exact frozenGridRow195
  · exact frozenGridRow196
  · exact frozenGridRow197
  · exact frozenGridRow198
  · exact frozenGridRow199
  · exact frozenGridRow200
  · exact frozenGridRow201
  · exact frozenGridRow202
  · exact frozenGridRow203
  · exact frozenGridRow204
  · exact frozenGridRow205
  · exact frozenGridRow206

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.frozenGridWitnessRows20
