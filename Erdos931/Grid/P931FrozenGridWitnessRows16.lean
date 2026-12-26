module
public import Erdos931.Grid.P931FrozenGridWitness
public import Erdos931.Grid.Cells.C121To130.GFO122
public import Erdos931.Grid.Cells.C121To130.GFO123
public import Erdos931.Grid.Cells.C121To130.GFO124
public import Erdos931.Grid.Cells.C121To130.GFO125
public import Erdos931.Grid.Cells.C121To130.GFO126
public import Erdos931.Grid.Cells.C121To130.GFO127
public import Erdos931.Grid.Cells.C121To130.GFO128
public import Erdos931.Grid.Cells.C121To130.GFO129
public import Erdos931.Grid.Cells.C121To130.GFO130
public import Erdos931.Grid.Cells.C131To140.GFO131
public import Erdos931.Grid.Cells.C131To140.GFO132
public import Erdos931.Grid.Cells.C131To140.GFO133
public import Erdos931.Grid.Cells.C131To140.GFO134
public import Erdos931.Grid.Cells.C131To140.GFO135
public import Erdos931.Grid.Cells.C131To140.GFO136

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Conjectures.Erdos.P931

theorem frozenGridRow122 : FrozenGridWitness ⟨16, 3, 5, 6, 8, 3, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO122.certified

theorem frozenGridRow123 : FrozenGridWitness ⟨16, 3, 6, 8, 10, 4, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO123.certified

theorem frozenGridRow124 : FrozenGridWitness ⟨16, 4, 15/4, 16/3, 8, 3, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO124.certified

theorem frozenGridRow125 : FrozenGridWitness ⟨16, 5, 3, 4, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO125.certified

theorem frozenGridRow126 : FrozenGridWitness ⟨16, 6, 5/2, 16/5, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO126.certified

theorem frozenGridRow127 : FrozenGridWitness ⟨16, 7, 15/7, 8/3, 4, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO127.certified

theorem frozenGridRow128 : FrozenGridWitness ⟨16, 8, 15/8, 16/7, 4, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO128.certified

theorem frozenGridRow129 : FrozenGridWitness ⟨16, 9, 5/3, 2, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO129.certified

theorem frozenGridRow130 : FrozenGridWitness ⟨16, 10, 3/2, 16/9, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO130.certified

theorem frozenGridRow131 : FrozenGridWitness ⟨16, 11, 15/11, 8/5, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO131.certified

theorem frozenGridRow132 : FrozenGridWitness ⟨16, 12, 5/4, 16/11, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO132.certified

theorem frozenGridRow133 : FrozenGridWitness ⟨16, 13, 15/13, 4/3, 4, 2, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO133.certified

theorem frozenGridRow134 : FrozenGridWitness ⟨16, 14, 15/14, 16/13, 4, 2, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO134.certified

theorem frozenGridRow135 : FrozenGridWitness ⟨16, 15, 1, 8/7, 4, 2, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO135.certified

theorem frozenGridRow136 : FrozenGridWitness ⟨16, 16, 1, 16/15, 4, 2, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO136.certified

theorem frozenGridWitnessRows16 (c : FrozenGridCell)
    (hc : c ∈ frozenGridRows16) : FrozenGridWitness c := by
  simp only [frozenGridRows16, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frozenGridRow122
  · exact frozenGridRow123
  · exact frozenGridRow124
  · exact frozenGridRow125
  · exact frozenGridRow126
  · exact frozenGridRow127
  · exact frozenGridRow128
  · exact frozenGridRow129
  · exact frozenGridRow130
  · exact frozenGridRow131
  · exact frozenGridRow132
  · exact frozenGridRow133
  · exact frozenGridRow134
  · exact frozenGridRow135
  · exact frozenGridRow136

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.frozenGridWitnessRows16
