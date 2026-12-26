module
public import Erdos931.Grid.P931FrozenGridWitness
public import Erdos931.Grid.Cells.C081To090.GFO083
public import Erdos931.Grid.Cells.C081To090.GFO084
public import Erdos931.Grid.Cells.C081To090.GFO085
public import Erdos931.Grid.Cells.C081To090.GFO086
public import Erdos931.Grid.Cells.C081To090.GFO087
public import Erdos931.Grid.Cells.C081To090.GFO088
public import Erdos931.Grid.Cells.C081To090.GFO089
public import Erdos931.Grid.Cells.C081To090.GFO090
public import Erdos931.Grid.Cells.C091To100.GFO091
public import Erdos931.Grid.Cells.C091To100.GFO092
public import Erdos931.Grid.Cells.C091To100.GFO093
public import Erdos931.Grid.Cells.C091To100.GFO094

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Conjectures.Erdos.P931

theorem frozenGridRow083 : FrozenGridWitness ⟨13, 3, 4, 5, 8, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO083.certified

theorem frozenGridRow084 : FrozenGridWitness ⟨13, 3, 5, 13/2, 10, 4, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO084.certified

theorem frozenGridRow085 : FrozenGridWitness ⟨13, 4, 3, 13/3, 10, 3, 3⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO085.certified

theorem frozenGridRow086 : FrozenGridWitness ⟨13, 5, 12/5, 13/4, 8, 3, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO086.certified

theorem frozenGridRow087 : FrozenGridWitness ⟨13, 6, 2, 13/5, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO087.certified

theorem frozenGridRow088 : FrozenGridWitness ⟨13, 7, 12/7, 13/6, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO088.certified

theorem frozenGridRow089 : FrozenGridWitness ⟨13, 8, 3/2, 13/7, 4, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO089.certified

theorem frozenGridRow090 : FrozenGridWitness ⟨13, 9, 4/3, 13/8, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO090.certified

theorem frozenGridRow091 : FrozenGridWitness ⟨13, 10, 6/5, 13/9, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO091.certified

theorem frozenGridRow092 : FrozenGridWitness ⟨13, 11, 12/11, 13/10, 4, 2, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO092.certified

theorem frozenGridRow093 : FrozenGridWitness ⟨13, 12, 1, 13/11, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO093.certified

theorem frozenGridRow094 : FrozenGridWitness ⟨13, 13, 1, 13/12, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO094.certified

theorem frozenGridWitnessRows13 (c : FrozenGridCell)
    (hc : c ∈ frozenGridRows13) : FrozenGridWitness c := by
  simp only [frozenGridRows13, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frozenGridRow083
  · exact frozenGridRow084
  · exact frozenGridRow085
  · exact frozenGridRow086
  · exact frozenGridRow087
  · exact frozenGridRow088
  · exact frozenGridRow089
  · exact frozenGridRow090
  · exact frozenGridRow091
  · exact frozenGridRow092
  · exact frozenGridRow093
  · exact frozenGridRow094

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.frozenGridWitnessRows13
