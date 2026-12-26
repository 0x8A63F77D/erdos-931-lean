module
public import Erdos931.Grid.P931FrozenGridWitness
public import Erdos931.Grid.Cells.C071To080.GFO072
public import Erdos931.Grid.Cells.C071To080.GFO073
public import Erdos931.Grid.Cells.C071To080.GFO074
public import Erdos931.Grid.Cells.C071To080.GFO075
public import Erdos931.Grid.Cells.C071To080.GFO076
public import Erdos931.Grid.Cells.C071To080.GFO077
public import Erdos931.Grid.Cells.C071To080.GFO078
public import Erdos931.Grid.Cells.C071To080.GFO079
public import Erdos931.Grid.Cells.C071To080.GFO080
public import Erdos931.Grid.Cells.C081To090.GFO081
public import Erdos931.Grid.Cells.C081To090.GFO082

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Conjectures.Erdos.P931

theorem frozenGridRow072 : FrozenGridWitness ⟨12, 3, 11/3, 5, 12, 4, 3⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO072.certified

theorem frozenGridRow073 : FrozenGridWitness ⟨12, 3, 5, 6, 8, 4, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO073.certified

theorem frozenGridRow074 : FrozenGridWitness ⟨12, 4, 11/4, 4, 8, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO074.certified

theorem frozenGridRow075 : FrozenGridWitness ⟨12, 5, 11/5, 3, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO075.certified

theorem frozenGridRow076 : FrozenGridWitness ⟨12, 6, 11/6, 12/5, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO076.certified

theorem frozenGridRow077 : FrozenGridWitness ⟨12, 7, 11/7, 2, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO077.certified

theorem frozenGridRow078 : FrozenGridWitness ⟨12, 8, 11/8, 12/7, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO078.certified

theorem frozenGridRow079 : FrozenGridWitness ⟨12, 9, 11/9, 3/2, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO079.certified

theorem frozenGridRow080 : FrozenGridWitness ⟨12, 10, 11/10, 4/3, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO080.certified

theorem frozenGridRow081 : FrozenGridWitness ⟨12, 11, 1, 6/5, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO081.certified

theorem frozenGridRow082 : FrozenGridWitness ⟨12, 12, 1, 12/11, 4, 2, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO082.certified

theorem frozenGridWitnessRows12 (c : FrozenGridCell)
    (hc : c ∈ frozenGridRows12) : FrozenGridWitness c := by
  simp only [frozenGridRows12, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frozenGridRow072
  · exact frozenGridRow073
  · exact frozenGridRow074
  · exact frozenGridRow075
  · exact frozenGridRow076
  · exact frozenGridRow077
  · exact frozenGridRow078
  · exact frozenGridRow079
  · exact frozenGridRow080
  · exact frozenGridRow081
  · exact frozenGridRow082

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.frozenGridWitnessRows12
