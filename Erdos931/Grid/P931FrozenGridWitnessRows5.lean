module
public import Erdos931.Grid.P931FrozenGridWitness
public import Erdos931.Grid.Cells.C001To010.GFO006
public import Erdos931.Grid.Cells.C001To010.GFO007
public import Erdos931.Grid.Cells.C001To010.GFO008
public import Erdos931.Grid.Cells.C001To010.GFO009
public import Erdos931.Grid.Cells.C001To010.GFO010
public import Erdos931.Grid.Cells.C011To020.GFO011

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Conjectures.Erdos.P931

theorem frozenGridRow006 : FrozenGridWitness ⟨5, 4, 1, 4/3, 14, 3, 4⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO006.certified

theorem frozenGridRow007 : FrozenGridWitness ⟨5, 4, 4/3, 4/3, 11, 3, 3⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO007.certified

theorem frozenGridRow008 : FrozenGridWitness ⟨5, 4, 4/3, 3/2, 10, 3, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO008.certified

theorem frozenGridRow009 : FrozenGridWitness ⟨5, 4, 3/2, 3/2, 12, 5, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO009.certified

theorem frozenGridRow010 : FrozenGridWitness ⟨5, 4, 3/2, 5/3, 8, 3, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO010.certified

theorem frozenGridRow011 : FrozenGridWitness ⟨5, 5, 1, 5/4, 8, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO011.certified

theorem frozenGridWitnessRows5 (c : FrozenGridCell)
    (hc : c ∈ frozenGridRows5) : FrozenGridWitness c := by
  simp only [frozenGridRows5, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact frozenGridRow006
  · exact frozenGridRow007
  · exact frozenGridRow008
  · exact frozenGridRow009
  · exact frozenGridRow010
  · exact frozenGridRow011

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.frozenGridWitnessRows5
