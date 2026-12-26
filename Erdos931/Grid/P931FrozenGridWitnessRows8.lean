module
public import Erdos931.Grid.P931FrozenGridWitness
public import Erdos931.Grid.Cells.C031To040.GFO034
public import Erdos931.Grid.Cells.C031To040.GFO035
public import Erdos931.Grid.Cells.C031To040.GFO036
public import Erdos931.Grid.Cells.C031To040.GFO037
public import Erdos931.Grid.Cells.C031To040.GFO038
public import Erdos931.Grid.Cells.C031To040.GFO039
public import Erdos931.Grid.Cells.C031To040.GFO040
public import Erdos931.Grid.Cells.C041To050.GFO041

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Conjectures.Erdos.P931

theorem frozenGridRow034 : FrozenGridWitness ⟨8, 3, 7/3, 3, 12, 3, 3⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO034.certified

theorem frozenGridRow035 : FrozenGridWitness ⟨8, 3, 3, 4, 15, 6, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO035.certified

theorem frozenGridRow036 : FrozenGridWitness ⟨8, 4, 7/4, 2, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO036.certified

theorem frozenGridRow037 : FrozenGridWitness ⟨8, 4, 2, 8/3, 8, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO037.certified

theorem frozenGridRow038 : FrozenGridWitness ⟨8, 5, 7/5, 2, 8, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO038.certified

theorem frozenGridRow039 : FrozenGridWitness ⟨8, 6, 7/6, 8/5, 8, 3, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO039.certified

theorem frozenGridRow040 : FrozenGridWitness ⟨8, 7, 1, 4/3, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO040.certified

theorem frozenGridRow041 : FrozenGridWitness ⟨8, 8, 1, 8/7, 4, 2, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO041.certified

theorem frozenGridWitnessRows8 (c : FrozenGridCell)
    (hc : c ∈ frozenGridRows8) : FrozenGridWitness c := by
  simp only [frozenGridRows8, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frozenGridRow034
  · exact frozenGridRow035
  · exact frozenGridRow036
  · exact frozenGridRow037
  · exact frozenGridRow038
  · exact frozenGridRow039
  · exact frozenGridRow040
  · exact frozenGridRow041

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.frozenGridWitnessRows8
