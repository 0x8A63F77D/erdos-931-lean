module
public import Erdos931.Grid.P931FrozenGridWitness
public import Erdos931.Grid.Cells.C041To050.GFO042
public import Erdos931.Grid.Cells.C041To050.GFO043
public import Erdos931.Grid.Cells.C041To050.GFO044
public import Erdos931.Grid.Cells.C041To050.GFO045
public import Erdos931.Grid.Cells.C041To050.GFO046
public import Erdos931.Grid.Cells.C041To050.GFO047
public import Erdos931.Grid.Cells.C041To050.GFO048
public import Erdos931.Grid.Cells.C041To050.GFO049
public import Erdos931.Grid.Cells.C041To050.GFO050
public import Erdos931.Grid.Cells.C051To060.GFO051
public import Erdos931.Grid.P931FrozenGridWitnessSamples

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Conjectures.Erdos.P931

theorem frozenGridRow042 : FrozenGridWitness ⟨9, 3, 8/3, 3, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO042.certified

theorem frozenGridRow043 : FrozenGridWitness ⟨9, 3, 3, 7/2, 10, 3, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO043.certified

theorem frozenGridRow044 : FrozenGridWitness ⟨9, 3, 7/2, 7/2, 10, 4, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO044.certified

theorem frozenGridRow045 : FrozenGridWitness ⟨9, 3, 7/2, 4, 9, 3, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO045.certified

theorem frozenGridRow046 : FrozenGridWitness ⟨9, 3, 4, 9/2, 8, 4, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO046.certified

theorem frozenGridRow047 : FrozenGridWitness ⟨9, 4, 2, 3, 9, 3, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO047.certified

theorem frozenGridRow048 : FrozenGridWitness ⟨9, 5, 8/5, 9/4, 8, 3, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO048.certified

theorem frozenGridRow049 : FrozenGridWitness ⟨9, 6, 4/3, 9/5, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO049.certified

theorem frozenGridRow050 : FrozenGridWitness ⟨9, 7, 8/7, 3/2, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO050.certified

theorem frozenGridRow051 : FrozenGridWitness ⟨9, 8, 1, 9/7, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO051.certified

theorem frozenGridRow052 : FrozenGridWitness ⟨9, 9, 1, 9/8, 3, 1, 1⟩ :=
  frozenGridWitness_9_9

theorem frozenGridWitnessRows9 (c : FrozenGridCell)
    (hc : c ∈ frozenGridRows9) : FrozenGridWitness c := by
  simp only [frozenGridRows9, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frozenGridRow042
  · exact frozenGridRow043
  · exact frozenGridRow044
  · exact frozenGridRow045
  · exact frozenGridRow046
  · exact frozenGridRow047
  · exact frozenGridRow048
  · exact frozenGridRow049
  · exact frozenGridRow050
  · exact frozenGridRow051
  · exact frozenGridRow052

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.frozenGridWitnessRows9
