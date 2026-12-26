module
public import Erdos931.Grid.P931FrozenGridWitness
public import Erdos931.Grid.Cells.C021To030.GFO025
public import Erdos931.Grid.Cells.C021To030.GFO026
public import Erdos931.Grid.Cells.C021To030.GFO027
public import Erdos931.Grid.Cells.C021To030.GFO028
public import Erdos931.Grid.Cells.C021To030.GFO029
public import Erdos931.Grid.Cells.C021To030.GFO030
public import Erdos931.Grid.Cells.C031To040.GFO031
public import Erdos931.Grid.Cells.C031To040.GFO032
public import Erdos931.Grid.Cells.C031To040.GFO033

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Conjectures.Erdos.P931

theorem frozenGridRow025 : FrozenGridWitness ⟨7, 3, 2, 5/2, 14, 3, 4⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO025.certified

theorem frozenGridRow026 : FrozenGridWitness ⟨7, 3, 5/2, 5/2, 13, 4, 3⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO026.certified

theorem frozenGridRow027 : FrozenGridWitness ⟨7, 3, 5/2, 3, 13, 4, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO027.certified

theorem frozenGridRow028 : FrozenGridWitness ⟨7, 3, 3, 7/2, 10, 3, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO028.certified

theorem frozenGridRow029 : FrozenGridWitness ⟨7, 4, 3/2, 2, 8, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO029.certified

theorem frozenGridRow030 : FrozenGridWitness ⟨7, 4, 2, 7/3, 8, 3, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO030.certified

theorem frozenGridRow031 : FrozenGridWitness ⟨7, 5, 6/5, 7/4, 9, 3, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO031.certified

theorem frozenGridRow032 : FrozenGridWitness ⟨7, 6, 1, 7/5, 8, 3, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO032.certified

theorem frozenGridRow033 : FrozenGridWitness ⟨7, 7, 1, 7/6, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO033.certified

theorem frozenGridWitnessRows7 (c : FrozenGridCell)
    (hc : c ∈ frozenGridRows7) : FrozenGridWitness c := by
  simp only [frozenGridRows7, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frozenGridRow025
  · exact frozenGridRow026
  · exact frozenGridRow027
  · exact frozenGridRow028
  · exact frozenGridRow029
  · exact frozenGridRow030
  · exact frozenGridRow031
  · exact frozenGridRow032
  · exact frozenGridRow033

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.frozenGridWitnessRows7
