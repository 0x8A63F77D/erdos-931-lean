module
public import Erdos931.Grid.P931FrozenGridWitness
public import Erdos931.Grid.Cells.C091To100.GFO095
public import Erdos931.Grid.Cells.C091To100.GFO096
public import Erdos931.Grid.Cells.C091To100.GFO097
public import Erdos931.Grid.Cells.C091To100.GFO098
public import Erdos931.Grid.Cells.C091To100.GFO099
public import Erdos931.Grid.Cells.C091To100.GFO100
public import Erdos931.Grid.Cells.C101To110.GFO101
public import Erdos931.Grid.Cells.C101To110.GFO102
public import Erdos931.Grid.Cells.C101To110.GFO103
public import Erdos931.Grid.Cells.C101To110.GFO104
public import Erdos931.Grid.P931FrozenGridWitnessSamples
public import Erdos931.Grid.Cells.C101To110.GFO107

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Conjectures.Erdos.P931

theorem frozenGridRow095 : FrozenGridWitness ⟨14, 3, 13/3, 6, 12, 4, 3⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO095.certified

theorem frozenGridRow096 : FrozenGridWitness ⟨14, 3, 6, 7, 6, 3, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO096.certified

theorem frozenGridRow097 : FrozenGridWitness ⟨14, 4, 13/4, 14/3, 10, 3, 3⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO097.certified

theorem frozenGridRow098 : FrozenGridWitness ⟨14, 5, 13/5, 7/2, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO098.certified

theorem frozenGridRow099 : FrozenGridWitness ⟨14, 6, 13/6, 14/5, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO099.certified

theorem frozenGridRow100 : FrozenGridWitness ⟨14, 7, 13/7, 7/3, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO100.certified

theorem frozenGridRow101 : FrozenGridWitness ⟨14, 8, 13/8, 2, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO101.certified

theorem frozenGridRow102 : FrozenGridWitness ⟨14, 9, 13/9, 7/4, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO102.certified

theorem frozenGridRow103 : FrozenGridWitness ⟨14, 10, 13/10, 14/9, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO103.certified

theorem frozenGridRow104 : FrozenGridWitness ⟨14, 11, 13/11, 7/5, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO104.certified

theorem frozenGridRow105 : FrozenGridWitness ⟨14, 12, 13/12, 14/11, 4, 2, 1⟩ :=
  frozenGridWitness_14_12

theorem frozenGridRow106 : FrozenGridWitness ⟨14, 13, 1, 7/6, 3, 1, 1⟩ :=
  frozenGridWitness_14_13

theorem frozenGridRow107 : FrozenGridWitness ⟨14, 14, 1, 14/13, 4, 2, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO107.certified

theorem frozenGridWitnessRows14 (c : FrozenGridCell)
    (hc : c ∈ frozenGridRows14) : FrozenGridWitness c := by
  simp only [frozenGridRows14, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frozenGridRow095
  · exact frozenGridRow096
  · exact frozenGridRow097
  · exact frozenGridRow098
  · exact frozenGridRow099
  · exact frozenGridRow100
  · exact frozenGridRow101
  · exact frozenGridRow102
  · exact frozenGridRow103
  · exact frozenGridRow104
  · exact frozenGridRow105
  · exact frozenGridRow106
  · exact frozenGridRow107

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.frozenGridWitnessRows14
