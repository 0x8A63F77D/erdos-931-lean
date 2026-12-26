module
public import Erdos931.Grid.P931FrozenGridWitness
public import Erdos931.Grid.Cells.C101To110.GFO108
public import Erdos931.Grid.Cells.C101To110.GFO109
public import Erdos931.Grid.Cells.C101To110.GFO110
public import Erdos931.Grid.Cells.C111To120.GFO111
public import Erdos931.Grid.Cells.C111To120.GFO112
public import Erdos931.Grid.Cells.C111To120.GFO113
public import Erdos931.Grid.Cells.C111To120.GFO114
public import Erdos931.Grid.Cells.C111To120.GFO115
public import Erdos931.Grid.Cells.C111To120.GFO116
public import Erdos931.Grid.Cells.C111To120.GFO117
public import Erdos931.Grid.Cells.C111To120.GFO118
public import Erdos931.Grid.Cells.C111To120.GFO119
public import Erdos931.Grid.Cells.C111To120.GFO120
public import Erdos931.Grid.Cells.C121To130.GFO121

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Conjectures.Erdos.P931

theorem frozenGridRow108 : FrozenGridWitness ⟨15, 3, 14/3, 6, 9, 3, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO108.certified

theorem frozenGridRow109 : FrozenGridWitness ⟨15, 3, 6, 15/2, 8, 3, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO109.certified

theorem frozenGridRow110 : FrozenGridWitness ⟨15, 4, 7/2, 5, 8, 3, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO110.certified

theorem frozenGridRow111 : FrozenGridWitness ⟨15, 5, 14/5, 15/4, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO111.certified

theorem frozenGridRow112 : FrozenGridWitness ⟨15, 6, 7/3, 3, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO112.certified

theorem frozenGridRow113 : FrozenGridWitness ⟨15, 7, 2, 5/2, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO113.certified

theorem frozenGridRow114 : FrozenGridWitness ⟨15, 8, 7/4, 15/7, 4, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO114.certified

theorem frozenGridRow115 : FrozenGridWitness ⟨15, 9, 14/9, 15/8, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO115.certified

theorem frozenGridRow116 : FrozenGridWitness ⟨15, 10, 7/5, 5/3, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO116.certified

theorem frozenGridRow117 : FrozenGridWitness ⟨15, 11, 14/11, 3/2, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO117.certified

theorem frozenGridRow118 : FrozenGridWitness ⟨15, 12, 7/6, 15/11, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO118.certified

theorem frozenGridRow119 : FrozenGridWitness ⟨15, 13, 14/13, 5/4, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO119.certified

theorem frozenGridRow120 : FrozenGridWitness ⟨15, 14, 1, 15/13, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO120.certified

theorem frozenGridRow121 : FrozenGridWitness ⟨15, 15, 1, 15/14, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO121.certified

theorem frozenGridWitnessRows15 (c : FrozenGridCell)
    (hc : c ∈ frozenGridRows15) : FrozenGridWitness c := by
  simp only [frozenGridRows15, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frozenGridRow108
  · exact frozenGridRow109
  · exact frozenGridRow110
  · exact frozenGridRow111
  · exact frozenGridRow112
  · exact frozenGridRow113
  · exact frozenGridRow114
  · exact frozenGridRow115
  · exact frozenGridRow116
  · exact frozenGridRow117
  · exact frozenGridRow118
  · exact frozenGridRow119
  · exact frozenGridRow120
  · exact frozenGridRow121

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.frozenGridWitnessRows15
