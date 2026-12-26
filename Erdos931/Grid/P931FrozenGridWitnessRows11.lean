module
public import Erdos931.Grid.P931FrozenGridWitness
public import Erdos931.Grid.Cells.C061To070.GFO062
public import Erdos931.Grid.Cells.C061To070.GFO063
public import Erdos931.Grid.Cells.C061To070.GFO064
public import Erdos931.Grid.Cells.C061To070.GFO065
public import Erdos931.Grid.Cells.C061To070.GFO066
public import Erdos931.Grid.Cells.C061To070.GFO067
public import Erdos931.Grid.Cells.C061To070.GFO068
public import Erdos931.Grid.Cells.C061To070.GFO069
public import Erdos931.Grid.Cells.C061To070.GFO070
public import Erdos931.Grid.Cells.C071To080.GFO071

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Conjectures.Erdos.P931

theorem frozenGridRow062 : FrozenGridWitness ⟨11, 3, 10/3, 4, 8, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO062.certified

theorem frozenGridRow063 : FrozenGridWitness ⟨11, 3, 4, 11/2, 14, 5, 3⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO063.certified

theorem frozenGridRow064 : FrozenGridWitness ⟨11, 4, 5/2, 11/3, 10, 4, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO064.certified

theorem frozenGridRow065 : FrozenGridWitness ⟨11, 5, 2, 11/4, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO065.certified

theorem frozenGridRow066 : FrozenGridWitness ⟨11, 6, 5/3, 11/5, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO066.certified

theorem frozenGridRow067 : FrozenGridWitness ⟨11, 7, 10/7, 11/6, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO067.certified

theorem frozenGridRow068 : FrozenGridWitness ⟨11, 8, 5/4, 11/7, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO068.certified

theorem frozenGridRow069 : FrozenGridWitness ⟨11, 9, 10/9, 11/8, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO069.certified

theorem frozenGridRow070 : FrozenGridWitness ⟨11, 10, 1, 11/9, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO070.certified

theorem frozenGridRow071 : FrozenGridWitness ⟨11, 11, 1, 11/10, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO071.certified

theorem frozenGridWitnessRows11 (c : FrozenGridCell)
    (hc : c ∈ frozenGridRows11) : FrozenGridWitness c := by
  simp only [frozenGridRows11, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frozenGridRow062
  · exact frozenGridRow063
  · exact frozenGridRow064
  · exact frozenGridRow065
  · exact frozenGridRow066
  · exact frozenGridRow067
  · exact frozenGridRow068
  · exact frozenGridRow069
  · exact frozenGridRow070
  · exact frozenGridRow071

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.frozenGridWitnessRows11
