module
public import Erdos931.Grid.P931FrozenGridWitness
public import Erdos931.Grid.Cells.C001To010.GFO001
public import Erdos931.Grid.Cells.C001To010.GFO002
public import Erdos931.Grid.Cells.C001To010.GFO003
public import Erdos931.Grid.Cells.C001To010.GFO004
public import Erdos931.Grid.Cells.C001To010.GFO005

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Conjectures.Erdos.P931

theorem frozenGridRow001 : FrozenGridWitness ⟨4, 4, 1, 7/6, 12, 3, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO001.certified

theorem frozenGridRow002 : FrozenGridWitness ⟨4, 4, 7/6, 7/6, 14, 5, 3⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO002.certified

theorem frozenGridRow003 : FrozenGridWitness ⟨4, 4, 7/6, 5/4, 15, 6, 3⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO003.certified

theorem frozenGridRow004 : FrozenGridWitness ⟨4, 4, 5/4, 5/4, 12, 5, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO004.certified

theorem frozenGridRow005 : FrozenGridWitness ⟨4, 4, 5/4, 4/3, 11, 5, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO005.certified

theorem frozenGridWitnessRows4 (c : FrozenGridCell)
    (hc : c ∈ frozenGridRows4) : FrozenGridWitness c := by
  simp only [frozenGridRows4, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact frozenGridRow001
  · exact frozenGridRow002
  · exact frozenGridRow003
  · exact frozenGridRow004
  · exact frozenGridRow005

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.frozenGridWitnessRows4
