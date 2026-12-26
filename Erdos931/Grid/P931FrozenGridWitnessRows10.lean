module
public import Erdos931.Grid.P931FrozenGridWitness
public import Erdos931.Grid.Cells.C051To060.GFO053
public import Erdos931.Grid.Cells.C051To060.GFO054
public import Erdos931.Grid.Cells.C051To060.GFO055
public import Erdos931.Grid.Cells.C051To060.GFO056
public import Erdos931.Grid.Cells.C051To060.GFO057
public import Erdos931.Grid.Cells.C051To060.GFO058
public import Erdos931.Grid.Cells.C051To060.GFO059
public import Erdos931.Grid.Cells.C051To060.GFO060
public import Erdos931.Grid.Cells.C061To070.GFO061

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Conjectures.Erdos.P931

theorem frozenGridRow053 : FrozenGridWitness ⟨10, 3, 3, 4, 12, 4, 3⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO053.certified

theorem frozenGridRow054 : FrozenGridWitness ⟨10, 3, 4, 5, 10, 4, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO054.certified

theorem frozenGridRow055 : FrozenGridWitness ⟨10, 4, 9/4, 10/3, 13, 5, 3⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO055.certified

theorem frozenGridRow056 : FrozenGridWitness ⟨10, 5, 9/5, 5/2, 8, 3, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO056.certified

theorem frozenGridRow057 : FrozenGridWitness ⟨10, 6, 3/2, 2, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO057.certified

theorem frozenGridRow058 : FrozenGridWitness ⟨10, 7, 9/7, 5/3, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO058.certified

theorem frozenGridRow059 : FrozenGridWitness ⟨10, 8, 9/8, 10/7, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO059.certified

theorem frozenGridRow060 : FrozenGridWitness ⟨10, 9, 1, 5/4, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO060.certified

theorem frozenGridRow061 : FrozenGridWitness ⟨10, 10, 1, 10/9, 4, 2, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO061.certified

theorem frozenGridWitnessRows10 (c : FrozenGridCell)
    (hc : c ∈ frozenGridRows10) : FrozenGridWitness c := by
  simp only [frozenGridRows10, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frozenGridRow053
  · exact frozenGridRow054
  · exact frozenGridRow055
  · exact frozenGridRow056
  · exact frozenGridRow057
  · exact frozenGridRow058
  · exact frozenGridRow059
  · exact frozenGridRow060
  · exact frozenGridRow061

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.frozenGridWitnessRows10
