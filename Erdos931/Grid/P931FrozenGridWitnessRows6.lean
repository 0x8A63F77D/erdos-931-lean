module
public import Erdos931.Grid.P931FrozenGridWitness
public import Erdos931.Grid.Cells.C011To020.GFO012
public import Erdos931.Grid.Cells.C011To020.GFO013Merge
public import Erdos931.Grid.Cells.C011To020.GFO014
public import Erdos931.Grid.Cells.C011To020.GFO015
public import Erdos931.Grid.Cells.C011To020.GFO016
public import Erdos931.Grid.Cells.C011To020.GFO017
public import Erdos931.Grid.Cells.C011To020.GFO018
public import Erdos931.Grid.Cells.C011To020.GFO019
public import Erdos931.Grid.Cells.C011To020.GFO020
public import Erdos931.Grid.Cells.C021To030.GFO021
public import Erdos931.Grid.Cells.C021To030.GFO022
public import Erdos931.Grid.Cells.C021To030.GFO023
public import Erdos931.Grid.Cells.C021To030.GFO024

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Conjectures.Erdos.P931

theorem frozenGridRow012 : FrozenGridWitness ⟨6, 3, 5/3, 2, 14, 3, 4⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO012.certified

theorem frozenGridRow013 : FrozenGridWitness ⟨6, 3, 2, 9/4, 16, 4, 4⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO013.certified

theorem frozenGridRow014 : FrozenGridWitness ⟨6, 3, 9/4, 9/4, 15, 5, 3⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO014.certified

theorem frozenGridRow015 : FrozenGridWitness ⟨6, 3, 9/4, 7/3, 14, 4, 3⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO015.certified

theorem frozenGridRow016 : FrozenGridWitness ⟨6, 3, 7/3, 7/3, 14, 4, 3⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO016.certified

theorem frozenGridRow017 : FrozenGridWitness ⟨6, 3, 7/3, 5/2, 15, 5, 3⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO017.certified

theorem frozenGridRow018 : FrozenGridWitness ⟨6, 3, 5/2, 5/2, 17, 7, 3⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO018.certified

theorem frozenGridRow019 : FrozenGridWitness ⟨6, 3, 5/2, 3, 15, 6, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO019.certified

theorem frozenGridRow020 : FrozenGridWitness ⟨6, 4, 5/4, 3/2, 8, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO020.certified

theorem frozenGridRow021 : FrozenGridWitness ⟨6, 4, 3/2, 3/2, 10, 2, 3⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO021.certified

theorem frozenGridRow022 : FrozenGridWitness ⟨6, 4, 3/2, 2, 10, 3, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO022.certified

theorem frozenGridRow023 : FrozenGridWitness ⟨6, 5, 1, 3/2, 9, 3, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO023.certified

theorem frozenGridRow024 : FrozenGridWitness ⟨6, 6, 1, 6/5, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO024.certified

theorem frozenGridWitnessRows6 (c : FrozenGridCell)
    (hc : c ∈ frozenGridRows6) : FrozenGridWitness c := by
  simp only [frozenGridRows6, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frozenGridRow012
  · exact frozenGridRow013
  · exact frozenGridRow014
  · exact frozenGridRow015
  · exact frozenGridRow016
  · exact frozenGridRow017
  · exact frozenGridRow018
  · exact frozenGridRow019
  · exact frozenGridRow020
  · exact frozenGridRow021
  · exact frozenGridRow022
  · exact frozenGridRow023
  · exact frozenGridRow024

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.frozenGridWitnessRows6
