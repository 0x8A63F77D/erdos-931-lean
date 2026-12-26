module
public import Erdos931.Grid.P931FrozenGridWitness
public import Erdos931.Grid.Cells.C131To140.GFO137
public import Erdos931.Grid.Cells.C131To140.GFO138
public import Erdos931.Grid.Cells.C131To140.GFO139
public import Erdos931.Grid.Cells.C131To140.GFO140
public import Erdos931.Grid.Cells.C141To150.GFO141
public import Erdos931.Grid.Cells.C141To150.GFO142
public import Erdos931.Grid.Cells.C141To150.GFO143
public import Erdos931.Grid.Cells.C141To150.GFO144
public import Erdos931.Grid.Cells.C141To150.GFO145
public import Erdos931.Grid.Cells.C141To150.GFO146
public import Erdos931.Grid.Cells.C141To150.GFO147
public import Erdos931.Grid.Cells.C141To150.GFO148
public import Erdos931.Grid.Cells.C141To150.GFO149
public import Erdos931.Grid.Cells.C141To150.GFO150
public import Erdos931.Grid.Cells.C151To160.GFO151
public import Erdos931.Grid.Cells.C151To160.GFO152

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Conjectures.Erdos.P931

theorem frozenGridRow137 : FrozenGridWitness ⟨17, 3, 16/3, 7, 10, 4, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO137.certified

theorem frozenGridRow138 : FrozenGridWitness ⟨17, 3, 7, 17/2, 8, 4, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO138.certified

theorem frozenGridRow139 : FrozenGridWitness ⟨17, 4, 4, 17/3, 8, 3, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO139.certified

theorem frozenGridRow140 : FrozenGridWitness ⟨17, 5, 16/5, 17/4, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO140.certified

theorem frozenGridRow141 : FrozenGridWitness ⟨17, 6, 8/3, 17/5, 6, 2, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO141.certified

theorem frozenGridRow142 : FrozenGridWitness ⟨17, 7, 16/7, 17/6, 4, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO142.certified

theorem frozenGridRow143 : FrozenGridWitness ⟨17, 8, 2, 17/7, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO143.certified

theorem frozenGridRow144 : FrozenGridWitness ⟨17, 9, 16/9, 17/8, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO144.certified

theorem frozenGridRow145 : FrozenGridWitness ⟨17, 10, 8/5, 17/9, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO145.certified

theorem frozenGridRow146 : FrozenGridWitness ⟨17, 11, 16/11, 17/10, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO146.certified

theorem frozenGridRow147 : FrozenGridWitness ⟨17, 12, 4/3, 17/11, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO147.certified

theorem frozenGridRow148 : FrozenGridWitness ⟨17, 13, 16/13, 17/12, 4, 2, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO148.certified

theorem frozenGridRow149 : FrozenGridWitness ⟨17, 14, 8/7, 17/13, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO149.certified

theorem frozenGridRow150 : FrozenGridWitness ⟨17, 15, 16/15, 17/14, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO150.certified

theorem frozenGridRow151 : FrozenGridWitness ⟨17, 16, 1, 17/15, 4, 1, 2⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO151.certified

theorem frozenGridRow152 : FrozenGridWitness ⟨17, 17, 1, 17/16, 3, 1, 1⟩ :=
  Conjectures.Erdos.P931.GeneralFirstOrder.Radix.GFO152.certified

theorem frozenGridWitnessRows17 (c : FrozenGridCell)
    (hc : c ∈ frozenGridRows17) : FrozenGridWitness c := by
  simp only [frozenGridRows17, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frozenGridRow137
  · exact frozenGridRow138
  · exact frozenGridRow139
  · exact frozenGridRow140
  · exact frozenGridRow141
  · exact frozenGridRow142
  · exact frozenGridRow143
  · exact frozenGridRow144
  · exact frozenGridRow145
  · exact frozenGridRow146
  · exact frozenGridRow147
  · exact frozenGridRow148
  · exact frozenGridRow149
  · exact frozenGridRow150
  · exact frozenGridRow151
  · exact frozenGridRow152

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.frozenGridWitnessRows17
