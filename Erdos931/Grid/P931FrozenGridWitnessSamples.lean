module
public import Erdos931.Grid.P931FrozenGridWitness
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderGeneratedK9L9A1D1B9D8
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderGeneratedK14L12A13D12B14D11
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderGeneratedK14L13A1D1B7D6

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Polynomial Finset Conjectures.Erdos.P931
open Conjectures.Erdos.P931.GeneralFirstOrder

theorem frozenGridWitness_9_9 : FrozenGridWitness ⟨9,9,1,9/8,3,1,1⟩ := by
  open Conjectures.Erdos.P931.GeneralFirstOrder.K9L9A1D1B9D8 in
  exact ⟨17, cols, top, weightCert, witness⟩

theorem frozenGridWitness_14_12 : FrozenGridWitness ⟨14,12,13/12,14/11,4,2,1⟩ := by
  open Conjectures.Erdos.P931.GeneralFirstOrder.K14L12A13D12B14D11 in
  exact ⟨49, cols, top, weightCert, witness⟩

open Conjectures.Erdos.P931.GeneralFirstOrder.K14L13A1D1B7D6

theorem frozenGridWitness_14_13 : FrozenGridWitness ⟨14,13,1,7/6,3,1,1⟩ := by
  exact ⟨54, cols, top, weightCert, witness⟩

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.frozenGridWitness_9_9
#print axioms P931.UpstreamCurve.frozenGridWitness_14_12
#print axioms P931.UpstreamCurve.frozenGridWitness_14_13
