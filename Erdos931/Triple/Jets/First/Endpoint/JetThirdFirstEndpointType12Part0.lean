module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT12B0S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 3⟩ 0 0 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT12B0 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 3⟩ 0 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 3⟩ 0 0 7 (by decide +kernel) firstEndpointT12B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT12B0
theorem firstEndpointT12B1S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 3⟩ 1 0 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT12B1 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 3⟩ 1 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 3⟩ 1 0 4 (by decide +kernel) firstEndpointT12B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT12B1
theorem firstEndpointT12B2S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 3⟩ 2 0 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT12B2 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 3⟩ 2 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 3⟩ 2 0 2 (by decide +kernel) firstEndpointT12B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT12B2
theorem firstEndpointT12B3S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 3⟩ 3 0 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT12B3 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 3⟩ 3 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 3⟩ 3 0 1 (by decide +kernel) firstEndpointT12B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT12B3

end Conjectures.Erdos.P931.JetThirdCore
