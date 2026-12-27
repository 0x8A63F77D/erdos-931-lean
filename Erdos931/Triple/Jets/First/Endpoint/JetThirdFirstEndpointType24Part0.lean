module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT24B0S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 3, 1⟩ 0 0 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT24B0 : blockCheck firstEndpointCachedGroups ⟨1, 1, 3, 1⟩ 0 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 3, 1⟩ 0 0 4 (by decide +kernel) firstEndpointT24B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT24B0
theorem firstEndpointT24B1S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 3, 1⟩ 0 1 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT24B1 : blockCheck firstEndpointCachedGroups ⟨1, 1, 3, 1⟩ 0 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 3, 1⟩ 0 1 2 (by decide +kernel) firstEndpointT24B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT24B1
theorem firstEndpointT24B2S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 3, 1⟩ 0 2 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT24B2 : blockCheck firstEndpointCachedGroups ⟨1, 1, 3, 1⟩ 0 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 3, 1⟩ 0 2 1 (by decide +kernel) firstEndpointT24B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT24B2

end Conjectures.Erdos.P931.JetThirdCore
