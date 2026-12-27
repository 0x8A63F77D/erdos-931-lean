module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT2B0S0 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 3⟩ 0 0 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT2B0 : blockCheck firstEndpointCachedGroups ⟨0, 0, 1, 3⟩ 0 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 0, 1, 3⟩ 0 0 4 (by decide +kernel) firstEndpointT2B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT2B0
theorem firstEndpointT2B1S0 : blockSlice firstEndpointCachedGroups ⟨0, 0, 1, 3⟩ 1 0 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT2B1 : blockCheck firstEndpointCachedGroups ⟨0, 0, 1, 3⟩ 1 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 0, 1, 3⟩ 1 0 1 (by decide +kernel) firstEndpointT2B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT2B1

end Conjectures.Erdos.P931.JetThirdCore
