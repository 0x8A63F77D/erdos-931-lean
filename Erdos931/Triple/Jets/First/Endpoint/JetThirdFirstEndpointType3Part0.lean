module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT3B0S0 : blockSlice firstEndpointCachedGroups ⟨0, 0, 2, 1⟩ 0 0 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT3B0 : blockCheck firstEndpointCachedGroups ⟨0, 0, 2, 1⟩ 0 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 0, 2, 1⟩ 0 0 11 (by decide +kernel) firstEndpointT3B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT3B0
theorem firstEndpointT3B1S0 : blockSlice firstEndpointCachedGroups ⟨0, 0, 2, 1⟩ 0 1 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT3B1 : blockCheck firstEndpointCachedGroups ⟨0, 0, 2, 1⟩ 0 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 0, 2, 1⟩ 0 1 4 (by decide +kernel) firstEndpointT3B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT3B1
theorem firstEndpointT3B2S0 : blockSlice firstEndpointCachedGroups ⟨0, 0, 2, 1⟩ 0 2 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT3B2 : blockCheck firstEndpointCachedGroups ⟨0, 0, 2, 1⟩ 0 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 0, 2, 1⟩ 0 2 1 (by decide +kernel) firstEndpointT3B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT3B2
theorem firstEndpointT3B3S0 : blockSlice firstEndpointCachedGroups ⟨0, 0, 2, 1⟩ 1 0 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT3B3 : blockCheck firstEndpointCachedGroups ⟨0, 0, 2, 1⟩ 1 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 0, 2, 1⟩ 1 0 1 (by decide +kernel) firstEndpointT3B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT3B3

end Conjectures.Erdos.P931.JetThirdCore
