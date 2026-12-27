module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT19B0S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 4⟩ 0 0 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT19B0 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 4⟩ 0 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 4⟩ 0 0 7 (by decide +kernel) secondEndpointT19B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT19B0
theorem secondEndpointT19B1S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 4⟩ 1 0 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT19B1 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 4⟩ 1 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 4⟩ 1 0 4 (by decide +kernel) secondEndpointT19B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT19B1
theorem secondEndpointT19B2S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 4⟩ 2 0 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT19B2 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 4⟩ 2 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 4⟩ 2 0 2 (by decide +kernel) secondEndpointT19B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT19B2
theorem secondEndpointT19B3S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 4⟩ 3 0 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT19B3 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 4⟩ 3 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 4⟩ 3 0 1 (by decide +kernel) secondEndpointT19B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT19B3

end Conjectures.Erdos.P931.JetThirdCore
