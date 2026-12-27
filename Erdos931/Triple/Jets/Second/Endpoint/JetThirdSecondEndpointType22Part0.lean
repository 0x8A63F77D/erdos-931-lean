module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT22B0S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 2⟩ 0 0 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT22B0 : blockCheck secondEndpointCachedGroups ⟨1, 1, 2, 2⟩ 0 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 2, 2⟩ 0 0 4 (by decide +kernel) secondEndpointT22B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT22B0
theorem secondEndpointT22B1S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 2⟩ 0 1 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT22B1 : blockCheck secondEndpointCachedGroups ⟨1, 1, 2, 2⟩ 0 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 2, 2⟩ 0 1 1 (by decide +kernel) secondEndpointT22B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT22B1
theorem secondEndpointT22B2S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 2⟩ 1 0 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT22B2 : blockCheck secondEndpointCachedGroups ⟨1, 1, 2, 2⟩ 1 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 2, 2⟩ 1 0 1 (by decide +kernel) secondEndpointT22B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT22B2

end Conjectures.Erdos.P931.JetThirdCore
