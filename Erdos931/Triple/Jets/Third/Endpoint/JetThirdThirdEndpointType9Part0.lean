module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT9B0S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 2, 2⟩ 0 0 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT9B0 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 2, 2⟩ 0 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 2, 2⟩ 0 0 4 (by decide +kernel) thirdEndpointT9B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT9B0
theorem thirdEndpointT9B1S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 2, 2⟩ 0 1 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT9B1 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 2, 2⟩ 0 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 2, 2⟩ 0 1 1 (by decide +kernel) thirdEndpointT9B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT9B1

end Conjectures.Erdos.P931.JetThirdCore
