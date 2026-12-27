module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT24B0S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 3, 1⟩ 0 0 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT24B0 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 3, 1⟩ 0 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 3, 1⟩ 0 0 4 (by decide +kernel) thirdEndpointT24B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT24B0
theorem thirdEndpointT24B1S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 3, 1⟩ 0 1 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT24B1 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 3, 1⟩ 0 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 3, 1⟩ 0 1 2 (by decide +kernel) thirdEndpointT24B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT24B1
theorem thirdEndpointT24B2S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 3, 1⟩ 0 2 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT24B2 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 3, 1⟩ 0 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 3, 1⟩ 0 2 1 (by decide +kernel) thirdEndpointT24B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT24B2

end Conjectures.Erdos.P931.JetThirdCore
