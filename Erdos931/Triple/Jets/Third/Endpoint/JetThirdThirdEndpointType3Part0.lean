module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT3B0S0 : blockSlice thirdEndpointCachedGroups ⟨0, 0, 2, 1⟩ 0 0 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT3B0 : blockCheck thirdEndpointCachedGroups ⟨0, 0, 2, 1⟩ 0 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 0, 2, 1⟩ 0 0 11 (by decide +kernel) thirdEndpointT3B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT3B0
theorem thirdEndpointT3B1S0 : blockSlice thirdEndpointCachedGroups ⟨0, 0, 2, 1⟩ 0 1 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT3B1 : blockCheck thirdEndpointCachedGroups ⟨0, 0, 2, 1⟩ 0 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 0, 2, 1⟩ 0 1 4 (by decide +kernel) thirdEndpointT3B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT3B1
theorem thirdEndpointT3B2S0 : blockSlice thirdEndpointCachedGroups ⟨0, 0, 2, 1⟩ 0 2 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT3B2 : blockCheck thirdEndpointCachedGroups ⟨0, 0, 2, 1⟩ 0 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 0, 2, 1⟩ 0 2 1 (by decide +kernel) thirdEndpointT3B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT3B2
theorem thirdEndpointT3B3S0 : blockSlice thirdEndpointCachedGroups ⟨0, 0, 2, 1⟩ 1 0 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT3B3 : blockCheck thirdEndpointCachedGroups ⟨0, 0, 2, 1⟩ 1 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 0, 2, 1⟩ 1 0 1 (by decide +kernel) thirdEndpointT3B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT3B3

end Conjectures.Erdos.P931.JetThirdCore
