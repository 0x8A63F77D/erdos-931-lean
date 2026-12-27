module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT22B0S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 2⟩ 0 0 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT22B0 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 2, 2⟩ 0 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 2, 2⟩ 0 0 4 (by decide +kernel) thirdEndpointT22B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT22B0
theorem thirdEndpointT22B1S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 2⟩ 0 1 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT22B1 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 2, 2⟩ 0 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 2, 2⟩ 0 1 1 (by decide +kernel) thirdEndpointT22B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT22B1
theorem thirdEndpointT22B2S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 2⟩ 1 0 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT22B2 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 2, 2⟩ 1 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 2, 2⟩ 1 0 1 (by decide +kernel) thirdEndpointT22B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT22B2

end Conjectures.Erdos.P931.JetThirdCore
