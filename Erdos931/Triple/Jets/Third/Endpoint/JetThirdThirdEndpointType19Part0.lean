module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT19B0S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 4⟩ 0 0 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT19B0 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 4⟩ 0 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 4⟩ 0 0 7 (by decide +kernel) thirdEndpointT19B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT19B0
theorem thirdEndpointT19B1S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 4⟩ 1 0 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT19B1 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 4⟩ 1 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 4⟩ 1 0 4 (by decide +kernel) thirdEndpointT19B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT19B1
theorem thirdEndpointT19B2S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 4⟩ 2 0 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT19B2 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 4⟩ 2 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 4⟩ 2 0 2 (by decide +kernel) thirdEndpointT19B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT19B2
theorem thirdEndpointT19B3S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 4⟩ 3 0 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT19B3 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 4⟩ 3 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 4⟩ 3 0 1 (by decide +kernel) thirdEndpointT19B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT19B3

end Conjectures.Erdos.P931.JetThirdCore
