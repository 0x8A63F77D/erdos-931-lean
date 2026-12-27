module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT4B2S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B2S12 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B2S24 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 24 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B2S36 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 36 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B2S48 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 48 5 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B2J24 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 12 12 thirdEndpointT4B2S0 thirdEndpointT4B2S12
theorem thirdEndpointT4B2J36 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 36 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 24 12 thirdEndpointT4B2J24 thirdEndpointT4B2S24
theorem thirdEndpointT4B2J48 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 48 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 36 12 thirdEndpointT4B2J36 thirdEndpointT4B2S36
theorem thirdEndpointT4B2J53 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 53 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 0 48 5 thirdEndpointT4B2J48 thirdEndpointT4B2S48
theorem thirdEndpointT4B2 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 2 53 (by decide +kernel) thirdEndpointT4B2J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B2

end Conjectures.Erdos.P931.JetThirdCore
