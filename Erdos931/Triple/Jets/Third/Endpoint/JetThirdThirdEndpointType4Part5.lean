module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT4B12S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B12S12 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B12S24 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 24 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B12S36 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 36 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B12S48 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 48 5 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B12J24 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 12 12 thirdEndpointT4B12S0 thirdEndpointT4B12S12
theorem thirdEndpointT4B12J36 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 36 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 24 12 thirdEndpointT4B12J24 thirdEndpointT4B12S24
theorem thirdEndpointT4B12J48 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 48 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 36 12 thirdEndpointT4B12J36 thirdEndpointT4B12S36
theorem thirdEndpointT4B12J53 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 53 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 0 48 5 thirdEndpointT4B12J48 thirdEndpointT4B12S48
theorem thirdEndpointT4B12 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 0 53 (by decide +kernel) thirdEndpointT4B12J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B12

end Conjectures.Erdos.P931.JetThirdCore
