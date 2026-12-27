module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT4B0S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B0S12 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B0S24 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 24 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B0S36 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 36 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B0S48 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 48 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B0S60 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 60 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B0S72 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 72 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B0J24 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 12 12 thirdEndpointT4B0S0 thirdEndpointT4B0S12
theorem thirdEndpointT4B0J36 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 36 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 24 12 thirdEndpointT4B0J24 thirdEndpointT4B0S24
theorem thirdEndpointT4B0J48 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 48 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 36 12 thirdEndpointT4B0J36 thirdEndpointT4B0S36
theorem thirdEndpointT4B0J60 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 60 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 48 12 thirdEndpointT4B0J48 thirdEndpointT4B0S48
theorem thirdEndpointT4B0J72 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 72 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 60 12 thirdEndpointT4B0J60 thirdEndpointT4B0S60
theorem thirdEndpointT4B0J83 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 83 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 0 72 11 thirdEndpointT4B0J72 thirdEndpointT4B0S72
theorem thirdEndpointT4B0 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 0 83 (by decide +kernel) thirdEndpointT4B0J83
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B0

end Conjectures.Erdos.P931.JetThirdCore
