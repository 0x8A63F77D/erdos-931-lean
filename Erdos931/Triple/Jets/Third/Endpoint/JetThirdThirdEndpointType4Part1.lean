module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT4B1S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B1S12 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B1S24 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 24 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B1S36 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 36 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B1S48 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 48 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B1S60 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 60 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B1J24 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 12 12 thirdEndpointT4B1S0 thirdEndpointT4B1S12
theorem thirdEndpointT4B1J36 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 36 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 24 12 thirdEndpointT4B1J24 thirdEndpointT4B1S24
theorem thirdEndpointT4B1J48 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 48 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 36 12 thirdEndpointT4B1J36 thirdEndpointT4B1S36
theorem thirdEndpointT4B1J60 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 60 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 48 12 thirdEndpointT4B1J48 thirdEndpointT4B1S48
theorem thirdEndpointT4B1J67 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 67 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 0 60 7 thirdEndpointT4B1J60 thirdEndpointT4B1S60
theorem thirdEndpointT4B1 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 1 67 (by decide +kernel) thirdEndpointT4B1J67
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B1

end Conjectures.Erdos.P931.JetThirdCore
