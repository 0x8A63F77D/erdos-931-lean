module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT10B1S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 1 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B1S12 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 1 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B1S24 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 1 24 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B1S36 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 1 36 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B1S48 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 1 48 5 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B1J24 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 1 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 1 0 12 12 thirdEndpointT10B1S0 thirdEndpointT10B1S12
theorem thirdEndpointT10B1J36 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 1 0 36 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 1 0 24 12 thirdEndpointT10B1J24 thirdEndpointT10B1S24
theorem thirdEndpointT10B1J48 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 1 0 48 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 1 0 36 12 thirdEndpointT10B1J36 thirdEndpointT10B1S36
theorem thirdEndpointT10B1J53 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 1 0 53 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 1 0 48 5 thirdEndpointT10B1J48 thirdEndpointT10B1S48
theorem thirdEndpointT10B1 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 1 53 (by decide +kernel) thirdEndpointT10B1J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B1

end Conjectures.Erdos.P931.JetThirdCore
