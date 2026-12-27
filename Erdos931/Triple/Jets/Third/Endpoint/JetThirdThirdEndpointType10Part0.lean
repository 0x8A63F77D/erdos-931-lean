module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT10B0S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B0S12 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B0S24 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 24 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B0S36 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 36 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B0S48 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 48 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B0S60 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 60 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B0S72 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 72 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B0J24 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 12 12 thirdEndpointT10B0S0 thirdEndpointT10B0S12
theorem thirdEndpointT10B0J36 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 36 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 24 12 thirdEndpointT10B0J24 thirdEndpointT10B0S24
theorem thirdEndpointT10B0J48 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 48 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 36 12 thirdEndpointT10B0J36 thirdEndpointT10B0S36
theorem thirdEndpointT10B0J60 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 60 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 48 12 thirdEndpointT10B0J48 thirdEndpointT10B0S48
theorem thirdEndpointT10B0J72 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 72 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 60 12 thirdEndpointT10B0J60 thirdEndpointT10B0S60
theorem thirdEndpointT10B0J83 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 83 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 0 72 11 thirdEndpointT10B0J72 thirdEndpointT10B0S72
theorem thirdEndpointT10B0 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 0 83 (by decide +kernel) thirdEndpointT10B0J83
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B0

end Conjectures.Erdos.P931.JetThirdCore
