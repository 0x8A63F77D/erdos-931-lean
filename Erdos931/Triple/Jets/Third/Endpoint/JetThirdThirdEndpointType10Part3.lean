module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT10B6S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B6S12 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B6S24 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 24 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B6S36 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 36 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B6S48 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 48 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B6S60 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 60 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT10B6J24 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 12 12 thirdEndpointT10B6S0 thirdEndpointT10B6S12
theorem thirdEndpointT10B6J36 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 36 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 24 12 thirdEndpointT10B6J24 thirdEndpointT10B6S24
theorem thirdEndpointT10B6J48 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 48 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 36 12 thirdEndpointT10B6J36 thirdEndpointT10B6S36
theorem thirdEndpointT10B6J60 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 60 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 48 12 thirdEndpointT10B6J48 thirdEndpointT10B6S48
theorem thirdEndpointT10B6J67 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 67 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 0 60 7 thirdEndpointT10B6J60 thirdEndpointT10B6S60
theorem thirdEndpointT10B6 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 0 67 (by decide +kernel) thirdEndpointT10B6J67
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT10B6

end Conjectures.Erdos.P931.JetThirdCore
