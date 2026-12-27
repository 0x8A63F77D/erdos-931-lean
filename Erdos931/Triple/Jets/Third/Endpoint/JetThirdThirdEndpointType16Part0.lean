module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT16B0S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B0S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B0S24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 24 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B0S36 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 36 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B0S48 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 48 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B0S60 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 60 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B0J24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 12 12 thirdEndpointT16B0S0 thirdEndpointT16B0S12
theorem thirdEndpointT16B0J36 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 36 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 24 12 thirdEndpointT16B0J24 thirdEndpointT16B0S24
theorem thirdEndpointT16B0J48 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 48 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 36 12 thirdEndpointT16B0J36 thirdEndpointT16B0S36
theorem thirdEndpointT16B0J60 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 60 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 48 12 thirdEndpointT16B0J48 thirdEndpointT16B0S48
theorem thirdEndpointT16B0J67 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 67 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 60 7 thirdEndpointT16B0J60 thirdEndpointT16B0S60
theorem thirdEndpointT16B0 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 67 (by decide +kernel) thirdEndpointT16B0J67
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B0

end Conjectures.Erdos.P931.JetThirdCore
