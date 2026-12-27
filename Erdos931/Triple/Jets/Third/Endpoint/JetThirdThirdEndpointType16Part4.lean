module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT16B11S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B11S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B11S24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 24 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B11S36 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 36 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B11S48 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 48 5 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B11J24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 12 12 thirdEndpointT16B11S0 thirdEndpointT16B11S12
theorem thirdEndpointT16B11J36 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 36 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 24 12 thirdEndpointT16B11J24 thirdEndpointT16B11S24
theorem thirdEndpointT16B11J48 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 48 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 36 12 thirdEndpointT16B11J36 thirdEndpointT16B11S36
theorem thirdEndpointT16B11J53 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 53 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 48 5 thirdEndpointT16B11J48 thirdEndpointT16B11S48
theorem thirdEndpointT16B11 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 53 (by decide +kernel) thirdEndpointT16B11J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B11

end Conjectures.Erdos.P931.JetThirdCore
