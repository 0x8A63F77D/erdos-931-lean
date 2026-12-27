module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT16B12S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B12S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B12S24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 24 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B12S36 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 36 5 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B12J24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 12 12 thirdEndpointT16B12S0 thirdEndpointT16B12S12
theorem thirdEndpointT16B12J36 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 36 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 24 12 thirdEndpointT16B12J24 thirdEndpointT16B12S24
theorem thirdEndpointT16B12J41 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 41 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 36 5 thirdEndpointT16B12J36 thirdEndpointT16B12S36
theorem thirdEndpointT16B12 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 41 (by decide +kernel) thirdEndpointT16B12J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B12
theorem thirdEndpointT16B13S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B13S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 2 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B13S24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 2 24 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B13J24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 12 12 thirdEndpointT16B13S0 thirdEndpointT16B13S12
theorem thirdEndpointT16B13J31 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 31 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 24 7 thirdEndpointT16B13J24 thirdEndpointT16B13S24
theorem thirdEndpointT16B13 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 2 31 (by decide +kernel) thirdEndpointT16B13J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B13

end Conjectures.Erdos.P931.JetThirdCore
