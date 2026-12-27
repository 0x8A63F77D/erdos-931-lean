module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT16B2S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B2S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B2S24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 24 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B2S36 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 36 5 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B2J24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 12 12 thirdEndpointT16B2S0 thirdEndpointT16B2S12
theorem thirdEndpointT16B2J36 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 36 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 24 12 thirdEndpointT16B2J24 thirdEndpointT16B2S24
theorem thirdEndpointT16B2J41 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 41 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 36 5 thirdEndpointT16B2J36 thirdEndpointT16B2S36
theorem thirdEndpointT16B2 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 41 (by decide +kernel) thirdEndpointT16B2J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B2
theorem thirdEndpointT16B3S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B3S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 3 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B3S24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 3 24 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B3J24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 12 12 thirdEndpointT16B3S0 thirdEndpointT16B3S12
theorem thirdEndpointT16B3J31 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 31 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 24 7 thirdEndpointT16B3J24 thirdEndpointT16B3S24
theorem thirdEndpointT16B3 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 3 31 (by decide +kernel) thirdEndpointT16B3J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B3

end Conjectures.Erdos.P931.JetThirdCore
