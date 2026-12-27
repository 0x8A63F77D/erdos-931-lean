module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT16B21S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B21S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B21S24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 24 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B21S36 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 36 5 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B21J24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 12 12 thirdEndpointT16B21S0 thirdEndpointT16B21S12
theorem thirdEndpointT16B21J36 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 36 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 24 12 thirdEndpointT16B21J24 thirdEndpointT16B21S24
theorem thirdEndpointT16B21J41 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 41 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 36 5 thirdEndpointT16B21J36 thirdEndpointT16B21S36
theorem thirdEndpointT16B21 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 41 (by decide +kernel) thirdEndpointT16B21J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B21
theorem thirdEndpointT16B22S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B22S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 1 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B22S24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 1 24 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B22J24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 12 12 thirdEndpointT16B22S0 thirdEndpointT16B22S12
theorem thirdEndpointT16B22J31 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 31 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 24 7 thirdEndpointT16B22J24 thirdEndpointT16B22S24
theorem thirdEndpointT16B22 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 1 31 (by decide +kernel) thirdEndpointT16B22J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B22

end Conjectures.Erdos.P931.JetThirdCore
