module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT16B30S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B30S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 0 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B30S24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 0 24 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B30J24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 12 12 thirdEndpointT16B30S0 thirdEndpointT16B30S12
theorem thirdEndpointT16B30J31 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 31 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 24 7 thirdEndpointT16B30J24 thirdEndpointT16B30S24
theorem thirdEndpointT16B30 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 0 31 (by decide +kernel) thirdEndpointT16B30J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B30
theorem thirdEndpointT16B31S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 1 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B31S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 1 12 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B31J23 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 1 0 23 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 1 0 12 11 thirdEndpointT16B31S0 thirdEndpointT16B31S12
theorem thirdEndpointT16B31 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 1 23 (by decide +kernel) thirdEndpointT16B31J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B31
theorem thirdEndpointT16B32S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 2 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B32S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 2 12 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B32J16 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 2 0 16 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 2 0 12 4 thirdEndpointT16B32S0 thirdEndpointT16B32S12
theorem thirdEndpointT16B32 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 2 16 (by decide +kernel) thirdEndpointT16B32J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B32
theorem thirdEndpointT16B33S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 3 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B33 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 3 11 (by decide +kernel) thirdEndpointT16B33S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B33

end Conjectures.Erdos.P931.JetThirdCore
