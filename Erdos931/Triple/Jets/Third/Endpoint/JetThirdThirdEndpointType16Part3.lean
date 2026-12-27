module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT16B4S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 4 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B4S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 4 12 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B4J23 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 4 0 23 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 4 0 12 11 thirdEndpointT16B4S0 thirdEndpointT16B4S12
theorem thirdEndpointT16B4 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 4 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 4 23 (by decide +kernel) thirdEndpointT16B4J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B4
theorem thirdEndpointT16B5S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 5 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B5S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 5 12 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B5J16 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 5 0 16 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 5 0 12 4 thirdEndpointT16B5S0 thirdEndpointT16B5S12
theorem thirdEndpointT16B5 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 5 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 5 16 (by decide +kernel) thirdEndpointT16B5J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B5
theorem thirdEndpointT16B6S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 6 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B6 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 6 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 6 11 (by decide +kernel) thirdEndpointT16B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B6
theorem thirdEndpointT16B7S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 7 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B7 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 7 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 7 7 (by decide +kernel) thirdEndpointT16B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B7
theorem thirdEndpointT16B8S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 8 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B8 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 8 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 8 4 (by decide +kernel) thirdEndpointT16B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B8
theorem thirdEndpointT16B9S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 9 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B9 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 9 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 9 2 (by decide +kernel) thirdEndpointT16B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B9
theorem thirdEndpointT16B10S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 10 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B10 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 10 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 10 1 (by decide +kernel) thirdEndpointT16B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B10

end Conjectures.Erdos.P931.JetThirdCore
