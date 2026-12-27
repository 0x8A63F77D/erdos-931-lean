module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT4B5S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 5 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B5S12 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 5 12 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B5J23 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 5 0 23 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 5 0 12 11 thirdEndpointT4B5S0 thirdEndpointT4B5S12
theorem thirdEndpointT4B5 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 5 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 5 23 (by decide +kernel) thirdEndpointT4B5J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B5
theorem thirdEndpointT4B6S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 6 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B6S12 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 6 12 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B6J16 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 6 0 16 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 6 0 12 4 thirdEndpointT4B6S0 thirdEndpointT4B6S12
theorem thirdEndpointT4B6 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 6 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 6 16 (by decide +kernel) thirdEndpointT4B6J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B6
theorem thirdEndpointT4B7S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 7 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B7 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 7 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 7 11 (by decide +kernel) thirdEndpointT4B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B7
theorem thirdEndpointT4B8S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 8 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B8 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 8 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 8 7 (by decide +kernel) thirdEndpointT4B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B8
theorem thirdEndpointT4B9S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 9 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B9 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 9 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 9 4 (by decide +kernel) thirdEndpointT4B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B9
theorem thirdEndpointT4B10S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 10 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B10 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 10 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 10 2 (by decide +kernel) thirdEndpointT4B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B10
theorem thirdEndpointT4B11S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 11 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT4B11 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 11 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 11 1 (by decide +kernel) thirdEndpointT4B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT4B11

end Conjectures.Erdos.P931.JetThirdCore
