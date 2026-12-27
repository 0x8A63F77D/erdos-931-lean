module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT5B5S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT5B5S12 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 0 12 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT5B5J23 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 0 0 23 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 0 0 12 11 thirdEndpointT5B5S0 thirdEndpointT5B5S12
theorem thirdEndpointT5B5 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 0 23 (by decide +kernel) thirdEndpointT5B5J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT5B5
theorem thirdEndpointT5B6S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 1 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT5B6 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 1 11 (by decide +kernel) thirdEndpointT5B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT5B6
theorem thirdEndpointT5B7S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 2 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT5B7 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 2 4 (by decide +kernel) thirdEndpointT5B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT5B7
theorem thirdEndpointT5B8S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 3 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT5B8 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 3 1 (by decide +kernel) thirdEndpointT5B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT5B8
theorem thirdEndpointT5B9S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 2 0 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT5B9 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 2 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 2 0 11 (by decide +kernel) thirdEndpointT5B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT5B9
theorem thirdEndpointT5B10S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 2 1 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT5B10 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 2 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 2 1 4 (by decide +kernel) thirdEndpointT5B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT5B10
theorem thirdEndpointT5B11S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 2 2 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT5B11 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 2 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 2 2 1 (by decide +kernel) thirdEndpointT5B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT5B11
theorem thirdEndpointT5B12S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 3 0 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT5B12 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 3 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 3 0 4 (by decide +kernel) thirdEndpointT5B12S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT5B12
theorem thirdEndpointT5B13S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 3 1 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT5B13 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 3 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 3 1 1 (by decide +kernel) thirdEndpointT5B13S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT5B13
theorem thirdEndpointT5B14S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 4 0 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT5B14 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 4 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 4 0 1 (by decide +kernel) thirdEndpointT5B14S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT5B14

end Conjectures.Erdos.P931.JetThirdCore
