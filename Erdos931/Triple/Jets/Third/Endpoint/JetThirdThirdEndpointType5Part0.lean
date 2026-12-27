module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT5B0S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT5B0S12 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 0 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT5B0S24 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 0 24 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT5B0S36 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 0 36 5 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT5B0J24 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 12 12 thirdEndpointT5B0S0 thirdEndpointT5B0S12
theorem thirdEndpointT5B0J36 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 36 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 24 12 thirdEndpointT5B0J24 thirdEndpointT5B0S24
theorem thirdEndpointT5B0J41 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 41 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 0 0 36 5 thirdEndpointT5B0J36 thirdEndpointT5B0S36
theorem thirdEndpointT5B0 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 0 41 (by decide +kernel) thirdEndpointT5B0J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT5B0
theorem thirdEndpointT5B1S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 1 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT5B1S12 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 1 12 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT5B1J23 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 1 0 23 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 1 0 12 11 thirdEndpointT5B1S0 thirdEndpointT5B1S12
theorem thirdEndpointT5B1 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 1 23 (by decide +kernel) thirdEndpointT5B1J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT5B1
theorem thirdEndpointT5B2S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 2 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT5B2 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 2 11 (by decide +kernel) thirdEndpointT5B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT5B2
theorem thirdEndpointT5B3S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 3 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT5B3 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 3 4 (by decide +kernel) thirdEndpointT5B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT5B3
theorem thirdEndpointT5B4S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 4 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT5B4 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 4 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 2⟩ 0 4 1 (by decide +kernel) thirdEndpointT5B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT5B4

end Conjectures.Erdos.P931.JetThirdCore
