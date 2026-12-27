module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT8B0S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT8B0S12 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 0 12 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT8B0J16 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 0 0 16 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 0 0 12 4 thirdEndpointT8B0S0 thirdEndpointT8B0S12
theorem thirdEndpointT8B0 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 0 16 (by decide +kernel) thirdEndpointT8B0J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT8B0
theorem thirdEndpointT8B1S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 1 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT8B1 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 1 11 (by decide +kernel) thirdEndpointT8B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT8B1
theorem thirdEndpointT8B2S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 2 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT8B2 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 2 7 (by decide +kernel) thirdEndpointT8B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT8B2
theorem thirdEndpointT8B3S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 3 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT8B3 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 3 4 (by decide +kernel) thirdEndpointT8B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT8B3
theorem thirdEndpointT8B4S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 4 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT8B4 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 4 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 4 2 (by decide +kernel) thirdEndpointT8B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT8B4
theorem thirdEndpointT8B5S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 5 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT8B5 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 5 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 5 1 (by decide +kernel) thirdEndpointT8B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT8B5
theorem thirdEndpointT8B6S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ 1 0 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT8B6 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ 1 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ 1 0 2 (by decide +kernel) thirdEndpointT8B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT8B6
theorem thirdEndpointT8B7S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ 1 1 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT8B7 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ 1 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 2, 1⟩ 1 1 1 (by decide +kernel) thirdEndpointT8B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT8B7

end Conjectures.Erdos.P931.JetThirdCore
