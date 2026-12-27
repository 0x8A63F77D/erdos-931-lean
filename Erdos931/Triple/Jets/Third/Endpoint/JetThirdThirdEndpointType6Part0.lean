module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT6B0S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 3⟩ 0 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT6B0S12 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 3⟩ 0 0 12 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT6B0J16 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 3⟩ 0 0 0 16 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 1, 1, 3⟩ 0 0 0 12 4 thirdEndpointT6B0S0 thirdEndpointT6B0S12
theorem thirdEndpointT6B0 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 3⟩ 0 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 3⟩ 0 0 16 (by decide +kernel) thirdEndpointT6B0J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT6B0
theorem thirdEndpointT6B1S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 3⟩ 0 1 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT6B1 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 3⟩ 0 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 3⟩ 0 1 4 (by decide +kernel) thirdEndpointT6B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT6B1
theorem thirdEndpointT6B2S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 3⟩ 1 0 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT6B2 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 3⟩ 1 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 3⟩ 1 0 7 (by decide +kernel) thirdEndpointT6B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT6B2
theorem thirdEndpointT6B3S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 3⟩ 1 1 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT6B3 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 3⟩ 1 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 3⟩ 1 1 1 (by decide +kernel) thirdEndpointT6B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT6B3
theorem thirdEndpointT6B4S0 : blockSlice thirdEndpointCachedGroups ⟨0, 1, 1, 3⟩ 2 0 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT6B4 : blockCheck thirdEndpointCachedGroups ⟨0, 1, 1, 3⟩ 2 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 1, 1, 3⟩ 2 0 2 (by decide +kernel) thirdEndpointT6B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT6B4

end Conjectures.Erdos.P931.JetThirdCore
