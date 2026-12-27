module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT1B0S0 : blockSlice thirdEndpointCachedGroups ⟨0, 0, 1, 2⟩ 0 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT1B0S12 : blockSlice thirdEndpointCachedGroups ⟨0, 0, 1, 2⟩ 0 0 12 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT1B0J23 : blockSlice thirdEndpointCachedGroups ⟨0, 0, 1, 2⟩ 0 0 0 23 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨0, 0, 1, 2⟩ 0 0 0 12 11 thirdEndpointT1B0S0 thirdEndpointT1B0S12
theorem thirdEndpointT1B0 : blockCheck thirdEndpointCachedGroups ⟨0, 0, 1, 2⟩ 0 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 0, 1, 2⟩ 0 0 23 (by decide +kernel) thirdEndpointT1B0J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT1B0
theorem thirdEndpointT1B1S0 : blockSlice thirdEndpointCachedGroups ⟨0, 0, 1, 2⟩ 0 1 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT1B1 : blockCheck thirdEndpointCachedGroups ⟨0, 0, 1, 2⟩ 0 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 0, 1, 2⟩ 0 1 4 (by decide +kernel) thirdEndpointT1B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT1B1
theorem thirdEndpointT1B2S0 : blockSlice thirdEndpointCachedGroups ⟨0, 0, 1, 2⟩ 1 0 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT1B2 : blockCheck thirdEndpointCachedGroups ⟨0, 0, 1, 2⟩ 1 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 0, 1, 2⟩ 1 0 11 (by decide +kernel) thirdEndpointT1B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT1B2
theorem thirdEndpointT1B3S0 : blockSlice thirdEndpointCachedGroups ⟨0, 0, 1, 2⟩ 1 1 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT1B3 : blockCheck thirdEndpointCachedGroups ⟨0, 0, 1, 2⟩ 1 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 0, 1, 2⟩ 1 1 1 (by decide +kernel) thirdEndpointT1B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT1B3
theorem thirdEndpointT1B4S0 : blockSlice thirdEndpointCachedGroups ⟨0, 0, 1, 2⟩ 2 0 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT1B4 : blockCheck thirdEndpointCachedGroups ⟨0, 0, 1, 2⟩ 2 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 0, 1, 2⟩ 2 0 4 (by decide +kernel) thirdEndpointT1B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT1B4
theorem thirdEndpointT1B5S0 : blockSlice thirdEndpointCachedGroups ⟨0, 0, 1, 2⟩ 3 0 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT1B5 : blockCheck thirdEndpointCachedGroups ⟨0, 0, 1, 2⟩ 3 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨0, 0, 1, 2⟩ 3 0 1 (by decide +kernel) thirdEndpointT1B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT1B5

end Conjectures.Erdos.P931.JetThirdCore
