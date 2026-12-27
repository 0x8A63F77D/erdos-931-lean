module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT1B0S0 : blockSlice secondEndpointCachedGroups ⟨0, 0, 1, 2⟩ 0 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT1B0S12 : blockSlice secondEndpointCachedGroups ⟨0, 0, 1, 2⟩ 0 0 12 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT1B0J23 : blockSlice secondEndpointCachedGroups ⟨0, 0, 1, 2⟩ 0 0 0 23 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 0, 1, 2⟩ 0 0 0 12 11 secondEndpointT1B0S0 secondEndpointT1B0S12
theorem secondEndpointT1B0 : blockCheck secondEndpointCachedGroups ⟨0, 0, 1, 2⟩ 0 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 0, 1, 2⟩ 0 0 23 (by decide +kernel) secondEndpointT1B0J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT1B0
theorem secondEndpointT1B1S0 : blockSlice secondEndpointCachedGroups ⟨0, 0, 1, 2⟩ 0 1 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT1B1 : blockCheck secondEndpointCachedGroups ⟨0, 0, 1, 2⟩ 0 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 0, 1, 2⟩ 0 1 4 (by decide +kernel) secondEndpointT1B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT1B1
theorem secondEndpointT1B2S0 : blockSlice secondEndpointCachedGroups ⟨0, 0, 1, 2⟩ 1 0 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT1B2 : blockCheck secondEndpointCachedGroups ⟨0, 0, 1, 2⟩ 1 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 0, 1, 2⟩ 1 0 11 (by decide +kernel) secondEndpointT1B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT1B2
theorem secondEndpointT1B3S0 : blockSlice secondEndpointCachedGroups ⟨0, 0, 1, 2⟩ 1 1 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT1B3 : blockCheck secondEndpointCachedGroups ⟨0, 0, 1, 2⟩ 1 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 0, 1, 2⟩ 1 1 1 (by decide +kernel) secondEndpointT1B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT1B3
theorem secondEndpointT1B4S0 : blockSlice secondEndpointCachedGroups ⟨0, 0, 1, 2⟩ 2 0 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT1B4 : blockCheck secondEndpointCachedGroups ⟨0, 0, 1, 2⟩ 2 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 0, 1, 2⟩ 2 0 4 (by decide +kernel) secondEndpointT1B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT1B4
theorem secondEndpointT1B5S0 : blockSlice secondEndpointCachedGroups ⟨0, 0, 1, 2⟩ 3 0 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT1B5 : blockCheck secondEndpointCachedGroups ⟨0, 0, 1, 2⟩ 3 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 0, 1, 2⟩ 3 0 1 (by decide +kernel) secondEndpointT1B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT1B5

end Conjectures.Erdos.P931.JetThirdCore
