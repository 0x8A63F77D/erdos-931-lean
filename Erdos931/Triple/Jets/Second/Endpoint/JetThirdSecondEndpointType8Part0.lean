module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT8B0S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT8B0S12 : blockSlice secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 0 12 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT8B0J16 : blockSlice secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 0 0 16 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 0 0 12 4 secondEndpointT8B0S0 secondEndpointT8B0S12
theorem secondEndpointT8B0 : blockCheck secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 0 16 (by decide +kernel) secondEndpointT8B0J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT8B0
theorem secondEndpointT8B1S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 1 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT8B1 : blockCheck secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 1 11 (by decide +kernel) secondEndpointT8B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT8B1
theorem secondEndpointT8B2S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 2 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT8B2 : blockCheck secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 2 7 (by decide +kernel) secondEndpointT8B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT8B2
theorem secondEndpointT8B3S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 3 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT8B3 : blockCheck secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 3 4 (by decide +kernel) secondEndpointT8B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT8B3
theorem secondEndpointT8B4S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 4 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT8B4 : blockCheck secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 4 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 4 2 (by decide +kernel) secondEndpointT8B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT8B4
theorem secondEndpointT8B5S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 5 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT8B5 : blockCheck secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 5 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ 0 5 1 (by decide +kernel) secondEndpointT8B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT8B5
theorem secondEndpointT8B6S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ 1 0 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT8B6 : blockCheck secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ 1 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ 1 0 2 (by decide +kernel) secondEndpointT8B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT8B6
theorem secondEndpointT8B7S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ 1 1 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT8B7 : blockCheck secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ 1 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 2, 1⟩ 1 1 1 (by decide +kernel) secondEndpointT8B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT8B7

end Conjectures.Erdos.P931.JetThirdCore
