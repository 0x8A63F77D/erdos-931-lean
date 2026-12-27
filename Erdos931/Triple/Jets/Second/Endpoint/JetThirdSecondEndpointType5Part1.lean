module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT5B5S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT5B5S12 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 0 12 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT5B5J23 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 0 0 23 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 0 0 12 11 secondEndpointT5B5S0 secondEndpointT5B5S12
theorem secondEndpointT5B5 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 0 23 (by decide +kernel) secondEndpointT5B5J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT5B5
theorem secondEndpointT5B6S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 1 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT5B6 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 1 11 (by decide +kernel) secondEndpointT5B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT5B6
theorem secondEndpointT5B7S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 2 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT5B7 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 2 4 (by decide +kernel) secondEndpointT5B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT5B7
theorem secondEndpointT5B8S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 3 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT5B8 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 1 3 1 (by decide +kernel) secondEndpointT5B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT5B8
theorem secondEndpointT5B9S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 2 0 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT5B9 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 2 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 2 0 11 (by decide +kernel) secondEndpointT5B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT5B9
theorem secondEndpointT5B10S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 2 1 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT5B10 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 2 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 2 1 4 (by decide +kernel) secondEndpointT5B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT5B10
theorem secondEndpointT5B11S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 2 2 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT5B11 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 2 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 2 2 1 (by decide +kernel) secondEndpointT5B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT5B11
theorem secondEndpointT5B12S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 3 0 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT5B12 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 3 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 3 0 4 (by decide +kernel) secondEndpointT5B12S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT5B12
theorem secondEndpointT5B13S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 3 1 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT5B13 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 3 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 3 1 1 (by decide +kernel) secondEndpointT5B13S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT5B13
theorem secondEndpointT5B14S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 4 0 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT5B14 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 4 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 2⟩ 4 0 1 (by decide +kernel) secondEndpointT5B14S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT5B14

end Conjectures.Erdos.P931.JetThirdCore
