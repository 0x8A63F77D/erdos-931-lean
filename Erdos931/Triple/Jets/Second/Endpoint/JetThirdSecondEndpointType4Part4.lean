module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT4B5S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 5 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B5S12 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 5 12 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B5J23 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 5 0 23 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 5 0 12 11 secondEndpointT4B5S0 secondEndpointT4B5S12
theorem secondEndpointT4B5 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 5 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 5 23 (by decide +kernel) secondEndpointT4B5J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B5
theorem secondEndpointT4B6S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 6 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B6S12 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 6 12 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B6J16 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 6 0 16 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 6 0 12 4 secondEndpointT4B6S0 secondEndpointT4B6S12
theorem secondEndpointT4B6 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 6 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 6 16 (by decide +kernel) secondEndpointT4B6J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B6
theorem secondEndpointT4B7S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 7 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B7 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 7 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 7 11 (by decide +kernel) secondEndpointT4B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B7
theorem secondEndpointT4B8S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 8 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B8 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 8 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 8 7 (by decide +kernel) secondEndpointT4B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B8
theorem secondEndpointT4B9S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 9 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B9 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 9 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 9 4 (by decide +kernel) secondEndpointT4B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B9
theorem secondEndpointT4B10S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 10 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B10 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 10 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 10 2 (by decide +kernel) secondEndpointT4B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B10
theorem secondEndpointT4B11S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 11 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B11 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 11 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 0 11 1 (by decide +kernel) secondEndpointT4B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B11

end Conjectures.Erdos.P931.JetThirdCore
