module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT0B5S0 : blockSlice secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT0B5S12 : blockSlice secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 0 12 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT0B5J23 : blockSlice secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 0 0 23 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 0 0 12 11 secondEndpointT0B5S0 secondEndpointT0B5S12
theorem secondEndpointT0B5 : blockCheck secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 0 23 (by decide +kernel) secondEndpointT0B5J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT0B5
theorem secondEndpointT0B6S0 : blockSlice secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 1 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT0B6 : blockCheck secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 1 11 (by decide +kernel) secondEndpointT0B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT0B6
theorem secondEndpointT0B7S0 : blockSlice secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 2 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT0B7 : blockCheck secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 2 4 (by decide +kernel) secondEndpointT0B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT0B7
theorem secondEndpointT0B8S0 : blockSlice secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 3 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT0B8 : blockCheck secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 1 3 1 (by decide +kernel) secondEndpointT0B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT0B8
theorem secondEndpointT0B9S0 : blockSlice secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 2 0 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT0B9 : blockCheck secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 2 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 2 0 11 (by decide +kernel) secondEndpointT0B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT0B9
theorem secondEndpointT0B10S0 : blockSlice secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 2 1 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT0B10 : blockCheck secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 2 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 2 1 4 (by decide +kernel) secondEndpointT0B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT0B10
theorem secondEndpointT0B11S0 : blockSlice secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 2 2 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT0B11 : blockCheck secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 2 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 2 2 1 (by decide +kernel) secondEndpointT0B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT0B11
theorem secondEndpointT0B12S0 : blockSlice secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 3 0 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT0B12 : blockCheck secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 3 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 3 0 4 (by decide +kernel) secondEndpointT0B12S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT0B12
theorem secondEndpointT0B13S0 : blockSlice secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 3 1 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT0B13 : blockCheck secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 3 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 3 1 1 (by decide +kernel) secondEndpointT0B13S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT0B13
theorem secondEndpointT0B14S0 : blockSlice secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 4 0 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT0B14 : blockCheck secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 4 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 0, 1, 1⟩ 4 0 1 (by decide +kernel) secondEndpointT0B14S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT0B14

end Conjectures.Erdos.P931.JetThirdCore
