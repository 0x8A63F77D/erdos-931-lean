module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT11B6S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 3 0 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT11B6 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 3 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 3 0 11 (by decide +kernel) secondEndpointT11B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT11B6
theorem secondEndpointT11B7S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 3 1 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT11B7 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 3 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 3 1 1 (by decide +kernel) secondEndpointT11B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT11B7
theorem secondEndpointT11B8S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 4 0 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT11B8 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 4 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 4 0 7 (by decide +kernel) secondEndpointT11B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT11B8
theorem secondEndpointT11B9S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 5 0 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT11B9 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 5 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 5 0 4 (by decide +kernel) secondEndpointT11B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT11B9
theorem secondEndpointT11B10S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 6 0 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT11B10 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 6 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 6 0 2 (by decide +kernel) secondEndpointT11B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT11B10
theorem secondEndpointT11B11S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 7 0 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT11B11 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 7 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 7 0 1 (by decide +kernel) secondEndpointT11B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT11B11

end Conjectures.Erdos.P931.JetThirdCore
