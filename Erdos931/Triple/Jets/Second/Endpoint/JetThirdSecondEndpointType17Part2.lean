module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT17B5S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B5S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B5S24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 24 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B5S36 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 36 5 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B5J24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 12 12 secondEndpointT17B5S0 secondEndpointT17B5S12
theorem secondEndpointT17B5J36 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 36 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 24 12 secondEndpointT17B5J24 secondEndpointT17B5S24
theorem secondEndpointT17B5J41 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 41 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 36 5 secondEndpointT17B5J36 secondEndpointT17B5S36
theorem secondEndpointT17B5 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 41 (by decide +kernel) secondEndpointT17B5J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B5
theorem secondEndpointT17B6S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 1 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B6S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 1 12 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B6J23 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 1 0 23 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 1 0 12 11 secondEndpointT17B6S0 secondEndpointT17B6S12
theorem secondEndpointT17B6 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 1 23 (by decide +kernel) secondEndpointT17B6J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B6
theorem secondEndpointT17B7S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 2 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B7 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 2 11 (by decide +kernel) secondEndpointT17B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B7
theorem secondEndpointT17B8S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 3 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B8 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 3 4 (by decide +kernel) secondEndpointT17B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B8
theorem secondEndpointT17B9S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 4 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B9 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 4 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 4 1 (by decide +kernel) secondEndpointT17B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B9

end Conjectures.Erdos.P931.JetThirdCore
