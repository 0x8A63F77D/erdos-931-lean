module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT4B13S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B13S12 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B13S24 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 24 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B13S36 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 36 5 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B13J24 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 12 12 secondEndpointT4B13S0 secondEndpointT4B13S12
theorem secondEndpointT4B13J36 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 36 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 24 12 secondEndpointT4B13J24 secondEndpointT4B13S24
theorem secondEndpointT4B13J41 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 41 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 0 36 5 secondEndpointT4B13J36 secondEndpointT4B13S36
theorem secondEndpointT4B13 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 1 41 (by decide +kernel) secondEndpointT4B13J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B13
theorem secondEndpointT4B14S0 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B14S12 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 2 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B14S24 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 2 24 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT4B14J24 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 12 12 secondEndpointT4B14S0 secondEndpointT4B14S12
theorem secondEndpointT4B14J31 : blockSlice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 31 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 2 0 24 7 secondEndpointT4B14J24 secondEndpointT4B14S24
theorem secondEndpointT4B14 : blockCheck secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 2 31 (by decide +kernel) secondEndpointT4B14J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT4B14

end Conjectures.Erdos.P931.JetThirdCore
