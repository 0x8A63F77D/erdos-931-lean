module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT16B12S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B12S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B12S24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 24 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B12S36 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 36 5 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B12J24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 12 12 secondEndpointT16B12S0 secondEndpointT16B12S12
theorem secondEndpointT16B12J36 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 36 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 24 12 secondEndpointT16B12J24 secondEndpointT16B12S24
theorem secondEndpointT16B12J41 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 41 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 0 36 5 secondEndpointT16B12J36 secondEndpointT16B12S36
theorem secondEndpointT16B12 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 1 41 (by decide +kernel) secondEndpointT16B12J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B12
theorem secondEndpointT16B13S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B13S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 2 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B13S24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 2 24 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B13J24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 12 12 secondEndpointT16B13S0 secondEndpointT16B13S12
theorem secondEndpointT16B13J31 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 31 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 2 0 24 7 secondEndpointT16B13J24 secondEndpointT16B13S24
theorem secondEndpointT16B13 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 2 31 (by decide +kernel) secondEndpointT16B13J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B13

end Conjectures.Erdos.P931.JetThirdCore
