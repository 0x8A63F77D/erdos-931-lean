module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT16B11S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B11S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B11S24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 24 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B11S36 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 36 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B11S48 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 48 5 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B11J24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 12 12 secondEndpointT16B11S0 secondEndpointT16B11S12
theorem secondEndpointT16B11J36 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 36 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 24 12 secondEndpointT16B11J24 secondEndpointT16B11S24
theorem secondEndpointT16B11J48 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 48 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 36 12 secondEndpointT16B11J36 secondEndpointT16B11S36
theorem secondEndpointT16B11J53 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 53 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 0 48 5 secondEndpointT16B11J48 secondEndpointT16B11S48
theorem secondEndpointT16B11 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 0 53 (by decide +kernel) secondEndpointT16B11J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B11

end Conjectures.Erdos.P931.JetThirdCore
