module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT16B21S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B21S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B21S24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 24 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B21S36 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 36 5 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B21J24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 12 12 secondEndpointT16B21S0 secondEndpointT16B21S12
theorem secondEndpointT16B21J36 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 36 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 24 12 secondEndpointT16B21J24 secondEndpointT16B21S24
theorem secondEndpointT16B21J41 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 41 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 0 36 5 secondEndpointT16B21J36 secondEndpointT16B21S36
theorem secondEndpointT16B21 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 0 41 (by decide +kernel) secondEndpointT16B21J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B21
theorem secondEndpointT16B22S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B22S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 1 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B22S24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 1 24 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B22J24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 12 12 secondEndpointT16B22S0 secondEndpointT16B22S12
theorem secondEndpointT16B22J31 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 31 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 1 0 24 7 secondEndpointT16B22J24 secondEndpointT16B22S24
theorem secondEndpointT16B22 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 1 31 (by decide +kernel) secondEndpointT16B22J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B22

end Conjectures.Erdos.P931.JetThirdCore
