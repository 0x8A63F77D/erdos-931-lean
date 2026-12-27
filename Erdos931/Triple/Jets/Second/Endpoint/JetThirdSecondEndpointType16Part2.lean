module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT16B2S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B2S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B2S24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 24 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B2S36 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 36 5 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B2J24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 12 12 secondEndpointT16B2S0 secondEndpointT16B2S12
theorem secondEndpointT16B2J36 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 36 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 24 12 secondEndpointT16B2J24 secondEndpointT16B2S24
theorem secondEndpointT16B2J41 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 41 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 0 36 5 secondEndpointT16B2J36 secondEndpointT16B2S36
theorem secondEndpointT16B2 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 2 41 (by decide +kernel) secondEndpointT16B2J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B2
theorem secondEndpointT16B3S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B3S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 3 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B3S24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 3 24 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B3J24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 12 12 secondEndpointT16B3S0 secondEndpointT16B3S12
theorem secondEndpointT16B3J31 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 31 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 3 0 24 7 secondEndpointT16B3J24 secondEndpointT16B3S24
theorem secondEndpointT16B3 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 3 31 (by decide +kernel) secondEndpointT16B3J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B3

end Conjectures.Erdos.P931.JetThirdCore
