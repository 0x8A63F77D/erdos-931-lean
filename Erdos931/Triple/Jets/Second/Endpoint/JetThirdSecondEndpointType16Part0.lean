module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT16B0S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B0S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B0S24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 24 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B0S36 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 36 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B0S48 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 48 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B0S60 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 60 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B0J24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 12 12 secondEndpointT16B0S0 secondEndpointT16B0S12
theorem secondEndpointT16B0J36 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 36 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 24 12 secondEndpointT16B0J24 secondEndpointT16B0S24
theorem secondEndpointT16B0J48 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 48 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 36 12 secondEndpointT16B0J36 secondEndpointT16B0S36
theorem secondEndpointT16B0J60 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 60 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 48 12 secondEndpointT16B0J48 secondEndpointT16B0S48
theorem secondEndpointT16B0J67 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 67 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 0 60 7 secondEndpointT16B0J60 secondEndpointT16B0S60
theorem secondEndpointT16B0 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 0 67 (by decide +kernel) secondEndpointT16B0J67
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B0

end Conjectures.Erdos.P931.JetThirdCore
