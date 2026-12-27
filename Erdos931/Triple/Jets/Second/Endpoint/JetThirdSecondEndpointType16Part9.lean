module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT16B30S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B30S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 0 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B30S24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 0 24 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B30J24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 12 12 secondEndpointT16B30S0 secondEndpointT16B30S12
theorem secondEndpointT16B30J31 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 31 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 0 0 24 7 secondEndpointT16B30J24 secondEndpointT16B30S24
theorem secondEndpointT16B30 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 0 31 (by decide +kernel) secondEndpointT16B30J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B30
theorem secondEndpointT16B31S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 1 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B31S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 1 12 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B31J23 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 1 0 23 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 1 0 12 11 secondEndpointT16B31S0 secondEndpointT16B31S12
theorem secondEndpointT16B31 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 1 23 (by decide +kernel) secondEndpointT16B31J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B31
theorem secondEndpointT16B32S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 2 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B32S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 2 12 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B32J16 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 2 0 16 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 2 0 12 4 secondEndpointT16B32S0 secondEndpointT16B32S12
theorem secondEndpointT16B32 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 2 16 (by decide +kernel) secondEndpointT16B32J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B32
theorem secondEndpointT16B33S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 3 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B33 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 3 11 (by decide +kernel) secondEndpointT16B33S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B33

end Conjectures.Erdos.P931.JetThirdCore
