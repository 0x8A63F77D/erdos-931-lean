module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT10B22S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B22S12 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 0 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B22S24 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 0 24 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B22J24 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 12 12 secondEndpointT10B22S0 secondEndpointT10B22S12
theorem secondEndpointT10B22J31 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 31 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 0 0 24 7 secondEndpointT10B22J24 secondEndpointT10B22S24
theorem secondEndpointT10B22 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 0 31 (by decide +kernel) secondEndpointT10B22J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B22
theorem secondEndpointT10B23S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 1 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B23S12 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 1 12 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B23J16 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 1 0 16 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 1 0 12 4 secondEndpointT10B23S0 secondEndpointT10B23S12
theorem secondEndpointT10B23 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 1 16 (by decide +kernel) secondEndpointT10B23J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B23
theorem secondEndpointT10B24S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 2 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B24 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 2 7 (by decide +kernel) secondEndpointT10B24S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B24
theorem secondEndpointT10B25S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 3 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B25 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 4 3 2 (by decide +kernel) secondEndpointT10B25S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B25
theorem secondEndpointT10B26S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B26S12 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 0 12 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B26J23 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 0 0 23 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 0 0 12 11 secondEndpointT10B26S0 secondEndpointT10B26S12
theorem secondEndpointT10B26 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 0 23 (by decide +kernel) secondEndpointT10B26J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B26

end Conjectures.Erdos.P931.JetThirdCore
