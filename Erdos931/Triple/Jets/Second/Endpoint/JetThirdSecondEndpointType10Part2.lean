module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT10B2S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B2S12 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 2 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B2S24 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 2 24 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B2J24 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 12 12 secondEndpointT10B2S0 secondEndpointT10B2S12
theorem secondEndpointT10B2J31 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 31 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 2 0 24 7 secondEndpointT10B2J24 secondEndpointT10B2S24
theorem secondEndpointT10B2 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 2 31 (by decide +kernel) secondEndpointT10B2J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B2
theorem secondEndpointT10B3S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 3 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B3S12 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 3 12 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B3J16 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 3 0 16 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 3 0 12 4 secondEndpointT10B3S0 secondEndpointT10B3S12
theorem secondEndpointT10B3 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 3 16 (by decide +kernel) secondEndpointT10B3J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B3
theorem secondEndpointT10B4S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 4 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B4 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 4 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 4 7 (by decide +kernel) secondEndpointT10B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B4
theorem secondEndpointT10B5S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 5 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B5 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 5 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 0 5 2 (by decide +kernel) secondEndpointT10B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B5

end Conjectures.Erdos.P931.JetThirdCore
