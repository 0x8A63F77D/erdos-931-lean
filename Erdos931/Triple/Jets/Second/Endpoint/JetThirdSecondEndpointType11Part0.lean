module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT11B0S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT11B0S12 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 0 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT11B0S24 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 0 24 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT11B0J24 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 12 12 secondEndpointT11B0S0 secondEndpointT11B0S12
theorem secondEndpointT11B0J31 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 31 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 0 0 24 7 secondEndpointT11B0J24 secondEndpointT11B0S24
theorem secondEndpointT11B0 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 0 31 (by decide +kernel) secondEndpointT11B0J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT11B0
theorem secondEndpointT11B1S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 1 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT11B1 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 0 1 7 (by decide +kernel) secondEndpointT11B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT11B1
theorem secondEndpointT11B2S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 1 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT11B2S12 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 1 0 12 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT11B2J23 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 1 0 0 23 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 1 0 0 12 11 secondEndpointT11B2S0 secondEndpointT11B2S12
theorem secondEndpointT11B2 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 1 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 1 0 23 (by decide +kernel) secondEndpointT11B2J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT11B2
theorem secondEndpointT11B3S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 1 1 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT11B3 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 1 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 1 1 4 (by decide +kernel) secondEndpointT11B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT11B3
theorem secondEndpointT11B4S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 2 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT11B4S12 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 2 0 12 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT11B4J16 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 2 0 0 16 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 2 0 0 12 4 secondEndpointT11B4S0 secondEndpointT11B4S12
theorem secondEndpointT11B4 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 2 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 2 0 16 (by decide +kernel) secondEndpointT11B4J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT11B4
theorem secondEndpointT11B5S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 2 1 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT11B5 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 2 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 2⟩ 2 1 2 (by decide +kernel) secondEndpointT11B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT11B5

end Conjectures.Erdos.P931.JetThirdCore
