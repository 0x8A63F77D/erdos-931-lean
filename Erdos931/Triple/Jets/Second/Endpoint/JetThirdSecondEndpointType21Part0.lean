module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT21B0S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT21B0S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 0 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT21B0S24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 0 24 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT21B0J24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 12 12 secondEndpointT21B0S0 secondEndpointT21B0S12
theorem secondEndpointT21B0J31 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 31 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 0 0 24 7 secondEndpointT21B0J24 secondEndpointT21B0S24
theorem secondEndpointT21B0 : blockCheck secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 0 31 (by decide +kernel) secondEndpointT21B0J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT21B0
theorem secondEndpointT21B1S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 1 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT21B1S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 1 12 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT21B1J23 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 1 0 23 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 1 0 12 11 secondEndpointT21B1S0 secondEndpointT21B1S12
theorem secondEndpointT21B1 : blockCheck secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 1 23 (by decide +kernel) secondEndpointT21B1J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT21B1
theorem secondEndpointT21B2S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 2 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT21B2S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 2 12 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT21B2J16 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 2 0 16 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 2 0 12 4 secondEndpointT21B2S0 secondEndpointT21B2S12
theorem secondEndpointT21B2 : blockCheck secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 2 16 (by decide +kernel) secondEndpointT21B2J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT21B2
theorem secondEndpointT21B3S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 3 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT21B3 : blockCheck secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 3 11 (by decide +kernel) secondEndpointT21B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT21B3

end Conjectures.Erdos.P931.JetThirdCore
