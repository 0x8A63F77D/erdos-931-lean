module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT17B1S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B1S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 1 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B1S24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 1 24 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B1J24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 12 12 secondEndpointT17B1S0 secondEndpointT17B1S12
theorem secondEndpointT17B1J31 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 31 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 24 7 secondEndpointT17B1J24 secondEndpointT17B1S24
theorem secondEndpointT17B1 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 1 31 (by decide +kernel) secondEndpointT17B1J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B1
theorem secondEndpointT17B2S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 2 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B2S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 2 12 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B2J16 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 2 0 16 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 2 0 12 4 secondEndpointT17B2S0 secondEndpointT17B2S12
theorem secondEndpointT17B2 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 2 16 (by decide +kernel) secondEndpointT17B2J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B2
theorem secondEndpointT17B3S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 3 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B3 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 3 7 (by decide +kernel) secondEndpointT17B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B3
theorem secondEndpointT17B4S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 4 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B4 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 4 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 4 2 (by decide +kernel) secondEndpointT17B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B4

end Conjectures.Erdos.P931.JetThirdCore
