module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT10B13S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B13S12 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 1 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B13S24 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 1 24 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B13J24 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 12 12 secondEndpointT10B13S0 secondEndpointT10B13S12
theorem secondEndpointT10B13J31 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 31 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 1 0 24 7 secondEndpointT10B13J24 secondEndpointT10B13S24
theorem secondEndpointT10B13 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 1 31 (by decide +kernel) secondEndpointT10B13J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B13
theorem secondEndpointT10B14S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 2 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B14S12 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 2 12 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B14J16 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 2 0 16 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 2 0 12 4 secondEndpointT10B14S0 secondEndpointT10B14S12
theorem secondEndpointT10B14 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 2 16 (by decide +kernel) secondEndpointT10B14J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B14
theorem secondEndpointT10B15S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 3 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B15 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 3 7 (by decide +kernel) secondEndpointT10B15S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B15
theorem secondEndpointT10B16S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 4 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B16 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 4 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 2 4 2 (by decide +kernel) secondEndpointT10B16S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B16

end Conjectures.Erdos.P931.JetThirdCore
