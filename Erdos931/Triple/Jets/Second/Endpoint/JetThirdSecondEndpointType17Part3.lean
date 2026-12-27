module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT17B10S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B10S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 0 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B10S24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 0 24 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B10J24 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 12 12 secondEndpointT17B10S0 secondEndpointT17B10S12
theorem secondEndpointT17B10J31 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 31 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 24 7 secondEndpointT17B10J24 secondEndpointT17B10S24
theorem secondEndpointT17B10 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 0 31 (by decide +kernel) secondEndpointT17B10J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B10
theorem secondEndpointT17B11S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 1 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B11S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 1 12 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B11J16 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 1 0 16 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 1 0 12 4 secondEndpointT17B11S0 secondEndpointT17B11S12
theorem secondEndpointT17B11 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 1 16 (by decide +kernel) secondEndpointT17B11J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B11
theorem secondEndpointT17B12S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 2 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B12 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 2 7 (by decide +kernel) secondEndpointT17B12S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B12
theorem secondEndpointT17B13S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 3 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B13 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 3 2 (by decide +kernel) secondEndpointT17B13S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B13
theorem secondEndpointT17B14S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B14S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 0 12 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT17B14J23 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 0 0 23 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 0 0 12 11 secondEndpointT17B14S0 secondEndpointT17B14S12
theorem secondEndpointT17B14 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 0 23 (by decide +kernel) secondEndpointT17B14J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT17B14

end Conjectures.Erdos.P931.JetThirdCore
