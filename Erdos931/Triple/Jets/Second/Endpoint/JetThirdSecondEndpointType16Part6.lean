module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT16B14S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 3 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B14S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 3 12 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B14J23 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 3 0 23 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 3 0 12 11 secondEndpointT16B14S0 secondEndpointT16B14S12
theorem secondEndpointT16B14 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 3 23 (by decide +kernel) secondEndpointT16B14J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B14
theorem secondEndpointT16B15S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 4 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B15S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 4 12 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B15J16 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 4 0 16 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 4 0 12 4 secondEndpointT16B15S0 secondEndpointT16B15S12
theorem secondEndpointT16B15 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 4 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 4 16 (by decide +kernel) secondEndpointT16B15J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B15
theorem secondEndpointT16B16S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 5 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B16 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 5 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 5 11 (by decide +kernel) secondEndpointT16B16S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B16
theorem secondEndpointT16B17S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 6 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B17 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 6 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 6 7 (by decide +kernel) secondEndpointT16B17S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B17
theorem secondEndpointT16B18S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 7 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B18 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 7 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 7 4 (by decide +kernel) secondEndpointT16B18S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B18
theorem secondEndpointT16B19S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 8 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B19 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 8 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 8 2 (by decide +kernel) secondEndpointT16B19S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B19
theorem secondEndpointT16B20S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 9 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B20 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 9 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 1 9 1 (by decide +kernel) secondEndpointT16B20S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B20

end Conjectures.Erdos.P931.JetThirdCore
