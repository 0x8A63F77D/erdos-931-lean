module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT16B23S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 2 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B23S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 2 12 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B23J23 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 2 0 23 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 2 0 12 11 secondEndpointT16B23S0 secondEndpointT16B23S12
theorem secondEndpointT16B23 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 2 23 (by decide +kernel) secondEndpointT16B23J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B23
theorem secondEndpointT16B24S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 3 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B24S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 3 12 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B24J16 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 3 0 16 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 3 0 12 4 secondEndpointT16B24S0 secondEndpointT16B24S12
theorem secondEndpointT16B24 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 3 16 (by decide +kernel) secondEndpointT16B24J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B24
theorem secondEndpointT16B25S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 4 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B25 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 4 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 4 11 (by decide +kernel) secondEndpointT16B25S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B25
theorem secondEndpointT16B26S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 5 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B26 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 5 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 5 7 (by decide +kernel) secondEndpointT16B26S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B26
theorem secondEndpointT16B27S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 6 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B27 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 6 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 6 4 (by decide +kernel) secondEndpointT16B27S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B27
theorem secondEndpointT16B28S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 7 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B28 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 7 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 7 2 (by decide +kernel) secondEndpointT16B28S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B28
theorem secondEndpointT16B29S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 8 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B29 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 8 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 2 8 1 (by decide +kernel) secondEndpointT16B29S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B29

end Conjectures.Erdos.P931.JetThirdCore
