module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT16B4S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 4 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B4S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 4 12 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B4J23 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 4 0 23 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 4 0 12 11 secondEndpointT16B4S0 secondEndpointT16B4S12
theorem secondEndpointT16B4 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 4 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 4 23 (by decide +kernel) secondEndpointT16B4J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B4
theorem secondEndpointT16B5S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 5 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B5S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 5 12 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B5J16 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 5 0 16 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 5 0 12 4 secondEndpointT16B5S0 secondEndpointT16B5S12
theorem secondEndpointT16B5 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 5 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 5 16 (by decide +kernel) secondEndpointT16B5J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B5
theorem secondEndpointT16B6S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 6 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B6 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 6 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 6 11 (by decide +kernel) secondEndpointT16B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B6
theorem secondEndpointT16B7S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 7 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B7 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 7 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 7 7 (by decide +kernel) secondEndpointT16B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B7
theorem secondEndpointT16B8S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 8 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B8 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 8 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 8 4 (by decide +kernel) secondEndpointT16B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B8
theorem secondEndpointT16B9S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 9 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B9 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 9 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 9 2 (by decide +kernel) secondEndpointT16B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B9
theorem secondEndpointT16B10S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 10 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B10 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 10 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 0 10 1 (by decide +kernel) secondEndpointT16B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B10

end Conjectures.Erdos.P931.JetThirdCore
