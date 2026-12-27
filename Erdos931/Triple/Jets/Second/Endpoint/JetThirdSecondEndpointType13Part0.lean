module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT13B0S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT13B0S12 : blockSlice secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 0 12 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT13B0J23 : blockSlice secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 0 0 23 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 0 0 12 11 secondEndpointT13B0S0 secondEndpointT13B0S12
theorem secondEndpointT13B0 : blockCheck secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 0 23 (by decide +kernel) secondEndpointT13B0J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT13B0
theorem secondEndpointT13B1S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 1 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT13B1 : blockCheck secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 1 11 (by decide +kernel) secondEndpointT13B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT13B1
theorem secondEndpointT13B2S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 2 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT13B2 : blockCheck secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 2 4 (by decide +kernel) secondEndpointT13B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT13B2
theorem secondEndpointT13B3S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 3 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT13B3 : blockCheck secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 0 3 1 (by decide +kernel) secondEndpointT13B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT13B3
theorem secondEndpointT13B4S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 1 0 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT13B4 : blockCheck secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 1 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 1 0 11 (by decide +kernel) secondEndpointT13B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT13B4
theorem secondEndpointT13B5S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 1 1 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT13B5 : blockCheck secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 1 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 1 1 4 (by decide +kernel) secondEndpointT13B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT13B5
theorem secondEndpointT13B6S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 1 2 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT13B6 : blockCheck secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 1 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 1 2 1 (by decide +kernel) secondEndpointT13B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT13B6
theorem secondEndpointT13B7S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 2 0 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT13B7 : blockCheck secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 2 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 2 0 4 (by decide +kernel) secondEndpointT13B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT13B7
theorem secondEndpointT13B8S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 2 1 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT13B8 : blockCheck secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 2 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 2 1 1 (by decide +kernel) secondEndpointT13B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT13B8
theorem secondEndpointT13B9S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 3 0 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT13B9 : blockCheck secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 3 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 2, 1⟩ 3 0 1 (by decide +kernel) secondEndpointT13B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT13B9

end Conjectures.Erdos.P931.JetThirdCore
