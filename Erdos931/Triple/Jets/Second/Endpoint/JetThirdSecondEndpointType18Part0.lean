module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT18B0S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT18B0S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 0 12 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT18B0J23 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 0 0 23 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 0 0 12 11 secondEndpointT18B0S0 secondEndpointT18B0S12
theorem secondEndpointT18B0 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 0 23 (by decide +kernel) secondEndpointT18B0J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT18B0
theorem secondEndpointT18B1S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 1 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT18B1 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 1 7 (by decide +kernel) secondEndpointT18B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT18B1
theorem secondEndpointT18B2S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 2 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT18B2 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 0 2 1 (by decide +kernel) secondEndpointT18B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT18B2
theorem secondEndpointT18B3S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 1 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT18B3S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 1 0 12 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT18B3J16 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 1 0 0 16 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 1 0 0 12 4 secondEndpointT18B3S0 secondEndpointT18B3S12
theorem secondEndpointT18B3 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 1 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 1 0 16 (by decide +kernel) secondEndpointT18B3J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT18B3
theorem secondEndpointT18B4S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 1 1 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT18B4 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 1 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 1 1 4 (by decide +kernel) secondEndpointT18B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT18B4
theorem secondEndpointT18B5S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 2 0 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT18B5 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 2 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 2 0 11 (by decide +kernel) secondEndpointT18B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT18B5
theorem secondEndpointT18B6S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 2 1 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT18B6 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 2 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 2 1 2 (by decide +kernel) secondEndpointT18B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT18B6
theorem secondEndpointT18B7S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 3 0 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT18B7 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 3 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 3 0 7 (by decide +kernel) secondEndpointT18B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT18B7
theorem secondEndpointT18B8S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 3 1 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT18B8 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 3 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 3 1 1 (by decide +kernel) secondEndpointT18B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT18B8
theorem secondEndpointT18B9S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 4 0 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT18B9 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 4 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 4 0 4 (by decide +kernel) secondEndpointT18B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT18B9
theorem secondEndpointT18B10S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 5 0 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT18B10 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 5 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 5 0 2 (by decide +kernel) secondEndpointT18B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT18B10
theorem secondEndpointT18B11S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 6 0 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT18B11 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 6 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 3⟩ 6 0 1 (by decide +kernel) secondEndpointT18B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT18B11

end Conjectures.Erdos.P931.JetThirdCore
