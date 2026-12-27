module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT21B4S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 4 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT21B4 : blockCheck secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 4 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 4 7 (by decide +kernel) secondEndpointT21B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT21B4
theorem secondEndpointT21B5S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 5 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT21B5 : blockCheck secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 5 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 5 4 (by decide +kernel) secondEndpointT21B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT21B5
theorem secondEndpointT21B6S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 6 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT21B6 : blockCheck secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 6 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 6 2 (by decide +kernel) secondEndpointT21B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT21B6
theorem secondEndpointT21B7S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 7 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT21B7 : blockCheck secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 7 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 7 1 (by decide +kernel) secondEndpointT21B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT21B7
theorem secondEndpointT21B8S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT21B8S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 0 12 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT21B8J16 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 0 0 16 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 0 0 12 4 secondEndpointT21B8S0 secondEndpointT21B8S12
theorem secondEndpointT21B8 : blockCheck secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 0 16 (by decide +kernel) secondEndpointT21B8J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT21B8
theorem secondEndpointT21B9S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 1 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT21B9 : blockCheck secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 1 11 (by decide +kernel) secondEndpointT21B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT21B9
theorem secondEndpointT21B10S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 2 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT21B10 : blockCheck secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 2 7 (by decide +kernel) secondEndpointT21B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT21B10
theorem secondEndpointT21B11S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 3 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT21B11 : blockCheck secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 3 4 (by decide +kernel) secondEndpointT21B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT21B11
theorem secondEndpointT21B12S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 4 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT21B12 : blockCheck secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 4 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 4 2 (by decide +kernel) secondEndpointT21B12S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT21B12
theorem secondEndpointT21B13S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 5 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT21B13 : blockCheck secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 5 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 5 1 (by decide +kernel) secondEndpointT21B13S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT21B13
theorem secondEndpointT21B14S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 0 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT21B14 : blockCheck secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 0 7 (by decide +kernel) secondEndpointT21B14S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT21B14
theorem secondEndpointT21B15S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 1 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT21B15 : blockCheck secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 1 4 (by decide +kernel) secondEndpointT21B15S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT21B15
theorem secondEndpointT21B16S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 2 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT21B16 : blockCheck secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 2 2 (by decide +kernel) secondEndpointT21B16S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT21B16
theorem secondEndpointT21B17S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 3 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT21B17 : blockCheck secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 3 1 (by decide +kernel) secondEndpointT21B17S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT21B17
theorem secondEndpointT21B18S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 3 0 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT21B18 : blockCheck secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 3 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 3 0 2 (by decide +kernel) secondEndpointT21B18S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT21B18
theorem secondEndpointT21B19S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 3 1 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT21B19 : blockCheck secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 3 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 2, 1⟩ 3 1 1 (by decide +kernel) secondEndpointT21B19S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT21B19

end Conjectures.Erdos.P931.JetThirdCore
