module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT10B17S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B17S12 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B17S24 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 24 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B17S36 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 36 5 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B17J24 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 12 12 secondEndpointT10B17S0 secondEndpointT10B17S12
theorem secondEndpointT10B17J36 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 36 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 24 12 secondEndpointT10B17J24 secondEndpointT10B17S24
theorem secondEndpointT10B17J41 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 41 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 36 5 secondEndpointT10B17J36 secondEndpointT10B17S36
theorem secondEndpointT10B17 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 41 (by decide +kernel) secondEndpointT10B17J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B17
theorem secondEndpointT10B18S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 1 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B18S12 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 1 12 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B18J23 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 1 0 23 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 1 0 12 11 secondEndpointT10B18S0 secondEndpointT10B18S12
theorem secondEndpointT10B18 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 1 23 (by decide +kernel) secondEndpointT10B18J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B18
theorem secondEndpointT10B19S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 2 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B19 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 2 11 (by decide +kernel) secondEndpointT10B19S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B19
theorem secondEndpointT10B20S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 3 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B20 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 3 4 (by decide +kernel) secondEndpointT10B20S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B20
theorem secondEndpointT10B21S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 4 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B21 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 4 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 4 1 (by decide +kernel) secondEndpointT10B21S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B21

end Conjectures.Erdos.P931.JetThirdCore
