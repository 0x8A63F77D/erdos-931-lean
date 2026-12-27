module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT10B7S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B7S12 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 12 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B7S24 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 24 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B7S36 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 36 5 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B7J24 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 24 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 12 12 secondEndpointT10B7S0 secondEndpointT10B7S12
theorem secondEndpointT10B7J36 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 36 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 24 12 secondEndpointT10B7J24 secondEndpointT10B7S24
theorem secondEndpointT10B7J41 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 41 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 36 5 secondEndpointT10B7J36 secondEndpointT10B7S36
theorem secondEndpointT10B7 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 1 41 (by decide +kernel) secondEndpointT10B7J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B7
theorem secondEndpointT10B8S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 2 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B8S12 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 2 12 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B8J23 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 2 0 23 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 2 0 12 11 secondEndpointT10B8S0 secondEndpointT10B8S12
theorem secondEndpointT10B8 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 2 23 (by decide +kernel) secondEndpointT10B8J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B8
theorem secondEndpointT10B9S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 3 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B9 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 3 11 (by decide +kernel) secondEndpointT10B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B9
theorem secondEndpointT10B10S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 4 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B10 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 4 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 4 4 (by decide +kernel) secondEndpointT10B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B10
theorem secondEndpointT10B11S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 5 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B11 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 5 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 1 5 1 (by decide +kernel) secondEndpointT10B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B11

end Conjectures.Erdos.P931.JetThirdCore
