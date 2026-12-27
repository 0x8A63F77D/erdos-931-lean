module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT16B60S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 8 0 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B60 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 8 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 8 0 4 (by decide +kernel) secondEndpointT16B60S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B60
theorem secondEndpointT16B61S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 8 1 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B61 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 8 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 8 1 2 (by decide +kernel) secondEndpointT16B61S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B61
theorem secondEndpointT16B62S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 8 2 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B62 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 8 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 8 2 1 (by decide +kernel) secondEndpointT16B62S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B62
theorem secondEndpointT16B63S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 9 0 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B63 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 9 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 9 0 2 (by decide +kernel) secondEndpointT16B63S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B63
theorem secondEndpointT16B64S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 9 1 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B64 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 9 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 9 1 1 (by decide +kernel) secondEndpointT16B64S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B64
theorem secondEndpointT16B65S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 10 0 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B65 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 10 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 10 0 1 (by decide +kernel) secondEndpointT16B65S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B65

end Conjectures.Erdos.P931.JetThirdCore
