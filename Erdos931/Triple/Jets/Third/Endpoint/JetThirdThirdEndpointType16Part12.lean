module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT16B60S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 8 0 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B60 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 8 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 8 0 4 (by decide +kernel) thirdEndpointT16B60S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B60
theorem thirdEndpointT16B61S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 8 1 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B61 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 8 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 8 1 2 (by decide +kernel) thirdEndpointT16B61S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B61
theorem thirdEndpointT16B62S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 8 2 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B62 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 8 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 8 2 1 (by decide +kernel) thirdEndpointT16B62S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B62
theorem thirdEndpointT16B63S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 9 0 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B63 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 9 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 9 0 2 (by decide +kernel) thirdEndpointT16B63S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B63
theorem thirdEndpointT16B64S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 9 1 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B64 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 9 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 9 1 1 (by decide +kernel) thirdEndpointT16B64S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B64
theorem thirdEndpointT16B65S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 10 0 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B65 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 10 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 10 0 1 (by decide +kernel) thirdEndpointT16B65S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B65

end Conjectures.Erdos.P931.JetThirdCore
