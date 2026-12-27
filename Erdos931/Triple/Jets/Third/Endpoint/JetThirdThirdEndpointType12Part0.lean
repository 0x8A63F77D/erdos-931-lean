module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT12B0S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 3⟩ 0 0 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT12B0 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 3⟩ 0 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 3⟩ 0 0 7 (by decide +kernel) thirdEndpointT12B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT12B0
theorem thirdEndpointT12B1S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 3⟩ 1 0 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT12B1 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 3⟩ 1 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 3⟩ 1 0 4 (by decide +kernel) thirdEndpointT12B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT12B1
theorem thirdEndpointT12B2S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 3⟩ 2 0 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT12B2 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 3⟩ 2 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 3⟩ 2 0 2 (by decide +kernel) thirdEndpointT12B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT12B2
theorem thirdEndpointT12B3S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 1, 3⟩ 3 0 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT12B3 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 1, 3⟩ 3 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 1, 3⟩ 3 0 1 (by decide +kernel) thirdEndpointT12B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT12B3

end Conjectures.Erdos.P931.JetThirdCore
