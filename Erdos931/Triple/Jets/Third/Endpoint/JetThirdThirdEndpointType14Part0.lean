module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT14B0S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 2, 2⟩ 0 0 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT14B0 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 2, 2⟩ 0 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 2, 2⟩ 0 0 4 (by decide +kernel) thirdEndpointT14B0S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT14B0
theorem thirdEndpointT14B1S0 : blockSlice thirdEndpointCachedGroups ⟨1, 0, 2, 2⟩ 1 0 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT14B1 : blockCheck thirdEndpointCachedGroups ⟨1, 0, 2, 2⟩ 1 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 0, 2, 2⟩ 1 0 1 (by decide +kernel) thirdEndpointT14B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT14B1

end Conjectures.Erdos.P931.JetThirdCore
