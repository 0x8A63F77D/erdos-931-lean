module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT17B0S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B0S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B0S24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 24 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B0S36 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 36 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B0S48 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 48 5 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B0J24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 12 12 thirdEndpointT17B0S0 thirdEndpointT17B0S12
theorem thirdEndpointT17B0J36 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 36 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 24 12 thirdEndpointT17B0J24 thirdEndpointT17B0S24
theorem thirdEndpointT17B0J48 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 48 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 36 12 thirdEndpointT17B0J36 thirdEndpointT17B0S36
theorem thirdEndpointT17B0J53 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 53 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 0 48 5 thirdEndpointT17B0J48 thirdEndpointT17B0S48
theorem thirdEndpointT17B0 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 0 53 (by decide +kernel) thirdEndpointT17B0J53
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B0

end Conjectures.Erdos.P931.JetThirdCore
