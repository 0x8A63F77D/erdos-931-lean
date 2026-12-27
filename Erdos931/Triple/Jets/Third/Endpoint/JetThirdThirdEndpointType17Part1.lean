module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT17B1S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B1S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 1 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B1S24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 1 24 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B1J24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 12 12 thirdEndpointT17B1S0 thirdEndpointT17B1S12
theorem thirdEndpointT17B1J31 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 31 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 1 0 24 7 thirdEndpointT17B1J24 thirdEndpointT17B1S24
theorem thirdEndpointT17B1 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 1 31 (by decide +kernel) thirdEndpointT17B1J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B1
theorem thirdEndpointT17B2S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 2 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B2S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 2 12 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B2J16 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 2 0 16 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 2 0 12 4 thirdEndpointT17B2S0 thirdEndpointT17B2S12
theorem thirdEndpointT17B2 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 2 16 (by decide +kernel) thirdEndpointT17B2J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B2
theorem thirdEndpointT17B3S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 3 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B3 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 3 7 (by decide +kernel) thirdEndpointT17B3S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B3
theorem thirdEndpointT17B4S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 4 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B4 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 4 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 0 4 2 (by decide +kernel) thirdEndpointT17B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B4

end Conjectures.Erdos.P931.JetThirdCore
