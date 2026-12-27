module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT17B5S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B5S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B5S24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 24 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B5S36 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 36 5 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B5J24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 12 12 thirdEndpointT17B5S0 thirdEndpointT17B5S12
theorem thirdEndpointT17B5J36 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 36 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 24 12 thirdEndpointT17B5J24 thirdEndpointT17B5S24
theorem thirdEndpointT17B5J41 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 41 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 36 5 thirdEndpointT17B5J36 thirdEndpointT17B5S36
theorem thirdEndpointT17B5 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 0 41 (by decide +kernel) thirdEndpointT17B5J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B5
theorem thirdEndpointT17B6S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 1 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B6S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 1 12 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B6J23 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 1 0 23 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 1 0 12 11 thirdEndpointT17B6S0 thirdEndpointT17B6S12
theorem thirdEndpointT17B6 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 1 23 (by decide +kernel) thirdEndpointT17B6J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B6
theorem thirdEndpointT17B7S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 2 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B7 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 2 11 (by decide +kernel) thirdEndpointT17B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B7
theorem thirdEndpointT17B8S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 3 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B8 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 3 4 (by decide +kernel) thirdEndpointT17B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B8
theorem thirdEndpointT17B9S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 4 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B9 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 4 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 1 4 1 (by decide +kernel) thirdEndpointT17B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B9

end Conjectures.Erdos.P931.JetThirdCore
