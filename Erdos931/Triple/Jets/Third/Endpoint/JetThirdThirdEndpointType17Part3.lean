module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT17B10S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B10S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 0 12 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B10S24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 0 24 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B10J24 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 24 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 12 12 thirdEndpointT17B10S0 thirdEndpointT17B10S12
theorem thirdEndpointT17B10J31 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 31 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 0 0 24 7 thirdEndpointT17B10J24 thirdEndpointT17B10S24
theorem thirdEndpointT17B10 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 0 31 (by decide +kernel) thirdEndpointT17B10J31
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B10
theorem thirdEndpointT17B11S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 1 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B11S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 1 12 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B11J16 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 1 0 16 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 1 0 12 4 thirdEndpointT17B11S0 thirdEndpointT17B11S12
theorem thirdEndpointT17B11 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 1 16 (by decide +kernel) thirdEndpointT17B11J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B11
theorem thirdEndpointT17B12S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 2 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B12 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 2 7 (by decide +kernel) thirdEndpointT17B12S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B12
theorem thirdEndpointT17B13S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 3 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B13 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 2 3 2 (by decide +kernel) thirdEndpointT17B13S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B13
theorem thirdEndpointT17B14S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B14S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 0 12 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT17B14J23 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 0 0 23 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 0 0 12 11 thirdEndpointT17B14S0 thirdEndpointT17B14S12
theorem thirdEndpointT17B14 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 0 23 (by decide +kernel) thirdEndpointT17B14J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT17B14

end Conjectures.Erdos.P931.JetThirdCore
