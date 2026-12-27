module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT21B4S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 4 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT21B4 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 4 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 4 7 (by decide +kernel) thirdEndpointT21B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT21B4
theorem thirdEndpointT21B5S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 5 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT21B5 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 5 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 5 4 (by decide +kernel) thirdEndpointT21B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT21B5
theorem thirdEndpointT21B6S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 6 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT21B6 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 6 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 6 2 (by decide +kernel) thirdEndpointT21B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT21B6
theorem thirdEndpointT21B7S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 7 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT21B7 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 7 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 7 1 (by decide +kernel) thirdEndpointT21B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT21B7
theorem thirdEndpointT21B8S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT21B8S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 0 12 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT21B8J16 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 0 0 16 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 0 0 12 4 thirdEndpointT21B8S0 thirdEndpointT21B8S12
theorem thirdEndpointT21B8 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 0 16 (by decide +kernel) thirdEndpointT21B8J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT21B8
theorem thirdEndpointT21B9S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 1 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT21B9 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 1 11 (by decide +kernel) thirdEndpointT21B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT21B9
theorem thirdEndpointT21B10S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 2 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT21B10 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 2 7 (by decide +kernel) thirdEndpointT21B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT21B10
theorem thirdEndpointT21B11S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 3 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT21B11 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 3 4 (by decide +kernel) thirdEndpointT21B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT21B11
theorem thirdEndpointT21B12S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 4 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT21B12 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 4 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 4 2 (by decide +kernel) thirdEndpointT21B12S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT21B12
theorem thirdEndpointT21B13S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 5 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT21B13 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 5 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 5 1 (by decide +kernel) thirdEndpointT21B13S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT21B13
theorem thirdEndpointT21B14S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 0 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT21B14 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 0 7 (by decide +kernel) thirdEndpointT21B14S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT21B14
theorem thirdEndpointT21B15S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 1 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT21B15 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 1 4 (by decide +kernel) thirdEndpointT21B15S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT21B15
theorem thirdEndpointT21B16S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 2 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT21B16 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 2 2 (by decide +kernel) thirdEndpointT21B16S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT21B16
theorem thirdEndpointT21B17S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 3 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT21B17 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 3 1 (by decide +kernel) thirdEndpointT21B17S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT21B17
theorem thirdEndpointT21B18S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 3 0 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT21B18 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 3 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 3 0 2 (by decide +kernel) thirdEndpointT21B18S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT21B18
theorem thirdEndpointT21B19S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 3 1 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT21B19 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 3 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 2, 1⟩ 3 1 1 (by decide +kernel) thirdEndpointT21B19S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT21B19

end Conjectures.Erdos.P931.JetThirdCore
