module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT16B34S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 4 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B34 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 4 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 4 7 (by decide +kernel) thirdEndpointT16B34S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B34
theorem thirdEndpointT16B35S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 5 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B35 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 5 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 5 4 (by decide +kernel) thirdEndpointT16B35S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B35
theorem thirdEndpointT16B36S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 6 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B36 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 6 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 6 2 (by decide +kernel) thirdEndpointT16B36S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B36
theorem thirdEndpointT16B37S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 7 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B37 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 7 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 7 1 (by decide +kernel) thirdEndpointT16B37S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B37
theorem thirdEndpointT16B38S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B38S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 0 12 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B38J23 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 0 0 23 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 0 0 12 11 thirdEndpointT16B38S0 thirdEndpointT16B38S12
theorem thirdEndpointT16B38 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 0 23 (by decide +kernel) thirdEndpointT16B38J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B38
theorem thirdEndpointT16B39S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 1 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B39S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 1 12 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B39J16 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 1 0 16 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 1 0 12 4 thirdEndpointT16B39S0 thirdEndpointT16B39S12
theorem thirdEndpointT16B39 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 1 16 (by decide +kernel) thirdEndpointT16B39J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B39
theorem thirdEndpointT16B40S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 2 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B40 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 2 11 (by decide +kernel) thirdEndpointT16B40S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B40
theorem thirdEndpointT16B41S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 3 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B41 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 3 7 (by decide +kernel) thirdEndpointT16B41S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B41
theorem thirdEndpointT16B42S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 4 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B42 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 4 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 4 4 (by decide +kernel) thirdEndpointT16B42S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B42
theorem thirdEndpointT16B43S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 5 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B43 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 5 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 5 2 (by decide +kernel) thirdEndpointT16B43S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B43
theorem thirdEndpointT16B44S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 6 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B44 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 6 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 6 1 (by decide +kernel) thirdEndpointT16B44S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B44

end Conjectures.Erdos.P931.JetThirdCore
