module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT16B34S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 4 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B34 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 4 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 4 7 (by decide +kernel) secondEndpointT16B34S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B34
theorem secondEndpointT16B35S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 5 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B35 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 5 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 5 4 (by decide +kernel) secondEndpointT16B35S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B35
theorem secondEndpointT16B36S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 6 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B36 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 6 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 6 2 (by decide +kernel) secondEndpointT16B36S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B36
theorem secondEndpointT16B37S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 7 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B37 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 7 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 7 1 (by decide +kernel) secondEndpointT16B37S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B37
theorem secondEndpointT16B38S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B38S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 0 12 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B38J23 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 0 0 23 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 0 0 12 11 secondEndpointT16B38S0 secondEndpointT16B38S12
theorem secondEndpointT16B38 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 0 23 (by decide +kernel) secondEndpointT16B38J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B38
theorem secondEndpointT16B39S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 1 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B39S12 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 1 12 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B39J16 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 1 0 16 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 1 0 12 4 secondEndpointT16B39S0 secondEndpointT16B39S12
theorem secondEndpointT16B39 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 1 16 (by decide +kernel) secondEndpointT16B39J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B39
theorem secondEndpointT16B40S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 2 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B40 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 2 11 (by decide +kernel) secondEndpointT16B40S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B40
theorem secondEndpointT16B41S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 3 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B41 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 3 7 (by decide +kernel) secondEndpointT16B41S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B41
theorem secondEndpointT16B42S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 4 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B42 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 4 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 4 4 (by decide +kernel) secondEndpointT16B42S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B42
theorem secondEndpointT16B43S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 5 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B43 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 5 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 5 2 (by decide +kernel) secondEndpointT16B43S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B43
theorem secondEndpointT16B44S0 : blockSlice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 6 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT16B44 : blockCheck secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 6 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 6 1 (by decide +kernel) secondEndpointT16B44S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT16B44

end Conjectures.Erdos.P931.JetThirdCore
