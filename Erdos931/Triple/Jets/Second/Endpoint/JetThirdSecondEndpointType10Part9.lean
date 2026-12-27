module
public import Erdos931.Triple.Jets.Second.Endpoint.JetThirdSecondEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondEndpointT10B27S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 1 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B27 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 1 11 (by decide +kernel) secondEndpointT10B27S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B27
theorem secondEndpointT10B28S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 2 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B28 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 2 4 (by decide +kernel) secondEndpointT10B28S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B28
theorem secondEndpointT10B29S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 3 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B29 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 3 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 3 1 (by decide +kernel) secondEndpointT10B29S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B29
theorem secondEndpointT10B30S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 0 0 12 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B30S12 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 0 12 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B30J16 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 0 0 16 = true :=
  blockSlice_join secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 0 0 12 4 secondEndpointT10B30S0 secondEndpointT10B30S12
theorem secondEndpointT10B30 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 0 16 (by decide +kernel) secondEndpointT10B30J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B30
theorem secondEndpointT10B31S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 1 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B31 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 1 7 (by decide +kernel) secondEndpointT10B31S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B31
theorem secondEndpointT10B32S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 2 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B32 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 2 2 (by decide +kernel) secondEndpointT10B32S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B32
theorem secondEndpointT10B33S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 7 0 0 11 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B33 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 7 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 7 0 11 (by decide +kernel) secondEndpointT10B33S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B33
theorem secondEndpointT10B34S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 7 1 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B34 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 7 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 7 1 4 (by decide +kernel) secondEndpointT10B34S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B34
theorem secondEndpointT10B35S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 7 2 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B35 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 7 2 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 7 2 1 (by decide +kernel) secondEndpointT10B35S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B35
theorem secondEndpointT10B36S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 8 0 0 7 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B36 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 8 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 8 0 7 (by decide +kernel) secondEndpointT10B36S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B36
theorem secondEndpointT10B37S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 8 1 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B37 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 8 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 8 1 2 (by decide +kernel) secondEndpointT10B37S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B37
theorem secondEndpointT10B38S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 9 0 0 4 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B38 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 9 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 9 0 4 (by decide +kernel) secondEndpointT10B38S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B38
theorem secondEndpointT10B39S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 9 1 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B39 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 9 1 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 9 1 1 (by decide +kernel) secondEndpointT10B39S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B39
theorem secondEndpointT10B40S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 10 0 0 2 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B40 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 10 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 10 0 2 (by decide +kernel) secondEndpointT10B40S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B40
theorem secondEndpointT10B41S0 : blockSlice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 11 0 0 1 = true := Specialized.secondEndpoint.fastProj (by decide) (by decide +kernel)
theorem secondEndpointT10B41 : blockCheck secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 11 0 = true :=
  blockCheck_of_slice secondEndpointCachedGroups ⟨1, 0, 1, 1⟩ 11 0 1 (by decide +kernel) secondEndpointT10B41S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondEndpointT10B41

end Conjectures.Erdos.P931.JetThirdCore
