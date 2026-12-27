module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT10B27S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 1 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B27 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 1 11 (by decide +kernel) firstEndpointT10B27S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B27
theorem firstEndpointT10B28S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 2 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B28 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 2 4 (by decide +kernel) firstEndpointT10B28S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B28
theorem firstEndpointT10B29S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 3 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B29 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 5 3 1 (by decide +kernel) firstEndpointT10B29S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B29
theorem firstEndpointT10B30S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B30S12 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 0 12 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B30J16 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 0 0 16 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 0 0 12 4 firstEndpointT10B30S0 firstEndpointT10B30S12
theorem firstEndpointT10B30 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 0 16 (by decide +kernel) firstEndpointT10B30J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B30
theorem firstEndpointT10B31S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 1 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B31 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 1 7 (by decide +kernel) firstEndpointT10B31S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B31
theorem firstEndpointT10B32S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 2 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B32 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 6 2 2 (by decide +kernel) firstEndpointT10B32S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B32
theorem firstEndpointT10B33S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 7 0 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B33 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 7 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 7 0 11 (by decide +kernel) firstEndpointT10B33S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B33
theorem firstEndpointT10B34S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 7 1 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B34 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 7 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 7 1 4 (by decide +kernel) firstEndpointT10B34S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B34
theorem firstEndpointT10B35S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 7 2 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B35 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 7 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 7 2 1 (by decide +kernel) firstEndpointT10B35S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B35
theorem firstEndpointT10B36S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 8 0 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B36 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 8 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 8 0 7 (by decide +kernel) firstEndpointT10B36S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B36
theorem firstEndpointT10B37S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 8 1 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B37 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 8 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 8 1 2 (by decide +kernel) firstEndpointT10B37S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B37
theorem firstEndpointT10B38S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 9 0 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B38 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 9 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 9 0 4 (by decide +kernel) firstEndpointT10B38S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B38
theorem firstEndpointT10B39S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 9 1 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B39 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 9 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 9 1 1 (by decide +kernel) firstEndpointT10B39S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B39
theorem firstEndpointT10B40S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 10 0 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B40 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 10 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 10 0 2 (by decide +kernel) firstEndpointT10B40S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B40
theorem firstEndpointT10B41S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 11 0 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B41 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 11 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 11 0 1 (by decide +kernel) firstEndpointT10B41S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B41

end Conjectures.Erdos.P931.JetThirdCore
