module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT16B34S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 4 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B34 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 4 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 4 7 (by decide +kernel) firstEndpointT16B34S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B34
theorem firstEndpointT16B35S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 5 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B35 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 5 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 5 4 (by decide +kernel) firstEndpointT16B35S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B35
theorem firstEndpointT16B36S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 6 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B36 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 6 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 6 2 (by decide +kernel) firstEndpointT16B36S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B36
theorem firstEndpointT16B37S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 7 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B37 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 7 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 3 7 1 (by decide +kernel) firstEndpointT16B37S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B37
theorem firstEndpointT16B38S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B38S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 0 12 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B38J23 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 0 0 23 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 0 0 12 11 firstEndpointT16B38S0 firstEndpointT16B38S12
theorem firstEndpointT16B38 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 0 23 (by decide +kernel) firstEndpointT16B38J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B38
theorem firstEndpointT16B39S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 1 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B39S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 1 12 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B39J16 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 1 0 16 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 1 0 12 4 firstEndpointT16B39S0 firstEndpointT16B39S12
theorem firstEndpointT16B39 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 1 16 (by decide +kernel) firstEndpointT16B39J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B39
theorem firstEndpointT16B40S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 2 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B40 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 2 11 (by decide +kernel) firstEndpointT16B40S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B40
theorem firstEndpointT16B41S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 3 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B41 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 3 7 (by decide +kernel) firstEndpointT16B41S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B41
theorem firstEndpointT16B42S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 4 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B42 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 4 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 4 4 (by decide +kernel) firstEndpointT16B42S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B42
theorem firstEndpointT16B43S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 5 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B43 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 5 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 5 2 (by decide +kernel) firstEndpointT16B43S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B43
theorem firstEndpointT16B44S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 6 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B44 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 6 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 4 6 1 (by decide +kernel) firstEndpointT16B44S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B44

end Conjectures.Erdos.P931.JetThirdCore
