module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT4B15S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 3 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B15S12 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 3 12 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B15J23 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 3 0 23 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 3 0 12 11 firstEndpointT4B15S0 firstEndpointT4B15S12
theorem firstEndpointT4B15 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 3 23 (by decide +kernel) firstEndpointT4B15J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B15
theorem firstEndpointT4B16S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 4 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B16S12 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 4 12 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B16J16 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 4 0 16 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 4 0 12 4 firstEndpointT4B16S0 firstEndpointT4B16S12
theorem firstEndpointT4B16 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 4 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 4 16 (by decide +kernel) firstEndpointT4B16J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B16
theorem firstEndpointT4B17S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 5 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B17 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 5 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 5 11 (by decide +kernel) firstEndpointT4B17S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B17
theorem firstEndpointT4B18S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 6 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B18 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 6 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 6 7 (by decide +kernel) firstEndpointT4B18S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B18
theorem firstEndpointT4B19S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 7 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B19 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 7 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 7 4 (by decide +kernel) firstEndpointT4B19S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B19
theorem firstEndpointT4B20S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 8 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B20 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 8 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 8 2 (by decide +kernel) firstEndpointT4B20S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B20
theorem firstEndpointT4B21S0 : blockSlice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 9 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT4B21 : blockCheck firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 9 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨0, 1, 1, 1⟩ 1 9 1 (by decide +kernel) firstEndpointT4B21S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT4B21

end Conjectures.Erdos.P931.JetThirdCore
