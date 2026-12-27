module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT10B17S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B17S12 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 12 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B17S24 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 24 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B17S36 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 36 5 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B17J24 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 24 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 12 12 firstEndpointT10B17S0 firstEndpointT10B17S12
theorem firstEndpointT10B17J36 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 36 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 24 12 firstEndpointT10B17J24 firstEndpointT10B17S24
theorem firstEndpointT10B17J41 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 41 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 0 36 5 firstEndpointT10B17J36 firstEndpointT10B17S36
theorem firstEndpointT10B17 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 0 41 (by decide +kernel) firstEndpointT10B17J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B17
theorem firstEndpointT10B18S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 1 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B18S12 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 1 12 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B18J23 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 1 0 23 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 1 0 12 11 firstEndpointT10B18S0 firstEndpointT10B18S12
theorem firstEndpointT10B18 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 1 23 (by decide +kernel) firstEndpointT10B18J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B18
theorem firstEndpointT10B19S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 2 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B19 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 2 11 (by decide +kernel) firstEndpointT10B19S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B19
theorem firstEndpointT10B20S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 3 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B20 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 3 4 (by decide +kernel) firstEndpointT10B20S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B20
theorem firstEndpointT10B21S0 : blockSlice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 4 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT10B21 : blockCheck firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 4 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 0, 1, 1⟩ 3 4 1 (by decide +kernel) firstEndpointT10B21S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT10B21

end Conjectures.Erdos.P931.JetThirdCore
