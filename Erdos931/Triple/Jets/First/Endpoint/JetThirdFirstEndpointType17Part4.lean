module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT17B15S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 1 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B15 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 1 11 (by decide +kernel) firstEndpointT17B15S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B15
theorem firstEndpointT17B16S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 2 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B16 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 2 4 (by decide +kernel) firstEndpointT17B16S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B16
theorem firstEndpointT17B17S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 3 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B17 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 3 3 1 (by decide +kernel) firstEndpointT17B17S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B17
theorem firstEndpointT17B18S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B18S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 0 12 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B18J16 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 0 0 16 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 0 0 12 4 firstEndpointT17B18S0 firstEndpointT17B18S12
theorem firstEndpointT17B18 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 0 16 (by decide +kernel) firstEndpointT17B18J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B18
theorem firstEndpointT17B19S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 1 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B19 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 1 7 (by decide +kernel) firstEndpointT17B19S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B19
theorem firstEndpointT17B20S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 2 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B20 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 4 2 2 (by decide +kernel) firstEndpointT17B20S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B20
theorem firstEndpointT17B21S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 5 0 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B21 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 5 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 5 0 11 (by decide +kernel) firstEndpointT17B21S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B21
theorem firstEndpointT17B22S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 5 1 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B22 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 5 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 5 1 4 (by decide +kernel) firstEndpointT17B22S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B22
theorem firstEndpointT17B23S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 5 2 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B23 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 5 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 5 2 1 (by decide +kernel) firstEndpointT17B23S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B23
theorem firstEndpointT17B24S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 6 0 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B24 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 6 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 6 0 7 (by decide +kernel) firstEndpointT17B24S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B24
theorem firstEndpointT17B25S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 6 1 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B25 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 6 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 6 1 2 (by decide +kernel) firstEndpointT17B25S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B25
theorem firstEndpointT17B26S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 7 0 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B26 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 7 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 7 0 4 (by decide +kernel) firstEndpointT17B26S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B26
theorem firstEndpointT17B27S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 7 1 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B27 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 7 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 7 1 1 (by decide +kernel) firstEndpointT17B27S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B27
theorem firstEndpointT17B28S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 8 0 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B28 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 8 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 8 0 2 (by decide +kernel) firstEndpointT17B28S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B28
theorem firstEndpointT17B29S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 9 0 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT17B29 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 9 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 2⟩ 9 0 1 (by decide +kernel) firstEndpointT17B29S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT17B29

end Conjectures.Erdos.P931.JetThirdCore
