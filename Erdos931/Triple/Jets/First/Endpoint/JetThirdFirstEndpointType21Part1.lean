module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT21B4S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 4 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT21B4 : blockCheck firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 4 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 4 7 (by decide +kernel) firstEndpointT21B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT21B4
theorem firstEndpointT21B5S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 5 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT21B5 : blockCheck firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 5 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 5 4 (by decide +kernel) firstEndpointT21B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT21B5
theorem firstEndpointT21B6S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 6 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT21B6 : blockCheck firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 6 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 6 2 (by decide +kernel) firstEndpointT21B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT21B6
theorem firstEndpointT21B7S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 7 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT21B7 : blockCheck firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 7 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 0 7 1 (by decide +kernel) firstEndpointT21B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT21B7
theorem firstEndpointT21B8S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT21B8S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 0 12 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT21B8J16 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 0 0 16 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 0 0 12 4 firstEndpointT21B8S0 firstEndpointT21B8S12
theorem firstEndpointT21B8 : blockCheck firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 0 16 (by decide +kernel) firstEndpointT21B8J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT21B8
theorem firstEndpointT21B9S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 1 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT21B9 : blockCheck firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 1 11 (by decide +kernel) firstEndpointT21B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT21B9
theorem firstEndpointT21B10S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 2 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT21B10 : blockCheck firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 2 7 (by decide +kernel) firstEndpointT21B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT21B10
theorem firstEndpointT21B11S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 3 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT21B11 : blockCheck firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 3 4 (by decide +kernel) firstEndpointT21B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT21B11
theorem firstEndpointT21B12S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 4 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT21B12 : blockCheck firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 4 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 4 2 (by decide +kernel) firstEndpointT21B12S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT21B12
theorem firstEndpointT21B13S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 5 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT21B13 : blockCheck firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 5 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 1 5 1 (by decide +kernel) firstEndpointT21B13S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT21B13
theorem firstEndpointT21B14S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 0 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT21B14 : blockCheck firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 0 7 (by decide +kernel) firstEndpointT21B14S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT21B14
theorem firstEndpointT21B15S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 1 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT21B15 : blockCheck firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 1 4 (by decide +kernel) firstEndpointT21B15S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT21B15
theorem firstEndpointT21B16S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 2 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT21B16 : blockCheck firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 2 2 (by decide +kernel) firstEndpointT21B16S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT21B16
theorem firstEndpointT21B17S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 3 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT21B17 : blockCheck firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 2 3 1 (by decide +kernel) firstEndpointT21B17S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT21B17
theorem firstEndpointT21B18S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 3 0 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT21B18 : blockCheck firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 3 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 3 0 2 (by decide +kernel) firstEndpointT21B18S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT21B18
theorem firstEndpointT21B19S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 3 1 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT21B19 : blockCheck firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 3 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 2, 1⟩ 3 1 1 (by decide +kernel) firstEndpointT21B19S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT21B19

end Conjectures.Erdos.P931.JetThirdCore
