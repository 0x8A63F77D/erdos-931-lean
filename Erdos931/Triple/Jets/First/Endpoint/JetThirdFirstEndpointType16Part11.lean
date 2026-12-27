module
public import Erdos931.Triple.Jets.First.Endpoint.JetThirdFirstEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem firstEndpointT16B45S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 0 0 12 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B45S12 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 0 12 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B45J16 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 0 0 16 = true :=
  blockSlice_join firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 0 0 12 4 firstEndpointT16B45S0 firstEndpointT16B45S12
theorem firstEndpointT16B45 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 0 16 (by decide +kernel) firstEndpointT16B45J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B45
theorem firstEndpointT16B46S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 1 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B46 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 1 11 (by decide +kernel) firstEndpointT16B46S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B46
theorem firstEndpointT16B47S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 2 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B47 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 2 7 (by decide +kernel) firstEndpointT16B47S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B47
theorem firstEndpointT16B48S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 3 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B48 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 3 4 (by decide +kernel) firstEndpointT16B48S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B48
theorem firstEndpointT16B49S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 4 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B49 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 4 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 4 2 (by decide +kernel) firstEndpointT16B49S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B49
theorem firstEndpointT16B50S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 5 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B50 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 5 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 5 1 (by decide +kernel) firstEndpointT16B50S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B50
theorem firstEndpointT16B51S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 0 0 11 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B51 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 0 11 (by decide +kernel) firstEndpointT16B51S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B51
theorem firstEndpointT16B52S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 1 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B52 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 1 7 (by decide +kernel) firstEndpointT16B52S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B52
theorem firstEndpointT16B53S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 2 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B53 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 2 4 (by decide +kernel) firstEndpointT16B53S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B53
theorem firstEndpointT16B54S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 3 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B54 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 3 2 (by decide +kernel) firstEndpointT16B54S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B54
theorem firstEndpointT16B55S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 4 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B55 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 4 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 4 1 (by decide +kernel) firstEndpointT16B55S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B55
theorem firstEndpointT16B56S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 0 0 7 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B56 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 0 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 0 7 (by decide +kernel) firstEndpointT16B56S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B56
theorem firstEndpointT16B57S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 1 0 4 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B57 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 1 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 1 4 (by decide +kernel) firstEndpointT16B57S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B57
theorem firstEndpointT16B58S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 2 0 2 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B58 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 2 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 2 2 (by decide +kernel) firstEndpointT16B58S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B58
theorem firstEndpointT16B59S0 : blockSlice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 3 0 1 = true := Specialized.firstEndpoint.fastProj (by decide) (by decide +kernel)
theorem firstEndpointT16B59 : blockCheck firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 3 = true :=
  blockCheck_of_slice firstEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 3 1 (by decide +kernel) firstEndpointT16B59S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.firstEndpointT16B59

end Conjectures.Erdos.P931.JetThirdCore
