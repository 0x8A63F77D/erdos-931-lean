module
public import Erdos931.Triple.Jets.Third.Endpoint.JetThirdThirdEndpointCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdEndpointT16B45S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 0 0 12 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B45S12 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 0 12 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B45J16 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 0 0 16 = true :=
  blockSlice_join thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 0 0 12 4 thirdEndpointT16B45S0 thirdEndpointT16B45S12
theorem thirdEndpointT16B45 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 0 16 (by decide +kernel) thirdEndpointT16B45J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B45
theorem thirdEndpointT16B46S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 1 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B46 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 1 11 (by decide +kernel) thirdEndpointT16B46S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B46
theorem thirdEndpointT16B47S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 2 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B47 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 2 7 (by decide +kernel) thirdEndpointT16B47S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B47
theorem thirdEndpointT16B48S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 3 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B48 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 3 4 (by decide +kernel) thirdEndpointT16B48S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B48
theorem thirdEndpointT16B49S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 4 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B49 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 4 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 4 2 (by decide +kernel) thirdEndpointT16B49S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B49
theorem thirdEndpointT16B50S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 5 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B50 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 5 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 5 5 1 (by decide +kernel) thirdEndpointT16B50S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B50
theorem thirdEndpointT16B51S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 0 0 11 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B51 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 0 11 (by decide +kernel) thirdEndpointT16B51S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B51
theorem thirdEndpointT16B52S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 1 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B52 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 1 7 (by decide +kernel) thirdEndpointT16B52S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B52
theorem thirdEndpointT16B53S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 2 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B53 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 2 4 (by decide +kernel) thirdEndpointT16B53S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B53
theorem thirdEndpointT16B54S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 3 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B54 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 3 2 (by decide +kernel) thirdEndpointT16B54S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B54
theorem thirdEndpointT16B55S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 4 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B55 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 4 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 6 4 1 (by decide +kernel) thirdEndpointT16B55S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B55
theorem thirdEndpointT16B56S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 0 0 7 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B56 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 0 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 0 7 (by decide +kernel) thirdEndpointT16B56S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B56
theorem thirdEndpointT16B57S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 1 0 4 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B57 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 1 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 1 4 (by decide +kernel) thirdEndpointT16B57S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B57
theorem thirdEndpointT16B58S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 2 0 2 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B58 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 2 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 2 2 (by decide +kernel) thirdEndpointT16B58S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B58
theorem thirdEndpointT16B59S0 : blockSlice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 3 0 1 = true := Specialized.thirdEndpoint.fastProj (by decide) (by decide +kernel)
theorem thirdEndpointT16B59 : blockCheck thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 3 = true :=
  blockCheck_of_slice thirdEndpointCachedGroups ⟨1, 1, 1, 1⟩ 7 3 1 (by decide +kernel) thirdEndpointT16B59S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdEndpointT16B59

end Conjectures.Erdos.P931.JetThirdCore
