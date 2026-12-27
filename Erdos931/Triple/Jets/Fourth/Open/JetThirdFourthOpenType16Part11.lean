module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT16B45S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B45S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 0 12 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B45J16 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 0 0 16 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 0 0 12 4 fourthOpenT16B45S0 fourthOpenT16B45S12
theorem fourthOpenT16B45 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 0 16 (by decide +kernel) fourthOpenT16B45J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B45
theorem fourthOpenT16B46S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 1 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B46 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 1 11 (by decide +kernel) fourthOpenT16B46S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B46
theorem fourthOpenT16B47S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 2 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B47 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 2 7 (by decide +kernel) fourthOpenT16B47S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B47
theorem fourthOpenT16B48S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 3 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B48 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 3 4 (by decide +kernel) fourthOpenT16B48S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B48
theorem fourthOpenT16B49S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 4 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B49 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 4 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 4 2 (by decide +kernel) fourthOpenT16B49S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B49
theorem fourthOpenT16B50S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 5 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B50 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 5 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 5 1 (by decide +kernel) fourthOpenT16B50S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B50
theorem fourthOpenT16B51S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 0 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B51 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 0 11 (by decide +kernel) fourthOpenT16B51S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B51
theorem fourthOpenT16B52S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 1 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B52 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 1 7 (by decide +kernel) fourthOpenT16B52S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B52
theorem fourthOpenT16B53S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 2 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B53 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 2 4 (by decide +kernel) fourthOpenT16B53S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B53
theorem fourthOpenT16B54S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 3 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B54 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 3 2 (by decide +kernel) fourthOpenT16B54S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B54
theorem fourthOpenT16B55S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 4 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B55 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 4 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 4 1 (by decide +kernel) fourthOpenT16B55S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B55
theorem fourthOpenT16B56S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 0 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B56 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 0 7 (by decide +kernel) fourthOpenT16B56S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B56
theorem fourthOpenT16B57S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 1 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B57 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 1 4 (by decide +kernel) fourthOpenT16B57S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B57
theorem fourthOpenT16B58S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 2 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B58 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 2 2 (by decide +kernel) fourthOpenT16B58S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B58
theorem fourthOpenT16B59S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 3 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B59 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 3 1 (by decide +kernel) fourthOpenT16B59S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B59

end Conjectures.Erdos.P931.JetThirdCore
