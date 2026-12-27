module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT16B45S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B45S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 0 12 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B45J16 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 0 0 16 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 0 0 12 4 thirdOpenT16B45S0 thirdOpenT16B45S12
theorem thirdOpenT16B45 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 0 16 (by decide +kernel) thirdOpenT16B45J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B45
theorem thirdOpenT16B46S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 1 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B46 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 1 11 (by decide +kernel) thirdOpenT16B46S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B46
theorem thirdOpenT16B47S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 2 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B47 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 2 7 (by decide +kernel) thirdOpenT16B47S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B47
theorem thirdOpenT16B48S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 3 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B48 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 3 4 (by decide +kernel) thirdOpenT16B48S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B48
theorem thirdOpenT16B49S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 4 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B49 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 4 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 4 2 (by decide +kernel) thirdOpenT16B49S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B49
theorem thirdOpenT16B50S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 5 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B50 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 5 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 5 5 1 (by decide +kernel) thirdOpenT16B50S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B50
theorem thirdOpenT16B51S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 0 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B51 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 0 11 (by decide +kernel) thirdOpenT16B51S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B51
theorem thirdOpenT16B52S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 1 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B52 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 1 7 (by decide +kernel) thirdOpenT16B52S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B52
theorem thirdOpenT16B53S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 2 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B53 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 2 4 (by decide +kernel) thirdOpenT16B53S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B53
theorem thirdOpenT16B54S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 3 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B54 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 3 2 (by decide +kernel) thirdOpenT16B54S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B54
theorem thirdOpenT16B55S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 4 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B55 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 4 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 6 4 1 (by decide +kernel) thirdOpenT16B55S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B55
theorem thirdOpenT16B56S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 0 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B56 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 0 7 (by decide +kernel) thirdOpenT16B56S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B56
theorem thirdOpenT16B57S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 1 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B57 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 1 4 (by decide +kernel) thirdOpenT16B57S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B57
theorem thirdOpenT16B58S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 2 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B58 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 2 2 (by decide +kernel) thirdOpenT16B58S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B58
theorem thirdOpenT16B59S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 3 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B59 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 7 3 1 (by decide +kernel) thirdOpenT16B59S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B59

end Conjectures.Erdos.P931.JetThirdCore
