module
public import Erdos931.FiveThree.Case2.FiveThreeCase2N0
public import Erdos931.FiveThree.Case2.FiveThreeCase2N1
public import Erdos931.FiveThree.Case2.FiveThreeCase2N2

@[expose] public section
namespace Conjectures.Erdos.P931
noncomputable section
def case2NTree_1_3 : List ℕ := case2NShard_1 ++ case2NShard_2
theorem case2NTree_1_3_len : case2NTree_1_3.length = 700 := by simp only [case2NTree_1_3, List.length_append, case2NShard_1_length, case2NShard_2_length]
def case2NTree_0_3 : List ℕ := case2NShard_0 ++ case2NTree_1_3
theorem case2NTree_0_3_len : case2NTree_0_3.length = 1050 := by simp only [case2NTree_0_3, List.length_append, case2NShard_0_length, case2NTree_1_3_len]
abbrev case2NPacked : List ℕ := case2NTree_0_3
theorem case2NPacked_length : case2NPacked.length = 1050 := case2NTree_0_3_len
def case2N : List (List ℕ) := case2NPacked.map (fun x => (List.range 1050).map (getLimb 32 x))
theorem case2N_length : case2N.length = 1050 := by simp [case2N, case2NPacked_length]

open Packed53

/- Specialize dot to this case once. The equality below checks all coordinates,
inverse rows, and their order by definitional equality. -/
noncomputable def case2Dot1008 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨3,6,17⟩) case2Inverse1008) (
  Nat.add (scale (mul3 a b c ⟨5,6,17⟩) case2Inverse1009) (
  Nat.add (scale (mul3 a b c ⟨1,8,17⟩) case2Inverse1010) (
  Nat.add (scale (mul3 a b c ⟨3,8,17⟩) case2Inverse1011) (
  Nat.add (scale (mul3 a b c ⟨1,0,18⟩) case2Inverse1012) (
  Nat.add (scale (mul3 a b c ⟨3,0,18⟩) case2Inverse1013) (
  Nat.add (scale (mul3 a b c ⟨5,0,18⟩) case2Inverse1014) (
  Nat.add (scale (mul3 a b c ⟨7,0,18⟩) case2Inverse1015) (
  Nat.add (scale (mul3 a b c ⟨9,0,18⟩) case2Inverse1016) (
  Nat.add (scale (mul3 a b c ⟨11,0,18⟩) case2Inverse1017) (
  Nat.add (scale (mul3 a b c ⟨13,0,18⟩) case2Inverse1018) (
  Nat.add (scale (mul3 a b c ⟨1,2,18⟩) case2Inverse1019) (
  Nat.add (scale (mul3 a b c ⟨3,2,18⟩) case2Inverse1020) (
  Nat.add (scale (mul3 a b c ⟨5,2,18⟩) case2Inverse1021) (
  Nat.add (scale (mul3 a b c ⟨7,2,18⟩) case2Inverse1022) (
  Nat.add (scale (mul3 a b c ⟨9,2,18⟩) case2Inverse1023) (
  Nat.add (scale (mul3 a b c ⟨11,2,18⟩) case2Inverse1024) (
  Nat.add (scale (mul3 a b c ⟨1,4,18⟩) case2Inverse1025) (
  Nat.add (scale (mul3 a b c ⟨3,4,18⟩) case2Inverse1026) (
  Nat.add (scale (mul3 a b c ⟨5,4,18⟩) case2Inverse1027) (
  Nat.add (scale (mul3 a b c ⟨7,4,18⟩) case2Inverse1028) (
  Nat.add (scale (mul3 a b c ⟨1,6,18⟩) case2Inverse1029) (
  Nat.add (scale (mul3 a b c ⟨3,6,18⟩) case2Inverse1030) (
  Nat.add (scale (mul3 a b c ⟨5,6,18⟩) case2Inverse1031) (
  Nat.add (scale (mul3 a b c ⟨1,8,18⟩) case2Inverse1032) (
  Nat.add (scale (mul3 a b c ⟨1,0,19⟩) case2Inverse1033) (
  Nat.add (scale (mul3 a b c ⟨3,0,19⟩) case2Inverse1034) (
  Nat.add (scale (mul3 a b c ⟨5,0,19⟩) case2Inverse1035) (
  Nat.add (scale (mul3 a b c ⟨7,0,19⟩) case2Inverse1036) (
  Nat.add (scale (mul3 a b c ⟨9,0,19⟩) case2Inverse1037) (
  Nat.add (scale (mul3 a b c ⟨11,0,19⟩) case2Inverse1038) (
  Nat.add (scale (mul3 a b c ⟨13,0,19⟩) case2Inverse1039) (
  Nat.add (scale (mul3 a b c ⟨1,2,19⟩) case2Inverse1040) (
  Nat.add (scale (mul3 a b c ⟨3,2,19⟩) case2Inverse1041) (
  Nat.add (scale (mul3 a b c ⟨5,2,19⟩) case2Inverse1042) (
  Nat.add (scale (mul3 a b c ⟨7,2,19⟩) case2Inverse1043) (
  Nat.add (scale (mul3 a b c ⟨9,2,19⟩) case2Inverse1044) (
  Nat.add (scale (mul3 a b c ⟨1,4,19⟩) case2Inverse1045) (
  Nat.add (scale (mul3 a b c ⟨3,4,19⟩) case2Inverse1046) (
  Nat.add (scale (mul3 a b c ⟨5,4,19⟩) case2Inverse1047) (
  Nat.add (scale (mul3 a b c ⟨7,4,19⟩) case2Inverse1048) (
  Nat.add (scale (mul3 a b c ⟨1,6,19⟩) case2Inverse1049) (
    0))))))))))))))))))))))))))))))))))))))))))

noncomputable def case2Dot960 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨1,10,15⟩) case2Inverse960) (
  Nat.add (scale (mul3 a b c ⟨1,0,16⟩) case2Inverse961) (
  Nat.add (scale (mul3 a b c ⟨3,0,16⟩) case2Inverse962) (
  Nat.add (scale (mul3 a b c ⟨5,0,16⟩) case2Inverse963) (
  Nat.add (scale (mul3 a b c ⟨7,0,16⟩) case2Inverse964) (
  Nat.add (scale (mul3 a b c ⟨9,0,16⟩) case2Inverse965) (
  Nat.add (scale (mul3 a b c ⟨11,0,16⟩) case2Inverse966) (
  Nat.add (scale (mul3 a b c ⟨13,0,16⟩) case2Inverse967) (
  Nat.add (scale (mul3 a b c ⟨15,0,16⟩) case2Inverse968) (
  Nat.add (scale (mul3 a b c ⟨1,2,16⟩) case2Inverse969) (
  Nat.add (scale (mul3 a b c ⟨3,2,16⟩) case2Inverse970) (
  Nat.add (scale (mul3 a b c ⟨5,2,16⟩) case2Inverse971) (
  Nat.add (scale (mul3 a b c ⟨7,2,16⟩) case2Inverse972) (
  Nat.add (scale (mul3 a b c ⟨9,2,16⟩) case2Inverse973) (
  Nat.add (scale (mul3 a b c ⟨11,2,16⟩) case2Inverse974) (
  Nat.add (scale (mul3 a b c ⟨13,2,16⟩) case2Inverse975) (
  Nat.add (scale (mul3 a b c ⟨1,4,16⟩) case2Inverse976) (
  Nat.add (scale (mul3 a b c ⟨3,4,16⟩) case2Inverse977) (
  Nat.add (scale (mul3 a b c ⟨5,4,16⟩) case2Inverse978) (
  Nat.add (scale (mul3 a b c ⟨7,4,16⟩) case2Inverse979) (
  Nat.add (scale (mul3 a b c ⟨9,4,16⟩) case2Inverse980) (
  Nat.add (scale (mul3 a b c ⟨1,6,16⟩) case2Inverse981) (
  Nat.add (scale (mul3 a b c ⟨3,6,16⟩) case2Inverse982) (
  Nat.add (scale (mul3 a b c ⟨5,6,16⟩) case2Inverse983) (
  Nat.add (scale (mul3 a b c ⟨7,6,16⟩) case2Inverse984) (
  Nat.add (scale (mul3 a b c ⟨1,8,16⟩) case2Inverse985) (
  Nat.add (scale (mul3 a b c ⟨3,8,16⟩) case2Inverse986) (
  Nat.add (scale (mul3 a b c ⟨1,10,16⟩) case2Inverse987) (
  Nat.add (scale (mul3 a b c ⟨1,0,17⟩) case2Inverse988) (
  Nat.add (scale (mul3 a b c ⟨3,0,17⟩) case2Inverse989) (
  Nat.add (scale (mul3 a b c ⟨5,0,17⟩) case2Inverse990) (
  Nat.add (scale (mul3 a b c ⟨7,0,17⟩) case2Inverse991) (
  Nat.add (scale (mul3 a b c ⟨9,0,17⟩) case2Inverse992) (
  Nat.add (scale (mul3 a b c ⟨11,0,17⟩) case2Inverse993) (
  Nat.add (scale (mul3 a b c ⟨13,0,17⟩) case2Inverse994) (
  Nat.add (scale (mul3 a b c ⟨15,0,17⟩) case2Inverse995) (
  Nat.add (scale (mul3 a b c ⟨1,2,17⟩) case2Inverse996) (
  Nat.add (scale (mul3 a b c ⟨3,2,17⟩) case2Inverse997) (
  Nat.add (scale (mul3 a b c ⟨5,2,17⟩) case2Inverse998) (
  Nat.add (scale (mul3 a b c ⟨7,2,17⟩) case2Inverse999) (
  Nat.add (scale (mul3 a b c ⟨9,2,17⟩) case2Inverse1000) (
  Nat.add (scale (mul3 a b c ⟨11,2,17⟩) case2Inverse1001) (
  Nat.add (scale (mul3 a b c ⟨1,4,17⟩) case2Inverse1002) (
  Nat.add (scale (mul3 a b c ⟨3,4,17⟩) case2Inverse1003) (
  Nat.add (scale (mul3 a b c ⟨5,4,17⟩) case2Inverse1004) (
  Nat.add (scale (mul3 a b c ⟨7,4,17⟩) case2Inverse1005) (
  Nat.add (scale (mul3 a b c ⟨9,4,17⟩) case2Inverse1006) (
  Nat.add (scale (mul3 a b c ⟨1,6,17⟩) case2Inverse1007) (
    case2Dot1008 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case2Dot912 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨11,2,14⟩) case2Inverse912) (
  Nat.add (scale (mul3 a b c ⟨13,2,14⟩) case2Inverse913) (
  Nat.add (scale (mul3 a b c ⟨15,2,14⟩) case2Inverse914) (
  Nat.add (scale (mul3 a b c ⟨1,4,14⟩) case2Inverse915) (
  Nat.add (scale (mul3 a b c ⟨3,4,14⟩) case2Inverse916) (
  Nat.add (scale (mul3 a b c ⟨5,4,14⟩) case2Inverse917) (
  Nat.add (scale (mul3 a b c ⟨7,4,14⟩) case2Inverse918) (
  Nat.add (scale (mul3 a b c ⟨9,4,14⟩) case2Inverse919) (
  Nat.add (scale (mul3 a b c ⟨11,4,14⟩) case2Inverse920) (
  Nat.add (scale (mul3 a b c ⟨1,6,14⟩) case2Inverse921) (
  Nat.add (scale (mul3 a b c ⟨3,6,14⟩) case2Inverse922) (
  Nat.add (scale (mul3 a b c ⟨5,6,14⟩) case2Inverse923) (
  Nat.add (scale (mul3 a b c ⟨7,6,14⟩) case2Inverse924) (
  Nat.add (scale (mul3 a b c ⟨9,6,14⟩) case2Inverse925) (
  Nat.add (scale (mul3 a b c ⟨1,8,14⟩) case2Inverse926) (
  Nat.add (scale (mul3 a b c ⟨3,8,14⟩) case2Inverse927) (
  Nat.add (scale (mul3 a b c ⟨5,8,14⟩) case2Inverse928) (
  Nat.add (scale (mul3 a b c ⟨1,10,14⟩) case2Inverse929) (
  Nat.add (scale (mul3 a b c ⟨3,10,14⟩) case2Inverse930) (
  Nat.add (scale (mul3 a b c ⟨1,0,15⟩) case2Inverse931) (
  Nat.add (scale (mul3 a b c ⟨3,0,15⟩) case2Inverse932) (
  Nat.add (scale (mul3 a b c ⟨5,0,15⟩) case2Inverse933) (
  Nat.add (scale (mul3 a b c ⟨7,0,15⟩) case2Inverse934) (
  Nat.add (scale (mul3 a b c ⟨9,0,15⟩) case2Inverse935) (
  Nat.add (scale (mul3 a b c ⟨11,0,15⟩) case2Inverse936) (
  Nat.add (scale (mul3 a b c ⟨13,0,15⟩) case2Inverse937) (
  Nat.add (scale (mul3 a b c ⟨15,0,15⟩) case2Inverse938) (
  Nat.add (scale (mul3 a b c ⟨17,0,15⟩) case2Inverse939) (
  Nat.add (scale (mul3 a b c ⟨1,2,15⟩) case2Inverse940) (
  Nat.add (scale (mul3 a b c ⟨3,2,15⟩) case2Inverse941) (
  Nat.add (scale (mul3 a b c ⟨5,2,15⟩) case2Inverse942) (
  Nat.add (scale (mul3 a b c ⟨7,2,15⟩) case2Inverse943) (
  Nat.add (scale (mul3 a b c ⟨9,2,15⟩) case2Inverse944) (
  Nat.add (scale (mul3 a b c ⟨11,2,15⟩) case2Inverse945) (
  Nat.add (scale (mul3 a b c ⟨13,2,15⟩) case2Inverse946) (
  Nat.add (scale (mul3 a b c ⟨1,4,15⟩) case2Inverse947) (
  Nat.add (scale (mul3 a b c ⟨3,4,15⟩) case2Inverse948) (
  Nat.add (scale (mul3 a b c ⟨5,4,15⟩) case2Inverse949) (
  Nat.add (scale (mul3 a b c ⟨7,4,15⟩) case2Inverse950) (
  Nat.add (scale (mul3 a b c ⟨9,4,15⟩) case2Inverse951) (
  Nat.add (scale (mul3 a b c ⟨11,4,15⟩) case2Inverse952) (
  Nat.add (scale (mul3 a b c ⟨1,6,15⟩) case2Inverse953) (
  Nat.add (scale (mul3 a b c ⟨3,6,15⟩) case2Inverse954) (
  Nat.add (scale (mul3 a b c ⟨5,6,15⟩) case2Inverse955) (
  Nat.add (scale (mul3 a b c ⟨7,6,15⟩) case2Inverse956) (
  Nat.add (scale (mul3 a b c ⟨1,8,15⟩) case2Inverse957) (
  Nat.add (scale (mul3 a b c ⟨3,8,15⟩) case2Inverse958) (
  Nat.add (scale (mul3 a b c ⟨5,8,15⟩) case2Inverse959) (
    case2Dot960 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case2Dot864 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨7,0,13⟩) case2Inverse864) (
  Nat.add (scale (mul3 a b c ⟨9,0,13⟩) case2Inverse865) (
  Nat.add (scale (mul3 a b c ⟨11,0,13⟩) case2Inverse866) (
  Nat.add (scale (mul3 a b c ⟨13,0,13⟩) case2Inverse867) (
  Nat.add (scale (mul3 a b c ⟨15,0,13⟩) case2Inverse868) (
  Nat.add (scale (mul3 a b c ⟨17,0,13⟩) case2Inverse869) (
  Nat.add (scale (mul3 a b c ⟨19,0,13⟩) case2Inverse870) (
  Nat.add (scale (mul3 a b c ⟨1,2,13⟩) case2Inverse871) (
  Nat.add (scale (mul3 a b c ⟨3,2,13⟩) case2Inverse872) (
  Nat.add (scale (mul3 a b c ⟨5,2,13⟩) case2Inverse873) (
  Nat.add (scale (mul3 a b c ⟨7,2,13⟩) case2Inverse874) (
  Nat.add (scale (mul3 a b c ⟨9,2,13⟩) case2Inverse875) (
  Nat.add (scale (mul3 a b c ⟨11,2,13⟩) case2Inverse876) (
  Nat.add (scale (mul3 a b c ⟨13,2,13⟩) case2Inverse877) (
  Nat.add (scale (mul3 a b c ⟨15,2,13⟩) case2Inverse878) (
  Nat.add (scale (mul3 a b c ⟨1,4,13⟩) case2Inverse879) (
  Nat.add (scale (mul3 a b c ⟨3,4,13⟩) case2Inverse880) (
  Nat.add (scale (mul3 a b c ⟨5,4,13⟩) case2Inverse881) (
  Nat.add (scale (mul3 a b c ⟨7,4,13⟩) case2Inverse882) (
  Nat.add (scale (mul3 a b c ⟨9,4,13⟩) case2Inverse883) (
  Nat.add (scale (mul3 a b c ⟨11,4,13⟩) case2Inverse884) (
  Nat.add (scale (mul3 a b c ⟨13,4,13⟩) case2Inverse885) (
  Nat.add (scale (mul3 a b c ⟨1,6,13⟩) case2Inverse886) (
  Nat.add (scale (mul3 a b c ⟨3,6,13⟩) case2Inverse887) (
  Nat.add (scale (mul3 a b c ⟨5,6,13⟩) case2Inverse888) (
  Nat.add (scale (mul3 a b c ⟨7,6,13⟩) case2Inverse889) (
  Nat.add (scale (mul3 a b c ⟨9,6,13⟩) case2Inverse890) (
  Nat.add (scale (mul3 a b c ⟨1,8,13⟩) case2Inverse891) (
  Nat.add (scale (mul3 a b c ⟨3,8,13⟩) case2Inverse892) (
  Nat.add (scale (mul3 a b c ⟨5,8,13⟩) case2Inverse893) (
  Nat.add (scale (mul3 a b c ⟨7,8,13⟩) case2Inverse894) (
  Nat.add (scale (mul3 a b c ⟨1,10,13⟩) case2Inverse895) (
  Nat.add (scale (mul3 a b c ⟨3,10,13⟩) case2Inverse896) (
  Nat.add (scale (mul3 a b c ⟨1,12,13⟩) case2Inverse897) (
  Nat.add (scale (mul3 a b c ⟨1,0,14⟩) case2Inverse898) (
  Nat.add (scale (mul3 a b c ⟨3,0,14⟩) case2Inverse899) (
  Nat.add (scale (mul3 a b c ⟨5,0,14⟩) case2Inverse900) (
  Nat.add (scale (mul3 a b c ⟨7,0,14⟩) case2Inverse901) (
  Nat.add (scale (mul3 a b c ⟨9,0,14⟩) case2Inverse902) (
  Nat.add (scale (mul3 a b c ⟨11,0,14⟩) case2Inverse903) (
  Nat.add (scale (mul3 a b c ⟨13,0,14⟩) case2Inverse904) (
  Nat.add (scale (mul3 a b c ⟨15,0,14⟩) case2Inverse905) (
  Nat.add (scale (mul3 a b c ⟨17,0,14⟩) case2Inverse906) (
  Nat.add (scale (mul3 a b c ⟨1,2,14⟩) case2Inverse907) (
  Nat.add (scale (mul3 a b c ⟨3,2,14⟩) case2Inverse908) (
  Nat.add (scale (mul3 a b c ⟨5,2,14⟩) case2Inverse909) (
  Nat.add (scale (mul3 a b c ⟨7,2,14⟩) case2Inverse910) (
  Nat.add (scale (mul3 a b c ⟨9,2,14⟩) case2Inverse911) (
    case2Dot912 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case2Dot816 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨1,10,11⟩) case2Inverse816) (
  Nat.add (scale (mul3 a b c ⟨3,10,11⟩) case2Inverse817) (
  Nat.add (scale (mul3 a b c ⟨5,10,11⟩) case2Inverse818) (
  Nat.add (scale (mul3 a b c ⟨1,12,11⟩) case2Inverse819) (
  Nat.add (scale (mul3 a b c ⟨3,12,11⟩) case2Inverse820) (
  Nat.add (scale (mul3 a b c ⟨1,0,12⟩) case2Inverse821) (
  Nat.add (scale (mul3 a b c ⟨3,0,12⟩) case2Inverse822) (
  Nat.add (scale (mul3 a b c ⟨5,0,12⟩) case2Inverse823) (
  Nat.add (scale (mul3 a b c ⟨7,0,12⟩) case2Inverse824) (
  Nat.add (scale (mul3 a b c ⟨9,0,12⟩) case2Inverse825) (
  Nat.add (scale (mul3 a b c ⟨11,0,12⟩) case2Inverse826) (
  Nat.add (scale (mul3 a b c ⟨13,0,12⟩) case2Inverse827) (
  Nat.add (scale (mul3 a b c ⟨15,0,12⟩) case2Inverse828) (
  Nat.add (scale (mul3 a b c ⟨17,0,12⟩) case2Inverse829) (
  Nat.add (scale (mul3 a b c ⟨19,0,12⟩) case2Inverse830) (
  Nat.add (scale (mul3 a b c ⟨1,2,12⟩) case2Inverse831) (
  Nat.add (scale (mul3 a b c ⟨3,2,12⟩) case2Inverse832) (
  Nat.add (scale (mul3 a b c ⟨5,2,12⟩) case2Inverse833) (
  Nat.add (scale (mul3 a b c ⟨7,2,12⟩) case2Inverse834) (
  Nat.add (scale (mul3 a b c ⟨9,2,12⟩) case2Inverse835) (
  Nat.add (scale (mul3 a b c ⟨11,2,12⟩) case2Inverse836) (
  Nat.add (scale (mul3 a b c ⟨13,2,12⟩) case2Inverse837) (
  Nat.add (scale (mul3 a b c ⟨15,2,12⟩) case2Inverse838) (
  Nat.add (scale (mul3 a b c ⟨17,2,12⟩) case2Inverse839) (
  Nat.add (scale (mul3 a b c ⟨1,4,12⟩) case2Inverse840) (
  Nat.add (scale (mul3 a b c ⟨3,4,12⟩) case2Inverse841) (
  Nat.add (scale (mul3 a b c ⟨5,4,12⟩) case2Inverse842) (
  Nat.add (scale (mul3 a b c ⟨7,4,12⟩) case2Inverse843) (
  Nat.add (scale (mul3 a b c ⟨9,4,12⟩) case2Inverse844) (
  Nat.add (scale (mul3 a b c ⟨11,4,12⟩) case2Inverse845) (
  Nat.add (scale (mul3 a b c ⟨13,4,12⟩) case2Inverse846) (
  Nat.add (scale (mul3 a b c ⟨1,6,12⟩) case2Inverse847) (
  Nat.add (scale (mul3 a b c ⟨3,6,12⟩) case2Inverse848) (
  Nat.add (scale (mul3 a b c ⟨5,6,12⟩) case2Inverse849) (
  Nat.add (scale (mul3 a b c ⟨7,6,12⟩) case2Inverse850) (
  Nat.add (scale (mul3 a b c ⟨9,6,12⟩) case2Inverse851) (
  Nat.add (scale (mul3 a b c ⟨11,6,12⟩) case2Inverse852) (
  Nat.add (scale (mul3 a b c ⟨1,8,12⟩) case2Inverse853) (
  Nat.add (scale (mul3 a b c ⟨3,8,12⟩) case2Inverse854) (
  Nat.add (scale (mul3 a b c ⟨5,8,12⟩) case2Inverse855) (
  Nat.add (scale (mul3 a b c ⟨7,8,12⟩) case2Inverse856) (
  Nat.add (scale (mul3 a b c ⟨1,10,12⟩) case2Inverse857) (
  Nat.add (scale (mul3 a b c ⟨3,10,12⟩) case2Inverse858) (
  Nat.add (scale (mul3 a b c ⟨5,10,12⟩) case2Inverse859) (
  Nat.add (scale (mul3 a b c ⟨1,12,12⟩) case2Inverse860) (
  Nat.add (scale (mul3 a b c ⟨1,0,13⟩) case2Inverse861) (
  Nat.add (scale (mul3 a b c ⟨3,0,13⟩) case2Inverse862) (
  Nat.add (scale (mul3 a b c ⟨5,0,13⟩) case2Inverse863) (
    case2Dot864 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case2Dot768 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨7,8,10⟩) case2Inverse768) (
  Nat.add (scale (mul3 a b c ⟨9,8,10⟩) case2Inverse769) (
  Nat.add (scale (mul3 a b c ⟨1,10,10⟩) case2Inverse770) (
  Nat.add (scale (mul3 a b c ⟨3,10,10⟩) case2Inverse771) (
  Nat.add (scale (mul3 a b c ⟨5,10,10⟩) case2Inverse772) (
  Nat.add (scale (mul3 a b c ⟨7,10,10⟩) case2Inverse773) (
  Nat.add (scale (mul3 a b c ⟨1,12,10⟩) case2Inverse774) (
  Nat.add (scale (mul3 a b c ⟨3,12,10⟩) case2Inverse775) (
  Nat.add (scale (mul3 a b c ⟨1,14,10⟩) case2Inverse776) (
  Nat.add (scale (mul3 a b c ⟨1,0,11⟩) case2Inverse777) (
  Nat.add (scale (mul3 a b c ⟨3,0,11⟩) case2Inverse778) (
  Nat.add (scale (mul3 a b c ⟨5,0,11⟩) case2Inverse779) (
  Nat.add (scale (mul3 a b c ⟨7,0,11⟩) case2Inverse780) (
  Nat.add (scale (mul3 a b c ⟨9,0,11⟩) case2Inverse781) (
  Nat.add (scale (mul3 a b c ⟨11,0,11⟩) case2Inverse782) (
  Nat.add (scale (mul3 a b c ⟨13,0,11⟩) case2Inverse783) (
  Nat.add (scale (mul3 a b c ⟨15,0,11⟩) case2Inverse784) (
  Nat.add (scale (mul3 a b c ⟨17,0,11⟩) case2Inverse785) (
  Nat.add (scale (mul3 a b c ⟨19,0,11⟩) case2Inverse786) (
  Nat.add (scale (mul3 a b c ⟨21,0,11⟩) case2Inverse787) (
  Nat.add (scale (mul3 a b c ⟨1,2,11⟩) case2Inverse788) (
  Nat.add (scale (mul3 a b c ⟨3,2,11⟩) case2Inverse789) (
  Nat.add (scale (mul3 a b c ⟨5,2,11⟩) case2Inverse790) (
  Nat.add (scale (mul3 a b c ⟨7,2,11⟩) case2Inverse791) (
  Nat.add (scale (mul3 a b c ⟨9,2,11⟩) case2Inverse792) (
  Nat.add (scale (mul3 a b c ⟨11,2,11⟩) case2Inverse793) (
  Nat.add (scale (mul3 a b c ⟨13,2,11⟩) case2Inverse794) (
  Nat.add (scale (mul3 a b c ⟨15,2,11⟩) case2Inverse795) (
  Nat.add (scale (mul3 a b c ⟨17,2,11⟩) case2Inverse796) (
  Nat.add (scale (mul3 a b c ⟨1,4,11⟩) case2Inverse797) (
  Nat.add (scale (mul3 a b c ⟨3,4,11⟩) case2Inverse798) (
  Nat.add (scale (mul3 a b c ⟨5,4,11⟩) case2Inverse799) (
  Nat.add (scale (mul3 a b c ⟨7,4,11⟩) case2Inverse800) (
  Nat.add (scale (mul3 a b c ⟨9,4,11⟩) case2Inverse801) (
  Nat.add (scale (mul3 a b c ⟨11,4,11⟩) case2Inverse802) (
  Nat.add (scale (mul3 a b c ⟨13,4,11⟩) case2Inverse803) (
  Nat.add (scale (mul3 a b c ⟨15,4,11⟩) case2Inverse804) (
  Nat.add (scale (mul3 a b c ⟨1,6,11⟩) case2Inverse805) (
  Nat.add (scale (mul3 a b c ⟨3,6,11⟩) case2Inverse806) (
  Nat.add (scale (mul3 a b c ⟨5,6,11⟩) case2Inverse807) (
  Nat.add (scale (mul3 a b c ⟨7,6,11⟩) case2Inverse808) (
  Nat.add (scale (mul3 a b c ⟨9,6,11⟩) case2Inverse809) (
  Nat.add (scale (mul3 a b c ⟨11,6,11⟩) case2Inverse810) (
  Nat.add (scale (mul3 a b c ⟨1,8,11⟩) case2Inverse811) (
  Nat.add (scale (mul3 a b c ⟨3,8,11⟩) case2Inverse812) (
  Nat.add (scale (mul3 a b c ⟨5,8,11⟩) case2Inverse813) (
  Nat.add (scale (mul3 a b c ⟨7,8,11⟩) case2Inverse814) (
  Nat.add (scale (mul3 a b c ⟨9,8,11⟩) case2Inverse815) (
    case2Dot816 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case2Dot720 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨11,8,9⟩) case2Inverse720) (
  Nat.add (scale (mul3 a b c ⟨1,10,9⟩) case2Inverse721) (
  Nat.add (scale (mul3 a b c ⟨3,10,9⟩) case2Inverse722) (
  Nat.add (scale (mul3 a b c ⟨5,10,9⟩) case2Inverse723) (
  Nat.add (scale (mul3 a b c ⟨7,10,9⟩) case2Inverse724) (
  Nat.add (scale (mul3 a b c ⟨1,12,9⟩) case2Inverse725) (
  Nat.add (scale (mul3 a b c ⟨3,12,9⟩) case2Inverse726) (
  Nat.add (scale (mul3 a b c ⟨5,12,9⟩) case2Inverse727) (
  Nat.add (scale (mul3 a b c ⟨1,14,9⟩) case2Inverse728) (
  Nat.add (scale (mul3 a b c ⟨1,0,10⟩) case2Inverse729) (
  Nat.add (scale (mul3 a b c ⟨3,0,10⟩) case2Inverse730) (
  Nat.add (scale (mul3 a b c ⟨5,0,10⟩) case2Inverse731) (
  Nat.add (scale (mul3 a b c ⟨7,0,10⟩) case2Inverse732) (
  Nat.add (scale (mul3 a b c ⟨9,0,10⟩) case2Inverse733) (
  Nat.add (scale (mul3 a b c ⟨11,0,10⟩) case2Inverse734) (
  Nat.add (scale (mul3 a b c ⟨13,0,10⟩) case2Inverse735) (
  Nat.add (scale (mul3 a b c ⟨15,0,10⟩) case2Inverse736) (
  Nat.add (scale (mul3 a b c ⟨17,0,10⟩) case2Inverse737) (
  Nat.add (scale (mul3 a b c ⟨19,0,10⟩) case2Inverse738) (
  Nat.add (scale (mul3 a b c ⟨21,0,10⟩) case2Inverse739) (
  Nat.add (scale (mul3 a b c ⟨1,2,10⟩) case2Inverse740) (
  Nat.add (scale (mul3 a b c ⟨3,2,10⟩) case2Inverse741) (
  Nat.add (scale (mul3 a b c ⟨5,2,10⟩) case2Inverse742) (
  Nat.add (scale (mul3 a b c ⟨7,2,10⟩) case2Inverse743) (
  Nat.add (scale (mul3 a b c ⟨9,2,10⟩) case2Inverse744) (
  Nat.add (scale (mul3 a b c ⟨11,2,10⟩) case2Inverse745) (
  Nat.add (scale (mul3 a b c ⟨13,2,10⟩) case2Inverse746) (
  Nat.add (scale (mul3 a b c ⟨15,2,10⟩) case2Inverse747) (
  Nat.add (scale (mul3 a b c ⟨17,2,10⟩) case2Inverse748) (
  Nat.add (scale (mul3 a b c ⟨19,2,10⟩) case2Inverse749) (
  Nat.add (scale (mul3 a b c ⟨1,4,10⟩) case2Inverse750) (
  Nat.add (scale (mul3 a b c ⟨3,4,10⟩) case2Inverse751) (
  Nat.add (scale (mul3 a b c ⟨5,4,10⟩) case2Inverse752) (
  Nat.add (scale (mul3 a b c ⟨7,4,10⟩) case2Inverse753) (
  Nat.add (scale (mul3 a b c ⟨9,4,10⟩) case2Inverse754) (
  Nat.add (scale (mul3 a b c ⟨11,4,10⟩) case2Inverse755) (
  Nat.add (scale (mul3 a b c ⟨13,4,10⟩) case2Inverse756) (
  Nat.add (scale (mul3 a b c ⟨15,4,10⟩) case2Inverse757) (
  Nat.add (scale (mul3 a b c ⟨1,6,10⟩) case2Inverse758) (
  Nat.add (scale (mul3 a b c ⟨3,6,10⟩) case2Inverse759) (
  Nat.add (scale (mul3 a b c ⟨5,6,10⟩) case2Inverse760) (
  Nat.add (scale (mul3 a b c ⟨7,6,10⟩) case2Inverse761) (
  Nat.add (scale (mul3 a b c ⟨9,6,10⟩) case2Inverse762) (
  Nat.add (scale (mul3 a b c ⟨11,6,10⟩) case2Inverse763) (
  Nat.add (scale (mul3 a b c ⟨13,6,10⟩) case2Inverse764) (
  Nat.add (scale (mul3 a b c ⟨1,8,10⟩) case2Inverse765) (
  Nat.add (scale (mul3 a b c ⟨3,8,10⟩) case2Inverse766) (
  Nat.add (scale (mul3 a b c ⟨5,8,10⟩) case2Inverse767) (
    case2Dot768 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case2Dot672 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨1,12,8⟩) case2Inverse672) (
  Nat.add (scale (mul3 a b c ⟨3,12,8⟩) case2Inverse673) (
  Nat.add (scale (mul3 a b c ⟨5,12,8⟩) case2Inverse674) (
  Nat.add (scale (mul3 a b c ⟨1,14,8⟩) case2Inverse675) (
  Nat.add (scale (mul3 a b c ⟨3,14,8⟩) case2Inverse676) (
  Nat.add (scale (mul3 a b c ⟨1,0,9⟩) case2Inverse677) (
  Nat.add (scale (mul3 a b c ⟨3,0,9⟩) case2Inverse678) (
  Nat.add (scale (mul3 a b c ⟨5,0,9⟩) case2Inverse679) (
  Nat.add (scale (mul3 a b c ⟨7,0,9⟩) case2Inverse680) (
  Nat.add (scale (mul3 a b c ⟨9,0,9⟩) case2Inverse681) (
  Nat.add (scale (mul3 a b c ⟨11,0,9⟩) case2Inverse682) (
  Nat.add (scale (mul3 a b c ⟨13,0,9⟩) case2Inverse683) (
  Nat.add (scale (mul3 a b c ⟨15,0,9⟩) case2Inverse684) (
  Nat.add (scale (mul3 a b c ⟨17,0,9⟩) case2Inverse685) (
  Nat.add (scale (mul3 a b c ⟨19,0,9⟩) case2Inverse686) (
  Nat.add (scale (mul3 a b c ⟨21,0,9⟩) case2Inverse687) (
  Nat.add (scale (mul3 a b c ⟨23,0,9⟩) case2Inverse688) (
  Nat.add (scale (mul3 a b c ⟨1,2,9⟩) case2Inverse689) (
  Nat.add (scale (mul3 a b c ⟨3,2,9⟩) case2Inverse690) (
  Nat.add (scale (mul3 a b c ⟨5,2,9⟩) case2Inverse691) (
  Nat.add (scale (mul3 a b c ⟨7,2,9⟩) case2Inverse692) (
  Nat.add (scale (mul3 a b c ⟨9,2,9⟩) case2Inverse693) (
  Nat.add (scale (mul3 a b c ⟨11,2,9⟩) case2Inverse694) (
  Nat.add (scale (mul3 a b c ⟨13,2,9⟩) case2Inverse695) (
  Nat.add (scale (mul3 a b c ⟨15,2,9⟩) case2Inverse696) (
  Nat.add (scale (mul3 a b c ⟨17,2,9⟩) case2Inverse697) (
  Nat.add (scale (mul3 a b c ⟨19,2,9⟩) case2Inverse698) (
  Nat.add (scale (mul3 a b c ⟨1,4,9⟩) case2Inverse699) (
  Nat.add (scale (mul3 a b c ⟨3,4,9⟩) case2Inverse700) (
  Nat.add (scale (mul3 a b c ⟨5,4,9⟩) case2Inverse701) (
  Nat.add (scale (mul3 a b c ⟨7,4,9⟩) case2Inverse702) (
  Nat.add (scale (mul3 a b c ⟨9,4,9⟩) case2Inverse703) (
  Nat.add (scale (mul3 a b c ⟨11,4,9⟩) case2Inverse704) (
  Nat.add (scale (mul3 a b c ⟨13,4,9⟩) case2Inverse705) (
  Nat.add (scale (mul3 a b c ⟨15,4,9⟩) case2Inverse706) (
  Nat.add (scale (mul3 a b c ⟨17,4,9⟩) case2Inverse707) (
  Nat.add (scale (mul3 a b c ⟨1,6,9⟩) case2Inverse708) (
  Nat.add (scale (mul3 a b c ⟨3,6,9⟩) case2Inverse709) (
  Nat.add (scale (mul3 a b c ⟨5,6,9⟩) case2Inverse710) (
  Nat.add (scale (mul3 a b c ⟨7,6,9⟩) case2Inverse711) (
  Nat.add (scale (mul3 a b c ⟨9,6,9⟩) case2Inverse712) (
  Nat.add (scale (mul3 a b c ⟨11,6,9⟩) case2Inverse713) (
  Nat.add (scale (mul3 a b c ⟨13,6,9⟩) case2Inverse714) (
  Nat.add (scale (mul3 a b c ⟨1,8,9⟩) case2Inverse715) (
  Nat.add (scale (mul3 a b c ⟨3,8,9⟩) case2Inverse716) (
  Nat.add (scale (mul3 a b c ⟨5,8,9⟩) case2Inverse717) (
  Nat.add (scale (mul3 a b c ⟨7,8,9⟩) case2Inverse718) (
  Nat.add (scale (mul3 a b c ⟨9,8,9⟩) case2Inverse719) (
    case2Dot720 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case2Dot624 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨7,0,8⟩) case2Inverse624) (
  Nat.add (scale (mul3 a b c ⟨9,0,8⟩) case2Inverse625) (
  Nat.add (scale (mul3 a b c ⟨11,0,8⟩) case2Inverse626) (
  Nat.add (scale (mul3 a b c ⟨13,0,8⟩) case2Inverse627) (
  Nat.add (scale (mul3 a b c ⟨15,0,8⟩) case2Inverse628) (
  Nat.add (scale (mul3 a b c ⟨17,0,8⟩) case2Inverse629) (
  Nat.add (scale (mul3 a b c ⟨19,0,8⟩) case2Inverse630) (
  Nat.add (scale (mul3 a b c ⟨21,0,8⟩) case2Inverse631) (
  Nat.add (scale (mul3 a b c ⟨23,0,8⟩) case2Inverse632) (
  Nat.add (scale (mul3 a b c ⟨1,2,8⟩) case2Inverse633) (
  Nat.add (scale (mul3 a b c ⟨3,2,8⟩) case2Inverse634) (
  Nat.add (scale (mul3 a b c ⟨5,2,8⟩) case2Inverse635) (
  Nat.add (scale (mul3 a b c ⟨7,2,8⟩) case2Inverse636) (
  Nat.add (scale (mul3 a b c ⟨9,2,8⟩) case2Inverse637) (
  Nat.add (scale (mul3 a b c ⟨11,2,8⟩) case2Inverse638) (
  Nat.add (scale (mul3 a b c ⟨13,2,8⟩) case2Inverse639) (
  Nat.add (scale (mul3 a b c ⟨15,2,8⟩) case2Inverse640) (
  Nat.add (scale (mul3 a b c ⟨17,2,8⟩) case2Inverse641) (
  Nat.add (scale (mul3 a b c ⟨19,2,8⟩) case2Inverse642) (
  Nat.add (scale (mul3 a b c ⟨21,2,8⟩) case2Inverse643) (
  Nat.add (scale (mul3 a b c ⟨1,4,8⟩) case2Inverse644) (
  Nat.add (scale (mul3 a b c ⟨3,4,8⟩) case2Inverse645) (
  Nat.add (scale (mul3 a b c ⟨5,4,8⟩) case2Inverse646) (
  Nat.add (scale (mul3 a b c ⟨7,4,8⟩) case2Inverse647) (
  Nat.add (scale (mul3 a b c ⟨9,4,8⟩) case2Inverse648) (
  Nat.add (scale (mul3 a b c ⟨11,4,8⟩) case2Inverse649) (
  Nat.add (scale (mul3 a b c ⟨13,4,8⟩) case2Inverse650) (
  Nat.add (scale (mul3 a b c ⟨15,4,8⟩) case2Inverse651) (
  Nat.add (scale (mul3 a b c ⟨17,4,8⟩) case2Inverse652) (
  Nat.add (scale (mul3 a b c ⟨1,6,8⟩) case2Inverse653) (
  Nat.add (scale (mul3 a b c ⟨3,6,8⟩) case2Inverse654) (
  Nat.add (scale (mul3 a b c ⟨5,6,8⟩) case2Inverse655) (
  Nat.add (scale (mul3 a b c ⟨7,6,8⟩) case2Inverse656) (
  Nat.add (scale (mul3 a b c ⟨9,6,8⟩) case2Inverse657) (
  Nat.add (scale (mul3 a b c ⟨11,6,8⟩) case2Inverse658) (
  Nat.add (scale (mul3 a b c ⟨13,6,8⟩) case2Inverse659) (
  Nat.add (scale (mul3 a b c ⟨15,6,8⟩) case2Inverse660) (
  Nat.add (scale (mul3 a b c ⟨1,8,8⟩) case2Inverse661) (
  Nat.add (scale (mul3 a b c ⟨3,8,8⟩) case2Inverse662) (
  Nat.add (scale (mul3 a b c ⟨5,8,8⟩) case2Inverse663) (
  Nat.add (scale (mul3 a b c ⟨7,8,8⟩) case2Inverse664) (
  Nat.add (scale (mul3 a b c ⟨9,8,8⟩) case2Inverse665) (
  Nat.add (scale (mul3 a b c ⟨11,8,8⟩) case2Inverse666) (
  Nat.add (scale (mul3 a b c ⟨1,10,8⟩) case2Inverse667) (
  Nat.add (scale (mul3 a b c ⟨3,10,8⟩) case2Inverse668) (
  Nat.add (scale (mul3 a b c ⟨5,10,8⟩) case2Inverse669) (
  Nat.add (scale (mul3 a b c ⟨7,10,8⟩) case2Inverse670) (
  Nat.add (scale (mul3 a b c ⟨9,10,8⟩) case2Inverse671) (
    case2Dot672 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case2Dot576 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨7,2,7⟩) case2Inverse576) (
  Nat.add (scale (mul3 a b c ⟨9,2,7⟩) case2Inverse577) (
  Nat.add (scale (mul3 a b c ⟨11,2,7⟩) case2Inverse578) (
  Nat.add (scale (mul3 a b c ⟨13,2,7⟩) case2Inverse579) (
  Nat.add (scale (mul3 a b c ⟨15,2,7⟩) case2Inverse580) (
  Nat.add (scale (mul3 a b c ⟨17,2,7⟩) case2Inverse581) (
  Nat.add (scale (mul3 a b c ⟨19,2,7⟩) case2Inverse582) (
  Nat.add (scale (mul3 a b c ⟨21,2,7⟩) case2Inverse583) (
  Nat.add (scale (mul3 a b c ⟨1,4,7⟩) case2Inverse584) (
  Nat.add (scale (mul3 a b c ⟨3,4,7⟩) case2Inverse585) (
  Nat.add (scale (mul3 a b c ⟨5,4,7⟩) case2Inverse586) (
  Nat.add (scale (mul3 a b c ⟨7,4,7⟩) case2Inverse587) (
  Nat.add (scale (mul3 a b c ⟨9,4,7⟩) case2Inverse588) (
  Nat.add (scale (mul3 a b c ⟨11,4,7⟩) case2Inverse589) (
  Nat.add (scale (mul3 a b c ⟨13,4,7⟩) case2Inverse590) (
  Nat.add (scale (mul3 a b c ⟨15,4,7⟩) case2Inverse591) (
  Nat.add (scale (mul3 a b c ⟨17,4,7⟩) case2Inverse592) (
  Nat.add (scale (mul3 a b c ⟨19,4,7⟩) case2Inverse593) (
  Nat.add (scale (mul3 a b c ⟨1,6,7⟩) case2Inverse594) (
  Nat.add (scale (mul3 a b c ⟨3,6,7⟩) case2Inverse595) (
  Nat.add (scale (mul3 a b c ⟨5,6,7⟩) case2Inverse596) (
  Nat.add (scale (mul3 a b c ⟨7,6,7⟩) case2Inverse597) (
  Nat.add (scale (mul3 a b c ⟨9,6,7⟩) case2Inverse598) (
  Nat.add (scale (mul3 a b c ⟨11,6,7⟩) case2Inverse599) (
  Nat.add (scale (mul3 a b c ⟨13,6,7⟩) case2Inverse600) (
  Nat.add (scale (mul3 a b c ⟨15,6,7⟩) case2Inverse601) (
  Nat.add (scale (mul3 a b c ⟨1,8,7⟩) case2Inverse602) (
  Nat.add (scale (mul3 a b c ⟨3,8,7⟩) case2Inverse603) (
  Nat.add (scale (mul3 a b c ⟨5,8,7⟩) case2Inverse604) (
  Nat.add (scale (mul3 a b c ⟨7,8,7⟩) case2Inverse605) (
  Nat.add (scale (mul3 a b c ⟨9,8,7⟩) case2Inverse606) (
  Nat.add (scale (mul3 a b c ⟨11,8,7⟩) case2Inverse607) (
  Nat.add (scale (mul3 a b c ⟨13,8,7⟩) case2Inverse608) (
  Nat.add (scale (mul3 a b c ⟨1,10,7⟩) case2Inverse609) (
  Nat.add (scale (mul3 a b c ⟨3,10,7⟩) case2Inverse610) (
  Nat.add (scale (mul3 a b c ⟨5,10,7⟩) case2Inverse611) (
  Nat.add (scale (mul3 a b c ⟨7,10,7⟩) case2Inverse612) (
  Nat.add (scale (mul3 a b c ⟨9,10,7⟩) case2Inverse613) (
  Nat.add (scale (mul3 a b c ⟨1,12,7⟩) case2Inverse614) (
  Nat.add (scale (mul3 a b c ⟨3,12,7⟩) case2Inverse615) (
  Nat.add (scale (mul3 a b c ⟨5,12,7⟩) case2Inverse616) (
  Nat.add (scale (mul3 a b c ⟨7,12,7⟩) case2Inverse617) (
  Nat.add (scale (mul3 a b c ⟨1,14,7⟩) case2Inverse618) (
  Nat.add (scale (mul3 a b c ⟨3,14,7⟩) case2Inverse619) (
  Nat.add (scale (mul3 a b c ⟨1,16,7⟩) case2Inverse620) (
  Nat.add (scale (mul3 a b c ⟨1,0,8⟩) case2Inverse621) (
  Nat.add (scale (mul3 a b c ⟨3,0,8⟩) case2Inverse622) (
  Nat.add (scale (mul3 a b c ⟨5,0,8⟩) case2Inverse623) (
    case2Dot624 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case2Dot528 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨17,4,6⟩) case2Inverse528) (
  Nat.add (scale (mul3 a b c ⟨19,4,6⟩) case2Inverse529) (
  Nat.add (scale (mul3 a b c ⟨1,6,6⟩) case2Inverse530) (
  Nat.add (scale (mul3 a b c ⟨3,6,6⟩) case2Inverse531) (
  Nat.add (scale (mul3 a b c ⟨5,6,6⟩) case2Inverse532) (
  Nat.add (scale (mul3 a b c ⟨7,6,6⟩) case2Inverse533) (
  Nat.add (scale (mul3 a b c ⟨9,6,6⟩) case2Inverse534) (
  Nat.add (scale (mul3 a b c ⟨11,6,6⟩) case2Inverse535) (
  Nat.add (scale (mul3 a b c ⟨13,6,6⟩) case2Inverse536) (
  Nat.add (scale (mul3 a b c ⟨15,6,6⟩) case2Inverse537) (
  Nat.add (scale (mul3 a b c ⟨17,6,6⟩) case2Inverse538) (
  Nat.add (scale (mul3 a b c ⟨1,8,6⟩) case2Inverse539) (
  Nat.add (scale (mul3 a b c ⟨3,8,6⟩) case2Inverse540) (
  Nat.add (scale (mul3 a b c ⟨5,8,6⟩) case2Inverse541) (
  Nat.add (scale (mul3 a b c ⟨7,8,6⟩) case2Inverse542) (
  Nat.add (scale (mul3 a b c ⟨9,8,6⟩) case2Inverse543) (
  Nat.add (scale (mul3 a b c ⟨11,8,6⟩) case2Inverse544) (
  Nat.add (scale (mul3 a b c ⟨13,8,6⟩) case2Inverse545) (
  Nat.add (scale (mul3 a b c ⟨1,10,6⟩) case2Inverse546) (
  Nat.add (scale (mul3 a b c ⟨3,10,6⟩) case2Inverse547) (
  Nat.add (scale (mul3 a b c ⟨5,10,6⟩) case2Inverse548) (
  Nat.add (scale (mul3 a b c ⟨7,10,6⟩) case2Inverse549) (
  Nat.add (scale (mul3 a b c ⟨9,10,6⟩) case2Inverse550) (
  Nat.add (scale (mul3 a b c ⟨11,10,6⟩) case2Inverse551) (
  Nat.add (scale (mul3 a b c ⟨1,12,6⟩) case2Inverse552) (
  Nat.add (scale (mul3 a b c ⟨3,12,6⟩) case2Inverse553) (
  Nat.add (scale (mul3 a b c ⟨5,12,6⟩) case2Inverse554) (
  Nat.add (scale (mul3 a b c ⟨7,12,6⟩) case2Inverse555) (
  Nat.add (scale (mul3 a b c ⟨1,14,6⟩) case2Inverse556) (
  Nat.add (scale (mul3 a b c ⟨3,14,6⟩) case2Inverse557) (
  Nat.add (scale (mul3 a b c ⟨5,14,6⟩) case2Inverse558) (
  Nat.add (scale (mul3 a b c ⟨1,16,6⟩) case2Inverse559) (
  Nat.add (scale (mul3 a b c ⟨1,0,7⟩) case2Inverse560) (
  Nat.add (scale (mul3 a b c ⟨3,0,7⟩) case2Inverse561) (
  Nat.add (scale (mul3 a b c ⟨5,0,7⟩) case2Inverse562) (
  Nat.add (scale (mul3 a b c ⟨7,0,7⟩) case2Inverse563) (
  Nat.add (scale (mul3 a b c ⟨9,0,7⟩) case2Inverse564) (
  Nat.add (scale (mul3 a b c ⟨11,0,7⟩) case2Inverse565) (
  Nat.add (scale (mul3 a b c ⟨13,0,7⟩) case2Inverse566) (
  Nat.add (scale (mul3 a b c ⟨15,0,7⟩) case2Inverse567) (
  Nat.add (scale (mul3 a b c ⟨17,0,7⟩) case2Inverse568) (
  Nat.add (scale (mul3 a b c ⟨19,0,7⟩) case2Inverse569) (
  Nat.add (scale (mul3 a b c ⟨21,0,7⟩) case2Inverse570) (
  Nat.add (scale (mul3 a b c ⟨23,0,7⟩) case2Inverse571) (
  Nat.add (scale (mul3 a b c ⟨25,0,7⟩) case2Inverse572) (
  Nat.add (scale (mul3 a b c ⟨1,2,7⟩) case2Inverse573) (
  Nat.add (scale (mul3 a b c ⟨3,2,7⟩) case2Inverse574) (
  Nat.add (scale (mul3 a b c ⟨5,2,7⟩) case2Inverse575) (
    case2Dot576 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case2Dot480 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨3,10,5⟩) case2Inverse480) (
  Nat.add (scale (mul3 a b c ⟨5,10,5⟩) case2Inverse481) (
  Nat.add (scale (mul3 a b c ⟨7,10,5⟩) case2Inverse482) (
  Nat.add (scale (mul3 a b c ⟨9,10,5⟩) case2Inverse483) (
  Nat.add (scale (mul3 a b c ⟨11,10,5⟩) case2Inverse484) (
  Nat.add (scale (mul3 a b c ⟨1,12,5⟩) case2Inverse485) (
  Nat.add (scale (mul3 a b c ⟨3,12,5⟩) case2Inverse486) (
  Nat.add (scale (mul3 a b c ⟨5,12,5⟩) case2Inverse487) (
  Nat.add (scale (mul3 a b c ⟨7,12,5⟩) case2Inverse488) (
  Nat.add (scale (mul3 a b c ⟨9,12,5⟩) case2Inverse489) (
  Nat.add (scale (mul3 a b c ⟨1,14,5⟩) case2Inverse490) (
  Nat.add (scale (mul3 a b c ⟨3,14,5⟩) case2Inverse491) (
  Nat.add (scale (mul3 a b c ⟨5,14,5⟩) case2Inverse492) (
  Nat.add (scale (mul3 a b c ⟨1,16,5⟩) case2Inverse493) (
  Nat.add (scale (mul3 a b c ⟨3,16,5⟩) case2Inverse494) (
  Nat.add (scale (mul3 a b c ⟨1,0,6⟩) case2Inverse495) (
  Nat.add (scale (mul3 a b c ⟨3,0,6⟩) case2Inverse496) (
  Nat.add (scale (mul3 a b c ⟨5,0,6⟩) case2Inverse497) (
  Nat.add (scale (mul3 a b c ⟨7,0,6⟩) case2Inverse498) (
  Nat.add (scale (mul3 a b c ⟨9,0,6⟩) case2Inverse499) (
  Nat.add (scale (mul3 a b c ⟨11,0,6⟩) case2Inverse500) (
  Nat.add (scale (mul3 a b c ⟨13,0,6⟩) case2Inverse501) (
  Nat.add (scale (mul3 a b c ⟨15,0,6⟩) case2Inverse502) (
  Nat.add (scale (mul3 a b c ⟨17,0,6⟩) case2Inverse503) (
  Nat.add (scale (mul3 a b c ⟨19,0,6⟩) case2Inverse504) (
  Nat.add (scale (mul3 a b c ⟨21,0,6⟩) case2Inverse505) (
  Nat.add (scale (mul3 a b c ⟨23,0,6⟩) case2Inverse506) (
  Nat.add (scale (mul3 a b c ⟨25,0,6⟩) case2Inverse507) (
  Nat.add (scale (mul3 a b c ⟨1,2,6⟩) case2Inverse508) (
  Nat.add (scale (mul3 a b c ⟨3,2,6⟩) case2Inverse509) (
  Nat.add (scale (mul3 a b c ⟨5,2,6⟩) case2Inverse510) (
  Nat.add (scale (mul3 a b c ⟨7,2,6⟩) case2Inverse511) (
  Nat.add (scale (mul3 a b c ⟨9,2,6⟩) case2Inverse512) (
  Nat.add (scale (mul3 a b c ⟨11,2,6⟩) case2Inverse513) (
  Nat.add (scale (mul3 a b c ⟨13,2,6⟩) case2Inverse514) (
  Nat.add (scale (mul3 a b c ⟨15,2,6⟩) case2Inverse515) (
  Nat.add (scale (mul3 a b c ⟨17,2,6⟩) case2Inverse516) (
  Nat.add (scale (mul3 a b c ⟨19,2,6⟩) case2Inverse517) (
  Nat.add (scale (mul3 a b c ⟨21,2,6⟩) case2Inverse518) (
  Nat.add (scale (mul3 a b c ⟨23,2,6⟩) case2Inverse519) (
  Nat.add (scale (mul3 a b c ⟨1,4,6⟩) case2Inverse520) (
  Nat.add (scale (mul3 a b c ⟨3,4,6⟩) case2Inverse521) (
  Nat.add (scale (mul3 a b c ⟨5,4,6⟩) case2Inverse522) (
  Nat.add (scale (mul3 a b c ⟨7,4,6⟩) case2Inverse523) (
  Nat.add (scale (mul3 a b c ⟨9,4,6⟩) case2Inverse524) (
  Nat.add (scale (mul3 a b c ⟨11,4,6⟩) case2Inverse525) (
  Nat.add (scale (mul3 a b c ⟨13,4,6⟩) case2Inverse526) (
  Nat.add (scale (mul3 a b c ⟨15,4,6⟩) case2Inverse527) (
    case2Dot528 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case2Dot432 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨15,0,5⟩) case2Inverse432) (
  Nat.add (scale (mul3 a b c ⟨17,0,5⟩) case2Inverse433) (
  Nat.add (scale (mul3 a b c ⟨19,0,5⟩) case2Inverse434) (
  Nat.add (scale (mul3 a b c ⟨21,0,5⟩) case2Inverse435) (
  Nat.add (scale (mul3 a b c ⟨23,0,5⟩) case2Inverse436) (
  Nat.add (scale (mul3 a b c ⟨25,0,5⟩) case2Inverse437) (
  Nat.add (scale (mul3 a b c ⟨27,0,5⟩) case2Inverse438) (
  Nat.add (scale (mul3 a b c ⟨1,2,5⟩) case2Inverse439) (
  Nat.add (scale (mul3 a b c ⟨3,2,5⟩) case2Inverse440) (
  Nat.add (scale (mul3 a b c ⟨5,2,5⟩) case2Inverse441) (
  Nat.add (scale (mul3 a b c ⟨7,2,5⟩) case2Inverse442) (
  Nat.add (scale (mul3 a b c ⟨9,2,5⟩) case2Inverse443) (
  Nat.add (scale (mul3 a b c ⟨11,2,5⟩) case2Inverse444) (
  Nat.add (scale (mul3 a b c ⟨13,2,5⟩) case2Inverse445) (
  Nat.add (scale (mul3 a b c ⟨15,2,5⟩) case2Inverse446) (
  Nat.add (scale (mul3 a b c ⟨17,2,5⟩) case2Inverse447) (
  Nat.add (scale (mul3 a b c ⟨19,2,5⟩) case2Inverse448) (
  Nat.add (scale (mul3 a b c ⟨21,2,5⟩) case2Inverse449) (
  Nat.add (scale (mul3 a b c ⟨23,2,5⟩) case2Inverse450) (
  Nat.add (scale (mul3 a b c ⟨1,4,5⟩) case2Inverse451) (
  Nat.add (scale (mul3 a b c ⟨3,4,5⟩) case2Inverse452) (
  Nat.add (scale (mul3 a b c ⟨5,4,5⟩) case2Inverse453) (
  Nat.add (scale (mul3 a b c ⟨7,4,5⟩) case2Inverse454) (
  Nat.add (scale (mul3 a b c ⟨9,4,5⟩) case2Inverse455) (
  Nat.add (scale (mul3 a b c ⟨11,4,5⟩) case2Inverse456) (
  Nat.add (scale (mul3 a b c ⟨13,4,5⟩) case2Inverse457) (
  Nat.add (scale (mul3 a b c ⟨15,4,5⟩) case2Inverse458) (
  Nat.add (scale (mul3 a b c ⟨17,4,5⟩) case2Inverse459) (
  Nat.add (scale (mul3 a b c ⟨19,4,5⟩) case2Inverse460) (
  Nat.add (scale (mul3 a b c ⟨21,4,5⟩) case2Inverse461) (
  Nat.add (scale (mul3 a b c ⟨1,6,5⟩) case2Inverse462) (
  Nat.add (scale (mul3 a b c ⟨3,6,5⟩) case2Inverse463) (
  Nat.add (scale (mul3 a b c ⟨5,6,5⟩) case2Inverse464) (
  Nat.add (scale (mul3 a b c ⟨7,6,5⟩) case2Inverse465) (
  Nat.add (scale (mul3 a b c ⟨9,6,5⟩) case2Inverse466) (
  Nat.add (scale (mul3 a b c ⟨11,6,5⟩) case2Inverse467) (
  Nat.add (scale (mul3 a b c ⟨13,6,5⟩) case2Inverse468) (
  Nat.add (scale (mul3 a b c ⟨15,6,5⟩) case2Inverse469) (
  Nat.add (scale (mul3 a b c ⟨17,6,5⟩) case2Inverse470) (
  Nat.add (scale (mul3 a b c ⟨1,8,5⟩) case2Inverse471) (
  Nat.add (scale (mul3 a b c ⟨3,8,5⟩) case2Inverse472) (
  Nat.add (scale (mul3 a b c ⟨5,8,5⟩) case2Inverse473) (
  Nat.add (scale (mul3 a b c ⟨7,8,5⟩) case2Inverse474) (
  Nat.add (scale (mul3 a b c ⟨9,8,5⟩) case2Inverse475) (
  Nat.add (scale (mul3 a b c ⟨11,8,5⟩) case2Inverse476) (
  Nat.add (scale (mul3 a b c ⟨13,8,5⟩) case2Inverse477) (
  Nat.add (scale (mul3 a b c ⟨15,8,5⟩) case2Inverse478) (
  Nat.add (scale (mul3 a b c ⟨1,10,5⟩) case2Inverse479) (
    case2Dot480 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case2Dot384 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨15,4,4⟩) case2Inverse384) (
  Nat.add (scale (mul3 a b c ⟨17,4,4⟩) case2Inverse385) (
  Nat.add (scale (mul3 a b c ⟨19,4,4⟩) case2Inverse386) (
  Nat.add (scale (mul3 a b c ⟨21,4,4⟩) case2Inverse387) (
  Nat.add (scale (mul3 a b c ⟨1,6,4⟩) case2Inverse388) (
  Nat.add (scale (mul3 a b c ⟨3,6,4⟩) case2Inverse389) (
  Nat.add (scale (mul3 a b c ⟨5,6,4⟩) case2Inverse390) (
  Nat.add (scale (mul3 a b c ⟨7,6,4⟩) case2Inverse391) (
  Nat.add (scale (mul3 a b c ⟨9,6,4⟩) case2Inverse392) (
  Nat.add (scale (mul3 a b c ⟨11,6,4⟩) case2Inverse393) (
  Nat.add (scale (mul3 a b c ⟨13,6,4⟩) case2Inverse394) (
  Nat.add (scale (mul3 a b c ⟨15,6,4⟩) case2Inverse395) (
  Nat.add (scale (mul3 a b c ⟨17,6,4⟩) case2Inverse396) (
  Nat.add (scale (mul3 a b c ⟨19,6,4⟩) case2Inverse397) (
  Nat.add (scale (mul3 a b c ⟨1,8,4⟩) case2Inverse398) (
  Nat.add (scale (mul3 a b c ⟨3,8,4⟩) case2Inverse399) (
  Nat.add (scale (mul3 a b c ⟨5,8,4⟩) case2Inverse400) (
  Nat.add (scale (mul3 a b c ⟨7,8,4⟩) case2Inverse401) (
  Nat.add (scale (mul3 a b c ⟨9,8,4⟩) case2Inverse402) (
  Nat.add (scale (mul3 a b c ⟨11,8,4⟩) case2Inverse403) (
  Nat.add (scale (mul3 a b c ⟨13,8,4⟩) case2Inverse404) (
  Nat.add (scale (mul3 a b c ⟨15,8,4⟩) case2Inverse405) (
  Nat.add (scale (mul3 a b c ⟨1,10,4⟩) case2Inverse406) (
  Nat.add (scale (mul3 a b c ⟨3,10,4⟩) case2Inverse407) (
  Nat.add (scale (mul3 a b c ⟨5,10,4⟩) case2Inverse408) (
  Nat.add (scale (mul3 a b c ⟨7,10,4⟩) case2Inverse409) (
  Nat.add (scale (mul3 a b c ⟨9,10,4⟩) case2Inverse410) (
  Nat.add (scale (mul3 a b c ⟨11,10,4⟩) case2Inverse411) (
  Nat.add (scale (mul3 a b c ⟨13,10,4⟩) case2Inverse412) (
  Nat.add (scale (mul3 a b c ⟨1,12,4⟩) case2Inverse413) (
  Nat.add (scale (mul3 a b c ⟨3,12,4⟩) case2Inverse414) (
  Nat.add (scale (mul3 a b c ⟨5,12,4⟩) case2Inverse415) (
  Nat.add (scale (mul3 a b c ⟨7,12,4⟩) case2Inverse416) (
  Nat.add (scale (mul3 a b c ⟨9,12,4⟩) case2Inverse417) (
  Nat.add (scale (mul3 a b c ⟨1,14,4⟩) case2Inverse418) (
  Nat.add (scale (mul3 a b c ⟨3,14,4⟩) case2Inverse419) (
  Nat.add (scale (mul3 a b c ⟨5,14,4⟩) case2Inverse420) (
  Nat.add (scale (mul3 a b c ⟨7,14,4⟩) case2Inverse421) (
  Nat.add (scale (mul3 a b c ⟨1,16,4⟩) case2Inverse422) (
  Nat.add (scale (mul3 a b c ⟨3,16,4⟩) case2Inverse423) (
  Nat.add (scale (mul3 a b c ⟨1,18,4⟩) case2Inverse424) (
  Nat.add (scale (mul3 a b c ⟨1,0,5⟩) case2Inverse425) (
  Nat.add (scale (mul3 a b c ⟨3,0,5⟩) case2Inverse426) (
  Nat.add (scale (mul3 a b c ⟨5,0,5⟩) case2Inverse427) (
  Nat.add (scale (mul3 a b c ⟨7,0,5⟩) case2Inverse428) (
  Nat.add (scale (mul3 a b c ⟨9,0,5⟩) case2Inverse429) (
  Nat.add (scale (mul3 a b c ⟨11,0,5⟩) case2Inverse430) (
  Nat.add (scale (mul3 a b c ⟨13,0,5⟩) case2Inverse431) (
    case2Dot432 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case2Dot336 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨1,12,3⟩) case2Inverse336) (
  Nat.add (scale (mul3 a b c ⟨3,12,3⟩) case2Inverse337) (
  Nat.add (scale (mul3 a b c ⟨5,12,3⟩) case2Inverse338) (
  Nat.add (scale (mul3 a b c ⟨7,12,3⟩) case2Inverse339) (
  Nat.add (scale (mul3 a b c ⟨9,12,3⟩) case2Inverse340) (
  Nat.add (scale (mul3 a b c ⟨11,12,3⟩) case2Inverse341) (
  Nat.add (scale (mul3 a b c ⟨1,14,3⟩) case2Inverse342) (
  Nat.add (scale (mul3 a b c ⟨3,14,3⟩) case2Inverse343) (
  Nat.add (scale (mul3 a b c ⟨5,14,3⟩) case2Inverse344) (
  Nat.add (scale (mul3 a b c ⟨7,14,3⟩) case2Inverse345) (
  Nat.add (scale (mul3 a b c ⟨1,16,3⟩) case2Inverse346) (
  Nat.add (scale (mul3 a b c ⟨3,16,3⟩) case2Inverse347) (
  Nat.add (scale (mul3 a b c ⟨5,16,3⟩) case2Inverse348) (
  Nat.add (scale (mul3 a b c ⟨1,18,3⟩) case2Inverse349) (
  Nat.add (scale (mul3 a b c ⟨1,0,4⟩) case2Inverse350) (
  Nat.add (scale (mul3 a b c ⟨3,0,4⟩) case2Inverse351) (
  Nat.add (scale (mul3 a b c ⟨5,0,4⟩) case2Inverse352) (
  Nat.add (scale (mul3 a b c ⟨7,0,4⟩) case2Inverse353) (
  Nat.add (scale (mul3 a b c ⟨9,0,4⟩) case2Inverse354) (
  Nat.add (scale (mul3 a b c ⟨11,0,4⟩) case2Inverse355) (
  Nat.add (scale (mul3 a b c ⟨13,0,4⟩) case2Inverse356) (
  Nat.add (scale (mul3 a b c ⟨15,0,4⟩) case2Inverse357) (
  Nat.add (scale (mul3 a b c ⟨17,0,4⟩) case2Inverse358) (
  Nat.add (scale (mul3 a b c ⟨19,0,4⟩) case2Inverse359) (
  Nat.add (scale (mul3 a b c ⟨21,0,4⟩) case2Inverse360) (
  Nat.add (scale (mul3 a b c ⟨23,0,4⟩) case2Inverse361) (
  Nat.add (scale (mul3 a b c ⟨25,0,4⟩) case2Inverse362) (
  Nat.add (scale (mul3 a b c ⟨27,0,4⟩) case2Inverse363) (
  Nat.add (scale (mul3 a b c ⟨1,2,4⟩) case2Inverse364) (
  Nat.add (scale (mul3 a b c ⟨3,2,4⟩) case2Inverse365) (
  Nat.add (scale (mul3 a b c ⟨5,2,4⟩) case2Inverse366) (
  Nat.add (scale (mul3 a b c ⟨7,2,4⟩) case2Inverse367) (
  Nat.add (scale (mul3 a b c ⟨9,2,4⟩) case2Inverse368) (
  Nat.add (scale (mul3 a b c ⟨11,2,4⟩) case2Inverse369) (
  Nat.add (scale (mul3 a b c ⟨13,2,4⟩) case2Inverse370) (
  Nat.add (scale (mul3 a b c ⟨15,2,4⟩) case2Inverse371) (
  Nat.add (scale (mul3 a b c ⟨17,2,4⟩) case2Inverse372) (
  Nat.add (scale (mul3 a b c ⟨19,2,4⟩) case2Inverse373) (
  Nat.add (scale (mul3 a b c ⟨21,2,4⟩) case2Inverse374) (
  Nat.add (scale (mul3 a b c ⟨23,2,4⟩) case2Inverse375) (
  Nat.add (scale (mul3 a b c ⟨25,2,4⟩) case2Inverse376) (
  Nat.add (scale (mul3 a b c ⟨1,4,4⟩) case2Inverse377) (
  Nat.add (scale (mul3 a b c ⟨3,4,4⟩) case2Inverse378) (
  Nat.add (scale (mul3 a b c ⟨5,4,4⟩) case2Inverse379) (
  Nat.add (scale (mul3 a b c ⟨7,4,4⟩) case2Inverse380) (
  Nat.add (scale (mul3 a b c ⟨9,4,4⟩) case2Inverse381) (
  Nat.add (scale (mul3 a b c ⟨11,4,4⟩) case2Inverse382) (
  Nat.add (scale (mul3 a b c ⟨13,4,4⟩) case2Inverse383) (
    case2Dot384 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case2Dot288 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨7,2,3⟩) case2Inverse288) (
  Nat.add (scale (mul3 a b c ⟨9,2,3⟩) case2Inverse289) (
  Nat.add (scale (mul3 a b c ⟨11,2,3⟩) case2Inverse290) (
  Nat.add (scale (mul3 a b c ⟨13,2,3⟩) case2Inverse291) (
  Nat.add (scale (mul3 a b c ⟨15,2,3⟩) case2Inverse292) (
  Nat.add (scale (mul3 a b c ⟨17,2,3⟩) case2Inverse293) (
  Nat.add (scale (mul3 a b c ⟨19,2,3⟩) case2Inverse294) (
  Nat.add (scale (mul3 a b c ⟨21,2,3⟩) case2Inverse295) (
  Nat.add (scale (mul3 a b c ⟨23,2,3⟩) case2Inverse296) (
  Nat.add (scale (mul3 a b c ⟨25,2,3⟩) case2Inverse297) (
  Nat.add (scale (mul3 a b c ⟨1,4,3⟩) case2Inverse298) (
  Nat.add (scale (mul3 a b c ⟨3,4,3⟩) case2Inverse299) (
  Nat.add (scale (mul3 a b c ⟨5,4,3⟩) case2Inverse300) (
  Nat.add (scale (mul3 a b c ⟨7,4,3⟩) case2Inverse301) (
  Nat.add (scale (mul3 a b c ⟨9,4,3⟩) case2Inverse302) (
  Nat.add (scale (mul3 a b c ⟨11,4,3⟩) case2Inverse303) (
  Nat.add (scale (mul3 a b c ⟨13,4,3⟩) case2Inverse304) (
  Nat.add (scale (mul3 a b c ⟨15,4,3⟩) case2Inverse305) (
  Nat.add (scale (mul3 a b c ⟨17,4,3⟩) case2Inverse306) (
  Nat.add (scale (mul3 a b c ⟨19,4,3⟩) case2Inverse307) (
  Nat.add (scale (mul3 a b c ⟨21,4,3⟩) case2Inverse308) (
  Nat.add (scale (mul3 a b c ⟨23,4,3⟩) case2Inverse309) (
  Nat.add (scale (mul3 a b c ⟨1,6,3⟩) case2Inverse310) (
  Nat.add (scale (mul3 a b c ⟨3,6,3⟩) case2Inverse311) (
  Nat.add (scale (mul3 a b c ⟨5,6,3⟩) case2Inverse312) (
  Nat.add (scale (mul3 a b c ⟨7,6,3⟩) case2Inverse313) (
  Nat.add (scale (mul3 a b c ⟨9,6,3⟩) case2Inverse314) (
  Nat.add (scale (mul3 a b c ⟨11,6,3⟩) case2Inverse315) (
  Nat.add (scale (mul3 a b c ⟨13,6,3⟩) case2Inverse316) (
  Nat.add (scale (mul3 a b c ⟨15,6,3⟩) case2Inverse317) (
  Nat.add (scale (mul3 a b c ⟨17,6,3⟩) case2Inverse318) (
  Nat.add (scale (mul3 a b c ⟨19,6,3⟩) case2Inverse319) (
  Nat.add (scale (mul3 a b c ⟨1,8,3⟩) case2Inverse320) (
  Nat.add (scale (mul3 a b c ⟨3,8,3⟩) case2Inverse321) (
  Nat.add (scale (mul3 a b c ⟨5,8,3⟩) case2Inverse322) (
  Nat.add (scale (mul3 a b c ⟨7,8,3⟩) case2Inverse323) (
  Nat.add (scale (mul3 a b c ⟨9,8,3⟩) case2Inverse324) (
  Nat.add (scale (mul3 a b c ⟨11,8,3⟩) case2Inverse325) (
  Nat.add (scale (mul3 a b c ⟨13,8,3⟩) case2Inverse326) (
  Nat.add (scale (mul3 a b c ⟨15,8,3⟩) case2Inverse327) (
  Nat.add (scale (mul3 a b c ⟨17,8,3⟩) case2Inverse328) (
  Nat.add (scale (mul3 a b c ⟨1,10,3⟩) case2Inverse329) (
  Nat.add (scale (mul3 a b c ⟨3,10,3⟩) case2Inverse330) (
  Nat.add (scale (mul3 a b c ⟨5,10,3⟩) case2Inverse331) (
  Nat.add (scale (mul3 a b c ⟨7,10,3⟩) case2Inverse332) (
  Nat.add (scale (mul3 a b c ⟨9,10,3⟩) case2Inverse333) (
  Nat.add (scale (mul3 a b c ⟨11,10,3⟩) case2Inverse334) (
  Nat.add (scale (mul3 a b c ⟨13,10,3⟩) case2Inverse335) (
    case2Dot336 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case2Dot240 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨7,8,2⟩) case2Inverse240) (
  Nat.add (scale (mul3 a b c ⟨9,8,2⟩) case2Inverse241) (
  Nat.add (scale (mul3 a b c ⟨11,8,2⟩) case2Inverse242) (
  Nat.add (scale (mul3 a b c ⟨13,8,2⟩) case2Inverse243) (
  Nat.add (scale (mul3 a b c ⟨15,8,2⟩) case2Inverse244) (
  Nat.add (scale (mul3 a b c ⟨17,8,2⟩) case2Inverse245) (
  Nat.add (scale (mul3 a b c ⟨1,10,2⟩) case2Inverse246) (
  Nat.add (scale (mul3 a b c ⟨3,10,2⟩) case2Inverse247) (
  Nat.add (scale (mul3 a b c ⟨5,10,2⟩) case2Inverse248) (
  Nat.add (scale (mul3 a b c ⟨7,10,2⟩) case2Inverse249) (
  Nat.add (scale (mul3 a b c ⟨9,10,2⟩) case2Inverse250) (
  Nat.add (scale (mul3 a b c ⟨11,10,2⟩) case2Inverse251) (
  Nat.add (scale (mul3 a b c ⟨13,10,2⟩) case2Inverse252) (
  Nat.add (scale (mul3 a b c ⟨15,10,2⟩) case2Inverse253) (
  Nat.add (scale (mul3 a b c ⟨1,12,2⟩) case2Inverse254) (
  Nat.add (scale (mul3 a b c ⟨3,12,2⟩) case2Inverse255) (
  Nat.add (scale (mul3 a b c ⟨5,12,2⟩) case2Inverse256) (
  Nat.add (scale (mul3 a b c ⟨7,12,2⟩) case2Inverse257) (
  Nat.add (scale (mul3 a b c ⟨9,12,2⟩) case2Inverse258) (
  Nat.add (scale (mul3 a b c ⟨11,12,2⟩) case2Inverse259) (
  Nat.add (scale (mul3 a b c ⟨1,14,2⟩) case2Inverse260) (
  Nat.add (scale (mul3 a b c ⟨3,14,2⟩) case2Inverse261) (
  Nat.add (scale (mul3 a b c ⟨5,14,2⟩) case2Inverse262) (
  Nat.add (scale (mul3 a b c ⟨7,14,2⟩) case2Inverse263) (
  Nat.add (scale (mul3 a b c ⟨9,14,2⟩) case2Inverse264) (
  Nat.add (scale (mul3 a b c ⟨1,16,2⟩) case2Inverse265) (
  Nat.add (scale (mul3 a b c ⟨3,16,2⟩) case2Inverse266) (
  Nat.add (scale (mul3 a b c ⟨5,16,2⟩) case2Inverse267) (
  Nat.add (scale (mul3 a b c ⟨1,18,2⟩) case2Inverse268) (
  Nat.add (scale (mul3 a b c ⟨3,18,2⟩) case2Inverse269) (
  Nat.add (scale (mul3 a b c ⟨1,0,3⟩) case2Inverse270) (
  Nat.add (scale (mul3 a b c ⟨3,0,3⟩) case2Inverse271) (
  Nat.add (scale (mul3 a b c ⟨5,0,3⟩) case2Inverse272) (
  Nat.add (scale (mul3 a b c ⟨7,0,3⟩) case2Inverse273) (
  Nat.add (scale (mul3 a b c ⟨9,0,3⟩) case2Inverse274) (
  Nat.add (scale (mul3 a b c ⟨11,0,3⟩) case2Inverse275) (
  Nat.add (scale (mul3 a b c ⟨13,0,3⟩) case2Inverse276) (
  Nat.add (scale (mul3 a b c ⟨15,0,3⟩) case2Inverse277) (
  Nat.add (scale (mul3 a b c ⟨17,0,3⟩) case2Inverse278) (
  Nat.add (scale (mul3 a b c ⟨19,0,3⟩) case2Inverse279) (
  Nat.add (scale (mul3 a b c ⟨21,0,3⟩) case2Inverse280) (
  Nat.add (scale (mul3 a b c ⟨23,0,3⟩) case2Inverse281) (
  Nat.add (scale (mul3 a b c ⟨25,0,3⟩) case2Inverse282) (
  Nat.add (scale (mul3 a b c ⟨27,0,3⟩) case2Inverse283) (
  Nat.add (scale (mul3 a b c ⟨29,0,3⟩) case2Inverse284) (
  Nat.add (scale (mul3 a b c ⟨1,2,3⟩) case2Inverse285) (
  Nat.add (scale (mul3 a b c ⟨3,2,3⟩) case2Inverse286) (
  Nat.add (scale (mul3 a b c ⟨5,2,3⟩) case2Inverse287) (
    case2Dot288 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case2Dot192 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨15,0,2⟩) case2Inverse192) (
  Nat.add (scale (mul3 a b c ⟨17,0,2⟩) case2Inverse193) (
  Nat.add (scale (mul3 a b c ⟨19,0,2⟩) case2Inverse194) (
  Nat.add (scale (mul3 a b c ⟨21,0,2⟩) case2Inverse195) (
  Nat.add (scale (mul3 a b c ⟨23,0,2⟩) case2Inverse196) (
  Nat.add (scale (mul3 a b c ⟨25,0,2⟩) case2Inverse197) (
  Nat.add (scale (mul3 a b c ⟨27,0,2⟩) case2Inverse198) (
  Nat.add (scale (mul3 a b c ⟨29,0,2⟩) case2Inverse199) (
  Nat.add (scale (mul3 a b c ⟨1,2,2⟩) case2Inverse200) (
  Nat.add (scale (mul3 a b c ⟨3,2,2⟩) case2Inverse201) (
  Nat.add (scale (mul3 a b c ⟨5,2,2⟩) case2Inverse202) (
  Nat.add (scale (mul3 a b c ⟨7,2,2⟩) case2Inverse203) (
  Nat.add (scale (mul3 a b c ⟨9,2,2⟩) case2Inverse204) (
  Nat.add (scale (mul3 a b c ⟨11,2,2⟩) case2Inverse205) (
  Nat.add (scale (mul3 a b c ⟨13,2,2⟩) case2Inverse206) (
  Nat.add (scale (mul3 a b c ⟨15,2,2⟩) case2Inverse207) (
  Nat.add (scale (mul3 a b c ⟨17,2,2⟩) case2Inverse208) (
  Nat.add (scale (mul3 a b c ⟨19,2,2⟩) case2Inverse209) (
  Nat.add (scale (mul3 a b c ⟨21,2,2⟩) case2Inverse210) (
  Nat.add (scale (mul3 a b c ⟨23,2,2⟩) case2Inverse211) (
  Nat.add (scale (mul3 a b c ⟨25,2,2⟩) case2Inverse212) (
  Nat.add (scale (mul3 a b c ⟨27,2,2⟩) case2Inverse213) (
  Nat.add (scale (mul3 a b c ⟨1,4,2⟩) case2Inverse214) (
  Nat.add (scale (mul3 a b c ⟨3,4,2⟩) case2Inverse215) (
  Nat.add (scale (mul3 a b c ⟨5,4,2⟩) case2Inverse216) (
  Nat.add (scale (mul3 a b c ⟨7,4,2⟩) case2Inverse217) (
  Nat.add (scale (mul3 a b c ⟨9,4,2⟩) case2Inverse218) (
  Nat.add (scale (mul3 a b c ⟨11,4,2⟩) case2Inverse219) (
  Nat.add (scale (mul3 a b c ⟨13,4,2⟩) case2Inverse220) (
  Nat.add (scale (mul3 a b c ⟨15,4,2⟩) case2Inverse221) (
  Nat.add (scale (mul3 a b c ⟨17,4,2⟩) case2Inverse222) (
  Nat.add (scale (mul3 a b c ⟨19,4,2⟩) case2Inverse223) (
  Nat.add (scale (mul3 a b c ⟨21,4,2⟩) case2Inverse224) (
  Nat.add (scale (mul3 a b c ⟨23,4,2⟩) case2Inverse225) (
  Nat.add (scale (mul3 a b c ⟨1,6,2⟩) case2Inverse226) (
  Nat.add (scale (mul3 a b c ⟨3,6,2⟩) case2Inverse227) (
  Nat.add (scale (mul3 a b c ⟨5,6,2⟩) case2Inverse228) (
  Nat.add (scale (mul3 a b c ⟨7,6,2⟩) case2Inverse229) (
  Nat.add (scale (mul3 a b c ⟨9,6,2⟩) case2Inverse230) (
  Nat.add (scale (mul3 a b c ⟨11,6,2⟩) case2Inverse231) (
  Nat.add (scale (mul3 a b c ⟨13,6,2⟩) case2Inverse232) (
  Nat.add (scale (mul3 a b c ⟨15,6,2⟩) case2Inverse233) (
  Nat.add (scale (mul3 a b c ⟨17,6,2⟩) case2Inverse234) (
  Nat.add (scale (mul3 a b c ⟨19,6,2⟩) case2Inverse235) (
  Nat.add (scale (mul3 a b c ⟨21,6,2⟩) case2Inverse236) (
  Nat.add (scale (mul3 a b c ⟨1,8,2⟩) case2Inverse237) (
  Nat.add (scale (mul3 a b c ⟨3,8,2⟩) case2Inverse238) (
  Nat.add (scale (mul3 a b c ⟨5,8,2⟩) case2Inverse239) (
    case2Dot240 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case2Dot144 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨13,6,1⟩) case2Inverse144) (
  Nat.add (scale (mul3 a b c ⟨15,6,1⟩) case2Inverse145) (
  Nat.add (scale (mul3 a b c ⟨17,6,1⟩) case2Inverse146) (
  Nat.add (scale (mul3 a b c ⟨19,6,1⟩) case2Inverse147) (
  Nat.add (scale (mul3 a b c ⟨21,6,1⟩) case2Inverse148) (
  Nat.add (scale (mul3 a b c ⟨1,8,1⟩) case2Inverse149) (
  Nat.add (scale (mul3 a b c ⟨3,8,1⟩) case2Inverse150) (
  Nat.add (scale (mul3 a b c ⟨5,8,1⟩) case2Inverse151) (
  Nat.add (scale (mul3 a b c ⟨7,8,1⟩) case2Inverse152) (
  Nat.add (scale (mul3 a b c ⟨9,8,1⟩) case2Inverse153) (
  Nat.add (scale (mul3 a b c ⟨11,8,1⟩) case2Inverse154) (
  Nat.add (scale (mul3 a b c ⟨13,8,1⟩) case2Inverse155) (
  Nat.add (scale (mul3 a b c ⟨15,8,1⟩) case2Inverse156) (
  Nat.add (scale (mul3 a b c ⟨17,8,1⟩) case2Inverse157) (
  Nat.add (scale (mul3 a b c ⟨19,8,1⟩) case2Inverse158) (
  Nat.add (scale (mul3 a b c ⟨1,10,1⟩) case2Inverse159) (
  Nat.add (scale (mul3 a b c ⟨3,10,1⟩) case2Inverse160) (
  Nat.add (scale (mul3 a b c ⟨5,10,1⟩) case2Inverse161) (
  Nat.add (scale (mul3 a b c ⟨7,10,1⟩) case2Inverse162) (
  Nat.add (scale (mul3 a b c ⟨9,10,1⟩) case2Inverse163) (
  Nat.add (scale (mul3 a b c ⟨11,10,1⟩) case2Inverse164) (
  Nat.add (scale (mul3 a b c ⟨13,10,1⟩) case2Inverse165) (
  Nat.add (scale (mul3 a b c ⟨15,10,1⟩) case2Inverse166) (
  Nat.add (scale (mul3 a b c ⟨1,12,1⟩) case2Inverse167) (
  Nat.add (scale (mul3 a b c ⟨3,12,1⟩) case2Inverse168) (
  Nat.add (scale (mul3 a b c ⟨5,12,1⟩) case2Inverse169) (
  Nat.add (scale (mul3 a b c ⟨7,12,1⟩) case2Inverse170) (
  Nat.add (scale (mul3 a b c ⟨9,12,1⟩) case2Inverse171) (
  Nat.add (scale (mul3 a b c ⟨11,12,1⟩) case2Inverse172) (
  Nat.add (scale (mul3 a b c ⟨13,12,1⟩) case2Inverse173) (
  Nat.add (scale (mul3 a b c ⟨1,14,1⟩) case2Inverse174) (
  Nat.add (scale (mul3 a b c ⟨3,14,1⟩) case2Inverse175) (
  Nat.add (scale (mul3 a b c ⟨5,14,1⟩) case2Inverse176) (
  Nat.add (scale (mul3 a b c ⟨7,14,1⟩) case2Inverse177) (
  Nat.add (scale (mul3 a b c ⟨9,14,1⟩) case2Inverse178) (
  Nat.add (scale (mul3 a b c ⟨1,16,1⟩) case2Inverse179) (
  Nat.add (scale (mul3 a b c ⟨3,16,1⟩) case2Inverse180) (
  Nat.add (scale (mul3 a b c ⟨5,16,1⟩) case2Inverse181) (
  Nat.add (scale (mul3 a b c ⟨7,16,1⟩) case2Inverse182) (
  Nat.add (scale (mul3 a b c ⟨1,18,1⟩) case2Inverse183) (
  Nat.add (scale (mul3 a b c ⟨3,18,1⟩) case2Inverse184) (
  Nat.add (scale (mul3 a b c ⟨1,0,2⟩) case2Inverse185) (
  Nat.add (scale (mul3 a b c ⟨3,0,2⟩) case2Inverse186) (
  Nat.add (scale (mul3 a b c ⟨5,0,2⟩) case2Inverse187) (
  Nat.add (scale (mul3 a b c ⟨7,0,2⟩) case2Inverse188) (
  Nat.add (scale (mul3 a b c ⟨9,0,2⟩) case2Inverse189) (
  Nat.add (scale (mul3 a b c ⟨11,0,2⟩) case2Inverse190) (
  Nat.add (scale (mul3 a b c ⟨13,0,2⟩) case2Inverse191) (
    case2Dot192 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case2Dot96 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨3,0,1⟩) case2Inverse96) (
  Nat.add (scale (mul3 a b c ⟨5,0,1⟩) case2Inverse97) (
  Nat.add (scale (mul3 a b c ⟨7,0,1⟩) case2Inverse98) (
  Nat.add (scale (mul3 a b c ⟨9,0,1⟩) case2Inverse99) (
  Nat.add (scale (mul3 a b c ⟨11,0,1⟩) case2Inverse100) (
  Nat.add (scale (mul3 a b c ⟨13,0,1⟩) case2Inverse101) (
  Nat.add (scale (mul3 a b c ⟨15,0,1⟩) case2Inverse102) (
  Nat.add (scale (mul3 a b c ⟨17,0,1⟩) case2Inverse103) (
  Nat.add (scale (mul3 a b c ⟨19,0,1⟩) case2Inverse104) (
  Nat.add (scale (mul3 a b c ⟨21,0,1⟩) case2Inverse105) (
  Nat.add (scale (mul3 a b c ⟨23,0,1⟩) case2Inverse106) (
  Nat.add (scale (mul3 a b c ⟨25,0,1⟩) case2Inverse107) (
  Nat.add (scale (mul3 a b c ⟨27,0,1⟩) case2Inverse108) (
  Nat.add (scale (mul3 a b c ⟨29,0,1⟩) case2Inverse109) (
  Nat.add (scale (mul3 a b c ⟨31,0,1⟩) case2Inverse110) (
  Nat.add (scale (mul3 a b c ⟨1,2,1⟩) case2Inverse111) (
  Nat.add (scale (mul3 a b c ⟨3,2,1⟩) case2Inverse112) (
  Nat.add (scale (mul3 a b c ⟨5,2,1⟩) case2Inverse113) (
  Nat.add (scale (mul3 a b c ⟨7,2,1⟩) case2Inverse114) (
  Nat.add (scale (mul3 a b c ⟨9,2,1⟩) case2Inverse115) (
  Nat.add (scale (mul3 a b c ⟨11,2,1⟩) case2Inverse116) (
  Nat.add (scale (mul3 a b c ⟨13,2,1⟩) case2Inverse117) (
  Nat.add (scale (mul3 a b c ⟨15,2,1⟩) case2Inverse118) (
  Nat.add (scale (mul3 a b c ⟨17,2,1⟩) case2Inverse119) (
  Nat.add (scale (mul3 a b c ⟨19,2,1⟩) case2Inverse120) (
  Nat.add (scale (mul3 a b c ⟨21,2,1⟩) case2Inverse121) (
  Nat.add (scale (mul3 a b c ⟨23,2,1⟩) case2Inverse122) (
  Nat.add (scale (mul3 a b c ⟨25,2,1⟩) case2Inverse123) (
  Nat.add (scale (mul3 a b c ⟨27,2,1⟩) case2Inverse124) (
  Nat.add (scale (mul3 a b c ⟨1,4,1⟩) case2Inverse125) (
  Nat.add (scale (mul3 a b c ⟨3,4,1⟩) case2Inverse126) (
  Nat.add (scale (mul3 a b c ⟨5,4,1⟩) case2Inverse127) (
  Nat.add (scale (mul3 a b c ⟨7,4,1⟩) case2Inverse128) (
  Nat.add (scale (mul3 a b c ⟨9,4,1⟩) case2Inverse129) (
  Nat.add (scale (mul3 a b c ⟨11,4,1⟩) case2Inverse130) (
  Nat.add (scale (mul3 a b c ⟨13,4,1⟩) case2Inverse131) (
  Nat.add (scale (mul3 a b c ⟨15,4,1⟩) case2Inverse132) (
  Nat.add (scale (mul3 a b c ⟨17,4,1⟩) case2Inverse133) (
  Nat.add (scale (mul3 a b c ⟨19,4,1⟩) case2Inverse134) (
  Nat.add (scale (mul3 a b c ⟨21,4,1⟩) case2Inverse135) (
  Nat.add (scale (mul3 a b c ⟨23,4,1⟩) case2Inverse136) (
  Nat.add (scale (mul3 a b c ⟨25,4,1⟩) case2Inverse137) (
  Nat.add (scale (mul3 a b c ⟨1,6,1⟩) case2Inverse138) (
  Nat.add (scale (mul3 a b c ⟨3,6,1⟩) case2Inverse139) (
  Nat.add (scale (mul3 a b c ⟨5,6,1⟩) case2Inverse140) (
  Nat.add (scale (mul3 a b c ⟨7,6,1⟩) case2Inverse141) (
  Nat.add (scale (mul3 a b c ⟨9,6,1⟩) case2Inverse142) (
  Nat.add (scale (mul3 a b c ⟨11,6,1⟩) case2Inverse143) (
    case2Dot144 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case2Dot48 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨9,6,0⟩) case2Inverse48) (
  Nat.add (scale (mul3 a b c ⟨11,6,0⟩) case2Inverse49) (
  Nat.add (scale (mul3 a b c ⟨13,6,0⟩) case2Inverse50) (
  Nat.add (scale (mul3 a b c ⟨15,6,0⟩) case2Inverse51) (
  Nat.add (scale (mul3 a b c ⟨17,6,0⟩) case2Inverse52) (
  Nat.add (scale (mul3 a b c ⟨19,6,0⟩) case2Inverse53) (
  Nat.add (scale (mul3 a b c ⟨21,6,0⟩) case2Inverse54) (
  Nat.add (scale (mul3 a b c ⟨23,6,0⟩) case2Inverse55) (
  Nat.add (scale (mul3 a b c ⟨1,8,0⟩) case2Inverse56) (
  Nat.add (scale (mul3 a b c ⟨3,8,0⟩) case2Inverse57) (
  Nat.add (scale (mul3 a b c ⟨5,8,0⟩) case2Inverse58) (
  Nat.add (scale (mul3 a b c ⟨7,8,0⟩) case2Inverse59) (
  Nat.add (scale (mul3 a b c ⟨9,8,0⟩) case2Inverse60) (
  Nat.add (scale (mul3 a b c ⟨11,8,0⟩) case2Inverse61) (
  Nat.add (scale (mul3 a b c ⟨13,8,0⟩) case2Inverse62) (
  Nat.add (scale (mul3 a b c ⟨15,8,0⟩) case2Inverse63) (
  Nat.add (scale (mul3 a b c ⟨17,8,0⟩) case2Inverse64) (
  Nat.add (scale (mul3 a b c ⟨19,8,0⟩) case2Inverse65) (
  Nat.add (scale (mul3 a b c ⟨1,10,0⟩) case2Inverse66) (
  Nat.add (scale (mul3 a b c ⟨3,10,0⟩) case2Inverse67) (
  Nat.add (scale (mul3 a b c ⟨5,10,0⟩) case2Inverse68) (
  Nat.add (scale (mul3 a b c ⟨7,10,0⟩) case2Inverse69) (
  Nat.add (scale (mul3 a b c ⟨9,10,0⟩) case2Inverse70) (
  Nat.add (scale (mul3 a b c ⟨11,10,0⟩) case2Inverse71) (
  Nat.add (scale (mul3 a b c ⟨13,10,0⟩) case2Inverse72) (
  Nat.add (scale (mul3 a b c ⟨15,10,0⟩) case2Inverse73) (
  Nat.add (scale (mul3 a b c ⟨17,10,0⟩) case2Inverse74) (
  Nat.add (scale (mul3 a b c ⟨1,12,0⟩) case2Inverse75) (
  Nat.add (scale (mul3 a b c ⟨3,12,0⟩) case2Inverse76) (
  Nat.add (scale (mul3 a b c ⟨5,12,0⟩) case2Inverse77) (
  Nat.add (scale (mul3 a b c ⟨7,12,0⟩) case2Inverse78) (
  Nat.add (scale (mul3 a b c ⟨9,12,0⟩) case2Inverse79) (
  Nat.add (scale (mul3 a b c ⟨11,12,0⟩) case2Inverse80) (
  Nat.add (scale (mul3 a b c ⟨13,12,0⟩) case2Inverse81) (
  Nat.add (scale (mul3 a b c ⟨1,14,0⟩) case2Inverse82) (
  Nat.add (scale (mul3 a b c ⟨3,14,0⟩) case2Inverse83) (
  Nat.add (scale (mul3 a b c ⟨5,14,0⟩) case2Inverse84) (
  Nat.add (scale (mul3 a b c ⟨7,14,0⟩) case2Inverse85) (
  Nat.add (scale (mul3 a b c ⟨9,14,0⟩) case2Inverse86) (
  Nat.add (scale (mul3 a b c ⟨11,14,0⟩) case2Inverse87) (
  Nat.add (scale (mul3 a b c ⟨1,16,0⟩) case2Inverse88) (
  Nat.add (scale (mul3 a b c ⟨3,16,0⟩) case2Inverse89) (
  Nat.add (scale (mul3 a b c ⟨5,16,0⟩) case2Inverse90) (
  Nat.add (scale (mul3 a b c ⟨7,16,0⟩) case2Inverse91) (
  Nat.add (scale (mul3 a b c ⟨1,18,0⟩) case2Inverse92) (
  Nat.add (scale (mul3 a b c ⟨3,18,0⟩) case2Inverse93) (
  Nat.add (scale (mul3 a b c ⟨5,18,0⟩) case2Inverse94) (
  Nat.add (scale (mul3 a b c ⟨1,0,1⟩) case2Inverse95) (
    case2Dot96 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case2Dot0 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨1,0,0⟩) case2Inverse0) (
  Nat.add (scale (mul3 a b c ⟨3,0,0⟩) case2Inverse1) (
  Nat.add (scale (mul3 a b c ⟨5,0,0⟩) case2Inverse2) (
  Nat.add (scale (mul3 a b c ⟨7,0,0⟩) case2Inverse3) (
  Nat.add (scale (mul3 a b c ⟨9,0,0⟩) case2Inverse4) (
  Nat.add (scale (mul3 a b c ⟨11,0,0⟩) case2Inverse5) (
  Nat.add (scale (mul3 a b c ⟨13,0,0⟩) case2Inverse6) (
  Nat.add (scale (mul3 a b c ⟨15,0,0⟩) case2Inverse7) (
  Nat.add (scale (mul3 a b c ⟨17,0,0⟩) case2Inverse8) (
  Nat.add (scale (mul3 a b c ⟨19,0,0⟩) case2Inverse9) (
  Nat.add (scale (mul3 a b c ⟨21,0,0⟩) case2Inverse10) (
  Nat.add (scale (mul3 a b c ⟨23,0,0⟩) case2Inverse11) (
  Nat.add (scale (mul3 a b c ⟨25,0,0⟩) case2Inverse12) (
  Nat.add (scale (mul3 a b c ⟨27,0,0⟩) case2Inverse13) (
  Nat.add (scale (mul3 a b c ⟨29,0,0⟩) case2Inverse14) (
  Nat.add (scale (mul3 a b c ⟨31,0,0⟩) case2Inverse15) (
  Nat.add (scale (mul3 a b c ⟨1,2,0⟩) case2Inverse16) (
  Nat.add (scale (mul3 a b c ⟨3,2,0⟩) case2Inverse17) (
  Nat.add (scale (mul3 a b c ⟨5,2,0⟩) case2Inverse18) (
  Nat.add (scale (mul3 a b c ⟨7,2,0⟩) case2Inverse19) (
  Nat.add (scale (mul3 a b c ⟨9,2,0⟩) case2Inverse20) (
  Nat.add (scale (mul3 a b c ⟨11,2,0⟩) case2Inverse21) (
  Nat.add (scale (mul3 a b c ⟨13,2,0⟩) case2Inverse22) (
  Nat.add (scale (mul3 a b c ⟨15,2,0⟩) case2Inverse23) (
  Nat.add (scale (mul3 a b c ⟨17,2,0⟩) case2Inverse24) (
  Nat.add (scale (mul3 a b c ⟨19,2,0⟩) case2Inverse25) (
  Nat.add (scale (mul3 a b c ⟨21,2,0⟩) case2Inverse26) (
  Nat.add (scale (mul3 a b c ⟨23,2,0⟩) case2Inverse27) (
  Nat.add (scale (mul3 a b c ⟨25,2,0⟩) case2Inverse28) (
  Nat.add (scale (mul3 a b c ⟨27,2,0⟩) case2Inverse29) (
  Nat.add (scale (mul3 a b c ⟨29,2,0⟩) case2Inverse30) (
  Nat.add (scale (mul3 a b c ⟨1,4,0⟩) case2Inverse31) (
  Nat.add (scale (mul3 a b c ⟨3,4,0⟩) case2Inverse32) (
  Nat.add (scale (mul3 a b c ⟨5,4,0⟩) case2Inverse33) (
  Nat.add (scale (mul3 a b c ⟨7,4,0⟩) case2Inverse34) (
  Nat.add (scale (mul3 a b c ⟨9,4,0⟩) case2Inverse35) (
  Nat.add (scale (mul3 a b c ⟨11,4,0⟩) case2Inverse36) (
  Nat.add (scale (mul3 a b c ⟨13,4,0⟩) case2Inverse37) (
  Nat.add (scale (mul3 a b c ⟨15,4,0⟩) case2Inverse38) (
  Nat.add (scale (mul3 a b c ⟨17,4,0⟩) case2Inverse39) (
  Nat.add (scale (mul3 a b c ⟨19,4,0⟩) case2Inverse40) (
  Nat.add (scale (mul3 a b c ⟨21,4,0⟩) case2Inverse41) (
  Nat.add (scale (mul3 a b c ⟨23,4,0⟩) case2Inverse42) (
  Nat.add (scale (mul3 a b c ⟨25,4,0⟩) case2Inverse43) (
  Nat.add (scale (mul3 a b c ⟨1,6,0⟩) case2Inverse44) (
  Nat.add (scale (mul3 a b c ⟨3,6,0⟩) case2Inverse45) (
  Nat.add (scale (mul3 a b c ⟨5,6,0⟩) case2Inverse46) (
  Nat.add (scale (mul3 a b c ⟨7,6,0⟩) case2Inverse47) (
    case2Dot48 a b c))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem case2Dot_eq (a b c : ℕ) :
    dot a b c case2PivLow case2NPacked = case2Dot0 a b c := by rfl

theorem case2PivFits : case2PivLow.all fits = true := by decide +kernel

theorem case2InverseBounds : case2NPacked.all (bound 1050) = true := by decide +kernel

theorem case2Product {i : ℕ} {r : RowSpec53}
    (he : product 1050 i (case2Dot0 (table 64 (U r)) (table 32 (V 9 r)) (table 32 (S 19 r))) = true) :
    checkLimbsB 32 4294967296 1009 1050 i 0
      (spComb 0 (case2PivLow.map (entryMod53 1009 19 9 r)) case2NPacked) = true := by
  apply product_dot case2PivFits
  rwa [case2Dot_eq]


open Packed53

theorem case2BatchSplit {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

theorem case2ProductAt {start len : ℕ} {ys : List RowSpec53}
    (h : (case2Rows.drop start).take len = ys)
    (j : ℕ) (hj : j < len) (r : RowSpec53)
    (hr : ys.getD j ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩ = r)
    {a b e : ℕ}
    (hu : table 64 (U r) = a)
    (hv : table 32 (V 9 r) = b)
    (hs : table 32 (S 19 r) = e)
    (he : product 1050 (start + j) (case2Dot0 a b e) = true) :
    checkLimbsB 32 4294967296 1009 1050 (start + j) 0
      (spComb 0 (case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD (start + j) ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))) case2NPacked) = true := by
  apply case2Product
  rw [← h, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj, List.getElem?_drop,
      ← List.getD_eq_getElem?_getD] at hr
  rw [hr, hu, hv, hs]
  exact he

set_option maxRecDepth 5000 in
theorem case2Segment0 : (case2Rows.drop 0).take 160 = case2Rows_p0 := by rfl
set_option maxRecDepth 5000 in
theorem case2Segment1 : (case2Rows.drop 160).take 160 = case2Rows_p1 := by rfl
set_option maxRecDepth 5000 in
theorem case2Segment2 : (case2Rows.drop 320).take 160 = case2Rows_p2 := by rfl
set_option maxRecDepth 5000 in
theorem case2Segment3 : (case2Rows.drop 480).take 160 = case2Rows_p3 := by rfl
set_option maxRecDepth 5000 in
theorem case2Segment4 : (case2Rows.drop 640).take 160 = case2Rows_p4 := by rfl
set_option maxRecDepth 5000 in
theorem case2Segment5 : (case2Rows.drop 800).take 160 = case2Rows_p5 := by rfl
set_option maxRecDepth 5000 in
theorem case2Segment6 : (case2Rows.drop 960).take 90 = case2Rows_p6 := by rfl
theorem case2Factor0_0 : table 64 (U ⟨0, 1, 0, false, 1, 1, -16, 1, 0⟩) = 0x400 := by decide +kernel
theorem case2Factor1_0 : table 32 (V 9 ⟨0, 1, 0, false, 1, 1, -16, 1, 0⟩) = 0x401 := by decide +kernel
theorem case2Factor2_0 : table 32 (S 19 ⟨0, 1, 0, false, 1, 1, -16, 1, 0⟩) = 0xdaa40f36f762a5ed36ffe08465d96329dafe5d80f65fa95d9438cafe9d7fe6a3dc43c0ed500f8401 := by decide +kernel
theorem case2Factor2_1 : table 32 (S 19 ⟨0, 1, 0, false, 1, 1, -16, 1, 1⟩) = 0xaffaacdbae36b0d0116b9649c621391d58e76a7183d3a33ec2e510d69139f629cbf301c03d100400 := by decide +kernel
theorem case2Factor2_2 : table 32 (S 19 ⟨0, 1, 0, false, 1, 1, -16, 1, 2⟩) = 0x674de87819ef834fb895c4514bf0a1bc8e6c10b4545b88a5c3f3c52e238d501126660ff040100000 := by decide +kernel
theorem case2Factor2_3 : table 32 (S 19 ⟨0, 1, 0, false, 1, 1, -16, 1, 3⟩) = 0x4517790a15753d78e4e218b7e1d93ec425402dc42db83987699f693b16054bf3287bb10040000000 := by decide +kernel
theorem case2Factor2_4 : table 32 (S 19 ⟨0, 1, 0, false, 1, 1, -16, 1, 4⟩) = 0x9f12b924f9524a7e324c962892737dcb62ae42d81726a8df8689d03e3e5ee7f2de84010000000000 := by decide +kernel
theorem case2Factor2_5 : table 32 (S 19 ⟨0, 1, 0, false, 1, 1, -16, 1, 5⟩) = 0xa0de39f4e4af11ae6b5e5a851500e1485caa4ebad34af846cd5c32dde6a452f91004000000000000 := by decide +kernel
theorem case2Factor2_6 : table 32 (S 19 ⟨0, 1, 0, false, 1, 1, -16, 1, 6⟩) = 0xf589e1764041278e15b7cbf4546e731a7c84a38cebb820a2e0f6b2901469e0401000000000000000 := by decide +kernel
theorem case2Factor2_7 : table 32 (S 19 ⟨0, 1, 0, false, 1, 1, -16, 1, 7⟩) = 0xf733f1401fb12f0afde8931c9da12c2c6690afe89cc507d989f5f6821f7100400000000000000000 := by decide +kernel
theorem case2Factor2_8 : table 32 (S 19 ⟨0, 1, 0, false, 1, 1, -16, 1, 8⟩) = 0x10d2cb9dcc82207812f36bd7c46fb31395d1acf525976023ca2f9a5d840100000000000000000000 := by decide +kernel
theorem case2Factor2_9 : table 32 (S 19 ⟨0, 1, 0, false, 1, 2, -32, 1, 0⟩) = 0xdda9ac7dc0f8e38b8e40f7dbac98a41e518bb163931683c418bd25f718aff315cda0e18440ff4401 := by decide +kernel
theorem case2Factor2_10 : table 32 (S 19 ⟨0, 1, 0, false, 1, 2, -32, 1, 1⟩) = 0x74afbdd2693242b44a41132436859244d5bf794758d5b4e3e89bdf88dac9688bb1d0620b7b100400 := by decide +kernel
theorem case2Factor2_11 : table 32 (S 19 ⟨0, 1, 0, false, 1, 2, -32, 1, 2⟩) = 0x37c8f5cb1c13217a3b90192272e6dcc1b4640736140a66fac7bcb2caba972595c3d45ae440100000 := by decide +kernel
theorem case2Factor2_12 : table 32 (S 19 ⟨0, 1, 0, false, 1, 2, -32, 1, 3⟩) = 0xc96a1f2175c2e6f86720d76ac13c73e9e159bafbcfae00dbe69be5df5190cb1ea25b710040000000 := by decide +kernel
theorem case2Factor2_13 : table 32 (S 19 ⟨0, 1, 0, false, 2, 1, -8, 1, 0⟩) = 0xc4d18f3a7b4ad55931afcf60fcc418fba77c919471abc6844a3cd5c7363d8bf2d8443c7c440fa401 := by decide +kernel
theorem case2Factor2_14 : table 32 (S 19 ⟨0, 1, 0, false, 2, 1, -8, 1, 1⟩) = 0x983c83f52c1f899ab6d5037357e3b5de95acb8c966b19f0b82c863e1c1b4a18934b3d3303e100400 := by decide +kernel
theorem case2Factor2_15 : table 32 (S 19 ⟨0, 1, 0, false, 2, 1, -8, 1, 2⟩) = 0xdbb004eaf38a3417989cd85f35ef3c4110730cfd63aa8c630220a30ee63602b84e9980f640100000 := by decide +kernel
theorem case2Factor2_16 : table 32 (S 19 ⟨0, 1, 0, false, 2, 1, -8, 1, 3⟩) = 0xda471e306b6c8b048f621f9a9bbd84f84a1be5b95d69da1a08b11e6ac56b14b5ba03d10040000000 := by decide +kernel
theorem case2Factor1_17 : table 32 (V 9 ⟨0, 1, 1, false, 1, 1, -16, 1, 0⟩) = 0x100402409 := by decide +kernel
theorem case2Factor2_26 : table 32 (S 19 ⟨0, 1, 1, true, 1, 1, 8, 1, 0⟩) = 0x3791808e7bb1955695af2d20f3001800e77335948aebc9404abf95c8923d70b2d7803c8004002001 := by decide +kernel
theorem case2Factor1_27 : table 32 (V 9 ⟨0, 1, 2, false, 1, 1, -16, 1, 0⟩) = 0x40100802009024 := by decide +kernel
theorem case2Factor2_33 : table 32 (S 19 ⟨0, 1, 2, true, 1, 1, 8, 1, 1⟩) = 0x980293f6c51fb58ab51c034bc7e03cdea97cbb28668d8f086fc85b31c23da1b5e4b01e3001000400 := by decide +kernel
theorem case2Factor1_34 : table 32 (V 9 ⟨0, 1, 3, false, 1, 1, -16, 1, 0⟩) = 0x100401c0701c07015054 := by decide +kernel
theorem case2Factor2_39 : table 32 (S 19 ⟨0, 1, 3, true, 1, 1, 8, 1, 2⟩) = 0x20f00adef37274182c9c241f39db3cbb507cb8fd98ea836702dbe300e236f9f8412d800600100000 := by decide +kernel
theorem case2Factor1_40 : table 32 (V 9 ⟨0, 1, 4, false, 1, 1, -16, 1, 0⟩) = 0x401006018054150380e01f87e := by decide +kernel
theorem case2Factor2_44 : table 32 (S 19 ⟨0, 1, 4, true, 1, 1, 8, 1, 3⟩) = 0xda780e33866cb4148c8f1fa48bbe6df8750be6385d554a19e9b120bac68614896a00200040000000 := by decide +kernel
theorem case2Factor1_45 : table 32 (V 9 ⟨0, 1, 5, true, 1, 1, 8, 1, 0⟩) = 0x3c0f43d0ff03c08c230461181f87e := by decide +kernel
theorem case2Factor2_49 : table 32 (S 19 ⟨0, 1, 5, true, 1, 1, 8, 1, 4⟩) = 0xdeaf4f780bcf97a226f452e57f7ba1fa786631e3428f35206a2c4d1ed4a4bffc00a0010000000000 := by decide +kernel
theorem case2Factor1_50 : table 32 (V 9 ⟨0, 1, 6, true, 1, 1, 8, 1, 0⟩) = 0xf03c0f03c87a1e43d0f8c230380e015054 := by decide +kernel
theorem case2Factor2_55 : table 32 (S 19 ⟨0, 1, 6, true, 1, 1, 8, 1, 5⟩) = 0xd577fd9e643846bbc57a21140a87d1fb80dd0c2cb6539dc4df40b797c5a453c30004000000000000 := by decide +kernel
theorem case2Factor2_56 : table 32 (S 19 ⟨0, 1, 6, true, 2, 1, 4, 1, 0⟩) = 0x18018019fa9dd9a97d941970eaf0af4a04a82d7f5705744a3de10e1cb7c03c03c03d001001001001 := by decide +kernel
theorem case2Factor1_57 : table 32 (V 9 ⟨0, 1, 7, true, 1, 1, 8, 1, 0⟩) = 0x3c0f02d0b41685a87a1ef03c0541501c07009024 := by decide +kernel
theorem case2Factor2_63 : table 32 (S 19 ⟨0, 1, 7, true, 1, 1, 8, 1, 6⟩) = 0x6913feb029f68ec8da108ab12e07e7dc9e7737a7459764ee04c55ec9db0f0e001000000000000000 := by decide +kernel
theorem case2Factor2_65 : table 32 (S 19 ⟨0, 1, 7, true, 2, 1, 4, 1, 1⟩) = 0xba0b489203f528702996d0509a236b6354d7260b4a32960ac67243a8e38f6905a43d000c00800400 := by decide +kernel
theorem case2Factor1_66 : table 32 (V 9 ⟨0, 1, 8, true, 1, 1, 8, 1, 0⟩) = 0xf03c0781e02d0b40f03c43d0f601801c0700802002409 := by decide +kernel
theorem case2Factor2_73 : table 32 (S 19 ⟨0, 1, 8, true, 1, 1, 8, 1, 7⟩) = 0xad1a94eb959bb25271caf9691f4df6726f1874cb5c676a7b089d7844784000400000000000000000 := by decide +kernel
theorem case2Factor2_74 : table 32 (S 19 ⟨0, 1, 8, true, 1, 2, 16, 1, 0⟩) = 0x21e40092f799e5e292ff1bc469ed63d29af16980061fa66994c38af1297f15e3d387c00f10004001 := by decide +kernel
theorem case2Factor2_75 : table 32 (S 19 ⟨0, 1, 8, true, 1, 2, 16, 1, 1⟩) = 0xafc47cd843368e40128696755622b81d6637698083eb733d2fe52e4692b8f6155bf0f0c002000400 := by decide +kernel
theorem case2Factor2_78 : table 32 (S 19 ⟨0, 1, 8, true, 2, 1, 4, 1, 2⟩) = 0xc1094e365b2788207b938344198fafa044de495e81aac90ed44ff368e29f4ef2da00600300100000 := by decide +kernel
theorem case2Factor1_79 : table 32 (V 9 ⟨0, 1, 9, true, 1, 1, 8, 1, 0⟩) = 0xcb72df03c03c0f00f03c03c0f4010010040040100100400401 := by decide +kernel
theorem case2Factor2_87 : table 32 (S 19 ⟨0, 1, 9, true, 1, 1, 8, 1, 8⟩) = 0xbf2a12ac9fce5fb2abcdfb9a68c67e647c50d6e2e869c3f1b7b775e1200100000000000000000000 := by decide +kernel
theorem case2Factor2_90 : table 32 (S 19 ⟨0, 1, 9, true, 1, 2, 16, 1, 2⟩) = 0x950de74c190cc3400c95381143d4a13fce63b4b4a81b8721c3088521a78dac5129620f0c00100000 := by decide +kernel
theorem case2Factor2_91 : table 32 (S 19 ⟨0, 1, 9, true, 1, 2, 16, 1, 3⟩) = 0x4527a909dc7501a8e70f188731dab3c419d02e2d2d86e984889f55eb15ec4bcbf878400040000000 := by decide +kernel
theorem case2Factor2_95 : table 32 (S 19 ⟨0, 1, 9, true, 2, 1, 4, 1, 3⟩) = 0x2e009c4322285048c8a428b0d88f8ece1b79f848626acc3d0bf9224fb348de10f280100040000000 := by decide +kernel
theorem case2Factor0_96 : table 64 (U ⟨0, 3, 0, false, 1, 1, -16, 1, 0⟩) = 0x40000000 := by decide +kernel
theorem case2Factor0_144 : table 64 (U ⟨0, 5, 0, false, 1, 1, -16, 1, 0⟩) = 0x4000000000000 := by decide +kernel
theorem case2Factor0_168 : table 64 (U ⟨0, 7, 0, false, 1, 1, -16, 1, 0⟩) = 0x400000000000000000 := by decide +kernel
theorem case2Factor0_178 : table 64 (U ⟨0, 9, 0, false, 1, 1, -16, 1, 0⟩) = 0x40000000000000000000000 := by decide +kernel
theorem case2Factor0_180 : table 64 (U ⟨1, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 := by decide +kernel
theorem case2Factor2_180 : table 32 (S 19 ⟨1, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x1 := by decide +kernel
theorem case2Factor2_181 : table 32 (S 19 ⟨1, 0, 0, false, 0, 0, 0, 1, 1⟩) = 0x400 := by decide +kernel
theorem case2Factor2_182 : table 32 (S 19 ⟨1, 0, 0, false, 0, 0, 0, 1, 2⟩) = 0x100000 := by decide +kernel
theorem case2Factor2_183 : table 32 (S 19 ⟨1, 0, 0, false, 0, 0, 0, 1, 3⟩) = 0x40000000 := by decide +kernel
theorem case2Factor2_184 : table 32 (S 19 ⟨1, 0, 0, false, 0, 0, 0, 1, 4⟩) = 0x10000000000 := by decide +kernel
theorem case2Factor2_185 : table 32 (S 19 ⟨1, 0, 0, false, 0, 0, 0, 1, 5⟩) = 0x4000000000000 := by decide +kernel
theorem case2Factor2_186 : table 32 (S 19 ⟨1, 0, 0, false, 0, 0, 0, 1, 6⟩) = 0x1000000000000000 := by decide +kernel
theorem case2Factor2_187 : table 32 (S 19 ⟨1, 0, 0, false, 0, 0, 0, 1, 7⟩) = 0x400000000000000000 := by decide +kernel
theorem case2Factor2_188 : table 32 (S 19 ⟨1, 0, 0, false, 0, 0, 0, 1, 8⟩) = 0x100000000000000000000 := by decide +kernel
theorem case2Factor2_189 : table 32 (S 19 ⟨1, 0, 0, false, 0, 0, 0, 1, 9⟩) = 0x40000000000000000000000 := by decide +kernel
theorem case2Factor2_190 : table 32 (S 19 ⟨1, 0, 0, false, 0, 0, 0, 1, 10⟩) = 0x10000000000000000000000000 := by decide +kernel
theorem case2Factor2_191 : table 32 (S 19 ⟨1, 0, 0, false, 0, 0, 0, 1, 11⟩) = 0x4000000000000000000000000000 := by decide +kernel
theorem case2Factor2_192 : table 32 (S 19 ⟨1, 0, 0, false, 0, 0, 0, 1, 12⟩) = 0x1000000000000000000000000000000 := by decide +kernel
theorem case2Factor2_193 : table 32 (S 19 ⟨1, 0, 0, false, 0, 0, 0, 1, 13⟩) = 0x400000000000000000000000000000000 := by decide +kernel
theorem case2Factor2_194 : table 32 (S 19 ⟨1, 0, 0, false, 0, 0, 0, 1, 14⟩) = 0x100000000000000000000000000000000000 := by decide +kernel
theorem case2Factor2_195 : table 32 (S 19 ⟨1, 0, 0, false, 0, 0, 0, 1, 15⟩) = 0x40000000000000000000000000000000000000 := by decide +kernel
theorem case2Factor2_196 : table 32 (S 19 ⟨1, 0, 0, false, 0, 0, 0, 1, 16⟩) = 0x10000000000000000000000000000000000000000 := by decide +kernel
theorem case2Factor2_197 : table 32 (S 19 ⟨1, 0, 0, false, 0, 0, 0, 1, 17⟩) = 0x4000000000000000000000000000000000000000000 := by decide +kernel
theorem case2Factor2_198 : table 32 (S 19 ⟨1, 0, 0, false, 0, 0, 0, 1, 18⟩) = 0x1000000000000000000000000000000000000000000000 := by decide +kernel
theorem case2Factor2_199 : table 32 (S 19 ⟨1, 0, 0, false, 0, 0, 0, 1, 19⟩) = 0x400000000000000000000000000000000000000000000000 := by decide +kernel
theorem case2Factor2_200 : table 32 (S 19 ⟨1, 0, 1, false, 1, 1, 24, 1, 0⟩) = 0x3cba71467a99d942e52e6c7d9fc02a3f9af0f1fbe21766d35b3daff12ba05dd8a97738b0e4006001 := by decide +kernel
theorem case2Factor2_201 : table 32 (S 19 ⟨1, 0, 1, false, 1, 1, 24, 1, 1⟩) = 0xb759c38043ccb0679d2e727dbdc8231d44788d528d432113a65b6e4463d6b925b1532ab3c3000400 := by decide +kernel
theorem case2Factor2_202 : table 32 (S 19 ⟨1, 0, 1, false, 1, 1, 24, 1, 2⟩) = 0x5314d74d6159d15bb1b7bd26dda0a12ab77d5de45dddc044ac089875ffae954fc01dad1200100000 := by decide +kernel
theorem case2Factor2_203 : table 32 (S 19 ⟨1, 0, 1, false, 1, 1, 24, 1, 3⟩) = 0x67a7a0c69476efd49febb56a51db1de34550d3df5aaf066488be65cca2479300eb2c600040000000 := by decide +kernel
theorem case2Factor2_204 : table 32 (S 19 ⟨1, 0, 1, false, 1, 1, 24, 1, 4⟩) = 0x5d768bb52a5cd9474d3a1b689e25fda40ea6b1b7c8b9f6e909a30028aca7846381e0010000000000 := by decide +kernel
theorem case2Factor2_205 : table 32 (S 19 ⟨1, 0, 1, false, 1, 1, 24, 1, 5⟩) = 0xbf5ca1ca99c072e8c6d55abbbe7e5e1494a143b8bef42ac56266065e28f1f9490004000000000000 := by decide +kernel
theorem case2Factor2_206 : table 32 (S 19 ⟨1, 0, 1, false, 1, 1, 24, 1, 6⟩) = 0x323a04f829f19d289b7c897419fb2090f055d6110fa7bff30045f5d8be12a001000000000000000 := by decide +kernel
theorem case2Factor2_207 : table 32 (S 19 ⟨1, 0, 1, false, 1, 1, 24, 1, 7⟩) = 0x36a926560e9237aafc0be9a64cd0f736f728e40968a0d12b7e7cc548b0c000400000000000000000 := by decide +kernel
theorem case2Factor2_208 : table 32 (S 19 ⟨1, 0, 1, false, 1, 2, 48, 1, 0⟩) = 0xea9e2f46a003acb1e1fb712568bd7150d182b97e0cbc8d74514f5968adc5907e82f44398d1e0c001 := by decide +kernel
theorem case2Factor2_209 : table 32 (S 19 ⟨1, 0, 1, false, 2, 1, 12, 1, 0⟩) = 0x3c7b152dc0b1b8412efb792c9a20367f67776674b5689f4df634a0a8917e321619aa2cb3c9003001 := by decide +kernel
theorem case2Factor2_210 : table 32 (S 19 ⟨1, 0, 1, false, 2, 1, 12, 1, 1⟩) = 0x8b51dd2c5153ade46053fc821f45ade9ba929f5a3a4d761f6ae5b366e4f716a9beb5a6c01800400 := by decide +kernel
theorem case2Factor2_211 : table 32 (S 19 ⟨1, 0, 1, false, 2, 1, 12, 1, 2⟩) = 0x88c8fadca716f02e44217996eec73c28ce5b5cbbdd9153b092dbc2522723d990c1ff600900100000 := by decide +kernel
theorem case2Factor2_212 : table 32 (S 19 ⟨1, 0, 1, false, 2, 1, 12, 1, 3⟩) = 0xc978043601db0b144f5dc536cbbd9e1a54660d615e2fdf25e97631961d2e484fe6bc300040000000 := by decide +kernel
theorem case2Factor2_213 : table 32 (S 19 ⟨1, 0, 1, true, 1, 1, -12, 1, 0⟩) = 0xc03b1a99c04af84e9afb836c95a4367d2778627447289079f6c7e0a7357eca56161e2c48890f9401 := by decide +kernel
theorem case2Factor2_214 : table 32 (S 19 ⟨1, 0, 1, true, 1, 1, -12, 1, 1⟩) = 0x88a0dd12c15044e45ec3ff6f1f797dea37929fca39a4761fbae63e66da271548be8976c3d900400 := by decide +kernel
theorem case2Factor2_225 : table 32 (S 19 ⟨1, 0, 2, true, 1, 1, -12, 1, 2⟩) = 0x7388f4e8a7e5b021802182d6e1033cd38e5468bb1ed15c149220825da32322d0cdcb60f340100000 := by decide +kernel
theorem case2Factor2_233 : table 32 (S 19 ⟨1, 0, 3, true, 1, 1, -12, 1, 3⟩) = 0xc9471435f0db34044c94c5085bbe531a6ab60e905e0f4f2608760d861ec3486f36bfc10040000000 := by decide +kernel
theorem case2Factor2_240 : table 32 (S 19 ⟨1, 0, 4, true, 1, 1, -12, 1, 4⟩) = 0x1ddf88e44e8ed12e76b4022575760df38e4c09efe4f65aa597949d9d0a420f08eed4010000000000 := by decide +kernel
theorem case2Factor2_241 : table 32 (S 19 ⟨1, 0, 4, true, 2, 1, -6, 1, 0⟩) = 0x82c517aef75ebb280ef3b2c31282868d44a513bb025f7bd42afab4a312808d8f24a11fc6424fac01 := by decide +kernel
theorem case2Factor2_247 : table 32 (S 19 ⟨1, 0, 5, true, 1, 1, -12, 1, 5⟩) = 0xe2583d630810f066c5ba2107b2ef65416f2a8b8e936b83ec0d9f6936cc60fbba9004000000000000 := by decide +kernel
theorem case2Factor2_249 : table 32 (S 19 ⟨1, 0, 5, true, 2, 1, -6, 1, 1⟩) = 0x7b65ccd9ee4f511b24071d9ed704c96371316c90789fc88b9d2d7b7b2decab6ff6a8911b3e500400 := by decide +kernel
theorem case2Factor2_256 : table 32 (S 19 ⟨1, 0, 6, true, 1, 1, -12, 1, 6⟩) = 0x798f40ce897221328210f400d81f66b080438382b6f9ad950907ed5243ede7401000000000000000 := by decide +kernel
theorem case2Factor2_259 : table 32 (S 19 ⟨1, 0, 6, true, 2, 1, -6, 1, 2⟩) = 0x464de19192268bc941971e387957afe5b3335f3dc3f1b73c4daca24312d22890dd8cd8f7c0100000 := by decide +kernel
theorem case2Factor2_267 : table 32 (S 19 ⟨1, 0, 7, true, 1, 1, -12, 1, 7⟩) = 0x7e28beff2fdfd322701f52dde9436026e404cf263dad957396d4dee22f9100400000000000000000 := by decide +kernel
theorem case2Factor2_268 : table 32 (S 19 ⟨1, 0, 7, true, 1, 2, -24, 1, 0⟩) = 0xbffa7e827a62994ce12e903d90042abcdafed5fb1a5768f75bbeeffe9fa09e98a653384ba40f6401 := by decide +kernel
theorem case2Factor2_272 : table 32 (S 19 ⟨1, 0, 7, true, 2, 1, -6, 1, 3⟩) = 0x453e8d6c5caada6af7c0d955688c4223919f988ced1dfa7ae6a613d251b0f12d55a3d90040000000 := by decide +kernel
theorem case2Factor2_281 : table 32 (S 19 ⟨1, 0, 8, true, 1, 1, -12, 1, 8⟩) = 0xdcd3d8ba62451fb37fe11c66b3eb7c59fafef1ec79261b7f046adaae140100000000000000000000 := by decide +kernel
theorem case2Factor2_283 : table 32 (S 19 ⟨1, 0, 8, true, 1, 2, -24, 1, 1⟩) = 0xb7655383aecc8eb79ec372416dcbce1d7aa88e9f8d7bf1104b5b50d4601bb9196150c7b3fc100400 := by decide +kernel
theorem case2Factor2_284 : table 32 (S 19 ⟨1, 0, 8, true, 1, 2, -24, 1, 2⟩) = 0xa954d87961a2915415b73f66d224a1d1f77269e49e9dcf80acf3d879cbae670fcfa9adea40100000 := by decide +kernel
theorem case2Factor2_289 : table 32 (S 19 ⟨1, 0, 8, true, 2, 1, -6, 1, 4⟩) = 0xabf7da6ee951810eeca9715e6d4ec6909c794efd85d47e0bd71cd72f33978021cf4c010000000000 := by decide +kernel
theorem case2Factor2_290 : table 32 (S 19 ⟨1, 0, 8, true, 3, 1, -4, 1, 0⟩) = 0xe4418fadfa5e99a64994e330e4d4afb244a7997fa5457b7e3d1b4e1313c0c043cf8900ec410fb401 := by decide +kernel
theorem case2Factor0_311 : table 64 (U ⟨1, 1, 0, false, 1, 1, 24, 1, 0⟩) = 0xfafbe71ed0588ae9382a63f7d8763aabc289c667b1d31dd033d1e3e1c1d96f643b414323f3384c4aae8af7e4d153e1731f3682333ac4e84e0fe2c2698f69fc31682944b4780f700c0140200300400400 := by decide +kernel
theorem case2Factor2_319 : table 32 (S 19 ⟨1, 1, 0, false, 1, 1, 24, 1, 8⟩) = 0xc42fa2341a39607a67103d8ed4382b52413e1b4497a7aae0f49b2b73600100000000000000000000 := by decide +kernel
theorem case2Factor2_321 : table 32 (S 19 ⟨1, 1, 0, false, 1, 2, 48, 1, 1⟩) = 0xcc0314f5882185d8def69f4beab99644c696e32062bbb0b3096b9f90a644ec87d53daad686000400 := by decide +kernel
theorem case2Factor2_322 : table 32 (S 19 ⟨1, 1, 0, false, 1, 2, 48, 1, 2⟩) = 0x3fecf9ff63bbd3462a4529de338edc7b7a5ba87d971347fa323fccd942f5ebbed0e2c32400100000 := by decide +kernel
theorem case2Factor2_323 : table 32 (S 19 ⟨1, 1, 0, false, 1, 2, 48, 1, 3⟩) = 0xafd504d66bbcad421547a93e013e54d81b85d36384d6a1440b13e743f5ee51c70d28c00040000000 := by decide +kernel
theorem case2Factor2_402 : table 32 (S 19 ⟨1, 1, 9, true, 1, 2, -24, 1, 3⟩) = 0x679770c55d76cf449c06b554c1d8d4e379c0d0125a90166769be595ca1aa933e3b2f910040000000 := by decide +kernel
theorem case2Factor0_407 : table 64 (U ⟨1, 2, 0, false, 1, 1, 24, 1, 0⟩) = 0xe53dcc0e12163c62f049d39e1f4ec502dea6d79898498a0d283a54e1bf3cae2336aa2cb1fbb350452fa007f28ea62392e4bad2a046885d62e3fb02247b19f50bdee55a58f30fa80f0140180180100000 := by decide +kernel
theorem case2Factor0_475 : table 64 (U ⟨1, 3, 0, false, 1, 1, 24, 1, 0⟩) = 0x8e31f03aefd13b05ea91669d5bca0f40b7d3929706dba6503667e21364c74015f74dcc5eed1bdd59918234333013102876aae86c7a2d17edcbcbbe5e0e73e3fa81d9ce152f0f8c0a00a0080040000000 := by decide +kernel
theorem case2Factor0_523 : table 64 (U ⟨1, 4, 0, false, 1, 1, 24, 1, 0⟩) = 0x380d9979b0c9db4076b7a1c592b14786f404b944a366219e110e6fd44a1e23f8936d807ef869026c04fe9d9e14393e2b6e11ca431b12cfdf7590d4e493b79cda53d9d43fb46f4603c028010000000000 := by decide +kernel
theorem case2Factor0_558 : table 64 (U ⟨1, 5, 0, false, 1, 1, 24, 1, 0⟩) = 0xe5b579d65be2ee4d724bf4dbda049dccbea5780dac620b546283779cb087fb43269012412b00e2d7588b5a6042e83d09cc319d522c8221d0fe6f476fa2779869dc4cfe9fbdc01500c004000000000000 := by decide +kernel
theorem case2Factor0_582 : table 64 (U ⟨1, 6, 0, false, 1, 1, 24, 1, 0⟩) = 0x6470e917e689b9206ed9dd2d488abb6f4e2ecdd3e08b1b7f372567f68a86516821be27a2bde74f6fbfd254fe77592bb091f26de43629adc9b91f4431b1797ade66a494da807003801000000000000000 := by decide +kernel
theorem case2Factor0_598 : table 64 (U ⟨1, 7, 0, false, 1, 1, 24, 1, 0⟩) = 0xf6065c0586e8600bac0910cb0ce2370f5a63c988bd31a85968989ea092c0ad81a739cce4bcb3f0bfb44d67119f859a630560737b6459ad4f0ce1dc23a817dd50773afc02401000400000000000000000 := by decide +kernel
theorem case2Factor0_608 : table 64 (U ⟨1, 8, 0, false, 1, 1, 24, 1, 0⟩) = 0x6849e31d99bb66fecdd53260557f85693f05fdf4dc62401d48d90bd915bb5eea99984d1583ee4b62906ae1d75c28d7716d7673504fa3163b608b054f541e2ce3594dcb40480100000000000000000000 := by decide +kernel
theorem case2Factor0_613 : table 64 (U ⟨1, 9, 0, false, 1, 1, 24, 1, 0⟩) = 0x185daa0a6dec4a19a242ad4585d6e9a6d4e783e70ed049de90e1d65e04e3e947ebf5582061acd5e272586a058b1d17723b7d363db7cb5f4e591d650574df1556ef370140040000000000000000000000 := by decide +kernel
theorem case2Factor0_615 : table 64 (U ⟨2, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x8708747a4024024026f76ea6765a5ea40a40a6ff6f06f4604682a7b66d635574ab2daf5a05a83d8018018019fa9dd9a97d941970eaf0af4a04a82d7f5705744a3de10e1cb7c03c03c03d001001001001 := by decide +kernel
theorem case2Factor2_635 : table 32 (S 19 ⟨2, 0, 1, false, 1, 1, -96, 1, 0⟩) = 0xf60f282fb7640a4b27a0a5d93af11f7ae67e31c5360fa97f38910245ebaeca9b10183f27487e4401 := by decide +kernel
theorem case2Factor2_636 : table 32 (S 19 ⟨2, 0, 1, false, 1, 1, -96, 1, 1⟩) = 0x6de2b5406562178fab092f109f5ae3928c89f9adb4daa9bb8a632f1659aa010244ee746573100400 := by decide +kernel
theorem case2Factor2_637 : table 32 (S 19 ⟨2, 0, 1, false, 1, 1, -96, 1, 2⟩) = 0x6becf01bb07f961fcee836c83032fdeeb91cee32a13ed31669880ce30101fbb18c72ab440100000 := by decide +kernel
theorem case2Factor2_638 : table 32 (S 19 ⟨2, 0, 1, false, 1, 1, -96, 1, 3⟩) = 0x9b607e5fc22f9ac9f8a4bb98fa537f0aab27a380914ef339a60b1500c1502ec71556710040000000 := by decide +kernel
theorem case2Factor2_639 : table 32 (S 19 ⟨2, 0, 1, false, 1, 1, -96, 1, 4⟩) = 0xb9d4e68141d9c6f041d00625be4cd2bccb2c3532a12d1d8c84e7078bd17670807844010000000000 := by decide +kernel
theorem case2Factor2_640 : table 32 (S 19 ⟨2, 0, 1, false, 1, 1, -96, 1, 5⟩) = 0xd71dea2db6fad1d4b93d8abe7dcbea11d866cf522440688725421f7daed0cc5b1004000000000000 := by decide +kernel
theorem case2Factor2_641 : table 32 (S 19 ⟨2, 0, 1, false, 1, 1, -96, 1, 6⟩) = 0xc50e418fd5c2a7c780c64a8cf7823d389280dad303e578de10bc87111ef154401000000000000000 := by decide +kernel
theorem case2Factor2_642 : table 32 (S 19 ⟨2, 0, 1, false, 1, 1, -96, 1, 7⟩) = 0x48488df45548f968cd2d863a4b1ba65cd1bdeef3b0c7d652cc98aa6ce0f100400000000000000000 := by decide +kernel
theorem case2Factor2_643 : table 32 (S 19 ⟨2, 0, 1, false, 1, 2, -192, 1, 0⟩) = 0xbe9d5303f03de1ccc401be9d5303f03de1ccc401be9d5303f03de1ccc401be9d5303f03de1ccc401 := by decide +kernel
theorem case2Factor2_644 : table 32 (S 19 ⟨2, 0, 1, false, 2, 1, -48, 1, 0⟩) = 0x11de2082a0f8ecbde5fb8b65670971ab918d0d7eeffc825051ad196719c56c3e8cd0436391ef0401 := by decide +kernel
theorem case2Factor2_645 : table 32 (S 19 ⟨2, 0, 1, false, 2, 1, -48, 1, 1⟩) = 0xcc3c04f66921b948dcfb9f733aba5b44f886e0d1628360b0e86b9f80a5adecb7453e47d6b9100400 := by decide +kernel
theorem case2Factor2_646 : table 32 (S 19 ⟨2, 0, 1, false, 2, 1, -48, 1, 2⟩) = 0xbcacf5cb634093499e45d29e3c3adc813a541c7d655347ce32bc8cd686f510fedee6c3d840100000 := by decide +kernel
theorem case2Factor2_647 : table 32 (S 19 ⟨2, 0, 1, false, 2, 1, -48, 1, 3⟩) = 0xafea14d586bc91d216aaa901113d9dd82395d08e84e87147e613d7d3f60351f81d2b310040000000 := by decide +kernel
theorem case2Factor2_675 : table 32 (S 19 ⟨2, 0, 4, true, 1, 1, 48, 1, 4⟩) = 0x92b24b00e9d4d6845814a4fab1991c12299e386ad5714480edb388097e8e310fe3c0010000000000 := by decide +kernel
theorem case2Factor2_682 : table 32 (S 19 ⟨2, 0, 5, true, 1, 1, 48, 1, 5⟩) = 0xbacbcba946e9c2119152abcf7f7d207f4f9bf134568c9ccb94ddccd5cb97f0520004000000000000 := by decide +kernel
theorem case2Factor2_691 : table 32 (S 19 ⟨2, 0, 6, true, 1, 1, 48, 1, 6⟩) = 0x9eebfe1fe8a34610feda1abaffc00f47112320fafbce34befd883b9dabb154001000000000000000 := by decide +kernel
theorem case2Factor2_702 : table 32 (S 19 ⟨2, 0, 7, true, 1, 1, 48, 1, 7⟩) = 0xc9f4b3ee52398ea6f7aca208d0b57b05ce273e3c0da5eaf164e66a03398000400000000000000000 := by decide +kernel
theorem case2Factor2_703 : table 32 (S 19 ⟨2, 0, 7, true, 1, 2, 96, 1, 0⟩) = 0x64f279bb7984a44a3a0569934d51f81a67195c5c64fa64b386b4249dfae31db1fac3fd508718001 := by decide +kernel
theorem case2Factor2_716 : table 32 (S 19 ⟨2, 0, 8, true, 1, 1, 48, 1, 8⟩) = 0x9aab1df325084b967fa706d781c232c551db1c6cdd0d812b6de72fa6c00100000000000000000000 := by decide +kernel
theorem case2Factor2_718 : table 32 (S 19 ⟨2, 0, 8, true, 1, 2, 96, 1, 1⟩) = 0x6ddc65438c62279fa8e82f2e8f590e92b299fa44b4e479b8676310065a47013cd4ed7d654c000400 := by decide +kernel
theorem case2Factor2_719 : table 32 (S 19 ⟨2, 0, 8, true, 1, 2, 96, 1, 2⟩) = 0xf5fec0c5bbf4b96dc8ee792c8cc72f1dab9dfae3d253e2956663c0c19410dcfb17032a4800100000 := by decide +kernel
theorem case2Factor0_746 : table 64 (U ⟨2, 1, 0, false, 1, 1, -96, 1, 0⟩) = 0x6c643cfa381aa0add618842dfd1f2f490203e87b2b3041ef020f86d6b60b89ba8cb3541eefd8d02dba0b489203f528702996d0509a236b6354d7260b4a32960ac67243a8e38f6905a43d000c00800400 := by decide +kernel
theorem case2Factor2_754 : table 32 (S 19 ⟨2, 1, 0, false, 1, 1, -96, 1, 8⟩) = 0x83e3e2da02cf0404da57275b7ab9a7888ef36595d86c3a4f93aa0152440100000000000000000000 := by decide +kernel
theorem case2Factor2_756 : table 32 (S 19 ⟨2, 1, 0, false, 1, 2, -192, 1, 1⟩) = 0x676cbf535e718350647eae4bcf73882aa4404454f569ef93b2dfc620242a4008ffb3dc98e7100400 := by decide +kernel
theorem case2Factor2_757 : table 32 (S 19 ⟨2, 1, 0, false, 1, 2, -192, 1, 2⟩) = 0x7a23e61d2e34d458d9242430a66eb374499b2b11f779617d4586c2d2f40ffb7e2710d56c40100000 := by decide +kernel
theorem case2Factor2_758 : table 32 (S 19 ⟨2, 1, 0, false, 1, 2, -192, 1, 3⟩) = 0x89b738d670e2e1513c8f3dfe4c8449f24f8132368a86b0fc8a296760b696f3b8858cf10040000000 := by decide +kernel
theorem case2Factor2_837 : table 32 (S 19 ⟨2, 1, 9, true, 1, 2, 96, 1, 3⟩) = 0x9b5eae5c2f2fa459fb4dbba62a50720a93f7a0719170233a4b0b2a10c2a12ef80555800040000000 := by decide +kernel
theorem case2Factor0_842 : table 64 (U ⟨2, 2, 0, false, 1, 1, -96, 1, 0⟩) = 0x915f92ac99421b823692865c7e4611cc0c47ac5cf772b2b163cfba91ff8e169259ccc4c1dfb3bb25c1094e365b2788207b938344198fafa044de495e81aac90ed44ff368e29f4ef2da00600300100000 := by decide +kernel
theorem case2Factor0_910 : table 64 (U ⟨2, 3, 0, false, 1, 1, -96, 1, 0⟩) = 0x80dfb150eb3d6c462baf97922964124c710cfab1e991b462e2f6b01a64bfc3b6f0fcdbd9957c3df32e009c4322285048c8a428b0d88f8ece1b79f848626acc3d0bf9224fb348de10f280100040000000 := by decide +kernel
theorem case2Factor0_958 : table 64 (U ⟨2, 4, 0, false, 1, 1, -96, 1, 0⟩) = 0xa7925ca6885869c8f59c72222b9faae4d1d1d06d0b8c1b7ef46fda8302f53d85e412ffb6c61535cf50b4342476baa72043ccb0de63b454ce3554ca3388cda1bfca7c9ecdc6ff378f0050010000000000 := by decide +kernel
theorem case2Factor0_993 : table 64 (U ⟨2, 5, 0, false, 1, 1, -96, 1, 0⟩) = 0x73e236dcc83598772d08f0564a51b3de49741426fbec4bb9f7039928b7bfe9fc76b5a4a9e8ad13522124513eebbd51dce3cccdf4925d0d9aaba18888a386d7e184776f1f462d54018004000000000000 := by decide +kernel
theorem case2Factor0_1017 : table 64 (U ⟨2, 6, 0, false, 1, 1, -96, 1, 0⟩) = 0x308a4ac07af69917aa31e377f4dfd2c2c9df5fe17d6c13c5b7d7f6852f54b82bb8f0261716d9fec023d8b13f4ac2b70039095b77a6d42ad85260c6dfc24a72a3badb11b52dc007001000000000000000 := by decide +kernel
theorem case2Factor0_1033 : table 64 (U ⟨2, 7, 0, false, 1, 1, -96, 1, 0⟩) = 0x74d48e5fbc7c418610d1d08ed79b7645e17e07d91e75fa532cba3d1a69ca6cfaf56549cc16d6d3ae713032b45513c3480b339abad1f815c787ec22ff7d9500ab0db76699002000400000000000000000 := by decide +kernel
theorem case2Factor0_1043 : table 64 (U ⟨2, 8, 0, false, 1, 1, -96, 1, 0⟩) = 0x8d730b6cc42c71b58b193caf61112cbe935d7ad6e330006c38d17ce1349d6cf72dee85b2b4c19b1f54f852db0daa09d28f4d4d753eabda0bee1bafec9da4221a5375ad00900100000000000000000000 := by decide +kernel
theorem case2Factor0_1048 : table 64 (U ⟨2, 9, 0, false, 1, 1, -96, 1, 0⟩) = 0xa6cd7dc0ab7dfa8a2ad15d198156bfb9b613f4864dc8a460380e4177ae4cc6edff2b4607c313bf659f7afece2275e471a7385f5839ae99a4de56dc6f9cf0166fc3dc0280040000000000000000000000 := by decide +kernel

end
end Conjectures.Erdos.P931
