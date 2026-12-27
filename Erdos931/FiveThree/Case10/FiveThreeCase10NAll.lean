module
public import Erdos931.FiveThree.Case10.FiveThreeCase10N0
public import Erdos931.FiveThree.Case10.FiveThreeCase10N1
public import Erdos931.FiveThree.Case10.FiveThreeCase10N2

@[expose] public section
namespace Conjectures.Erdos.P931
noncomputable section
def case10NTree_1_3 : List ℕ := case10NShard_1 ++ case10NShard_2
theorem case10NTree_1_3_len : case10NTree_1_3.length = 678 := by simp only [case10NTree_1_3, List.length_append, case10NShard_1_length, case10NShard_2_length]
def case10NTree_0_3 : List ℕ := case10NShard_0 ++ case10NTree_1_3
theorem case10NTree_0_3_len : case10NTree_0_3.length = 1017 := by simp only [case10NTree_0_3, List.length_append, case10NShard_0_length, case10NTree_1_3_len]
abbrev case10NPacked : List ℕ := case10NTree_0_3
theorem case10NPacked_length : case10NPacked.length = 1017 := case10NTree_0_3_len
def case10N : List (List ℕ) := case10NPacked.map (fun x => (List.range 1017).map (getLimb 32 x))
theorem case10N_length : case10N.length = 1017 := by simp [case10N, case10NPacked_length]

open Packed53

/- Specialize dot to this case once. The equality below checks all coordinates,
inverse rows, and their order by definitional equality. -/
noncomputable def case10Dot1008 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨3,9,17⟩) case10Inverse1008) (
  Nat.add (scale (mul3 a b c ⟨5,9,17⟩) case10Inverse1009) (
  Nat.add (scale (mul3 a b c ⟨7,9,17⟩) case10Inverse1010) (
  Nat.add (scale (mul3 a b c ⟨9,9,17⟩) case10Inverse1011) (
  Nat.add (scale (mul3 a b c ⟨11,9,17⟩) case10Inverse1012) (
  Nat.add (scale (mul3 a b c ⟨13,9,17⟩) case10Inverse1013) (
  Nat.add (scale (mul3 a b c ⟨1,11,17⟩) case10Inverse1014) (
  Nat.add (scale (mul3 a b c ⟨3,11,17⟩) case10Inverse1015) (
  Nat.add (scale (mul3 a b c ⟨5,11,17⟩) case10Inverse1016) (
    0)))))))))

noncomputable def case10Dot960 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨3,1,17⟩) case10Inverse960) (
  Nat.add (scale (mul3 a b c ⟨5,1,17⟩) case10Inverse961) (
  Nat.add (scale (mul3 a b c ⟨7,1,17⟩) case10Inverse962) (
  Nat.add (scale (mul3 a b c ⟨9,1,17⟩) case10Inverse963) (
  Nat.add (scale (mul3 a b c ⟨11,1,17⟩) case10Inverse964) (
  Nat.add (scale (mul3 a b c ⟨13,1,17⟩) case10Inverse965) (
  Nat.add (scale (mul3 a b c ⟨15,1,17⟩) case10Inverse966) (
  Nat.add (scale (mul3 a b c ⟨17,1,17⟩) case10Inverse967) (
  Nat.add (scale (mul3 a b c ⟨19,1,17⟩) case10Inverse968) (
  Nat.add (scale (mul3 a b c ⟨21,1,17⟩) case10Inverse969) (
  Nat.add (scale (mul3 a b c ⟨23,1,17⟩) case10Inverse970) (
  Nat.add (scale (mul3 a b c ⟨25,1,17⟩) case10Inverse971) (
  Nat.add (scale (mul3 a b c ⟨27,1,17⟩) case10Inverse972) (
  Nat.add (scale (mul3 a b c ⟨29,1,17⟩) case10Inverse973) (
  Nat.add (scale (mul3 a b c ⟨1,3,17⟩) case10Inverse974) (
  Nat.add (scale (mul3 a b c ⟨3,3,17⟩) case10Inverse975) (
  Nat.add (scale (mul3 a b c ⟨5,3,17⟩) case10Inverse976) (
  Nat.add (scale (mul3 a b c ⟨7,3,17⟩) case10Inverse977) (
  Nat.add (scale (mul3 a b c ⟨9,3,17⟩) case10Inverse978) (
  Nat.add (scale (mul3 a b c ⟨11,3,17⟩) case10Inverse979) (
  Nat.add (scale (mul3 a b c ⟨13,3,17⟩) case10Inverse980) (
  Nat.add (scale (mul3 a b c ⟨15,3,17⟩) case10Inverse981) (
  Nat.add (scale (mul3 a b c ⟨17,3,17⟩) case10Inverse982) (
  Nat.add (scale (mul3 a b c ⟨19,3,17⟩) case10Inverse983) (
  Nat.add (scale (mul3 a b c ⟨21,3,17⟩) case10Inverse984) (
  Nat.add (scale (mul3 a b c ⟨23,3,17⟩) case10Inverse985) (
  Nat.add (scale (mul3 a b c ⟨25,3,17⟩) case10Inverse986) (
  Nat.add (scale (mul3 a b c ⟨1,5,17⟩) case10Inverse987) (
  Nat.add (scale (mul3 a b c ⟨3,5,17⟩) case10Inverse988) (
  Nat.add (scale (mul3 a b c ⟨5,5,17⟩) case10Inverse989) (
  Nat.add (scale (mul3 a b c ⟨7,5,17⟩) case10Inverse990) (
  Nat.add (scale (mul3 a b c ⟨9,5,17⟩) case10Inverse991) (
  Nat.add (scale (mul3 a b c ⟨11,5,17⟩) case10Inverse992) (
  Nat.add (scale (mul3 a b c ⟨13,5,17⟩) case10Inverse993) (
  Nat.add (scale (mul3 a b c ⟨15,5,17⟩) case10Inverse994) (
  Nat.add (scale (mul3 a b c ⟨17,5,17⟩) case10Inverse995) (
  Nat.add (scale (mul3 a b c ⟨19,5,17⟩) case10Inverse996) (
  Nat.add (scale (mul3 a b c ⟨21,5,17⟩) case10Inverse997) (
  Nat.add (scale (mul3 a b c ⟨1,7,17⟩) case10Inverse998) (
  Nat.add (scale (mul3 a b c ⟨3,7,17⟩) case10Inverse999) (
  Nat.add (scale (mul3 a b c ⟨5,7,17⟩) case10Inverse1000) (
  Nat.add (scale (mul3 a b c ⟨7,7,17⟩) case10Inverse1001) (
  Nat.add (scale (mul3 a b c ⟨9,7,17⟩) case10Inverse1002) (
  Nat.add (scale (mul3 a b c ⟨11,7,17⟩) case10Inverse1003) (
  Nat.add (scale (mul3 a b c ⟨13,7,17⟩) case10Inverse1004) (
  Nat.add (scale (mul3 a b c ⟨15,7,17⟩) case10Inverse1005) (
  Nat.add (scale (mul3 a b c ⟨17,7,17⟩) case10Inverse1006) (
  Nat.add (scale (mul3 a b c ⟨1,9,17⟩) case10Inverse1007) (
    case10Dot1008 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case10Dot912 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨27,1,16⟩) case10Inverse912) (
  Nat.add (scale (mul3 a b c ⟨29,1,16⟩) case10Inverse913) (
  Nat.add (scale (mul3 a b c ⟨1,3,16⟩) case10Inverse914) (
  Nat.add (scale (mul3 a b c ⟨3,3,16⟩) case10Inverse915) (
  Nat.add (scale (mul3 a b c ⟨5,3,16⟩) case10Inverse916) (
  Nat.add (scale (mul3 a b c ⟨7,3,16⟩) case10Inverse917) (
  Nat.add (scale (mul3 a b c ⟨9,3,16⟩) case10Inverse918) (
  Nat.add (scale (mul3 a b c ⟨11,3,16⟩) case10Inverse919) (
  Nat.add (scale (mul3 a b c ⟨13,3,16⟩) case10Inverse920) (
  Nat.add (scale (mul3 a b c ⟨15,3,16⟩) case10Inverse921) (
  Nat.add (scale (mul3 a b c ⟨17,3,16⟩) case10Inverse922) (
  Nat.add (scale (mul3 a b c ⟨19,3,16⟩) case10Inverse923) (
  Nat.add (scale (mul3 a b c ⟨21,3,16⟩) case10Inverse924) (
  Nat.add (scale (mul3 a b c ⟨23,3,16⟩) case10Inverse925) (
  Nat.add (scale (mul3 a b c ⟨25,3,16⟩) case10Inverse926) (
  Nat.add (scale (mul3 a b c ⟨1,5,16⟩) case10Inverse927) (
  Nat.add (scale (mul3 a b c ⟨3,5,16⟩) case10Inverse928) (
  Nat.add (scale (mul3 a b c ⟨5,5,16⟩) case10Inverse929) (
  Nat.add (scale (mul3 a b c ⟨7,5,16⟩) case10Inverse930) (
  Nat.add (scale (mul3 a b c ⟨9,5,16⟩) case10Inverse931) (
  Nat.add (scale (mul3 a b c ⟨11,5,16⟩) case10Inverse932) (
  Nat.add (scale (mul3 a b c ⟨13,5,16⟩) case10Inverse933) (
  Nat.add (scale (mul3 a b c ⟨15,5,16⟩) case10Inverse934) (
  Nat.add (scale (mul3 a b c ⟨17,5,16⟩) case10Inverse935) (
  Nat.add (scale (mul3 a b c ⟨19,5,16⟩) case10Inverse936) (
  Nat.add (scale (mul3 a b c ⟨21,5,16⟩) case10Inverse937) (
  Nat.add (scale (mul3 a b c ⟨1,7,16⟩) case10Inverse938) (
  Nat.add (scale (mul3 a b c ⟨3,7,16⟩) case10Inverse939) (
  Nat.add (scale (mul3 a b c ⟨5,7,16⟩) case10Inverse940) (
  Nat.add (scale (mul3 a b c ⟨7,7,16⟩) case10Inverse941) (
  Nat.add (scale (mul3 a b c ⟨9,7,16⟩) case10Inverse942) (
  Nat.add (scale (mul3 a b c ⟨11,7,16⟩) case10Inverse943) (
  Nat.add (scale (mul3 a b c ⟨13,7,16⟩) case10Inverse944) (
  Nat.add (scale (mul3 a b c ⟨15,7,16⟩) case10Inverse945) (
  Nat.add (scale (mul3 a b c ⟨17,7,16⟩) case10Inverse946) (
  Nat.add (scale (mul3 a b c ⟨1,9,16⟩) case10Inverse947) (
  Nat.add (scale (mul3 a b c ⟨3,9,16⟩) case10Inverse948) (
  Nat.add (scale (mul3 a b c ⟨5,9,16⟩) case10Inverse949) (
  Nat.add (scale (mul3 a b c ⟨7,9,16⟩) case10Inverse950) (
  Nat.add (scale (mul3 a b c ⟨9,9,16⟩) case10Inverse951) (
  Nat.add (scale (mul3 a b c ⟨11,9,16⟩) case10Inverse952) (
  Nat.add (scale (mul3 a b c ⟨13,9,16⟩) case10Inverse953) (
  Nat.add (scale (mul3 a b c ⟨1,11,16⟩) case10Inverse954) (
  Nat.add (scale (mul3 a b c ⟨3,11,16⟩) case10Inverse955) (
  Nat.add (scale (mul3 a b c ⟨5,11,16⟩) case10Inverse956) (
  Nat.add (scale (mul3 a b c ⟨7,11,16⟩) case10Inverse957) (
  Nat.add (scale (mul3 a b c ⟨9,11,16⟩) case10Inverse958) (
  Nat.add (scale (mul3 a b c ⟨1,1,17⟩) case10Inverse959) (
    case10Dot960 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case10Dot864 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨21,3,15⟩) case10Inverse864) (
  Nat.add (scale (mul3 a b c ⟨23,3,15⟩) case10Inverse865) (
  Nat.add (scale (mul3 a b c ⟨25,3,15⟩) case10Inverse866) (
  Nat.add (scale (mul3 a b c ⟨1,5,15⟩) case10Inverse867) (
  Nat.add (scale (mul3 a b c ⟨3,5,15⟩) case10Inverse868) (
  Nat.add (scale (mul3 a b c ⟨5,5,15⟩) case10Inverse869) (
  Nat.add (scale (mul3 a b c ⟨7,5,15⟩) case10Inverse870) (
  Nat.add (scale (mul3 a b c ⟨9,5,15⟩) case10Inverse871) (
  Nat.add (scale (mul3 a b c ⟨11,5,15⟩) case10Inverse872) (
  Nat.add (scale (mul3 a b c ⟨13,5,15⟩) case10Inverse873) (
  Nat.add (scale (mul3 a b c ⟨15,5,15⟩) case10Inverse874) (
  Nat.add (scale (mul3 a b c ⟨17,5,15⟩) case10Inverse875) (
  Nat.add (scale (mul3 a b c ⟨19,5,15⟩) case10Inverse876) (
  Nat.add (scale (mul3 a b c ⟨21,5,15⟩) case10Inverse877) (
  Nat.add (scale (mul3 a b c ⟨1,7,15⟩) case10Inverse878) (
  Nat.add (scale (mul3 a b c ⟨3,7,15⟩) case10Inverse879) (
  Nat.add (scale (mul3 a b c ⟨5,7,15⟩) case10Inverse880) (
  Nat.add (scale (mul3 a b c ⟨7,7,15⟩) case10Inverse881) (
  Nat.add (scale (mul3 a b c ⟨9,7,15⟩) case10Inverse882) (
  Nat.add (scale (mul3 a b c ⟨11,7,15⟩) case10Inverse883) (
  Nat.add (scale (mul3 a b c ⟨13,7,15⟩) case10Inverse884) (
  Nat.add (scale (mul3 a b c ⟨15,7,15⟩) case10Inverse885) (
  Nat.add (scale (mul3 a b c ⟨17,7,15⟩) case10Inverse886) (
  Nat.add (scale (mul3 a b c ⟨1,9,15⟩) case10Inverse887) (
  Nat.add (scale (mul3 a b c ⟨3,9,15⟩) case10Inverse888) (
  Nat.add (scale (mul3 a b c ⟨5,9,15⟩) case10Inverse889) (
  Nat.add (scale (mul3 a b c ⟨7,9,15⟩) case10Inverse890) (
  Nat.add (scale (mul3 a b c ⟨9,9,15⟩) case10Inverse891) (
  Nat.add (scale (mul3 a b c ⟨11,9,15⟩) case10Inverse892) (
  Nat.add (scale (mul3 a b c ⟨13,9,15⟩) case10Inverse893) (
  Nat.add (scale (mul3 a b c ⟨1,11,15⟩) case10Inverse894) (
  Nat.add (scale (mul3 a b c ⟨3,11,15⟩) case10Inverse895) (
  Nat.add (scale (mul3 a b c ⟨5,11,15⟩) case10Inverse896) (
  Nat.add (scale (mul3 a b c ⟨7,11,15⟩) case10Inverse897) (
  Nat.add (scale (mul3 a b c ⟨9,11,15⟩) case10Inverse898) (
  Nat.add (scale (mul3 a b c ⟨1,1,16⟩) case10Inverse899) (
  Nat.add (scale (mul3 a b c ⟨3,1,16⟩) case10Inverse900) (
  Nat.add (scale (mul3 a b c ⟨5,1,16⟩) case10Inverse901) (
  Nat.add (scale (mul3 a b c ⟨7,1,16⟩) case10Inverse902) (
  Nat.add (scale (mul3 a b c ⟨9,1,16⟩) case10Inverse903) (
  Nat.add (scale (mul3 a b c ⟨11,1,16⟩) case10Inverse904) (
  Nat.add (scale (mul3 a b c ⟨13,1,16⟩) case10Inverse905) (
  Nat.add (scale (mul3 a b c ⟨15,1,16⟩) case10Inverse906) (
  Nat.add (scale (mul3 a b c ⟨17,1,16⟩) case10Inverse907) (
  Nat.add (scale (mul3 a b c ⟨19,1,16⟩) case10Inverse908) (
  Nat.add (scale (mul3 a b c ⟨21,1,16⟩) case10Inverse909) (
  Nat.add (scale (mul3 a b c ⟨23,1,16⟩) case10Inverse910) (
  Nat.add (scale (mul3 a b c ⟨25,1,16⟩) case10Inverse911) (
    case10Dot912 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case10Dot816 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨19,5,14⟩) case10Inverse816) (
  Nat.add (scale (mul3 a b c ⟨21,5,14⟩) case10Inverse817) (
  Nat.add (scale (mul3 a b c ⟨1,7,14⟩) case10Inverse818) (
  Nat.add (scale (mul3 a b c ⟨3,7,14⟩) case10Inverse819) (
  Nat.add (scale (mul3 a b c ⟨5,7,14⟩) case10Inverse820) (
  Nat.add (scale (mul3 a b c ⟨7,7,14⟩) case10Inverse821) (
  Nat.add (scale (mul3 a b c ⟨9,7,14⟩) case10Inverse822) (
  Nat.add (scale (mul3 a b c ⟨11,7,14⟩) case10Inverse823) (
  Nat.add (scale (mul3 a b c ⟨13,7,14⟩) case10Inverse824) (
  Nat.add (scale (mul3 a b c ⟨15,7,14⟩) case10Inverse825) (
  Nat.add (scale (mul3 a b c ⟨17,7,14⟩) case10Inverse826) (
  Nat.add (scale (mul3 a b c ⟨1,9,14⟩) case10Inverse827) (
  Nat.add (scale (mul3 a b c ⟨3,9,14⟩) case10Inverse828) (
  Nat.add (scale (mul3 a b c ⟨5,9,14⟩) case10Inverse829) (
  Nat.add (scale (mul3 a b c ⟨7,9,14⟩) case10Inverse830) (
  Nat.add (scale (mul3 a b c ⟨9,9,14⟩) case10Inverse831) (
  Nat.add (scale (mul3 a b c ⟨11,9,14⟩) case10Inverse832) (
  Nat.add (scale (mul3 a b c ⟨13,9,14⟩) case10Inverse833) (
  Nat.add (scale (mul3 a b c ⟨1,11,14⟩) case10Inverse834) (
  Nat.add (scale (mul3 a b c ⟨3,11,14⟩) case10Inverse835) (
  Nat.add (scale (mul3 a b c ⟨5,11,14⟩) case10Inverse836) (
  Nat.add (scale (mul3 a b c ⟨7,11,14⟩) case10Inverse837) (
  Nat.add (scale (mul3 a b c ⟨9,11,14⟩) case10Inverse838) (
  Nat.add (scale (mul3 a b c ⟨1,1,15⟩) case10Inverse839) (
  Nat.add (scale (mul3 a b c ⟨3,1,15⟩) case10Inverse840) (
  Nat.add (scale (mul3 a b c ⟨5,1,15⟩) case10Inverse841) (
  Nat.add (scale (mul3 a b c ⟨7,1,15⟩) case10Inverse842) (
  Nat.add (scale (mul3 a b c ⟨9,1,15⟩) case10Inverse843) (
  Nat.add (scale (mul3 a b c ⟨11,1,15⟩) case10Inverse844) (
  Nat.add (scale (mul3 a b c ⟨13,1,15⟩) case10Inverse845) (
  Nat.add (scale (mul3 a b c ⟨15,1,15⟩) case10Inverse846) (
  Nat.add (scale (mul3 a b c ⟨17,1,15⟩) case10Inverse847) (
  Nat.add (scale (mul3 a b c ⟨19,1,15⟩) case10Inverse848) (
  Nat.add (scale (mul3 a b c ⟨21,1,15⟩) case10Inverse849) (
  Nat.add (scale (mul3 a b c ⟨23,1,15⟩) case10Inverse850) (
  Nat.add (scale (mul3 a b c ⟨25,1,15⟩) case10Inverse851) (
  Nat.add (scale (mul3 a b c ⟨27,1,15⟩) case10Inverse852) (
  Nat.add (scale (mul3 a b c ⟨29,1,15⟩) case10Inverse853) (
  Nat.add (scale (mul3 a b c ⟨1,3,15⟩) case10Inverse854) (
  Nat.add (scale (mul3 a b c ⟨3,3,15⟩) case10Inverse855) (
  Nat.add (scale (mul3 a b c ⟨5,3,15⟩) case10Inverse856) (
  Nat.add (scale (mul3 a b c ⟨7,3,15⟩) case10Inverse857) (
  Nat.add (scale (mul3 a b c ⟨9,3,15⟩) case10Inverse858) (
  Nat.add (scale (mul3 a b c ⟨11,3,15⟩) case10Inverse859) (
  Nat.add (scale (mul3 a b c ⟨13,3,15⟩) case10Inverse860) (
  Nat.add (scale (mul3 a b c ⟨15,3,15⟩) case10Inverse861) (
  Nat.add (scale (mul3 a b c ⟨17,3,15⟩) case10Inverse862) (
  Nat.add (scale (mul3 a b c ⟨19,3,15⟩) case10Inverse863) (
    case10Dot864 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case10Dot768 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨3,9,13⟩) case10Inverse768) (
  Nat.add (scale (mul3 a b c ⟨5,9,13⟩) case10Inverse769) (
  Nat.add (scale (mul3 a b c ⟨7,9,13⟩) case10Inverse770) (
  Nat.add (scale (mul3 a b c ⟨9,9,13⟩) case10Inverse771) (
  Nat.add (scale (mul3 a b c ⟨11,9,13⟩) case10Inverse772) (
  Nat.add (scale (mul3 a b c ⟨13,9,13⟩) case10Inverse773) (
  Nat.add (scale (mul3 a b c ⟨1,11,13⟩) case10Inverse774) (
  Nat.add (scale (mul3 a b c ⟨3,11,13⟩) case10Inverse775) (
  Nat.add (scale (mul3 a b c ⟨5,11,13⟩) case10Inverse776) (
  Nat.add (scale (mul3 a b c ⟨7,11,13⟩) case10Inverse777) (
  Nat.add (scale (mul3 a b c ⟨9,11,13⟩) case10Inverse778) (
  Nat.add (scale (mul3 a b c ⟨1,1,14⟩) case10Inverse779) (
  Nat.add (scale (mul3 a b c ⟨3,1,14⟩) case10Inverse780) (
  Nat.add (scale (mul3 a b c ⟨5,1,14⟩) case10Inverse781) (
  Nat.add (scale (mul3 a b c ⟨7,1,14⟩) case10Inverse782) (
  Nat.add (scale (mul3 a b c ⟨9,1,14⟩) case10Inverse783) (
  Nat.add (scale (mul3 a b c ⟨11,1,14⟩) case10Inverse784) (
  Nat.add (scale (mul3 a b c ⟨13,1,14⟩) case10Inverse785) (
  Nat.add (scale (mul3 a b c ⟨15,1,14⟩) case10Inverse786) (
  Nat.add (scale (mul3 a b c ⟨17,1,14⟩) case10Inverse787) (
  Nat.add (scale (mul3 a b c ⟨19,1,14⟩) case10Inverse788) (
  Nat.add (scale (mul3 a b c ⟨21,1,14⟩) case10Inverse789) (
  Nat.add (scale (mul3 a b c ⟨23,1,14⟩) case10Inverse790) (
  Nat.add (scale (mul3 a b c ⟨25,1,14⟩) case10Inverse791) (
  Nat.add (scale (mul3 a b c ⟨27,1,14⟩) case10Inverse792) (
  Nat.add (scale (mul3 a b c ⟨29,1,14⟩) case10Inverse793) (
  Nat.add (scale (mul3 a b c ⟨1,3,14⟩) case10Inverse794) (
  Nat.add (scale (mul3 a b c ⟨3,3,14⟩) case10Inverse795) (
  Nat.add (scale (mul3 a b c ⟨5,3,14⟩) case10Inverse796) (
  Nat.add (scale (mul3 a b c ⟨7,3,14⟩) case10Inverse797) (
  Nat.add (scale (mul3 a b c ⟨9,3,14⟩) case10Inverse798) (
  Nat.add (scale (mul3 a b c ⟨11,3,14⟩) case10Inverse799) (
  Nat.add (scale (mul3 a b c ⟨13,3,14⟩) case10Inverse800) (
  Nat.add (scale (mul3 a b c ⟨15,3,14⟩) case10Inverse801) (
  Nat.add (scale (mul3 a b c ⟨17,3,14⟩) case10Inverse802) (
  Nat.add (scale (mul3 a b c ⟨19,3,14⟩) case10Inverse803) (
  Nat.add (scale (mul3 a b c ⟨21,3,14⟩) case10Inverse804) (
  Nat.add (scale (mul3 a b c ⟨23,3,14⟩) case10Inverse805) (
  Nat.add (scale (mul3 a b c ⟨25,3,14⟩) case10Inverse806) (
  Nat.add (scale (mul3 a b c ⟨1,5,14⟩) case10Inverse807) (
  Nat.add (scale (mul3 a b c ⟨3,5,14⟩) case10Inverse808) (
  Nat.add (scale (mul3 a b c ⟨5,5,14⟩) case10Inverse809) (
  Nat.add (scale (mul3 a b c ⟨7,5,14⟩) case10Inverse810) (
  Nat.add (scale (mul3 a b c ⟨9,5,14⟩) case10Inverse811) (
  Nat.add (scale (mul3 a b c ⟨11,5,14⟩) case10Inverse812) (
  Nat.add (scale (mul3 a b c ⟨13,5,14⟩) case10Inverse813) (
  Nat.add (scale (mul3 a b c ⟨15,5,14⟩) case10Inverse814) (
  Nat.add (scale (mul3 a b c ⟨17,5,14⟩) case10Inverse815) (
    case10Dot816 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case10Dot720 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨3,1,13⟩) case10Inverse720) (
  Nat.add (scale (mul3 a b c ⟨5,1,13⟩) case10Inverse721) (
  Nat.add (scale (mul3 a b c ⟨7,1,13⟩) case10Inverse722) (
  Nat.add (scale (mul3 a b c ⟨9,1,13⟩) case10Inverse723) (
  Nat.add (scale (mul3 a b c ⟨11,1,13⟩) case10Inverse724) (
  Nat.add (scale (mul3 a b c ⟨13,1,13⟩) case10Inverse725) (
  Nat.add (scale (mul3 a b c ⟨15,1,13⟩) case10Inverse726) (
  Nat.add (scale (mul3 a b c ⟨17,1,13⟩) case10Inverse727) (
  Nat.add (scale (mul3 a b c ⟨19,1,13⟩) case10Inverse728) (
  Nat.add (scale (mul3 a b c ⟨21,1,13⟩) case10Inverse729) (
  Nat.add (scale (mul3 a b c ⟨23,1,13⟩) case10Inverse730) (
  Nat.add (scale (mul3 a b c ⟨25,1,13⟩) case10Inverse731) (
  Nat.add (scale (mul3 a b c ⟨27,1,13⟩) case10Inverse732) (
  Nat.add (scale (mul3 a b c ⟨29,1,13⟩) case10Inverse733) (
  Nat.add (scale (mul3 a b c ⟨1,3,13⟩) case10Inverse734) (
  Nat.add (scale (mul3 a b c ⟨3,3,13⟩) case10Inverse735) (
  Nat.add (scale (mul3 a b c ⟨5,3,13⟩) case10Inverse736) (
  Nat.add (scale (mul3 a b c ⟨7,3,13⟩) case10Inverse737) (
  Nat.add (scale (mul3 a b c ⟨9,3,13⟩) case10Inverse738) (
  Nat.add (scale (mul3 a b c ⟨11,3,13⟩) case10Inverse739) (
  Nat.add (scale (mul3 a b c ⟨13,3,13⟩) case10Inverse740) (
  Nat.add (scale (mul3 a b c ⟨15,3,13⟩) case10Inverse741) (
  Nat.add (scale (mul3 a b c ⟨17,3,13⟩) case10Inverse742) (
  Nat.add (scale (mul3 a b c ⟨19,3,13⟩) case10Inverse743) (
  Nat.add (scale (mul3 a b c ⟨21,3,13⟩) case10Inverse744) (
  Nat.add (scale (mul3 a b c ⟨23,3,13⟩) case10Inverse745) (
  Nat.add (scale (mul3 a b c ⟨25,3,13⟩) case10Inverse746) (
  Nat.add (scale (mul3 a b c ⟨1,5,13⟩) case10Inverse747) (
  Nat.add (scale (mul3 a b c ⟨3,5,13⟩) case10Inverse748) (
  Nat.add (scale (mul3 a b c ⟨5,5,13⟩) case10Inverse749) (
  Nat.add (scale (mul3 a b c ⟨7,5,13⟩) case10Inverse750) (
  Nat.add (scale (mul3 a b c ⟨9,5,13⟩) case10Inverse751) (
  Nat.add (scale (mul3 a b c ⟨11,5,13⟩) case10Inverse752) (
  Nat.add (scale (mul3 a b c ⟨13,5,13⟩) case10Inverse753) (
  Nat.add (scale (mul3 a b c ⟨15,5,13⟩) case10Inverse754) (
  Nat.add (scale (mul3 a b c ⟨17,5,13⟩) case10Inverse755) (
  Nat.add (scale (mul3 a b c ⟨19,5,13⟩) case10Inverse756) (
  Nat.add (scale (mul3 a b c ⟨21,5,13⟩) case10Inverse757) (
  Nat.add (scale (mul3 a b c ⟨1,7,13⟩) case10Inverse758) (
  Nat.add (scale (mul3 a b c ⟨3,7,13⟩) case10Inverse759) (
  Nat.add (scale (mul3 a b c ⟨5,7,13⟩) case10Inverse760) (
  Nat.add (scale (mul3 a b c ⟨7,7,13⟩) case10Inverse761) (
  Nat.add (scale (mul3 a b c ⟨9,7,13⟩) case10Inverse762) (
  Nat.add (scale (mul3 a b c ⟨11,7,13⟩) case10Inverse763) (
  Nat.add (scale (mul3 a b c ⟨13,7,13⟩) case10Inverse764) (
  Nat.add (scale (mul3 a b c ⟨15,7,13⟩) case10Inverse765) (
  Nat.add (scale (mul3 a b c ⟨17,7,13⟩) case10Inverse766) (
  Nat.add (scale (mul3 a b c ⟨1,9,13⟩) case10Inverse767) (
    case10Dot768 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case10Dot672 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨27,1,12⟩) case10Inverse672) (
  Nat.add (scale (mul3 a b c ⟨29,1,12⟩) case10Inverse673) (
  Nat.add (scale (mul3 a b c ⟨1,3,12⟩) case10Inverse674) (
  Nat.add (scale (mul3 a b c ⟨3,3,12⟩) case10Inverse675) (
  Nat.add (scale (mul3 a b c ⟨5,3,12⟩) case10Inverse676) (
  Nat.add (scale (mul3 a b c ⟨7,3,12⟩) case10Inverse677) (
  Nat.add (scale (mul3 a b c ⟨9,3,12⟩) case10Inverse678) (
  Nat.add (scale (mul3 a b c ⟨11,3,12⟩) case10Inverse679) (
  Nat.add (scale (mul3 a b c ⟨13,3,12⟩) case10Inverse680) (
  Nat.add (scale (mul3 a b c ⟨15,3,12⟩) case10Inverse681) (
  Nat.add (scale (mul3 a b c ⟨17,3,12⟩) case10Inverse682) (
  Nat.add (scale (mul3 a b c ⟨19,3,12⟩) case10Inverse683) (
  Nat.add (scale (mul3 a b c ⟨21,3,12⟩) case10Inverse684) (
  Nat.add (scale (mul3 a b c ⟨23,3,12⟩) case10Inverse685) (
  Nat.add (scale (mul3 a b c ⟨25,3,12⟩) case10Inverse686) (
  Nat.add (scale (mul3 a b c ⟨1,5,12⟩) case10Inverse687) (
  Nat.add (scale (mul3 a b c ⟨3,5,12⟩) case10Inverse688) (
  Nat.add (scale (mul3 a b c ⟨5,5,12⟩) case10Inverse689) (
  Nat.add (scale (mul3 a b c ⟨7,5,12⟩) case10Inverse690) (
  Nat.add (scale (mul3 a b c ⟨9,5,12⟩) case10Inverse691) (
  Nat.add (scale (mul3 a b c ⟨11,5,12⟩) case10Inverse692) (
  Nat.add (scale (mul3 a b c ⟨13,5,12⟩) case10Inverse693) (
  Nat.add (scale (mul3 a b c ⟨15,5,12⟩) case10Inverse694) (
  Nat.add (scale (mul3 a b c ⟨17,5,12⟩) case10Inverse695) (
  Nat.add (scale (mul3 a b c ⟨19,5,12⟩) case10Inverse696) (
  Nat.add (scale (mul3 a b c ⟨21,5,12⟩) case10Inverse697) (
  Nat.add (scale (mul3 a b c ⟨1,7,12⟩) case10Inverse698) (
  Nat.add (scale (mul3 a b c ⟨3,7,12⟩) case10Inverse699) (
  Nat.add (scale (mul3 a b c ⟨5,7,12⟩) case10Inverse700) (
  Nat.add (scale (mul3 a b c ⟨7,7,12⟩) case10Inverse701) (
  Nat.add (scale (mul3 a b c ⟨9,7,12⟩) case10Inverse702) (
  Nat.add (scale (mul3 a b c ⟨11,7,12⟩) case10Inverse703) (
  Nat.add (scale (mul3 a b c ⟨13,7,12⟩) case10Inverse704) (
  Nat.add (scale (mul3 a b c ⟨15,7,12⟩) case10Inverse705) (
  Nat.add (scale (mul3 a b c ⟨17,7,12⟩) case10Inverse706) (
  Nat.add (scale (mul3 a b c ⟨1,9,12⟩) case10Inverse707) (
  Nat.add (scale (mul3 a b c ⟨3,9,12⟩) case10Inverse708) (
  Nat.add (scale (mul3 a b c ⟨5,9,12⟩) case10Inverse709) (
  Nat.add (scale (mul3 a b c ⟨7,9,12⟩) case10Inverse710) (
  Nat.add (scale (mul3 a b c ⟨9,9,12⟩) case10Inverse711) (
  Nat.add (scale (mul3 a b c ⟨11,9,12⟩) case10Inverse712) (
  Nat.add (scale (mul3 a b c ⟨13,9,12⟩) case10Inverse713) (
  Nat.add (scale (mul3 a b c ⟨1,11,12⟩) case10Inverse714) (
  Nat.add (scale (mul3 a b c ⟨3,11,12⟩) case10Inverse715) (
  Nat.add (scale (mul3 a b c ⟨5,11,12⟩) case10Inverse716) (
  Nat.add (scale (mul3 a b c ⟨7,11,12⟩) case10Inverse717) (
  Nat.add (scale (mul3 a b c ⟨9,11,12⟩) case10Inverse718) (
  Nat.add (scale (mul3 a b c ⟨1,1,13⟩) case10Inverse719) (
    case10Dot720 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case10Dot624 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨21,3,11⟩) case10Inverse624) (
  Nat.add (scale (mul3 a b c ⟨23,3,11⟩) case10Inverse625) (
  Nat.add (scale (mul3 a b c ⟨25,3,11⟩) case10Inverse626) (
  Nat.add (scale (mul3 a b c ⟨1,5,11⟩) case10Inverse627) (
  Nat.add (scale (mul3 a b c ⟨3,5,11⟩) case10Inverse628) (
  Nat.add (scale (mul3 a b c ⟨5,5,11⟩) case10Inverse629) (
  Nat.add (scale (mul3 a b c ⟨7,5,11⟩) case10Inverse630) (
  Nat.add (scale (mul3 a b c ⟨9,5,11⟩) case10Inverse631) (
  Nat.add (scale (mul3 a b c ⟨11,5,11⟩) case10Inverse632) (
  Nat.add (scale (mul3 a b c ⟨13,5,11⟩) case10Inverse633) (
  Nat.add (scale (mul3 a b c ⟨15,5,11⟩) case10Inverse634) (
  Nat.add (scale (mul3 a b c ⟨17,5,11⟩) case10Inverse635) (
  Nat.add (scale (mul3 a b c ⟨19,5,11⟩) case10Inverse636) (
  Nat.add (scale (mul3 a b c ⟨21,5,11⟩) case10Inverse637) (
  Nat.add (scale (mul3 a b c ⟨1,7,11⟩) case10Inverse638) (
  Nat.add (scale (mul3 a b c ⟨3,7,11⟩) case10Inverse639) (
  Nat.add (scale (mul3 a b c ⟨5,7,11⟩) case10Inverse640) (
  Nat.add (scale (mul3 a b c ⟨7,7,11⟩) case10Inverse641) (
  Nat.add (scale (mul3 a b c ⟨9,7,11⟩) case10Inverse642) (
  Nat.add (scale (mul3 a b c ⟨11,7,11⟩) case10Inverse643) (
  Nat.add (scale (mul3 a b c ⟨13,7,11⟩) case10Inverse644) (
  Nat.add (scale (mul3 a b c ⟨15,7,11⟩) case10Inverse645) (
  Nat.add (scale (mul3 a b c ⟨17,7,11⟩) case10Inverse646) (
  Nat.add (scale (mul3 a b c ⟨1,9,11⟩) case10Inverse647) (
  Nat.add (scale (mul3 a b c ⟨3,9,11⟩) case10Inverse648) (
  Nat.add (scale (mul3 a b c ⟨5,9,11⟩) case10Inverse649) (
  Nat.add (scale (mul3 a b c ⟨7,9,11⟩) case10Inverse650) (
  Nat.add (scale (mul3 a b c ⟨9,9,11⟩) case10Inverse651) (
  Nat.add (scale (mul3 a b c ⟨11,9,11⟩) case10Inverse652) (
  Nat.add (scale (mul3 a b c ⟨13,9,11⟩) case10Inverse653) (
  Nat.add (scale (mul3 a b c ⟨1,11,11⟩) case10Inverse654) (
  Nat.add (scale (mul3 a b c ⟨3,11,11⟩) case10Inverse655) (
  Nat.add (scale (mul3 a b c ⟨5,11,11⟩) case10Inverse656) (
  Nat.add (scale (mul3 a b c ⟨7,11,11⟩) case10Inverse657) (
  Nat.add (scale (mul3 a b c ⟨9,11,11⟩) case10Inverse658) (
  Nat.add (scale (mul3 a b c ⟨1,1,12⟩) case10Inverse659) (
  Nat.add (scale (mul3 a b c ⟨3,1,12⟩) case10Inverse660) (
  Nat.add (scale (mul3 a b c ⟨5,1,12⟩) case10Inverse661) (
  Nat.add (scale (mul3 a b c ⟨7,1,12⟩) case10Inverse662) (
  Nat.add (scale (mul3 a b c ⟨9,1,12⟩) case10Inverse663) (
  Nat.add (scale (mul3 a b c ⟨11,1,12⟩) case10Inverse664) (
  Nat.add (scale (mul3 a b c ⟨13,1,12⟩) case10Inverse665) (
  Nat.add (scale (mul3 a b c ⟨15,1,12⟩) case10Inverse666) (
  Nat.add (scale (mul3 a b c ⟨17,1,12⟩) case10Inverse667) (
  Nat.add (scale (mul3 a b c ⟨19,1,12⟩) case10Inverse668) (
  Nat.add (scale (mul3 a b c ⟨21,1,12⟩) case10Inverse669) (
  Nat.add (scale (mul3 a b c ⟨23,1,12⟩) case10Inverse670) (
  Nat.add (scale (mul3 a b c ⟨25,1,12⟩) case10Inverse671) (
    case10Dot672 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case10Dot576 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨19,5,10⟩) case10Inverse576) (
  Nat.add (scale (mul3 a b c ⟨21,5,10⟩) case10Inverse577) (
  Nat.add (scale (mul3 a b c ⟨1,7,10⟩) case10Inverse578) (
  Nat.add (scale (mul3 a b c ⟨3,7,10⟩) case10Inverse579) (
  Nat.add (scale (mul3 a b c ⟨5,7,10⟩) case10Inverse580) (
  Nat.add (scale (mul3 a b c ⟨7,7,10⟩) case10Inverse581) (
  Nat.add (scale (mul3 a b c ⟨9,7,10⟩) case10Inverse582) (
  Nat.add (scale (mul3 a b c ⟨11,7,10⟩) case10Inverse583) (
  Nat.add (scale (mul3 a b c ⟨13,7,10⟩) case10Inverse584) (
  Nat.add (scale (mul3 a b c ⟨15,7,10⟩) case10Inverse585) (
  Nat.add (scale (mul3 a b c ⟨17,7,10⟩) case10Inverse586) (
  Nat.add (scale (mul3 a b c ⟨1,9,10⟩) case10Inverse587) (
  Nat.add (scale (mul3 a b c ⟨3,9,10⟩) case10Inverse588) (
  Nat.add (scale (mul3 a b c ⟨5,9,10⟩) case10Inverse589) (
  Nat.add (scale (mul3 a b c ⟨7,9,10⟩) case10Inverse590) (
  Nat.add (scale (mul3 a b c ⟨9,9,10⟩) case10Inverse591) (
  Nat.add (scale (mul3 a b c ⟨11,9,10⟩) case10Inverse592) (
  Nat.add (scale (mul3 a b c ⟨13,9,10⟩) case10Inverse593) (
  Nat.add (scale (mul3 a b c ⟨1,11,10⟩) case10Inverse594) (
  Nat.add (scale (mul3 a b c ⟨3,11,10⟩) case10Inverse595) (
  Nat.add (scale (mul3 a b c ⟨5,11,10⟩) case10Inverse596) (
  Nat.add (scale (mul3 a b c ⟨7,11,10⟩) case10Inverse597) (
  Nat.add (scale (mul3 a b c ⟨9,11,10⟩) case10Inverse598) (
  Nat.add (scale (mul3 a b c ⟨1,1,11⟩) case10Inverse599) (
  Nat.add (scale (mul3 a b c ⟨3,1,11⟩) case10Inverse600) (
  Nat.add (scale (mul3 a b c ⟨5,1,11⟩) case10Inverse601) (
  Nat.add (scale (mul3 a b c ⟨7,1,11⟩) case10Inverse602) (
  Nat.add (scale (mul3 a b c ⟨9,1,11⟩) case10Inverse603) (
  Nat.add (scale (mul3 a b c ⟨11,1,11⟩) case10Inverse604) (
  Nat.add (scale (mul3 a b c ⟨13,1,11⟩) case10Inverse605) (
  Nat.add (scale (mul3 a b c ⟨15,1,11⟩) case10Inverse606) (
  Nat.add (scale (mul3 a b c ⟨17,1,11⟩) case10Inverse607) (
  Nat.add (scale (mul3 a b c ⟨19,1,11⟩) case10Inverse608) (
  Nat.add (scale (mul3 a b c ⟨21,1,11⟩) case10Inverse609) (
  Nat.add (scale (mul3 a b c ⟨23,1,11⟩) case10Inverse610) (
  Nat.add (scale (mul3 a b c ⟨25,1,11⟩) case10Inverse611) (
  Nat.add (scale (mul3 a b c ⟨27,1,11⟩) case10Inverse612) (
  Nat.add (scale (mul3 a b c ⟨29,1,11⟩) case10Inverse613) (
  Nat.add (scale (mul3 a b c ⟨1,3,11⟩) case10Inverse614) (
  Nat.add (scale (mul3 a b c ⟨3,3,11⟩) case10Inverse615) (
  Nat.add (scale (mul3 a b c ⟨5,3,11⟩) case10Inverse616) (
  Nat.add (scale (mul3 a b c ⟨7,3,11⟩) case10Inverse617) (
  Nat.add (scale (mul3 a b c ⟨9,3,11⟩) case10Inverse618) (
  Nat.add (scale (mul3 a b c ⟨11,3,11⟩) case10Inverse619) (
  Nat.add (scale (mul3 a b c ⟨13,3,11⟩) case10Inverse620) (
  Nat.add (scale (mul3 a b c ⟨15,3,11⟩) case10Inverse621) (
  Nat.add (scale (mul3 a b c ⟨17,3,11⟩) case10Inverse622) (
  Nat.add (scale (mul3 a b c ⟨19,3,11⟩) case10Inverse623) (
    case10Dot624 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case10Dot528 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨1,9,9⟩) case10Inverse528) (
  Nat.add (scale (mul3 a b c ⟨3,9,9⟩) case10Inverse529) (
  Nat.add (scale (mul3 a b c ⟨5,9,9⟩) case10Inverse530) (
  Nat.add (scale (mul3 a b c ⟨7,9,9⟩) case10Inverse531) (
  Nat.add (scale (mul3 a b c ⟨9,9,9⟩) case10Inverse532) (
  Nat.add (scale (mul3 a b c ⟨11,9,9⟩) case10Inverse533) (
  Nat.add (scale (mul3 a b c ⟨13,9,9⟩) case10Inverse534) (
  Nat.add (scale (mul3 a b c ⟨1,11,9⟩) case10Inverse535) (
  Nat.add (scale (mul3 a b c ⟨3,11,9⟩) case10Inverse536) (
  Nat.add (scale (mul3 a b c ⟨5,11,9⟩) case10Inverse537) (
  Nat.add (scale (mul3 a b c ⟨7,11,9⟩) case10Inverse538) (
  Nat.add (scale (mul3 a b c ⟨1,1,10⟩) case10Inverse539) (
  Nat.add (scale (mul3 a b c ⟨3,1,10⟩) case10Inverse540) (
  Nat.add (scale (mul3 a b c ⟨5,1,10⟩) case10Inverse541) (
  Nat.add (scale (mul3 a b c ⟨7,1,10⟩) case10Inverse542) (
  Nat.add (scale (mul3 a b c ⟨9,1,10⟩) case10Inverse543) (
  Nat.add (scale (mul3 a b c ⟨11,1,10⟩) case10Inverse544) (
  Nat.add (scale (mul3 a b c ⟨13,1,10⟩) case10Inverse545) (
  Nat.add (scale (mul3 a b c ⟨15,1,10⟩) case10Inverse546) (
  Nat.add (scale (mul3 a b c ⟨17,1,10⟩) case10Inverse547) (
  Nat.add (scale (mul3 a b c ⟨19,1,10⟩) case10Inverse548) (
  Nat.add (scale (mul3 a b c ⟨21,1,10⟩) case10Inverse549) (
  Nat.add (scale (mul3 a b c ⟨23,1,10⟩) case10Inverse550) (
  Nat.add (scale (mul3 a b c ⟨25,1,10⟩) case10Inverse551) (
  Nat.add (scale (mul3 a b c ⟨27,1,10⟩) case10Inverse552) (
  Nat.add (scale (mul3 a b c ⟨29,1,10⟩) case10Inverse553) (
  Nat.add (scale (mul3 a b c ⟨1,3,10⟩) case10Inverse554) (
  Nat.add (scale (mul3 a b c ⟨3,3,10⟩) case10Inverse555) (
  Nat.add (scale (mul3 a b c ⟨5,3,10⟩) case10Inverse556) (
  Nat.add (scale (mul3 a b c ⟨7,3,10⟩) case10Inverse557) (
  Nat.add (scale (mul3 a b c ⟨9,3,10⟩) case10Inverse558) (
  Nat.add (scale (mul3 a b c ⟨11,3,10⟩) case10Inverse559) (
  Nat.add (scale (mul3 a b c ⟨13,3,10⟩) case10Inverse560) (
  Nat.add (scale (mul3 a b c ⟨15,3,10⟩) case10Inverse561) (
  Nat.add (scale (mul3 a b c ⟨17,3,10⟩) case10Inverse562) (
  Nat.add (scale (mul3 a b c ⟨19,3,10⟩) case10Inverse563) (
  Nat.add (scale (mul3 a b c ⟨21,3,10⟩) case10Inverse564) (
  Nat.add (scale (mul3 a b c ⟨23,3,10⟩) case10Inverse565) (
  Nat.add (scale (mul3 a b c ⟨25,3,10⟩) case10Inverse566) (
  Nat.add (scale (mul3 a b c ⟨1,5,10⟩) case10Inverse567) (
  Nat.add (scale (mul3 a b c ⟨3,5,10⟩) case10Inverse568) (
  Nat.add (scale (mul3 a b c ⟨5,5,10⟩) case10Inverse569) (
  Nat.add (scale (mul3 a b c ⟨7,5,10⟩) case10Inverse570) (
  Nat.add (scale (mul3 a b c ⟨9,5,10⟩) case10Inverse571) (
  Nat.add (scale (mul3 a b c ⟨11,5,10⟩) case10Inverse572) (
  Nat.add (scale (mul3 a b c ⟨13,5,10⟩) case10Inverse573) (
  Nat.add (scale (mul3 a b c ⟨15,5,10⟩) case10Inverse574) (
  Nat.add (scale (mul3 a b c ⟨17,5,10⟩) case10Inverse575) (
    case10Dot576 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case10Dot480 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨1,1,9⟩) case10Inverse480) (
  Nat.add (scale (mul3 a b c ⟨3,1,9⟩) case10Inverse481) (
  Nat.add (scale (mul3 a b c ⟨5,1,9⟩) case10Inverse482) (
  Nat.add (scale (mul3 a b c ⟨7,1,9⟩) case10Inverse483) (
  Nat.add (scale (mul3 a b c ⟨9,1,9⟩) case10Inverse484) (
  Nat.add (scale (mul3 a b c ⟨11,1,9⟩) case10Inverse485) (
  Nat.add (scale (mul3 a b c ⟨13,1,9⟩) case10Inverse486) (
  Nat.add (scale (mul3 a b c ⟨15,1,9⟩) case10Inverse487) (
  Nat.add (scale (mul3 a b c ⟨17,1,9⟩) case10Inverse488) (
  Nat.add (scale (mul3 a b c ⟨19,1,9⟩) case10Inverse489) (
  Nat.add (scale (mul3 a b c ⟨21,1,9⟩) case10Inverse490) (
  Nat.add (scale (mul3 a b c ⟨23,1,9⟩) case10Inverse491) (
  Nat.add (scale (mul3 a b c ⟨25,1,9⟩) case10Inverse492) (
  Nat.add (scale (mul3 a b c ⟨27,1,9⟩) case10Inverse493) (
  Nat.add (scale (mul3 a b c ⟨29,1,9⟩) case10Inverse494) (
  Nat.add (scale (mul3 a b c ⟨1,3,9⟩) case10Inverse495) (
  Nat.add (scale (mul3 a b c ⟨3,3,9⟩) case10Inverse496) (
  Nat.add (scale (mul3 a b c ⟨5,3,9⟩) case10Inverse497) (
  Nat.add (scale (mul3 a b c ⟨7,3,9⟩) case10Inverse498) (
  Nat.add (scale (mul3 a b c ⟨9,3,9⟩) case10Inverse499) (
  Nat.add (scale (mul3 a b c ⟨11,3,9⟩) case10Inverse500) (
  Nat.add (scale (mul3 a b c ⟨13,3,9⟩) case10Inverse501) (
  Nat.add (scale (mul3 a b c ⟨15,3,9⟩) case10Inverse502) (
  Nat.add (scale (mul3 a b c ⟨17,3,9⟩) case10Inverse503) (
  Nat.add (scale (mul3 a b c ⟨19,3,9⟩) case10Inverse504) (
  Nat.add (scale (mul3 a b c ⟨21,3,9⟩) case10Inverse505) (
  Nat.add (scale (mul3 a b c ⟨23,3,9⟩) case10Inverse506) (
  Nat.add (scale (mul3 a b c ⟨25,3,9⟩) case10Inverse507) (
  Nat.add (scale (mul3 a b c ⟨1,5,9⟩) case10Inverse508) (
  Nat.add (scale (mul3 a b c ⟨3,5,9⟩) case10Inverse509) (
  Nat.add (scale (mul3 a b c ⟨5,5,9⟩) case10Inverse510) (
  Nat.add (scale (mul3 a b c ⟨7,5,9⟩) case10Inverse511) (
  Nat.add (scale (mul3 a b c ⟨9,5,9⟩) case10Inverse512) (
  Nat.add (scale (mul3 a b c ⟨11,5,9⟩) case10Inverse513) (
  Nat.add (scale (mul3 a b c ⟨13,5,9⟩) case10Inverse514) (
  Nat.add (scale (mul3 a b c ⟨15,5,9⟩) case10Inverse515) (
  Nat.add (scale (mul3 a b c ⟨17,5,9⟩) case10Inverse516) (
  Nat.add (scale (mul3 a b c ⟨19,5,9⟩) case10Inverse517) (
  Nat.add (scale (mul3 a b c ⟨21,5,9⟩) case10Inverse518) (
  Nat.add (scale (mul3 a b c ⟨1,7,9⟩) case10Inverse519) (
  Nat.add (scale (mul3 a b c ⟨3,7,9⟩) case10Inverse520) (
  Nat.add (scale (mul3 a b c ⟨5,7,9⟩) case10Inverse521) (
  Nat.add (scale (mul3 a b c ⟨7,7,9⟩) case10Inverse522) (
  Nat.add (scale (mul3 a b c ⟨9,7,9⟩) case10Inverse523) (
  Nat.add (scale (mul3 a b c ⟨11,7,9⟩) case10Inverse524) (
  Nat.add (scale (mul3 a b c ⟨13,7,9⟩) case10Inverse525) (
  Nat.add (scale (mul3 a b c ⟨15,7,9⟩) case10Inverse526) (
  Nat.add (scale (mul3 a b c ⟨17,7,9⟩) case10Inverse527) (
    case10Dot528 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case10Dot432 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨21,1,8⟩) case10Inverse432) (
  Nat.add (scale (mul3 a b c ⟨23,1,8⟩) case10Inverse433) (
  Nat.add (scale (mul3 a b c ⟨25,1,8⟩) case10Inverse434) (
  Nat.add (scale (mul3 a b c ⟨27,1,8⟩) case10Inverse435) (
  Nat.add (scale (mul3 a b c ⟨29,1,8⟩) case10Inverse436) (
  Nat.add (scale (mul3 a b c ⟨1,3,8⟩) case10Inverse437) (
  Nat.add (scale (mul3 a b c ⟨3,3,8⟩) case10Inverse438) (
  Nat.add (scale (mul3 a b c ⟨5,3,8⟩) case10Inverse439) (
  Nat.add (scale (mul3 a b c ⟨7,3,8⟩) case10Inverse440) (
  Nat.add (scale (mul3 a b c ⟨9,3,8⟩) case10Inverse441) (
  Nat.add (scale (mul3 a b c ⟨11,3,8⟩) case10Inverse442) (
  Nat.add (scale (mul3 a b c ⟨13,3,8⟩) case10Inverse443) (
  Nat.add (scale (mul3 a b c ⟨15,3,8⟩) case10Inverse444) (
  Nat.add (scale (mul3 a b c ⟨17,3,8⟩) case10Inverse445) (
  Nat.add (scale (mul3 a b c ⟨19,3,8⟩) case10Inverse446) (
  Nat.add (scale (mul3 a b c ⟨21,3,8⟩) case10Inverse447) (
  Nat.add (scale (mul3 a b c ⟨23,3,8⟩) case10Inverse448) (
  Nat.add (scale (mul3 a b c ⟨25,3,8⟩) case10Inverse449) (
  Nat.add (scale (mul3 a b c ⟨1,5,8⟩) case10Inverse450) (
  Nat.add (scale (mul3 a b c ⟨3,5,8⟩) case10Inverse451) (
  Nat.add (scale (mul3 a b c ⟨5,5,8⟩) case10Inverse452) (
  Nat.add (scale (mul3 a b c ⟨7,5,8⟩) case10Inverse453) (
  Nat.add (scale (mul3 a b c ⟨9,5,8⟩) case10Inverse454) (
  Nat.add (scale (mul3 a b c ⟨11,5,8⟩) case10Inverse455) (
  Nat.add (scale (mul3 a b c ⟨13,5,8⟩) case10Inverse456) (
  Nat.add (scale (mul3 a b c ⟨15,5,8⟩) case10Inverse457) (
  Nat.add (scale (mul3 a b c ⟨17,5,8⟩) case10Inverse458) (
  Nat.add (scale (mul3 a b c ⟨19,5,8⟩) case10Inverse459) (
  Nat.add (scale (mul3 a b c ⟨21,5,8⟩) case10Inverse460) (
  Nat.add (scale (mul3 a b c ⟨1,7,8⟩) case10Inverse461) (
  Nat.add (scale (mul3 a b c ⟨3,7,8⟩) case10Inverse462) (
  Nat.add (scale (mul3 a b c ⟨5,7,8⟩) case10Inverse463) (
  Nat.add (scale (mul3 a b c ⟨7,7,8⟩) case10Inverse464) (
  Nat.add (scale (mul3 a b c ⟨9,7,8⟩) case10Inverse465) (
  Nat.add (scale (mul3 a b c ⟨11,7,8⟩) case10Inverse466) (
  Nat.add (scale (mul3 a b c ⟨13,7,8⟩) case10Inverse467) (
  Nat.add (scale (mul3 a b c ⟨15,7,8⟩) case10Inverse468) (
  Nat.add (scale (mul3 a b c ⟨17,7,8⟩) case10Inverse469) (
  Nat.add (scale (mul3 a b c ⟨1,9,8⟩) case10Inverse470) (
  Nat.add (scale (mul3 a b c ⟨3,9,8⟩) case10Inverse471) (
  Nat.add (scale (mul3 a b c ⟨5,9,8⟩) case10Inverse472) (
  Nat.add (scale (mul3 a b c ⟨7,9,8⟩) case10Inverse473) (
  Nat.add (scale (mul3 a b c ⟨9,9,8⟩) case10Inverse474) (
  Nat.add (scale (mul3 a b c ⟨11,9,8⟩) case10Inverse475) (
  Nat.add (scale (mul3 a b c ⟨1,11,8⟩) case10Inverse476) (
  Nat.add (scale (mul3 a b c ⟨3,11,8⟩) case10Inverse477) (
  Nat.add (scale (mul3 a b c ⟨5,11,8⟩) case10Inverse478) (
  Nat.add (scale (mul3 a b c ⟨7,11,8⟩) case10Inverse479) (
    case10Dot480 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case10Dot384 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨9,3,7⟩) case10Inverse384) (
  Nat.add (scale (mul3 a b c ⟨11,3,7⟩) case10Inverse385) (
  Nat.add (scale (mul3 a b c ⟨13,3,7⟩) case10Inverse386) (
  Nat.add (scale (mul3 a b c ⟨15,3,7⟩) case10Inverse387) (
  Nat.add (scale (mul3 a b c ⟨17,3,7⟩) case10Inverse388) (
  Nat.add (scale (mul3 a b c ⟨19,3,7⟩) case10Inverse389) (
  Nat.add (scale (mul3 a b c ⟨21,3,7⟩) case10Inverse390) (
  Nat.add (scale (mul3 a b c ⟨23,3,7⟩) case10Inverse391) (
  Nat.add (scale (mul3 a b c ⟨25,3,7⟩) case10Inverse392) (
  Nat.add (scale (mul3 a b c ⟨1,5,7⟩) case10Inverse393) (
  Nat.add (scale (mul3 a b c ⟨3,5,7⟩) case10Inverse394) (
  Nat.add (scale (mul3 a b c ⟨5,5,7⟩) case10Inverse395) (
  Nat.add (scale (mul3 a b c ⟨7,5,7⟩) case10Inverse396) (
  Nat.add (scale (mul3 a b c ⟨9,5,7⟩) case10Inverse397) (
  Nat.add (scale (mul3 a b c ⟨11,5,7⟩) case10Inverse398) (
  Nat.add (scale (mul3 a b c ⟨13,5,7⟩) case10Inverse399) (
  Nat.add (scale (mul3 a b c ⟨15,5,7⟩) case10Inverse400) (
  Nat.add (scale (mul3 a b c ⟨17,5,7⟩) case10Inverse401) (
  Nat.add (scale (mul3 a b c ⟨19,5,7⟩) case10Inverse402) (
  Nat.add (scale (mul3 a b c ⟨21,5,7⟩) case10Inverse403) (
  Nat.add (scale (mul3 a b c ⟨1,7,7⟩) case10Inverse404) (
  Nat.add (scale (mul3 a b c ⟨3,7,7⟩) case10Inverse405) (
  Nat.add (scale (mul3 a b c ⟨5,7,7⟩) case10Inverse406) (
  Nat.add (scale (mul3 a b c ⟨7,7,7⟩) case10Inverse407) (
  Nat.add (scale (mul3 a b c ⟨9,7,7⟩) case10Inverse408) (
  Nat.add (scale (mul3 a b c ⟨11,7,7⟩) case10Inverse409) (
  Nat.add (scale (mul3 a b c ⟨13,7,7⟩) case10Inverse410) (
  Nat.add (scale (mul3 a b c ⟨15,7,7⟩) case10Inverse411) (
  Nat.add (scale (mul3 a b c ⟨1,9,7⟩) case10Inverse412) (
  Nat.add (scale (mul3 a b c ⟨3,9,7⟩) case10Inverse413) (
  Nat.add (scale (mul3 a b c ⟨5,9,7⟩) case10Inverse414) (
  Nat.add (scale (mul3 a b c ⟨7,9,7⟩) case10Inverse415) (
  Nat.add (scale (mul3 a b c ⟨9,9,7⟩) case10Inverse416) (
  Nat.add (scale (mul3 a b c ⟨11,9,7⟩) case10Inverse417) (
  Nat.add (scale (mul3 a b c ⟨1,11,7⟩) case10Inverse418) (
  Nat.add (scale (mul3 a b c ⟨3,11,7⟩) case10Inverse419) (
  Nat.add (scale (mul3 a b c ⟨5,11,7⟩) case10Inverse420) (
  Nat.add (scale (mul3 a b c ⟨7,11,7⟩) case10Inverse421) (
  Nat.add (scale (mul3 a b c ⟨1,1,8⟩) case10Inverse422) (
  Nat.add (scale (mul3 a b c ⟨3,1,8⟩) case10Inverse423) (
  Nat.add (scale (mul3 a b c ⟨5,1,8⟩) case10Inverse424) (
  Nat.add (scale (mul3 a b c ⟨7,1,8⟩) case10Inverse425) (
  Nat.add (scale (mul3 a b c ⟨9,1,8⟩) case10Inverse426) (
  Nat.add (scale (mul3 a b c ⟨11,1,8⟩) case10Inverse427) (
  Nat.add (scale (mul3 a b c ⟨13,1,8⟩) case10Inverse428) (
  Nat.add (scale (mul3 a b c ⟨15,1,8⟩) case10Inverse429) (
  Nat.add (scale (mul3 a b c ⟨17,1,8⟩) case10Inverse430) (
  Nat.add (scale (mul3 a b c ⟨19,1,8⟩) case10Inverse431) (
    case10Dot432 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case10Dot336 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨25,3,6⟩) case10Inverse336) (
  Nat.add (scale (mul3 a b c ⟨1,5,6⟩) case10Inverse337) (
  Nat.add (scale (mul3 a b c ⟨3,5,6⟩) case10Inverse338) (
  Nat.add (scale (mul3 a b c ⟨5,5,6⟩) case10Inverse339) (
  Nat.add (scale (mul3 a b c ⟨7,5,6⟩) case10Inverse340) (
  Nat.add (scale (mul3 a b c ⟨9,5,6⟩) case10Inverse341) (
  Nat.add (scale (mul3 a b c ⟨11,5,6⟩) case10Inverse342) (
  Nat.add (scale (mul3 a b c ⟨13,5,6⟩) case10Inverse343) (
  Nat.add (scale (mul3 a b c ⟨15,5,6⟩) case10Inverse344) (
  Nat.add (scale (mul3 a b c ⟨17,5,6⟩) case10Inverse345) (
  Nat.add (scale (mul3 a b c ⟨19,5,6⟩) case10Inverse346) (
  Nat.add (scale (mul3 a b c ⟨1,7,6⟩) case10Inverse347) (
  Nat.add (scale (mul3 a b c ⟨3,7,6⟩) case10Inverse348) (
  Nat.add (scale (mul3 a b c ⟨5,7,6⟩) case10Inverse349) (
  Nat.add (scale (mul3 a b c ⟨7,7,6⟩) case10Inverse350) (
  Nat.add (scale (mul3 a b c ⟨9,7,6⟩) case10Inverse351) (
  Nat.add (scale (mul3 a b c ⟨11,7,6⟩) case10Inverse352) (
  Nat.add (scale (mul3 a b c ⟨13,7,6⟩) case10Inverse353) (
  Nat.add (scale (mul3 a b c ⟨15,7,6⟩) case10Inverse354) (
  Nat.add (scale (mul3 a b c ⟨1,9,6⟩) case10Inverse355) (
  Nat.add (scale (mul3 a b c ⟨3,9,6⟩) case10Inverse356) (
  Nat.add (scale (mul3 a b c ⟨5,9,6⟩) case10Inverse357) (
  Nat.add (scale (mul3 a b c ⟨7,9,6⟩) case10Inverse358) (
  Nat.add (scale (mul3 a b c ⟨9,9,6⟩) case10Inverse359) (
  Nat.add (scale (mul3 a b c ⟨11,9,6⟩) case10Inverse360) (
  Nat.add (scale (mul3 a b c ⟨1,11,6⟩) case10Inverse361) (
  Nat.add (scale (mul3 a b c ⟨3,11,6⟩) case10Inverse362) (
  Nat.add (scale (mul3 a b c ⟨5,11,6⟩) case10Inverse363) (
  Nat.add (scale (mul3 a b c ⟨7,11,6⟩) case10Inverse364) (
  Nat.add (scale (mul3 a b c ⟨1,1,7⟩) case10Inverse365) (
  Nat.add (scale (mul3 a b c ⟨3,1,7⟩) case10Inverse366) (
  Nat.add (scale (mul3 a b c ⟨5,1,7⟩) case10Inverse367) (
  Nat.add (scale (mul3 a b c ⟨7,1,7⟩) case10Inverse368) (
  Nat.add (scale (mul3 a b c ⟨9,1,7⟩) case10Inverse369) (
  Nat.add (scale (mul3 a b c ⟨11,1,7⟩) case10Inverse370) (
  Nat.add (scale (mul3 a b c ⟨13,1,7⟩) case10Inverse371) (
  Nat.add (scale (mul3 a b c ⟨15,1,7⟩) case10Inverse372) (
  Nat.add (scale (mul3 a b c ⟨17,1,7⟩) case10Inverse373) (
  Nat.add (scale (mul3 a b c ⟨19,1,7⟩) case10Inverse374) (
  Nat.add (scale (mul3 a b c ⟨21,1,7⟩) case10Inverse375) (
  Nat.add (scale (mul3 a b c ⟨23,1,7⟩) case10Inverse376) (
  Nat.add (scale (mul3 a b c ⟨25,1,7⟩) case10Inverse377) (
  Nat.add (scale (mul3 a b c ⟨27,1,7⟩) case10Inverse378) (
  Nat.add (scale (mul3 a b c ⟨29,1,7⟩) case10Inverse379) (
  Nat.add (scale (mul3 a b c ⟨1,3,7⟩) case10Inverse380) (
  Nat.add (scale (mul3 a b c ⟨3,3,7⟩) case10Inverse381) (
  Nat.add (scale (mul3 a b c ⟨5,3,7⟩) case10Inverse382) (
  Nat.add (scale (mul3 a b c ⟨7,3,7⟩) case10Inverse383) (
    case10Dot384 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case10Dot288 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨15,5,5⟩) case10Inverse288) (
  Nat.add (scale (mul3 a b c ⟨17,5,5⟩) case10Inverse289) (
  Nat.add (scale (mul3 a b c ⟨19,5,5⟩) case10Inverse290) (
  Nat.add (scale (mul3 a b c ⟨1,7,5⟩) case10Inverse291) (
  Nat.add (scale (mul3 a b c ⟨3,7,5⟩) case10Inverse292) (
  Nat.add (scale (mul3 a b c ⟨5,7,5⟩) case10Inverse293) (
  Nat.add (scale (mul3 a b c ⟨7,7,5⟩) case10Inverse294) (
  Nat.add (scale (mul3 a b c ⟨9,7,5⟩) case10Inverse295) (
  Nat.add (scale (mul3 a b c ⟨11,7,5⟩) case10Inverse296) (
  Nat.add (scale (mul3 a b c ⟨13,7,5⟩) case10Inverse297) (
  Nat.add (scale (mul3 a b c ⟨15,7,5⟩) case10Inverse298) (
  Nat.add (scale (mul3 a b c ⟨1,9,5⟩) case10Inverse299) (
  Nat.add (scale (mul3 a b c ⟨3,9,5⟩) case10Inverse300) (
  Nat.add (scale (mul3 a b c ⟨5,9,5⟩) case10Inverse301) (
  Nat.add (scale (mul3 a b c ⟨7,9,5⟩) case10Inverse302) (
  Nat.add (scale (mul3 a b c ⟨9,9,5⟩) case10Inverse303) (
  Nat.add (scale (mul3 a b c ⟨11,9,5⟩) case10Inverse304) (
  Nat.add (scale (mul3 a b c ⟨1,11,5⟩) case10Inverse305) (
  Nat.add (scale (mul3 a b c ⟨3,11,5⟩) case10Inverse306) (
  Nat.add (scale (mul3 a b c ⟨5,11,5⟩) case10Inverse307) (
  Nat.add (scale (mul3 a b c ⟨7,11,5⟩) case10Inverse308) (
  Nat.add (scale (mul3 a b c ⟨1,1,6⟩) case10Inverse309) (
  Nat.add (scale (mul3 a b c ⟨3,1,6⟩) case10Inverse310) (
  Nat.add (scale (mul3 a b c ⟨5,1,6⟩) case10Inverse311) (
  Nat.add (scale (mul3 a b c ⟨7,1,6⟩) case10Inverse312) (
  Nat.add (scale (mul3 a b c ⟨9,1,6⟩) case10Inverse313) (
  Nat.add (scale (mul3 a b c ⟨11,1,6⟩) case10Inverse314) (
  Nat.add (scale (mul3 a b c ⟨13,1,6⟩) case10Inverse315) (
  Nat.add (scale (mul3 a b c ⟨15,1,6⟩) case10Inverse316) (
  Nat.add (scale (mul3 a b c ⟨17,1,6⟩) case10Inverse317) (
  Nat.add (scale (mul3 a b c ⟨19,1,6⟩) case10Inverse318) (
  Nat.add (scale (mul3 a b c ⟨21,1,6⟩) case10Inverse319) (
  Nat.add (scale (mul3 a b c ⟨23,1,6⟩) case10Inverse320) (
  Nat.add (scale (mul3 a b c ⟨25,1,6⟩) case10Inverse321) (
  Nat.add (scale (mul3 a b c ⟨27,1,6⟩) case10Inverse322) (
  Nat.add (scale (mul3 a b c ⟨29,1,6⟩) case10Inverse323) (
  Nat.add (scale (mul3 a b c ⟨1,3,6⟩) case10Inverse324) (
  Nat.add (scale (mul3 a b c ⟨3,3,6⟩) case10Inverse325) (
  Nat.add (scale (mul3 a b c ⟨5,3,6⟩) case10Inverse326) (
  Nat.add (scale (mul3 a b c ⟨7,3,6⟩) case10Inverse327) (
  Nat.add (scale (mul3 a b c ⟨9,3,6⟩) case10Inverse328) (
  Nat.add (scale (mul3 a b c ⟨11,3,6⟩) case10Inverse329) (
  Nat.add (scale (mul3 a b c ⟨13,3,6⟩) case10Inverse330) (
  Nat.add (scale (mul3 a b c ⟨15,3,6⟩) case10Inverse331) (
  Nat.add (scale (mul3 a b c ⟨17,3,6⟩) case10Inverse332) (
  Nat.add (scale (mul3 a b c ⟨19,3,6⟩) case10Inverse333) (
  Nat.add (scale (mul3 a b c ⟨21,3,6⟩) case10Inverse334) (
  Nat.add (scale (mul3 a b c ⟨23,3,6⟩) case10Inverse335) (
    case10Dot336 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case10Dot240 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨7,7,4⟩) case10Inverse240) (
  Nat.add (scale (mul3 a b c ⟨9,7,4⟩) case10Inverse241) (
  Nat.add (scale (mul3 a b c ⟨11,7,4⟩) case10Inverse242) (
  Nat.add (scale (mul3 a b c ⟨13,7,4⟩) case10Inverse243) (
  Nat.add (scale (mul3 a b c ⟨15,7,4⟩) case10Inverse244) (
  Nat.add (scale (mul3 a b c ⟨1,9,4⟩) case10Inverse245) (
  Nat.add (scale (mul3 a b c ⟨3,9,4⟩) case10Inverse246) (
  Nat.add (scale (mul3 a b c ⟨5,9,4⟩) case10Inverse247) (
  Nat.add (scale (mul3 a b c ⟨7,9,4⟩) case10Inverse248) (
  Nat.add (scale (mul3 a b c ⟨9,9,4⟩) case10Inverse249) (
  Nat.add (scale (mul3 a b c ⟨11,9,4⟩) case10Inverse250) (
  Nat.add (scale (mul3 a b c ⟨1,11,4⟩) case10Inverse251) (
  Nat.add (scale (mul3 a b c ⟨3,11,4⟩) case10Inverse252) (
  Nat.add (scale (mul3 a b c ⟨5,11,4⟩) case10Inverse253) (
  Nat.add (scale (mul3 a b c ⟨1,1,5⟩) case10Inverse254) (
  Nat.add (scale (mul3 a b c ⟨3,1,5⟩) case10Inverse255) (
  Nat.add (scale (mul3 a b c ⟨5,1,5⟩) case10Inverse256) (
  Nat.add (scale (mul3 a b c ⟨7,1,5⟩) case10Inverse257) (
  Nat.add (scale (mul3 a b c ⟨9,1,5⟩) case10Inverse258) (
  Nat.add (scale (mul3 a b c ⟨11,1,5⟩) case10Inverse259) (
  Nat.add (scale (mul3 a b c ⟨13,1,5⟩) case10Inverse260) (
  Nat.add (scale (mul3 a b c ⟨15,1,5⟩) case10Inverse261) (
  Nat.add (scale (mul3 a b c ⟨17,1,5⟩) case10Inverse262) (
  Nat.add (scale (mul3 a b c ⟨19,1,5⟩) case10Inverse263) (
  Nat.add (scale (mul3 a b c ⟨21,1,5⟩) case10Inverse264) (
  Nat.add (scale (mul3 a b c ⟨23,1,5⟩) case10Inverse265) (
  Nat.add (scale (mul3 a b c ⟨25,1,5⟩) case10Inverse266) (
  Nat.add (scale (mul3 a b c ⟨27,1,5⟩) case10Inverse267) (
  Nat.add (scale (mul3 a b c ⟨29,1,5⟩) case10Inverse268) (
  Nat.add (scale (mul3 a b c ⟨1,3,5⟩) case10Inverse269) (
  Nat.add (scale (mul3 a b c ⟨3,3,5⟩) case10Inverse270) (
  Nat.add (scale (mul3 a b c ⟨5,3,5⟩) case10Inverse271) (
  Nat.add (scale (mul3 a b c ⟨7,3,5⟩) case10Inverse272) (
  Nat.add (scale (mul3 a b c ⟨9,3,5⟩) case10Inverse273) (
  Nat.add (scale (mul3 a b c ⟨11,3,5⟩) case10Inverse274) (
  Nat.add (scale (mul3 a b c ⟨13,3,5⟩) case10Inverse275) (
  Nat.add (scale (mul3 a b c ⟨15,3,5⟩) case10Inverse276) (
  Nat.add (scale (mul3 a b c ⟨17,3,5⟩) case10Inverse277) (
  Nat.add (scale (mul3 a b c ⟨19,3,5⟩) case10Inverse278) (
  Nat.add (scale (mul3 a b c ⟨21,3,5⟩) case10Inverse279) (
  Nat.add (scale (mul3 a b c ⟨23,3,5⟩) case10Inverse280) (
  Nat.add (scale (mul3 a b c ⟨1,5,5⟩) case10Inverse281) (
  Nat.add (scale (mul3 a b c ⟨3,5,5⟩) case10Inverse282) (
  Nat.add (scale (mul3 a b c ⟨5,5,5⟩) case10Inverse283) (
  Nat.add (scale (mul3 a b c ⟨7,5,5⟩) case10Inverse284) (
  Nat.add (scale (mul3 a b c ⟨9,5,5⟩) case10Inverse285) (
  Nat.add (scale (mul3 a b c ⟨11,5,5⟩) case10Inverse286) (
  Nat.add (scale (mul3 a b c ⟨13,5,5⟩) case10Inverse287) (
    case10Dot288 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case10Dot192 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨15,7,3⟩) case10Inverse192) (
  Nat.add (scale (mul3 a b c ⟨1,9,3⟩) case10Inverse193) (
  Nat.add (scale (mul3 a b c ⟨3,9,3⟩) case10Inverse194) (
  Nat.add (scale (mul3 a b c ⟨5,9,3⟩) case10Inverse195) (
  Nat.add (scale (mul3 a b c ⟨7,9,3⟩) case10Inverse196) (
  Nat.add (scale (mul3 a b c ⟨9,9,3⟩) case10Inverse197) (
  Nat.add (scale (mul3 a b c ⟨1,11,3⟩) case10Inverse198) (
  Nat.add (scale (mul3 a b c ⟨3,11,3⟩) case10Inverse199) (
  Nat.add (scale (mul3 a b c ⟨5,11,3⟩) case10Inverse200) (
  Nat.add (scale (mul3 a b c ⟨1,1,4⟩) case10Inverse201) (
  Nat.add (scale (mul3 a b c ⟨3,1,4⟩) case10Inverse202) (
  Nat.add (scale (mul3 a b c ⟨5,1,4⟩) case10Inverse203) (
  Nat.add (scale (mul3 a b c ⟨7,1,4⟩) case10Inverse204) (
  Nat.add (scale (mul3 a b c ⟨9,1,4⟩) case10Inverse205) (
  Nat.add (scale (mul3 a b c ⟨11,1,4⟩) case10Inverse206) (
  Nat.add (scale (mul3 a b c ⟨13,1,4⟩) case10Inverse207) (
  Nat.add (scale (mul3 a b c ⟨15,1,4⟩) case10Inverse208) (
  Nat.add (scale (mul3 a b c ⟨17,1,4⟩) case10Inverse209) (
  Nat.add (scale (mul3 a b c ⟨19,1,4⟩) case10Inverse210) (
  Nat.add (scale (mul3 a b c ⟨21,1,4⟩) case10Inverse211) (
  Nat.add (scale (mul3 a b c ⟨23,1,4⟩) case10Inverse212) (
  Nat.add (scale (mul3 a b c ⟨25,1,4⟩) case10Inverse213) (
  Nat.add (scale (mul3 a b c ⟨27,1,4⟩) case10Inverse214) (
  Nat.add (scale (mul3 a b c ⟨1,3,4⟩) case10Inverse215) (
  Nat.add (scale (mul3 a b c ⟨3,3,4⟩) case10Inverse216) (
  Nat.add (scale (mul3 a b c ⟨5,3,4⟩) case10Inverse217) (
  Nat.add (scale (mul3 a b c ⟨7,3,4⟩) case10Inverse218) (
  Nat.add (scale (mul3 a b c ⟨9,3,4⟩) case10Inverse219) (
  Nat.add (scale (mul3 a b c ⟨11,3,4⟩) case10Inverse220) (
  Nat.add (scale (mul3 a b c ⟨13,3,4⟩) case10Inverse221) (
  Nat.add (scale (mul3 a b c ⟨15,3,4⟩) case10Inverse222) (
  Nat.add (scale (mul3 a b c ⟨17,3,4⟩) case10Inverse223) (
  Nat.add (scale (mul3 a b c ⟨19,3,4⟩) case10Inverse224) (
  Nat.add (scale (mul3 a b c ⟨21,3,4⟩) case10Inverse225) (
  Nat.add (scale (mul3 a b c ⟨23,3,4⟩) case10Inverse226) (
  Nat.add (scale (mul3 a b c ⟨1,5,4⟩) case10Inverse227) (
  Nat.add (scale (mul3 a b c ⟨3,5,4⟩) case10Inverse228) (
  Nat.add (scale (mul3 a b c ⟨5,5,4⟩) case10Inverse229) (
  Nat.add (scale (mul3 a b c ⟨7,5,4⟩) case10Inverse230) (
  Nat.add (scale (mul3 a b c ⟨9,5,4⟩) case10Inverse231) (
  Nat.add (scale (mul3 a b c ⟨11,5,4⟩) case10Inverse232) (
  Nat.add (scale (mul3 a b c ⟨13,5,4⟩) case10Inverse233) (
  Nat.add (scale (mul3 a b c ⟨15,5,4⟩) case10Inverse234) (
  Nat.add (scale (mul3 a b c ⟨17,5,4⟩) case10Inverse235) (
  Nat.add (scale (mul3 a b c ⟨19,5,4⟩) case10Inverse236) (
  Nat.add (scale (mul3 a b c ⟨1,7,4⟩) case10Inverse237) (
  Nat.add (scale (mul3 a b c ⟨3,7,4⟩) case10Inverse238) (
  Nat.add (scale (mul3 a b c ⟨5,7,4⟩) case10Inverse239) (
    case10Dot240 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case10Dot144 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨7,9,2⟩) case10Inverse144) (
  Nat.add (scale (mul3 a b c ⟨9,9,2⟩) case10Inverse145) (
  Nat.add (scale (mul3 a b c ⟨1,11,2⟩) case10Inverse146) (
  Nat.add (scale (mul3 a b c ⟨3,11,2⟩) case10Inverse147) (
  Nat.add (scale (mul3 a b c ⟨5,11,2⟩) case10Inverse148) (
  Nat.add (scale (mul3 a b c ⟨1,1,3⟩) case10Inverse149) (
  Nat.add (scale (mul3 a b c ⟨3,1,3⟩) case10Inverse150) (
  Nat.add (scale (mul3 a b c ⟨5,1,3⟩) case10Inverse151) (
  Nat.add (scale (mul3 a b c ⟨7,1,3⟩) case10Inverse152) (
  Nat.add (scale (mul3 a b c ⟨9,1,3⟩) case10Inverse153) (
  Nat.add (scale (mul3 a b c ⟨11,1,3⟩) case10Inverse154) (
  Nat.add (scale (mul3 a b c ⟨13,1,3⟩) case10Inverse155) (
  Nat.add (scale (mul3 a b c ⟨15,1,3⟩) case10Inverse156) (
  Nat.add (scale (mul3 a b c ⟨17,1,3⟩) case10Inverse157) (
  Nat.add (scale (mul3 a b c ⟨19,1,3⟩) case10Inverse158) (
  Nat.add (scale (mul3 a b c ⟨21,1,3⟩) case10Inverse159) (
  Nat.add (scale (mul3 a b c ⟨23,1,3⟩) case10Inverse160) (
  Nat.add (scale (mul3 a b c ⟨25,1,3⟩) case10Inverse161) (
  Nat.add (scale (mul3 a b c ⟨27,1,3⟩) case10Inverse162) (
  Nat.add (scale (mul3 a b c ⟨1,3,3⟩) case10Inverse163) (
  Nat.add (scale (mul3 a b c ⟨3,3,3⟩) case10Inverse164) (
  Nat.add (scale (mul3 a b c ⟨5,3,3⟩) case10Inverse165) (
  Nat.add (scale (mul3 a b c ⟨7,3,3⟩) case10Inverse166) (
  Nat.add (scale (mul3 a b c ⟨9,3,3⟩) case10Inverse167) (
  Nat.add (scale (mul3 a b c ⟨11,3,3⟩) case10Inverse168) (
  Nat.add (scale (mul3 a b c ⟨13,3,3⟩) case10Inverse169) (
  Nat.add (scale (mul3 a b c ⟨15,3,3⟩) case10Inverse170) (
  Nat.add (scale (mul3 a b c ⟨17,3,3⟩) case10Inverse171) (
  Nat.add (scale (mul3 a b c ⟨19,3,3⟩) case10Inverse172) (
  Nat.add (scale (mul3 a b c ⟨21,3,3⟩) case10Inverse173) (
  Nat.add (scale (mul3 a b c ⟨23,3,3⟩) case10Inverse174) (
  Nat.add (scale (mul3 a b c ⟨1,5,3⟩) case10Inverse175) (
  Nat.add (scale (mul3 a b c ⟨3,5,3⟩) case10Inverse176) (
  Nat.add (scale (mul3 a b c ⟨5,5,3⟩) case10Inverse177) (
  Nat.add (scale (mul3 a b c ⟨7,5,3⟩) case10Inverse178) (
  Nat.add (scale (mul3 a b c ⟨9,5,3⟩) case10Inverse179) (
  Nat.add (scale (mul3 a b c ⟨11,5,3⟩) case10Inverse180) (
  Nat.add (scale (mul3 a b c ⟨13,5,3⟩) case10Inverse181) (
  Nat.add (scale (mul3 a b c ⟨15,5,3⟩) case10Inverse182) (
  Nat.add (scale (mul3 a b c ⟨17,5,3⟩) case10Inverse183) (
  Nat.add (scale (mul3 a b c ⟨19,5,3⟩) case10Inverse184) (
  Nat.add (scale (mul3 a b c ⟨1,7,3⟩) case10Inverse185) (
  Nat.add (scale (mul3 a b c ⟨3,7,3⟩) case10Inverse186) (
  Nat.add (scale (mul3 a b c ⟨5,7,3⟩) case10Inverse187) (
  Nat.add (scale (mul3 a b c ⟨7,7,3⟩) case10Inverse188) (
  Nat.add (scale (mul3 a b c ⟨9,7,3⟩) case10Inverse189) (
  Nat.add (scale (mul3 a b c ⟨11,7,3⟩) case10Inverse190) (
  Nat.add (scale (mul3 a b c ⟨13,7,3⟩) case10Inverse191) (
    case10Dot192 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case10Dot96 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨3,11,1⟩) case10Inverse96) (
  Nat.add (scale (mul3 a b c ⟨5,11,1⟩) case10Inverse97) (
  Nat.add (scale (mul3 a b c ⟨1,1,2⟩) case10Inverse98) (
  Nat.add (scale (mul3 a b c ⟨3,1,2⟩) case10Inverse99) (
  Nat.add (scale (mul3 a b c ⟨5,1,2⟩) case10Inverse100) (
  Nat.add (scale (mul3 a b c ⟨7,1,2⟩) case10Inverse101) (
  Nat.add (scale (mul3 a b c ⟨9,1,2⟩) case10Inverse102) (
  Nat.add (scale (mul3 a b c ⟨11,1,2⟩) case10Inverse103) (
  Nat.add (scale (mul3 a b c ⟨13,1,2⟩) case10Inverse104) (
  Nat.add (scale (mul3 a b c ⟨15,1,2⟩) case10Inverse105) (
  Nat.add (scale (mul3 a b c ⟨17,1,2⟩) case10Inverse106) (
  Nat.add (scale (mul3 a b c ⟨19,1,2⟩) case10Inverse107) (
  Nat.add (scale (mul3 a b c ⟨21,1,2⟩) case10Inverse108) (
  Nat.add (scale (mul3 a b c ⟨23,1,2⟩) case10Inverse109) (
  Nat.add (scale (mul3 a b c ⟨25,1,2⟩) case10Inverse110) (
  Nat.add (scale (mul3 a b c ⟨27,1,2⟩) case10Inverse111) (
  Nat.add (scale (mul3 a b c ⟨1,3,2⟩) case10Inverse112) (
  Nat.add (scale (mul3 a b c ⟨3,3,2⟩) case10Inverse113) (
  Nat.add (scale (mul3 a b c ⟨5,3,2⟩) case10Inverse114) (
  Nat.add (scale (mul3 a b c ⟨7,3,2⟩) case10Inverse115) (
  Nat.add (scale (mul3 a b c ⟨9,3,2⟩) case10Inverse116) (
  Nat.add (scale (mul3 a b c ⟨11,3,2⟩) case10Inverse117) (
  Nat.add (scale (mul3 a b c ⟨13,3,2⟩) case10Inverse118) (
  Nat.add (scale (mul3 a b c ⟨15,3,2⟩) case10Inverse119) (
  Nat.add (scale (mul3 a b c ⟨17,3,2⟩) case10Inverse120) (
  Nat.add (scale (mul3 a b c ⟨19,3,2⟩) case10Inverse121) (
  Nat.add (scale (mul3 a b c ⟨21,3,2⟩) case10Inverse122) (
  Nat.add (scale (mul3 a b c ⟨23,3,2⟩) case10Inverse123) (
  Nat.add (scale (mul3 a b c ⟨1,5,2⟩) case10Inverse124) (
  Nat.add (scale (mul3 a b c ⟨3,5,2⟩) case10Inverse125) (
  Nat.add (scale (mul3 a b c ⟨5,5,2⟩) case10Inverse126) (
  Nat.add (scale (mul3 a b c ⟨7,5,2⟩) case10Inverse127) (
  Nat.add (scale (mul3 a b c ⟨9,5,2⟩) case10Inverse128) (
  Nat.add (scale (mul3 a b c ⟨11,5,2⟩) case10Inverse129) (
  Nat.add (scale (mul3 a b c ⟨13,5,2⟩) case10Inverse130) (
  Nat.add (scale (mul3 a b c ⟨15,5,2⟩) case10Inverse131) (
  Nat.add (scale (mul3 a b c ⟨17,5,2⟩) case10Inverse132) (
  Nat.add (scale (mul3 a b c ⟨19,5,2⟩) case10Inverse133) (
  Nat.add (scale (mul3 a b c ⟨1,7,2⟩) case10Inverse134) (
  Nat.add (scale (mul3 a b c ⟨3,7,2⟩) case10Inverse135) (
  Nat.add (scale (mul3 a b c ⟨5,7,2⟩) case10Inverse136) (
  Nat.add (scale (mul3 a b c ⟨7,7,2⟩) case10Inverse137) (
  Nat.add (scale (mul3 a b c ⟨9,7,2⟩) case10Inverse138) (
  Nat.add (scale (mul3 a b c ⟨11,7,2⟩) case10Inverse139) (
  Nat.add (scale (mul3 a b c ⟨13,7,2⟩) case10Inverse140) (
  Nat.add (scale (mul3 a b c ⟨1,9,2⟩) case10Inverse141) (
  Nat.add (scale (mul3 a b c ⟨3,9,2⟩) case10Inverse142) (
  Nat.add (scale (mul3 a b c ⟨5,9,2⟩) case10Inverse143) (
    case10Dot144 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case10Dot48 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨1,1,1⟩) case10Inverse48) (
  Nat.add (scale (mul3 a b c ⟨3,1,1⟩) case10Inverse49) (
  Nat.add (scale (mul3 a b c ⟨5,1,1⟩) case10Inverse50) (
  Nat.add (scale (mul3 a b c ⟨7,1,1⟩) case10Inverse51) (
  Nat.add (scale (mul3 a b c ⟨9,1,1⟩) case10Inverse52) (
  Nat.add (scale (mul3 a b c ⟨11,1,1⟩) case10Inverse53) (
  Nat.add (scale (mul3 a b c ⟨13,1,1⟩) case10Inverse54) (
  Nat.add (scale (mul3 a b c ⟨15,1,1⟩) case10Inverse55) (
  Nat.add (scale (mul3 a b c ⟨17,1,1⟩) case10Inverse56) (
  Nat.add (scale (mul3 a b c ⟨19,1,1⟩) case10Inverse57) (
  Nat.add (scale (mul3 a b c ⟨21,1,1⟩) case10Inverse58) (
  Nat.add (scale (mul3 a b c ⟨23,1,1⟩) case10Inverse59) (
  Nat.add (scale (mul3 a b c ⟨25,1,1⟩) case10Inverse60) (
  Nat.add (scale (mul3 a b c ⟨27,1,1⟩) case10Inverse61) (
  Nat.add (scale (mul3 a b c ⟨1,3,1⟩) case10Inverse62) (
  Nat.add (scale (mul3 a b c ⟨3,3,1⟩) case10Inverse63) (
  Nat.add (scale (mul3 a b c ⟨5,3,1⟩) case10Inverse64) (
  Nat.add (scale (mul3 a b c ⟨7,3,1⟩) case10Inverse65) (
  Nat.add (scale (mul3 a b c ⟨9,3,1⟩) case10Inverse66) (
  Nat.add (scale (mul3 a b c ⟨11,3,1⟩) case10Inverse67) (
  Nat.add (scale (mul3 a b c ⟨13,3,1⟩) case10Inverse68) (
  Nat.add (scale (mul3 a b c ⟨15,3,1⟩) case10Inverse69) (
  Nat.add (scale (mul3 a b c ⟨17,3,1⟩) case10Inverse70) (
  Nat.add (scale (mul3 a b c ⟨19,3,1⟩) case10Inverse71) (
  Nat.add (scale (mul3 a b c ⟨21,3,1⟩) case10Inverse72) (
  Nat.add (scale (mul3 a b c ⟨23,3,1⟩) case10Inverse73) (
  Nat.add (scale (mul3 a b c ⟨1,5,1⟩) case10Inverse74) (
  Nat.add (scale (mul3 a b c ⟨3,5,1⟩) case10Inverse75) (
  Nat.add (scale (mul3 a b c ⟨5,5,1⟩) case10Inverse76) (
  Nat.add (scale (mul3 a b c ⟨7,5,1⟩) case10Inverse77) (
  Nat.add (scale (mul3 a b c ⟨9,5,1⟩) case10Inverse78) (
  Nat.add (scale (mul3 a b c ⟨11,5,1⟩) case10Inverse79) (
  Nat.add (scale (mul3 a b c ⟨13,5,1⟩) case10Inverse80) (
  Nat.add (scale (mul3 a b c ⟨15,5,1⟩) case10Inverse81) (
  Nat.add (scale (mul3 a b c ⟨17,5,1⟩) case10Inverse82) (
  Nat.add (scale (mul3 a b c ⟨1,7,1⟩) case10Inverse83) (
  Nat.add (scale (mul3 a b c ⟨3,7,1⟩) case10Inverse84) (
  Nat.add (scale (mul3 a b c ⟨5,7,1⟩) case10Inverse85) (
  Nat.add (scale (mul3 a b c ⟨7,7,1⟩) case10Inverse86) (
  Nat.add (scale (mul3 a b c ⟨9,7,1⟩) case10Inverse87) (
  Nat.add (scale (mul3 a b c ⟨11,7,1⟩) case10Inverse88) (
  Nat.add (scale (mul3 a b c ⟨13,7,1⟩) case10Inverse89) (
  Nat.add (scale (mul3 a b c ⟨1,9,1⟩) case10Inverse90) (
  Nat.add (scale (mul3 a b c ⟨3,9,1⟩) case10Inverse91) (
  Nat.add (scale (mul3 a b c ⟨5,9,1⟩) case10Inverse92) (
  Nat.add (scale (mul3 a b c ⟨7,9,1⟩) case10Inverse93) (
  Nat.add (scale (mul3 a b c ⟨9,9,1⟩) case10Inverse94) (
  Nat.add (scale (mul3 a b c ⟨1,11,1⟩) case10Inverse95) (
    case10Dot96 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case10Dot0 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨1,1,0⟩) case10Inverse0) (
  Nat.add (scale (mul3 a b c ⟨3,1,0⟩) case10Inverse1) (
  Nat.add (scale (mul3 a b c ⟨5,1,0⟩) case10Inverse2) (
  Nat.add (scale (mul3 a b c ⟨7,1,0⟩) case10Inverse3) (
  Nat.add (scale (mul3 a b c ⟨9,1,0⟩) case10Inverse4) (
  Nat.add (scale (mul3 a b c ⟨11,1,0⟩) case10Inverse5) (
  Nat.add (scale (mul3 a b c ⟨13,1,0⟩) case10Inverse6) (
  Nat.add (scale (mul3 a b c ⟨15,1,0⟩) case10Inverse7) (
  Nat.add (scale (mul3 a b c ⟨17,1,0⟩) case10Inverse8) (
  Nat.add (scale (mul3 a b c ⟨19,1,0⟩) case10Inverse9) (
  Nat.add (scale (mul3 a b c ⟨21,1,0⟩) case10Inverse10) (
  Nat.add (scale (mul3 a b c ⟨23,1,0⟩) case10Inverse11) (
  Nat.add (scale (mul3 a b c ⟨25,1,0⟩) case10Inverse12) (
  Nat.add (scale (mul3 a b c ⟨27,1,0⟩) case10Inverse13) (
  Nat.add (scale (mul3 a b c ⟨1,3,0⟩) case10Inverse14) (
  Nat.add (scale (mul3 a b c ⟨3,3,0⟩) case10Inverse15) (
  Nat.add (scale (mul3 a b c ⟨5,3,0⟩) case10Inverse16) (
  Nat.add (scale (mul3 a b c ⟨7,3,0⟩) case10Inverse17) (
  Nat.add (scale (mul3 a b c ⟨9,3,0⟩) case10Inverse18) (
  Nat.add (scale (mul3 a b c ⟨11,3,0⟩) case10Inverse19) (
  Nat.add (scale (mul3 a b c ⟨13,3,0⟩) case10Inverse20) (
  Nat.add (scale (mul3 a b c ⟨15,3,0⟩) case10Inverse21) (
  Nat.add (scale (mul3 a b c ⟨17,3,0⟩) case10Inverse22) (
  Nat.add (scale (mul3 a b c ⟨19,3,0⟩) case10Inverse23) (
  Nat.add (scale (mul3 a b c ⟨21,3,0⟩) case10Inverse24) (
  Nat.add (scale (mul3 a b c ⟨1,5,0⟩) case10Inverse25) (
  Nat.add (scale (mul3 a b c ⟨3,5,0⟩) case10Inverse26) (
  Nat.add (scale (mul3 a b c ⟨5,5,0⟩) case10Inverse27) (
  Nat.add (scale (mul3 a b c ⟨7,5,0⟩) case10Inverse28) (
  Nat.add (scale (mul3 a b c ⟨9,5,0⟩) case10Inverse29) (
  Nat.add (scale (mul3 a b c ⟨11,5,0⟩) case10Inverse30) (
  Nat.add (scale (mul3 a b c ⟨13,5,0⟩) case10Inverse31) (
  Nat.add (scale (mul3 a b c ⟨15,5,0⟩) case10Inverse32) (
  Nat.add (scale (mul3 a b c ⟨17,5,0⟩) case10Inverse33) (
  Nat.add (scale (mul3 a b c ⟨1,7,0⟩) case10Inverse34) (
  Nat.add (scale (mul3 a b c ⟨3,7,0⟩) case10Inverse35) (
  Nat.add (scale (mul3 a b c ⟨5,7,0⟩) case10Inverse36) (
  Nat.add (scale (mul3 a b c ⟨7,7,0⟩) case10Inverse37) (
  Nat.add (scale (mul3 a b c ⟨9,7,0⟩) case10Inverse38) (
  Nat.add (scale (mul3 a b c ⟨11,7,0⟩) case10Inverse39) (
  Nat.add (scale (mul3 a b c ⟨13,7,0⟩) case10Inverse40) (
  Nat.add (scale (mul3 a b c ⟨1,9,0⟩) case10Inverse41) (
  Nat.add (scale (mul3 a b c ⟨3,9,0⟩) case10Inverse42) (
  Nat.add (scale (mul3 a b c ⟨5,9,0⟩) case10Inverse43) (
  Nat.add (scale (mul3 a b c ⟨7,9,0⟩) case10Inverse44) (
  Nat.add (scale (mul3 a b c ⟨9,9,0⟩) case10Inverse45) (
  Nat.add (scale (mul3 a b c ⟨1,11,0⟩) case10Inverse46) (
  Nat.add (scale (mul3 a b c ⟨3,11,0⟩) case10Inverse47) (
    case10Dot48 a b c))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem case10Dot_eq (a b c : ℕ) :
    dot a b c case10PivLow case10NPacked = case10Dot0 a b c := by rfl

theorem case10PivFits : case10PivLow.all fits = true := by decide +kernel

theorem case10InverseBounds : case10NPacked.all (bound 1017) = true := by decide +kernel

theorem case10Product {i : ℕ} {r : RowSpec53}
    (he : product 1017 i (case10Dot0 (table 64 (U r)) (table 32 (V 5 r)) (table 32 (S 17 r))) = true) :
    checkLimbsB 32 4294967296 1009 1017 i 0
      (spComb 0 (case10PivLow.map (entryMod53 1009 17 5 r)) case10NPacked) = true := by
  apply product_dot case10PivFits
  rwa [case10Dot_eq]


open Packed53

theorem case10BatchSplit {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

theorem case10ProductAt {start len : ℕ} {ys : List RowSpec53}
    (h : (case10Rows.drop start).take len = ys)
    (j : ℕ) (hj : j < len) (r : RowSpec53)
    (hr : ys.getD j ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩ = r)
    {a b e : ℕ}
    (hu : table 64 (U r) = a)
    (hv : table 32 (V 5 r) = b)
    (hs : table 32 (S 17 r) = e)
    (he : product 1017 (start + j) (case10Dot0 a b e) = true) :
    checkLimbsB 32 4294967296 1009 1017 (start + j) 0
      (spComb 0 (case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD (start + j) ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))) case10NPacked) = true := by
  apply case10Product
  rw [← h, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj, List.getElem?_drop,
      ← List.getD_eq_getElem?_getD] at hr
  rw [hr, hu, hv, hs]
  exact he

set_option maxRecDepth 5000 in
theorem case10Segment0 : (case10Rows.drop 0).take 160 = case10Rows_p0 := by rfl
set_option maxRecDepth 5000 in
theorem case10Segment1 : (case10Rows.drop 160).take 160 = case10Rows_p1 := by rfl
set_option maxRecDepth 5000 in
theorem case10Segment2 : (case10Rows.drop 320).take 160 = case10Rows_p2 := by rfl
set_option maxRecDepth 5000 in
theorem case10Segment3 : (case10Rows.drop 480).take 160 = case10Rows_p3 := by rfl
set_option maxRecDepth 5000 in
theorem case10Segment4 : (case10Rows.drop 640).take 160 = case10Rows_p4 := by rfl
set_option maxRecDepth 5000 in
theorem case10Segment5 : (case10Rows.drop 800).take 160 = case10Rows_p5 := by rfl
set_option maxRecDepth 5000 in
theorem case10Segment6 : (case10Rows.drop 960).take 57 = case10Rows_p6 := by rfl
theorem case10Factor0_0 : table 64 (U ⟨0, 1, 0, false, 0, 0, 0, 1, 0⟩) = 0x400 := by decide +kernel
theorem case10Factor1_0 : table 32 (V 5 ⟨0, 1, 0, false, 0, 0, 0, 1, 0⟩) = 0x401 := by decide +kernel
theorem case10Factor2_0 : table 32 (S 17 ⟨0, 1, 0, false, 0, 0, 0, 1, 0⟩) = 0x1 := by decide +kernel
theorem case10Factor2_1 : table 32 (S 17 ⟨0, 1, 0, false, 0, 0, 0, 1, 1⟩) = 0x400 := by decide +kernel
theorem case10Factor2_2 : table 32 (S 17 ⟨0, 1, 0, false, 0, 0, 0, 1, 2⟩) = 0x100000 := by decide +kernel
theorem case10Factor2_3 : table 32 (S 17 ⟨0, 1, 0, false, 0, 0, 0, 1, 3⟩) = 0x40000000 := by decide +kernel
theorem case10Factor2_4 : table 32 (S 17 ⟨0, 1, 0, false, 0, 0, 0, 1, 4⟩) = 0x10000000000 := by decide +kernel
theorem case10Factor2_5 : table 32 (S 17 ⟨0, 1, 0, false, 0, 0, 0, 1, 5⟩) = 0x4000000000000 := by decide +kernel
theorem case10Factor2_6 : table 32 (S 17 ⟨0, 1, 0, false, 0, 0, 0, 1, 6⟩) = 0x1000000000000000 := by decide +kernel
theorem case10Factor2_7 : table 32 (S 17 ⟨0, 1, 0, false, 0, 0, 0, 1, 7⟩) = 0x400000000000000000 := by decide +kernel
theorem case10Factor2_8 : table 32 (S 17 ⟨0, 1, 0, false, 0, 0, 0, 1, 8⟩) = 0x100000000000000000000 := by decide +kernel
theorem case10Factor2_9 : table 32 (S 17 ⟨0, 1, 0, false, 0, 0, 0, 1, 9⟩) = 0x40000000000000000000000 := by decide +kernel
theorem case10Factor2_10 : table 32 (S 17 ⟨0, 1, 0, false, 0, 0, 0, 1, 10⟩) = 0x10000000000000000000000000 := by decide +kernel
theorem case10Factor2_11 : table 32 (S 17 ⟨0, 1, 0, false, 0, 0, 0, 1, 11⟩) = 0x4000000000000000000000000000 := by decide +kernel
theorem case10Factor2_12 : table 32 (S 17 ⟨0, 1, 0, false, 0, 0, 0, 1, 12⟩) = 0x1000000000000000000000000000000 := by decide +kernel
theorem case10Factor2_13 : table 32 (S 17 ⟨0, 1, 0, false, 0, 0, 0, 1, 13⟩) = 0x400000000000000000000000000000000 := by decide +kernel
theorem case10Factor2_14 : table 32 (S 17 ⟨0, 1, 0, false, 0, 0, 0, 1, 14⟩) = 0x100000000000000000000000000000000000 := by decide +kernel
theorem case10Factor2_15 : table 32 (S 17 ⟨0, 1, 0, false, 0, 0, 0, 1, 15⟩) = 0x40000000000000000000000000000000000000 := by decide +kernel
theorem case10Factor2_16 : table 32 (S 17 ⟨0, 1, 0, false, 0, 0, 0, 1, 16⟩) = 0x10000000000000000000000000000000000000000 := by decide +kernel
theorem case10Factor2_17 : table 32 (S 17 ⟨0, 1, 0, false, 0, 0, 0, 1, 17⟩) = 0x4000000000000000000000000000000000000000000 := by decide +kernel
theorem case10Factor1_18 : table 32 (V 5 ⟨0, 1, 1, false, 1, 1, -16, 1, 0⟩) = 0x100401405 := by decide +kernel
theorem case10Factor2_18 : table 32 (S 17 ⟨0, 1, 1, false, 1, 1, -16, 1, 0⟩) = 0xdaa40f36f762a5ed36ffe08465d96329dafe5d80f65fa95d9438cafe9d7fe6a3dc43c0ed500f8401 := by decide +kernel
theorem case10Factor2_19 : table 32 (S 17 ⟨0, 1, 1, false, 1, 1, -16, 1, 1⟩) = 0xaffaacdbae36b0d0116b9649c621391d58e76a7183d3a33ec2e510d69139f629cbf301c03d100400 := by decide +kernel
theorem case10Factor2_20 : table 32 (S 17 ⟨0, 1, 1, false, 1, 1, -16, 1, 2⟩) = 0x674de87819ef834fb895c4514bf0a1bc8e6c10b4545b88a5c3f3c52e238d501126660ff040100000 := by decide +kernel
theorem case10Factor2_21 : table 32 (S 17 ⟨0, 1, 1, false, 1, 1, -16, 1, 3⟩) = 0x4517790a15753d78e4e218b7e1d93ec425402dc42db83987699f693b16054bf3287bb10040000000 := by decide +kernel
theorem case10Factor2_22 : table 32 (S 17 ⟨0, 1, 1, false, 1, 1, -16, 1, 4⟩) = 0x9f12b924f9524a7e324c962892737dcb62ae42d81726a8df8689d03e3e5ee7f2de84010000000000 := by decide +kernel
theorem case10Factor2_23 : table 32 (S 17 ⟨0, 1, 1, false, 1, 1, -16, 1, 5⟩) = 0xa0de39f4e4af11ae6b5e5a851500e1485caa4ebad34af846cd5c32dde6a452f91004000000000000 := by decide +kernel
theorem case10Factor2_24 : table 32 (S 17 ⟨0, 1, 1, false, 1, 2, -32, 1, 0⟩) = 0xdda9ac7dc0f8e38b8e40f7dbac98a41e518bb163931683c418bd25f718aff315cda0e18440ff4401 := by decide +kernel
theorem case10Factor2_25 : table 32 (S 17 ⟨0, 1, 1, true, 1, 1, 8, 1, 0⟩) = 0x3791808e7bb1955695af2d20f3001800e77335948aebc9404abf95c8923d70b2d7803c8004002001 := by decide +kernel
theorem case10Factor2_26 : table 32 (S 17 ⟨0, 1, 1, true, 1, 1, 8, 1, 1⟩) = 0x980293f6c51fb58ab51c034bc7e03cdea97cbb28668d8f086fc85b31c23da1b5e4b01e3001000400 := by decide +kernel
theorem case10Factor2_27 : table 32 (S 17 ⟨0, 1, 1, true, 1, 1, 8, 1, 2⟩) = 0x20f00adef37274182c9c241f39db3cbb507cb8fd98ea836702dbe300e236f9f8412d800600100000 := by decide +kernel
theorem case10Factor2_28 : table 32 (S 17 ⟨0, 1, 1, true, 1, 1, 8, 1, 3⟩) = 0xda780e33866cb4148c8f1fa48bbe6df8750be6385d554a19e9b120bac68614896a00200040000000 := by decide +kernel
theorem case10Factor2_29 : table 32 (S 17 ⟨0, 1, 1, true, 1, 1, 8, 1, 4⟩) = 0xdeaf4f780bcf97a226f452e57f7ba1fa786631e3428f35206a2c4d1ed4a4bffc00a0010000000000 := by decide +kernel
theorem case10Factor1_30 : table 32 (V 5 ⟨0, 1, 2, false, 1, 1, -16, 1, 0⟩) = 0x4010040100280a := by decide +kernel
theorem case10Factor2_39 : table 32 (S 17 ⟨0, 1, 2, true, 1, 1, 8, 1, 5⟩) = 0xd577fd9e643846bbc57a21140a87d1fb80dd0c2cb6539dc4df40b797c5a453c30004000000000000 := by decide +kernel
theorem case10Factor2_40 : table 32 (S 17 ⟨0, 1, 2, true, 1, 2, 16, 1, 0⟩) = 0x21e40092f799e5e292ff1bc469ed63d29af16980061fa66994c38af1297f15e3d387c00f10004001 := by decide +kernel
theorem case10Factor1_41 : table 32 (V 5 ⟨0, 1, 3, false, 1, 1, -16, 1, 0⟩) = 0x100400c030060180280a := by decide +kernel
theorem case10Factor2_49 : table 32 (S 17 ⟨0, 1, 3, true, 1, 1, 8, 1, 6⟩) = 0x6913feb029f68ec8da108ab12e07e7dc9e7737a7459764ee04c55ec9db0f0e001000000000000000 := by decide +kernel
theorem case10Factor2_51 : table 32 (S 17 ⟨0, 1, 3, true, 1, 2, 16, 1, 1⟩) = 0xafc47cd843368e40128696755622b81d6637698083eb733d2fe52e4692b8f6155bf0f0c002000400 := by decide +kernel
theorem case10Factor2_52 : table 32 (S 17 ⟨0, 1, 3, true, 1, 2, 16, 1, 2⟩) = 0x950de74c190cc3400c95381143d4a13fce63b4b4a81b8721c3088521a78dac5129620f0c00100000 := by decide +kernel
theorem case10Factor2_53 : table 32 (S 17 ⟨0, 1, 3, true, 2, 1, 4, 1, 0⟩) = 0x18018019fa9dd9a97d941970eaf0af4a04a82d7f5705744a3de10e1cb7c03c03c03d001001001001 := by decide +kernel
theorem case10Factor1_54 : table 32 (V 5 ⟨0, 1, 4, true, 1, 1, 8, 1, 0⟩) = 0x40100200800c0300401001405 := by decide +kernel
theorem case10Factor2_61 : table 32 (S 17 ⟨0, 1, 4, true, 1, 1, 8, 1, 7⟩) = 0xad1a94eb959bb25271caf9691f4df6726f1874cb5c676a7b089d7844784000400000000000000000 := by decide +kernel
theorem case10Factor2_65 : table 32 (S 17 ⟨0, 1, 4, true, 1, 2, 16, 1, 3⟩) = 0x4527a909dc7501a8e70f188731dab3c419d02e2d2d86e984889f55eb15ec4bcbf878400040000000 := by decide +kernel
theorem case10Factor2_66 : table 32 (S 17 ⟨0, 1, 4, true, 1, 2, 16, 1, 4⟩) = 0x5d52b6a0f9aa0a71964c66689d577d3122a186d8e566a6eb867290318a5e14b2d140010000000000 := by decide +kernel
theorem case10Factor2_67 : table 32 (S 17 ⟨0, 1, 4, true, 1, 3, 24, 1, 0⟩) = 0x3cba71467a99d942e52e6c7d9fc02a3f9af0f1fbe21766d35b3daff12ba05dd8a97738b0e4006001 := by decide +kernel
theorem case10Factor2_68 : table 32 (S 17 ⟨0, 1, 4, true, 1, 3, 24, 1, 1⟩) = 0xb759c38043ccb0679d2e727dbdc8231d44788d528d432113a65b6e4463d6b925b1532ab3c3000400 := by decide +kernel
theorem case10Factor2_70 : table 32 (S 17 ⟨0, 1, 4, true, 2, 1, 4, 1, 1⟩) = 0xba0b489203f528702996d0509a236b6354d7260b4a32960ac67243a8e38f6905a43d000c00800400 := by decide +kernel
theorem case10Factor1_71 : table 32 (V 5 ⟨0, 1, 5, false, 0, 0, 0, 1, 0⟩) = 0x3c0f4010010040040100100400401 := by decide +kernel
theorem case10Factor0_89 : table 64 (U ⟨0, 3, 0, false, 1, 1, -16, 1, 0⟩) = 0x40000000 := by decide +kernel
theorem case10Factor2_96 : table 32 (S 17 ⟨0, 3, 0, false, 1, 2, -32, 1, 1⟩) = 0x74afbdd2693242b44a41132436859244d5bf794758d5b4e3e89bdf88dac9688bb1d0620b7b100400 := by decide +kernel
theorem case10Factor2_97 : table 32 (S 17 ⟨0, 3, 0, false, 1, 2, -32, 1, 2⟩) = 0x37c8f5cb1c13217a3b90192272e6dcc1b4640736140a66fac7bcb2caba972595c3d45ae440100000 := by decide +kernel
theorem case10Factor2_142 : table 32 (S 17 ⟨0, 3, 5, true, 1, 3, 24, 1, 2⟩) = 0x5314d74d6159d15bb1b7bd26dda0a12ab77d5de45dddc044ac089875ffae954fc01dad1200100000 := by decide +kernel
theorem case10Factor2_143 : table 32 (S 17 ⟨0, 3, 5, true, 1, 4, 32, 1, 0⟩) = 0x1ee9a349c003a3843a40049ba32ca4de1184156369568c00183f65f8acaf0955c224e17800f08001 := by decide +kernel
theorem case10Factor0_144 : table 64 (U ⟨0, 5, 0, false, 1, 1, -16, 1, 0⟩) = 0x4000000000000 := by decide +kernel
theorem case10Factor0_171 : table 64 (U ⟨0, 7, 0, false, 1, 1, -16, 1, 0⟩) = 0x400000000000000000 := by decide +kernel
theorem case10Factor0_180 : table 64 (U ⟨0, 9, 5, true, 1, 1, 8, 1, 0⟩) = 0x40000000000000000000000 := by decide +kernel
theorem case10Factor0_181 : table 64 (U ⟨1, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 := by decide +kernel
theorem case10Factor2_220 : table 32 (S 17 ⟨1, 0, 2, false, 1, 1, 24, 1, 3⟩) = 0x67a7a0c69476efd49febb56a51db1de34550d3df5aaf066488be65cca2479300eb2c600040000000 := by decide +kernel
theorem case10Factor2_221 : table 32 (S 17 ⟨1, 0, 2, false, 1, 1, 24, 1, 4⟩) = 0x5d768bb52a5cd9474d3a1b689e25fda40ea6b1b7c8b9f6e909a30028aca7846381e0010000000000 := by decide +kernel
theorem case10Factor2_222 : table 32 (S 17 ⟨1, 0, 2, true, 1, 1, -12, 1, 0⟩) = 0xc03b1a99c04af84e9afb836c95a4367d2778627447289079f6c7e0a7357eca56161e2c48890f9401 := by decide +kernel
theorem case10Factor2_223 : table 32 (S 17 ⟨1, 0, 2, true, 1, 1, -12, 1, 1⟩) = 0x88a0dd12c15044e45ec3ff6f1f797dea37929fca39a4761fbae63e66da271548be8976c3d900400 := by decide +kernel
theorem case10Factor2_224 : table 32 (S 17 ⟨1, 0, 2, true, 1, 1, -12, 1, 2⟩) = 0x7388f4e8a7e5b021802182d6e1033cd38e5468bb1ed15c149220825da32322d0cdcb60f340100000 := by decide +kernel
theorem case10Factor2_225 : table 32 (S 17 ⟨1, 0, 2, true, 1, 1, -12, 1, 3⟩) = 0xc9471435f0db34044c94c5085bbe531a6ab60e905e0f4f2608760d861ec3486f36bfc10040000000 := by decide +kernel
theorem case10Factor2_226 : table 32 (S 17 ⟨1, 0, 2, true, 1, 1, -12, 1, 4⟩) = 0x1ddf88e44e8ed12e76b4022575760df38e4c09efe4f65aa597949d9d0a420f08eed4010000000000 := by decide +kernel
theorem case10Factor2_227 : table 32 (S 17 ⟨1, 0, 2, true, 1, 1, -12, 1, 5⟩) = 0xe2583d630810f066c5ba2107b2ef65416f2a8b8e936b83ec0d9f6936cc60fbba9004000000000000 := by decide +kernel
theorem case10Factor2_228 : table 32 (S 17 ⟨1, 0, 2, true, 1, 1, -12, 1, 6⟩) = 0x798f40ce897221328210f400d81f66b080438382b6f9ad950907ed5243ede7401000000000000000 := by decide +kernel
theorem case10Factor2_229 : table 32 (S 17 ⟨1, 0, 2, true, 1, 2, -24, 1, 0⟩) = 0xbffa7e827a62994ce12e903d90042abcdafed5fb1a5768f75bbeeffe9fa09e98a653384ba40f6401 := by decide +kernel
theorem case10Factor2_230 : table 32 (S 17 ⟨1, 0, 2, true, 1, 2, -24, 1, 1⟩) = 0xb7655383aecc8eb79ec372416dcbce1d7aa88e9f8d7bf1104b5b50d4601bb9196150c7b3fc100400 := by decide +kernel
theorem case10Factor2_231 : table 32 (S 17 ⟨1, 0, 2, true, 2, 1, -6, 1, 0⟩) = 0x82c517aef75ebb280ef3b2c31282868d44a513bb025f7bd42afab4a312808d8f24a11fc6424fac01 := by decide +kernel
theorem case10Factor2_232 : table 32 (S 17 ⟨1, 0, 2, true, 2, 1, -6, 1, 1⟩) = 0x7b65ccd9ee4f511b24071d9ed704c96371316c90789fc88b9d2d7b7b2decab6ff6a8911b3e500400 := by decide +kernel
theorem case10Factor0_287 : table 64 (U ⟨1, 1, 0, false, 0, 0, 0, 1, 0⟩) = 0xfafbe71ed0588ae9382a63f7d8763aabc289c667b1d31dd033d1e3e1c1d96f643b414323f3384c4aae8af7e4d153e1731f3682333ac4e84e0fe2c2698f69fc31682944b4780f700c0140200300400400 := by decide +kernel
theorem case10Factor2_310 : table 32 (S 17 ⟨1, 1, 1, false, 1, 1, 24, 1, 5⟩) = 0xbf5ca1ca99c072e8c6d55abbbe7e5e1494a143b8bef42ac56266065e28f1f9490004000000000000 := by decide +kernel
theorem case10Factor2_311 : table 32 (S 17 ⟨1, 1, 1, false, 1, 2, 48, 1, 0⟩) = 0xea9e2f46a003acb1e1fb712568bd7150d182b97e0cbc8d74514f5968adc5907e82f44398d1e0c001 := by decide +kernel
theorem case10Factor2_339 : table 32 (S 17 ⟨1, 1, 3, true, 1, 2, -24, 1, 2⟩) = 0xa954d87961a2915415b73f66d224a1d1f77269e49e9dcf80acf3d879cbae670fcfa9adea40100000 := by decide +kernel
theorem case10Factor2_348 : table 32 (S 17 ⟨1, 1, 4, true, 1, 1, -12, 1, 7⟩) = 0x7e28beff2fdfd322701f52dde9436026e404cf263dad957396d4dee22f9100400000000000000000 := by decide +kernel
theorem case10Factor2_352 : table 32 (S 17 ⟨1, 1, 4, true, 1, 2, -24, 1, 3⟩) = 0x679770c55d76cf449c06b554c1d8d4e379c0d0125a90166769be595ca1aa933e3b2f910040000000 := by decide +kernel
theorem case10Factor2_353 : table 32 (S 17 ⟨1, 1, 4, true, 1, 2, -24, 1, 4⟩) = 0x9f3684112a9f9948793ae12891a1fd584ea915b733f9f8dd0959402718a778238de4010000000000 := by decide +kernel
theorem case10Factor2_354 : table 32 (S 17 ⟨1, 1, 4, true, 1, 3, -36, 1, 0⟩) = 0xe5dfb11bb762bae23bb55497f9ea579d1aff2782e82f70fef3f0286e9fbb7e82a29e80bfd1ff3401 := by decide +kernel
theorem case10Factor2_355 : table 32 (S 17 ⟨1, 1, 4, true, 1, 3, -36, 1, 1⟩) = 0x91852543ae3469981828b873f75dc41d52120ed247b72b79a50ad0d82c0c49bea2b429d77a900400 := by decide +kernel
theorem case10Factor0_376 : table 64 (U ⟨1, 2, 0, false, 1, 1, 24, 1, 0⟩) = 0xe53dcc0e12163c62f049d39e1f4ec502dea6d79898498a0d283a54e1bf3cae2336aa2cb1fbb350452fa007f28ea62392e4bad2a046885d62e3fb02247b19f50bdee55a58f30fa80f0140180180100000 := by decide +kernel
theorem case10Factor2_382 : table 32 (S 17 ⟨1, 2, 0, false, 1, 1, 24, 1, 6⟩) = 0x323a04f829f19d289b7c897419fb2090f055d6110fa7bff30045f5d8be12a001000000000000000 := by decide +kernel
theorem case10Factor2_384 : table 32 (S 17 ⟨1, 2, 0, false, 1, 2, 48, 1, 1⟩) = 0xcc0314f5882185d8def69f4beab99644c696e32062bbb0b3096b9f90a644ec87d53daad686000400 := by decide +kernel
theorem case10Factor2_385 : table 32 (S 17 ⟨1, 2, 0, false, 1, 2, 48, 1, 2⟩) = 0x3fecf9ff63bbd3462a4529de338edc7b7a5ba87d971347fa323fccd942f5ebbed0e2c32400100000 := by decide +kernel
theorem case10Factor2_386 : table 32 (S 17 ⟨1, 2, 0, false, 1, 2, 48, 1, 3⟩) = 0xafd504d66bbcad421547a93e013e54d81b85d36384d6a1440b13e743f5ee51c70d28c00040000000 := by decide +kernel
theorem case10Factor2_387 : table 32 (S 17 ⟨1, 2, 0, false, 1, 3, 72, 1, 0⟩) = 0x14b66ea7f003b2db5ba706e773de42f75181d18a86a1c80388736618ad2ecc69eb1896e7c8b12001 := by decide +kernel
theorem case10Factor0_447 : table 64 (U ⟨1, 3, 0, false, 1, 1, 24, 1, 0⟩) = 0x8e31f03aefd13b05ea91669d5bca0f40b7d3929706dba6503667e21364c74015f74dcc5eed1bdd59918234333013102876aae86c7a2d17edcbcbbe5e0e73e3fa81d9ce152f0f8c0a00a0080040000000 := by decide +kernel
theorem case10Factor2_500 : table 32 (S 17 ⟨1, 3, 5, true, 1, 3, -36, 1, 2⟩) = 0x41bec87b8c646a87d304f5088b18a137caa14d0e8c45d35902f3e550d8a77820797ec9e140100000 := by decide +kernel
theorem case10Factor2_501 : table 32 (S 17 ⟨1, 3, 5, true, 1, 4, -48, 1, 0⟩) = 0x11de2082a0f8ecbde5fb8b65670971ab918d0d7eeffc825051ad196719c56c3e8cd0436391ef0401 := by decide +kernel
theorem case10Factor0_502 : table 64 (U ⟨1, 4, 0, false, 1, 1, 24, 1, 0⟩) = 0x380d9979b0c9db4076b7a1c592b14786f404b944a366219e110e6fd44a1e23f8936d807ef869026c04fe9d9e14393e2b6e11ca431b12cfdf7590d4e493b79cda53d9d43fb46f4603c028010000000000 := by decide +kernel
theorem case10Factor0_542 : table 64 (U ⟨1, 5, 0, false, 1, 1, 24, 1, 0⟩) = 0xe5b579d65be2ee4d724bf4dbda049dccbea5780dac620b546283779cb087fb43269012412b00e2d7588b5a6042e83d09cc319d522c8221d0fe6f476fa2779869dc4cfe9fbdc01500c004000000000000 := by decide +kernel
theorem case10Factor0_569 : table 64 (U ⟨1, 6, 0, false, 1, 1, 24, 1, 0⟩) = 0x6470e917e689b9206ed9dd2d488abb6f4e2ecdd3e08b1b7f372567f68a86516821be27a2bde74f6fbfd254fe77592bb091f26de43629adc9b91f4431b1797ade66a494da807003801000000000000000 := by decide +kernel
theorem case10Factor0_585 : table 64 (U ⟨1, 7, 0, false, 1, 1, 24, 1, 0⟩) = 0xf6065c0586e8600bac0910cb0ce2370f5a63c988bd31a85968989ea092c0ad81a739cce4bcb3f0bfb44d67119f859a630560737b6459ad4f0ce1dc23a817dd50773afc02401000400000000000000000 := by decide +kernel
theorem case10Factor0_594 : table 64 (U ⟨1, 8, 0, false, 1, 1, 24, 1, 0⟩) = 0x6849e31d99bb66fecdd53260557f85693f05fdf4dc62401d48d90bd915bb5eea99984d1583ee4b62906ae1d75c28d7716d7673504fa3163b608b054f541e2ce3594dcb40480100000000000000000000 := by decide +kernel
theorem case10Factor0_598 : table 64 (U ⟨1, 9, 5, true, 1, 1, -12, 1, 0⟩) = 0x185daa0a6dec4a19a242ad4585d6e9a6d4e783e70ed049de90e1d65e04e3e947ebf5582061acd5e272586a058b1d17723b7d363db7cb5f4e591d650574df1556ef370140040000000000000000000000 := by decide +kernel
theorem case10Factor0_599 : table 64 (U ⟨2, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x8708747a4024024026f76ea6765a5ea40a40a6ff6f06f4604682a7b66d635574ab2daf5a05a83d8018018019fa9dd9a97d941970eaf0af4a04a82d7f5705744a3de10e1cb7c03c03c03d001001001001 := by decide +kernel
theorem case10Factor2_635 : table 32 (S 17 ⟨2, 0, 2, false, 1, 1, -96, 1, 0⟩) = 0xf60f282fb7640a4b27a0a5d93af11f7ae67e31c5360fa97f38910245ebaeca9b10183f27487e4401 := by decide +kernel
theorem case10Factor2_636 : table 32 (S 17 ⟨2, 0, 2, false, 1, 1, -96, 1, 1⟩) = 0x6de2b5406562178fab092f109f5ae3928c89f9adb4daa9bb8a632f1659aa010244ee746573100400 := by decide +kernel
theorem case10Factor2_637 : table 32 (S 17 ⟨2, 0, 2, false, 1, 1, -96, 1, 2⟩) = 0x6becf01bb07f961fcee836c83032fdeeb91cee32a13ed31669880ce30101fbb18c72ab440100000 := by decide +kernel
theorem case10Factor2_638 : table 32 (S 17 ⟨2, 0, 2, false, 1, 1, -96, 1, 3⟩) = 0x9b607e5fc22f9ac9f8a4bb98fa537f0aab27a380914ef339a60b1500c1502ec71556710040000000 := by decide +kernel
theorem case10Factor2_639 : table 32 (S 17 ⟨2, 0, 2, false, 1, 1, -96, 1, 4⟩) = 0xb9d4e68141d9c6f041d00625be4cd2bccb2c3532a12d1d8c84e7078bd17670807844010000000000 := by decide +kernel
theorem case10Factor2_644 : table 32 (S 17 ⟨2, 0, 2, true, 1, 1, 48, 1, 4⟩) = 0x92b24b00e9d4d6845814a4fab1991c12299e386ad5714480edb388097e8e310fe3c0010000000000 := by decide +kernel
theorem case10Factor2_645 : table 32 (S 17 ⟨2, 0, 2, true, 1, 1, 48, 1, 5⟩) = 0xbacbcba946e9c2119152abcf7f7d207f4f9bf134568c9ccb94ddccd5cb97f0520004000000000000 := by decide +kernel
theorem case10Factor2_646 : table 32 (S 17 ⟨2, 0, 2, true, 1, 1, 48, 1, 6⟩) = 0x9eebfe1fe8a34610feda1abaffc00f47112320fafbce34befd883b9dabb154001000000000000000 := by decide +kernel
theorem case10Factor2_647 : table 32 (S 17 ⟨2, 0, 2, true, 1, 2, 96, 1, 0⟩) = 0x64f279bb7984a44a3a0569934d51f81a67195c5c64fa64b386b4249dfae31db1fac3fd508718001 := by decide +kernel
theorem case10Factor2_648 : table 32 (S 17 ⟨2, 0, 2, true, 1, 2, 96, 1, 1⟩) = 0x6ddc65438c62279fa8e82f2e8f590e92b299fa44b4e479b8676310065a47013cd4ed7d654c000400 := by decide +kernel
theorem case10Factor0_705 : table 64 (U ⟨2, 1, 0, false, 0, 0, 0, 1, 0⟩) = 0x6c643cfa381aa0add618842dfd1f2f490203e87b2b3041ef020f86d6b60b89ba8cb3541eefd8d02dba0b489203f528702996d0509a236b6354d7260b4a32960ac67243a8e38f6905a43d000c00800400 := by decide +kernel
theorem case10Factor2_728 : table 32 (S 17 ⟨2, 1, 1, false, 1, 1, -96, 1, 5⟩) = 0xd71dea2db6fad1d4b93d8abe7dcbea11d866cf522440688725421f7daed0cc5b1004000000000000 := by decide +kernel
theorem case10Factor2_729 : table 32 (S 17 ⟨2, 1, 1, false, 1, 2, -192, 1, 0⟩) = 0xbe9d5303f03de1ccc401be9d5303f03de1ccc401be9d5303f03de1ccc401be9d5303f03de1ccc401 := by decide +kernel
theorem case10Factor2_757 : table 32 (S 17 ⟨2, 1, 3, true, 1, 2, 96, 1, 2⟩) = 0xf5fec0c5bbf4b96dc8ee792c8cc72f1dab9dfae3d253e2956663c0c19410dcfb17032a4800100000 := by decide +kernel
theorem case10Factor2_766 : table 32 (S 17 ⟨2, 1, 4, true, 1, 1, 48, 1, 7⟩) = 0xc9f4b3ee52398ea6f7aca208d0b57b05ce273e3c0da5eaf164e66a03398000400000000000000000 := by decide +kernel
theorem case10Factor2_770 : table 32 (S 17 ⟨2, 1, 4, true, 1, 2, 96, 1, 3⟩) = 0x9b5eae5c2f2fa459fb4dbba62a50720a93f7a0719170233a4b0b2a10c2a12ef80555800040000000 := by decide +kernel
theorem case10Factor2_771 : table 32 (S 17 ⟨2, 1, 4, true, 1, 2, 96, 1, 4⟩) = 0x4294e945412286ff85d0f665b178d23f8b2391325b6d123884154783f5768bc07780010000000000 := by decide +kernel
theorem case10Factor2_772 : table 32 (S 17 ⟨2, 1, 4, true, 1, 3, 144, 1, 0⟩) = 0x8e03c9379a9870e913d92a34a28382c2667b936aec5c0e12fbb24369de74a25f68297e5862c24001 := by decide +kernel
theorem case10Factor2_773 : table 32 (S 17 ⟨2, 1, 4, true, 1, 3, 144, 1, 1⟩) = 0xd4e057e38ce9bba667ed30dedae195928cbb73e2a69ecd19e49490097c9379c69e1593a4d2000400 := by decide +kernel
theorem case10Factor0_794 : table 64 (U ⟨2, 2, 0, false, 1, 1, -96, 1, 0⟩) = 0x915f92ac99421b823692865c7e4611cc0c47ac5cf772b2b163cfba91ff8e169259ccc4c1dfb3bb25c1094e365b2788207b938344198fafa044de495e81aac90ed44ff368e29f4ef2da00600300100000 := by decide +kernel
theorem case10Factor2_800 : table 32 (S 17 ⟨2, 2, 0, false, 1, 1, -96, 1, 6⟩) = 0xc50e418fd5c2a7c780c64a8cf7823d389280dad303e578de10bc87111ef154401000000000000000 := by decide +kernel
theorem case10Factor2_802 : table 32 (S 17 ⟨2, 2, 0, false, 1, 2, -192, 1, 1⟩) = 0x676cbf535e718350647eae4bcf73882aa4404454f569ef93b2dfc620242a4008ffb3dc98e7100400 := by decide +kernel
theorem case10Factor2_803 : table 32 (S 17 ⟨2, 2, 0, false, 1, 2, -192, 1, 2⟩) = 0x7a23e61d2e34d458d9242430a66eb374499b2b11f779617d4586c2d2f40ffb7e2710d56c40100000 := by decide +kernel
theorem case10Factor2_804 : table 32 (S 17 ⟨2, 2, 0, false, 1, 2, -192, 1, 3⟩) = 0x89b738d670e2e1513c8f3dfe4c8449f24f8132368a86b0fc8a296760b696f3b8858cf10040000000 := by decide +kernel
theorem case10Factor2_805 : table 32 (S 17 ⟨2, 2, 0, false, 1, 3, -288, 1, 0⟩) = 0x322bc6c1f73dd683ed764b029a20fadae1cdc63170a36f3177ca32acc551a8f517043a32cceb4401 := by decide +kernel
theorem case10Factor0_865 : table 64 (U ⟨2, 3, 0, false, 1, 1, -96, 1, 0⟩) = 0x80dfb150eb3d6c462baf97922964124c710cfab1e991b462e2f6b01a64bfc3b6f0fcdbd9957c3df32e009c4322285048c8a428b0d88f8ece1b79f848626acc3d0bf9224fb348de10f280100040000000 := by decide +kernel
theorem case10Factor2_918 : table 32 (S 17 ⟨2, 3, 5, true, 1, 3, 144, 1, 2⟩) = 0x6f9f10c7c8c0d10efd421e251b472f67e165e51ba5f351de1963c08277abda2ad7dd356c00100000 := by decide +kernel
theorem case10Factor2_919 : table 32 (S 17 ⟨2, 3, 5, true, 1, 4, 192, 1, 0⟩) = 0x3ddd5cc7f0bea1c300013ddd5cc7f0bea1c300013ddd5cc7f0bea1c300013ddd5cc7f0bea1c30001 := by decide +kernel
theorem case10Factor0_920 : table 64 (U ⟨2, 4, 0, false, 1, 1, -96, 1, 0⟩) = 0xa7925ca6885869c8f59c72222b9faae4d1d1d06d0b8c1b7ef46fda8302f53d85e412ffb6c61535cf50b4342476baa72043ccb0de63b454ce3554ca3388cda1bfca7c9ecdc6ff378f0050010000000000 := by decide +kernel
theorem case10Factor0_960 : table 64 (U ⟨2, 5, 0, false, 1, 1, -96, 1, 0⟩) = 0x73e236dcc83598772d08f0564a51b3de49741426fbec4bb9f7039928b7bfe9fc76b5a4a9e8ad13522124513eebbd51dce3cccdf4925d0d9aaba18888a386d7e184776f1f462d54018004000000000000 := by decide +kernel
theorem case10Factor0_987 : table 64 (U ⟨2, 6, 0, false, 1, 1, -96, 1, 0⟩) = 0x308a4ac07af69917aa31e377f4dfd2c2c9df5fe17d6c13c5b7d7f6852f54b82bb8f0261716d9fec023d8b13f4ac2b70039095b77a6d42ad85260c6dfc24a72a3badb11b52dc007001000000000000000 := by decide +kernel
theorem case10Factor0_1003 : table 64 (U ⟨2, 7, 0, false, 1, 1, -96, 1, 0⟩) = 0x74d48e5fbc7c418610d1d08ed79b7645e17e07d91e75fa532cba3d1a69ca6cfaf56549cc16d6d3ae713032b45513c3480b339abad1f815c787ec22ff7d9500ab0db76699002000400000000000000000 := by decide +kernel
theorem case10Factor0_1012 : table 64 (U ⟨2, 8, 0, false, 1, 1, -96, 1, 0⟩) = 0x8d730b6cc42c71b58b193caf61112cbe935d7ad6e330006c38d17ce1349d6cf72dee85b2b4c19b1f54f852db0daa09d28f4d4d753eabda0bee1bafec9da4221a5375ad00900100000000000000000000 := by decide +kernel
theorem case10Factor0_1016 : table 64 (U ⟨2, 9, 5, true, 1, 1, 48, 1, 0⟩) = 0xa6cd7dc0ab7dfa8a2ad15d198156bfb9b613f4864dc8a460380e4177ae4cc6edff2b4607c313bf659f7afece2275e471a7385f5839ae99a4de56dc6f9cf0166fc3dc0280040000000000000000000000 := by decide +kernel

end
end Conjectures.Erdos.P931
