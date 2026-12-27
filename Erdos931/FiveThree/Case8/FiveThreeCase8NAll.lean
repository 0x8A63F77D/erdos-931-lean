module
public import Erdos931.FiveThree.Case8.FiveThreeCase8N0
public import Erdos931.FiveThree.Case8.FiveThreeCase8N1
public import Erdos931.FiveThree.Case8.FiveThreeCase8N2
public import Erdos931.FiveThree.Case8.FiveThreeCase8N3

@[expose] public section
namespace Conjectures.Erdos.P931
noncomputable section
def case8NTree_0_2 : List ℕ := case8NShard_0 ++ case8NShard_1
theorem case8NTree_0_2_len : case8NTree_0_2.length = 644 := by simp only [case8NTree_0_2, List.length_append, case8NShard_0_length, case8NShard_1_length]
def case8NTree_2_4 : List ℕ := case8NShard_2 ++ case8NShard_3
theorem case8NTree_2_4_len : case8NTree_2_4.length = 642 := by simp only [case8NTree_2_4, List.length_append, case8NShard_2_length, case8NShard_3_length]
def case8NTree_0_4 : List ℕ := case8NTree_0_2 ++ case8NTree_2_4
theorem case8NTree_0_4_len : case8NTree_0_4.length = 1286 := by simp only [case8NTree_0_4, List.length_append, case8NTree_0_2_len, case8NTree_2_4_len]
abbrev case8NPacked : List ℕ := case8NTree_0_4
theorem case8NPacked_length : case8NPacked.length = 1286 := case8NTree_0_4_len
def case8N : List (List ℕ) := case8NPacked.map (fun x => (List.range 1286).map (getLimb 32 x))
theorem case8N_length : case8N.length = 1286 := by simp [case8N, case8NPacked_length]

open Packed53

/- Specialize dot to this case once. The equality below checks all coordinates,
inverse rows, and their order by definitional equality. -/
noncomputable def case8Dot1248 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨22,1,20⟩) case8Inverse1248) (
  Nat.add (scale (mul3 a b c ⟨24,1,20⟩) case8Inverse1249) (
  Nat.add (scale (mul3 a b c ⟨0,3,20⟩) case8Inverse1250) (
  Nat.add (scale (mul3 a b c ⟨2,3,20⟩) case8Inverse1251) (
  Nat.add (scale (mul3 a b c ⟨4,3,20⟩) case8Inverse1252) (
  Nat.add (scale (mul3 a b c ⟨6,3,20⟩) case8Inverse1253) (
  Nat.add (scale (mul3 a b c ⟨8,3,20⟩) case8Inverse1254) (
  Nat.add (scale (mul3 a b c ⟨10,3,20⟩) case8Inverse1255) (
  Nat.add (scale (mul3 a b c ⟨12,3,20⟩) case8Inverse1256) (
  Nat.add (scale (mul3 a b c ⟨14,3,20⟩) case8Inverse1257) (
  Nat.add (scale (mul3 a b c ⟨16,3,20⟩) case8Inverse1258) (
  Nat.add (scale (mul3 a b c ⟨18,3,20⟩) case8Inverse1259) (
  Nat.add (scale (mul3 a b c ⟨20,3,20⟩) case8Inverse1260) (
  Nat.add (scale (mul3 a b c ⟨0,5,20⟩) case8Inverse1261) (
  Nat.add (scale (mul3 a b c ⟨2,5,20⟩) case8Inverse1262) (
  Nat.add (scale (mul3 a b c ⟨4,5,20⟩) case8Inverse1263) (
  Nat.add (scale (mul3 a b c ⟨6,5,20⟩) case8Inverse1264) (
  Nat.add (scale (mul3 a b c ⟨8,5,20⟩) case8Inverse1265) (
  Nat.add (scale (mul3 a b c ⟨10,5,20⟩) case8Inverse1266) (
  Nat.add (scale (mul3 a b c ⟨12,5,20⟩) case8Inverse1267) (
  Nat.add (scale (mul3 a b c ⟨14,5,20⟩) case8Inverse1268) (
  Nat.add (scale (mul3 a b c ⟨16,5,20⟩) case8Inverse1269) (
  Nat.add (scale (mul3 a b c ⟨0,7,20⟩) case8Inverse1270) (
  Nat.add (scale (mul3 a b c ⟨2,7,20⟩) case8Inverse1271) (
  Nat.add (scale (mul3 a b c ⟨4,7,20⟩) case8Inverse1272) (
  Nat.add (scale (mul3 a b c ⟨6,7,20⟩) case8Inverse1273) (
  Nat.add (scale (mul3 a b c ⟨8,7,20⟩) case8Inverse1274) (
  Nat.add (scale (mul3 a b c ⟨10,7,20⟩) case8Inverse1275) (
  Nat.add (scale (mul3 a b c ⟨12,7,20⟩) case8Inverse1276) (
  Nat.add (scale (mul3 a b c ⟨0,9,20⟩) case8Inverse1277) (
  Nat.add (scale (mul3 a b c ⟨2,9,20⟩) case8Inverse1278) (
  Nat.add (scale (mul3 a b c ⟨4,9,20⟩) case8Inverse1279) (
  Nat.add (scale (mul3 a b c ⟨6,9,20⟩) case8Inverse1280) (
  Nat.add (scale (mul3 a b c ⟨8,9,20⟩) case8Inverse1281) (
  Nat.add (scale (mul3 a b c ⟨0,11,20⟩) case8Inverse1282) (
  Nat.add (scale (mul3 a b c ⟨2,11,20⟩) case8Inverse1283) (
  Nat.add (scale (mul3 a b c ⟨4,11,20⟩) case8Inverse1284) (
  Nat.add (scale (mul3 a b c ⟨0,13,20⟩) case8Inverse1285) (
    0))))))))))))))))))))))))))))))))))))))

noncomputable def case8Dot1200 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨2,3,19⟩) case8Inverse1200) (
  Nat.add (scale (mul3 a b c ⟨4,3,19⟩) case8Inverse1201) (
  Nat.add (scale (mul3 a b c ⟨6,3,19⟩) case8Inverse1202) (
  Nat.add (scale (mul3 a b c ⟨8,3,19⟩) case8Inverse1203) (
  Nat.add (scale (mul3 a b c ⟨10,3,19⟩) case8Inverse1204) (
  Nat.add (scale (mul3 a b c ⟨12,3,19⟩) case8Inverse1205) (
  Nat.add (scale (mul3 a b c ⟨14,3,19⟩) case8Inverse1206) (
  Nat.add (scale (mul3 a b c ⟨16,3,19⟩) case8Inverse1207) (
  Nat.add (scale (mul3 a b c ⟨18,3,19⟩) case8Inverse1208) (
  Nat.add (scale (mul3 a b c ⟨20,3,19⟩) case8Inverse1209) (
  Nat.add (scale (mul3 a b c ⟨0,5,19⟩) case8Inverse1210) (
  Nat.add (scale (mul3 a b c ⟨2,5,19⟩) case8Inverse1211) (
  Nat.add (scale (mul3 a b c ⟨4,5,19⟩) case8Inverse1212) (
  Nat.add (scale (mul3 a b c ⟨6,5,19⟩) case8Inverse1213) (
  Nat.add (scale (mul3 a b c ⟨8,5,19⟩) case8Inverse1214) (
  Nat.add (scale (mul3 a b c ⟨10,5,19⟩) case8Inverse1215) (
  Nat.add (scale (mul3 a b c ⟨12,5,19⟩) case8Inverse1216) (
  Nat.add (scale (mul3 a b c ⟨14,5,19⟩) case8Inverse1217) (
  Nat.add (scale (mul3 a b c ⟨16,5,19⟩) case8Inverse1218) (
  Nat.add (scale (mul3 a b c ⟨0,7,19⟩) case8Inverse1219) (
  Nat.add (scale (mul3 a b c ⟨2,7,19⟩) case8Inverse1220) (
  Nat.add (scale (mul3 a b c ⟨4,7,19⟩) case8Inverse1221) (
  Nat.add (scale (mul3 a b c ⟨6,7,19⟩) case8Inverse1222) (
  Nat.add (scale (mul3 a b c ⟨8,7,19⟩) case8Inverse1223) (
  Nat.add (scale (mul3 a b c ⟨10,7,19⟩) case8Inverse1224) (
  Nat.add (scale (mul3 a b c ⟨12,7,19⟩) case8Inverse1225) (
  Nat.add (scale (mul3 a b c ⟨0,9,19⟩) case8Inverse1226) (
  Nat.add (scale (mul3 a b c ⟨2,9,19⟩) case8Inverse1227) (
  Nat.add (scale (mul3 a b c ⟨4,9,19⟩) case8Inverse1228) (
  Nat.add (scale (mul3 a b c ⟨6,9,19⟩) case8Inverse1229) (
  Nat.add (scale (mul3 a b c ⟨8,9,19⟩) case8Inverse1230) (
  Nat.add (scale (mul3 a b c ⟨0,11,19⟩) case8Inverse1231) (
  Nat.add (scale (mul3 a b c ⟨2,11,19⟩) case8Inverse1232) (
  Nat.add (scale (mul3 a b c ⟨4,11,19⟩) case8Inverse1233) (
  Nat.add (scale (mul3 a b c ⟨6,11,19⟩) case8Inverse1234) (
  Nat.add (scale (mul3 a b c ⟨0,13,19⟩) case8Inverse1235) (
  Nat.add (scale (mul3 a b c ⟨2,13,19⟩) case8Inverse1236) (
  Nat.add (scale (mul3 a b c ⟨0,1,20⟩) case8Inverse1237) (
  Nat.add (scale (mul3 a b c ⟨2,1,20⟩) case8Inverse1238) (
  Nat.add (scale (mul3 a b c ⟨4,1,20⟩) case8Inverse1239) (
  Nat.add (scale (mul3 a b c ⟨6,1,20⟩) case8Inverse1240) (
  Nat.add (scale (mul3 a b c ⟨8,1,20⟩) case8Inverse1241) (
  Nat.add (scale (mul3 a b c ⟨10,1,20⟩) case8Inverse1242) (
  Nat.add (scale (mul3 a b c ⟨12,1,20⟩) case8Inverse1243) (
  Nat.add (scale (mul3 a b c ⟨14,1,20⟩) case8Inverse1244) (
  Nat.add (scale (mul3 a b c ⟨16,1,20⟩) case8Inverse1245) (
  Nat.add (scale (mul3 a b c ⟨18,1,20⟩) case8Inverse1246) (
  Nat.add (scale (mul3 a b c ⟨20,1,20⟩) case8Inverse1247) (
    case8Dot1248 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case8Dot1152 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨10,3,18⟩) case8Inverse1152) (
  Nat.add (scale (mul3 a b c ⟨12,3,18⟩) case8Inverse1153) (
  Nat.add (scale (mul3 a b c ⟨14,3,18⟩) case8Inverse1154) (
  Nat.add (scale (mul3 a b c ⟨16,3,18⟩) case8Inverse1155) (
  Nat.add (scale (mul3 a b c ⟨18,3,18⟩) case8Inverse1156) (
  Nat.add (scale (mul3 a b c ⟨20,3,18⟩) case8Inverse1157) (
  Nat.add (scale (mul3 a b c ⟨0,5,18⟩) case8Inverse1158) (
  Nat.add (scale (mul3 a b c ⟨2,5,18⟩) case8Inverse1159) (
  Nat.add (scale (mul3 a b c ⟨4,5,18⟩) case8Inverse1160) (
  Nat.add (scale (mul3 a b c ⟨6,5,18⟩) case8Inverse1161) (
  Nat.add (scale (mul3 a b c ⟨8,5,18⟩) case8Inverse1162) (
  Nat.add (scale (mul3 a b c ⟨10,5,18⟩) case8Inverse1163) (
  Nat.add (scale (mul3 a b c ⟨12,5,18⟩) case8Inverse1164) (
  Nat.add (scale (mul3 a b c ⟨14,5,18⟩) case8Inverse1165) (
  Nat.add (scale (mul3 a b c ⟨16,5,18⟩) case8Inverse1166) (
  Nat.add (scale (mul3 a b c ⟨0,7,18⟩) case8Inverse1167) (
  Nat.add (scale (mul3 a b c ⟨2,7,18⟩) case8Inverse1168) (
  Nat.add (scale (mul3 a b c ⟨4,7,18⟩) case8Inverse1169) (
  Nat.add (scale (mul3 a b c ⟨6,7,18⟩) case8Inverse1170) (
  Nat.add (scale (mul3 a b c ⟨8,7,18⟩) case8Inverse1171) (
  Nat.add (scale (mul3 a b c ⟨10,7,18⟩) case8Inverse1172) (
  Nat.add (scale (mul3 a b c ⟨12,7,18⟩) case8Inverse1173) (
  Nat.add (scale (mul3 a b c ⟨0,9,18⟩) case8Inverse1174) (
  Nat.add (scale (mul3 a b c ⟨2,9,18⟩) case8Inverse1175) (
  Nat.add (scale (mul3 a b c ⟨4,9,18⟩) case8Inverse1176) (
  Nat.add (scale (mul3 a b c ⟨6,9,18⟩) case8Inverse1177) (
  Nat.add (scale (mul3 a b c ⟨8,9,18⟩) case8Inverse1178) (
  Nat.add (scale (mul3 a b c ⟨10,9,18⟩) case8Inverse1179) (
  Nat.add (scale (mul3 a b c ⟨0,11,18⟩) case8Inverse1180) (
  Nat.add (scale (mul3 a b c ⟨2,11,18⟩) case8Inverse1181) (
  Nat.add (scale (mul3 a b c ⟨4,11,18⟩) case8Inverse1182) (
  Nat.add (scale (mul3 a b c ⟨6,11,18⟩) case8Inverse1183) (
  Nat.add (scale (mul3 a b c ⟨0,13,18⟩) case8Inverse1184) (
  Nat.add (scale (mul3 a b c ⟨2,13,18⟩) case8Inverse1185) (
  Nat.add (scale (mul3 a b c ⟨0,1,19⟩) case8Inverse1186) (
  Nat.add (scale (mul3 a b c ⟨2,1,19⟩) case8Inverse1187) (
  Nat.add (scale (mul3 a b c ⟨4,1,19⟩) case8Inverse1188) (
  Nat.add (scale (mul3 a b c ⟨6,1,19⟩) case8Inverse1189) (
  Nat.add (scale (mul3 a b c ⟨8,1,19⟩) case8Inverse1190) (
  Nat.add (scale (mul3 a b c ⟨10,1,19⟩) case8Inverse1191) (
  Nat.add (scale (mul3 a b c ⟨12,1,19⟩) case8Inverse1192) (
  Nat.add (scale (mul3 a b c ⟨14,1,19⟩) case8Inverse1193) (
  Nat.add (scale (mul3 a b c ⟨16,1,19⟩) case8Inverse1194) (
  Nat.add (scale (mul3 a b c ⟨18,1,19⟩) case8Inverse1195) (
  Nat.add (scale (mul3 a b c ⟨20,1,19⟩) case8Inverse1196) (
  Nat.add (scale (mul3 a b c ⟨22,1,19⟩) case8Inverse1197) (
  Nat.add (scale (mul3 a b c ⟨24,1,19⟩) case8Inverse1198) (
  Nat.add (scale (mul3 a b c ⟨0,3,19⟩) case8Inverse1199) (
    case8Dot1200 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case8Dot1104 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨20,3,17⟩) case8Inverse1104) (
  Nat.add (scale (mul3 a b c ⟨0,5,17⟩) case8Inverse1105) (
  Nat.add (scale (mul3 a b c ⟨2,5,17⟩) case8Inverse1106) (
  Nat.add (scale (mul3 a b c ⟨4,5,17⟩) case8Inverse1107) (
  Nat.add (scale (mul3 a b c ⟨6,5,17⟩) case8Inverse1108) (
  Nat.add (scale (mul3 a b c ⟨8,5,17⟩) case8Inverse1109) (
  Nat.add (scale (mul3 a b c ⟨10,5,17⟩) case8Inverse1110) (
  Nat.add (scale (mul3 a b c ⟨12,5,17⟩) case8Inverse1111) (
  Nat.add (scale (mul3 a b c ⟨14,5,17⟩) case8Inverse1112) (
  Nat.add (scale (mul3 a b c ⟨16,5,17⟩) case8Inverse1113) (
  Nat.add (scale (mul3 a b c ⟨0,7,17⟩) case8Inverse1114) (
  Nat.add (scale (mul3 a b c ⟨2,7,17⟩) case8Inverse1115) (
  Nat.add (scale (mul3 a b c ⟨4,7,17⟩) case8Inverse1116) (
  Nat.add (scale (mul3 a b c ⟨6,7,17⟩) case8Inverse1117) (
  Nat.add (scale (mul3 a b c ⟨8,7,17⟩) case8Inverse1118) (
  Nat.add (scale (mul3 a b c ⟨10,7,17⟩) case8Inverse1119) (
  Nat.add (scale (mul3 a b c ⟨12,7,17⟩) case8Inverse1120) (
  Nat.add (scale (mul3 a b c ⟨14,7,17⟩) case8Inverse1121) (
  Nat.add (scale (mul3 a b c ⟨0,9,17⟩) case8Inverse1122) (
  Nat.add (scale (mul3 a b c ⟨2,9,17⟩) case8Inverse1123) (
  Nat.add (scale (mul3 a b c ⟨4,9,17⟩) case8Inverse1124) (
  Nat.add (scale (mul3 a b c ⟨6,9,17⟩) case8Inverse1125) (
  Nat.add (scale (mul3 a b c ⟨8,9,17⟩) case8Inverse1126) (
  Nat.add (scale (mul3 a b c ⟨10,9,17⟩) case8Inverse1127) (
  Nat.add (scale (mul3 a b c ⟨0,11,17⟩) case8Inverse1128) (
  Nat.add (scale (mul3 a b c ⟨2,11,17⟩) case8Inverse1129) (
  Nat.add (scale (mul3 a b c ⟨4,11,17⟩) case8Inverse1130) (
  Nat.add (scale (mul3 a b c ⟨6,11,17⟩) case8Inverse1131) (
  Nat.add (scale (mul3 a b c ⟨0,13,17⟩) case8Inverse1132) (
  Nat.add (scale (mul3 a b c ⟨2,13,17⟩) case8Inverse1133) (
  Nat.add (scale (mul3 a b c ⟨0,1,18⟩) case8Inverse1134) (
  Nat.add (scale (mul3 a b c ⟨2,1,18⟩) case8Inverse1135) (
  Nat.add (scale (mul3 a b c ⟨4,1,18⟩) case8Inverse1136) (
  Nat.add (scale (mul3 a b c ⟨6,1,18⟩) case8Inverse1137) (
  Nat.add (scale (mul3 a b c ⟨8,1,18⟩) case8Inverse1138) (
  Nat.add (scale (mul3 a b c ⟨10,1,18⟩) case8Inverse1139) (
  Nat.add (scale (mul3 a b c ⟨12,1,18⟩) case8Inverse1140) (
  Nat.add (scale (mul3 a b c ⟨14,1,18⟩) case8Inverse1141) (
  Nat.add (scale (mul3 a b c ⟨16,1,18⟩) case8Inverse1142) (
  Nat.add (scale (mul3 a b c ⟨18,1,18⟩) case8Inverse1143) (
  Nat.add (scale (mul3 a b c ⟨20,1,18⟩) case8Inverse1144) (
  Nat.add (scale (mul3 a b c ⟨22,1,18⟩) case8Inverse1145) (
  Nat.add (scale (mul3 a b c ⟨24,1,18⟩) case8Inverse1146) (
  Nat.add (scale (mul3 a b c ⟨0,3,18⟩) case8Inverse1147) (
  Nat.add (scale (mul3 a b c ⟨2,3,18⟩) case8Inverse1148) (
  Nat.add (scale (mul3 a b c ⟨4,3,18⟩) case8Inverse1149) (
  Nat.add (scale (mul3 a b c ⟨6,3,18⟩) case8Inverse1150) (
  Nat.add (scale (mul3 a b c ⟨8,3,18⟩) case8Inverse1151) (
    case8Dot1152 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case8Dot1056 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨10,5,16⟩) case8Inverse1056) (
  Nat.add (scale (mul3 a b c ⟨12,5,16⟩) case8Inverse1057) (
  Nat.add (scale (mul3 a b c ⟨14,5,16⟩) case8Inverse1058) (
  Nat.add (scale (mul3 a b c ⟨16,5,16⟩) case8Inverse1059) (
  Nat.add (scale (mul3 a b c ⟨18,5,16⟩) case8Inverse1060) (
  Nat.add (scale (mul3 a b c ⟨0,7,16⟩) case8Inverse1061) (
  Nat.add (scale (mul3 a b c ⟨2,7,16⟩) case8Inverse1062) (
  Nat.add (scale (mul3 a b c ⟨4,7,16⟩) case8Inverse1063) (
  Nat.add (scale (mul3 a b c ⟨6,7,16⟩) case8Inverse1064) (
  Nat.add (scale (mul3 a b c ⟨8,7,16⟩) case8Inverse1065) (
  Nat.add (scale (mul3 a b c ⟨10,7,16⟩) case8Inverse1066) (
  Nat.add (scale (mul3 a b c ⟨12,7,16⟩) case8Inverse1067) (
  Nat.add (scale (mul3 a b c ⟨14,7,16⟩) case8Inverse1068) (
  Nat.add (scale (mul3 a b c ⟨0,9,16⟩) case8Inverse1069) (
  Nat.add (scale (mul3 a b c ⟨2,9,16⟩) case8Inverse1070) (
  Nat.add (scale (mul3 a b c ⟨4,9,16⟩) case8Inverse1071) (
  Nat.add (scale (mul3 a b c ⟨6,9,16⟩) case8Inverse1072) (
  Nat.add (scale (mul3 a b c ⟨8,9,16⟩) case8Inverse1073) (
  Nat.add (scale (mul3 a b c ⟨10,9,16⟩) case8Inverse1074) (
  Nat.add (scale (mul3 a b c ⟨0,11,16⟩) case8Inverse1075) (
  Nat.add (scale (mul3 a b c ⟨2,11,16⟩) case8Inverse1076) (
  Nat.add (scale (mul3 a b c ⟨4,11,16⟩) case8Inverse1077) (
  Nat.add (scale (mul3 a b c ⟨6,11,16⟩) case8Inverse1078) (
  Nat.add (scale (mul3 a b c ⟨0,13,16⟩) case8Inverse1079) (
  Nat.add (scale (mul3 a b c ⟨2,13,16⟩) case8Inverse1080) (
  Nat.add (scale (mul3 a b c ⟨0,1,17⟩) case8Inverse1081) (
  Nat.add (scale (mul3 a b c ⟨2,1,17⟩) case8Inverse1082) (
  Nat.add (scale (mul3 a b c ⟨4,1,17⟩) case8Inverse1083) (
  Nat.add (scale (mul3 a b c ⟨6,1,17⟩) case8Inverse1084) (
  Nat.add (scale (mul3 a b c ⟨8,1,17⟩) case8Inverse1085) (
  Nat.add (scale (mul3 a b c ⟨10,1,17⟩) case8Inverse1086) (
  Nat.add (scale (mul3 a b c ⟨12,1,17⟩) case8Inverse1087) (
  Nat.add (scale (mul3 a b c ⟨14,1,17⟩) case8Inverse1088) (
  Nat.add (scale (mul3 a b c ⟨16,1,17⟩) case8Inverse1089) (
  Nat.add (scale (mul3 a b c ⟨18,1,17⟩) case8Inverse1090) (
  Nat.add (scale (mul3 a b c ⟨20,1,17⟩) case8Inverse1091) (
  Nat.add (scale (mul3 a b c ⟨22,1,17⟩) case8Inverse1092) (
  Nat.add (scale (mul3 a b c ⟨24,1,17⟩) case8Inverse1093) (
  Nat.add (scale (mul3 a b c ⟨0,3,17⟩) case8Inverse1094) (
  Nat.add (scale (mul3 a b c ⟨2,3,17⟩) case8Inverse1095) (
  Nat.add (scale (mul3 a b c ⟨4,3,17⟩) case8Inverse1096) (
  Nat.add (scale (mul3 a b c ⟨6,3,17⟩) case8Inverse1097) (
  Nat.add (scale (mul3 a b c ⟨8,3,17⟩) case8Inverse1098) (
  Nat.add (scale (mul3 a b c ⟨10,3,17⟩) case8Inverse1099) (
  Nat.add (scale (mul3 a b c ⟨12,3,17⟩) case8Inverse1100) (
  Nat.add (scale (mul3 a b c ⟨14,3,17⟩) case8Inverse1101) (
  Nat.add (scale (mul3 a b c ⟨16,3,17⟩) case8Inverse1102) (
  Nat.add (scale (mul3 a b c ⟨18,3,17⟩) case8Inverse1103) (
    case8Dot1104 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case8Dot1008 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨2,7,15⟩) case8Inverse1008) (
  Nat.add (scale (mul3 a b c ⟨4,7,15⟩) case8Inverse1009) (
  Nat.add (scale (mul3 a b c ⟨6,7,15⟩) case8Inverse1010) (
  Nat.add (scale (mul3 a b c ⟨8,7,15⟩) case8Inverse1011) (
  Nat.add (scale (mul3 a b c ⟨10,7,15⟩) case8Inverse1012) (
  Nat.add (scale (mul3 a b c ⟨12,7,15⟩) case8Inverse1013) (
  Nat.add (scale (mul3 a b c ⟨14,7,15⟩) case8Inverse1014) (
  Nat.add (scale (mul3 a b c ⟨0,9,15⟩) case8Inverse1015) (
  Nat.add (scale (mul3 a b c ⟨2,9,15⟩) case8Inverse1016) (
  Nat.add (scale (mul3 a b c ⟨4,9,15⟩) case8Inverse1017) (
  Nat.add (scale (mul3 a b c ⟨6,9,15⟩) case8Inverse1018) (
  Nat.add (scale (mul3 a b c ⟨8,9,15⟩) case8Inverse1019) (
  Nat.add (scale (mul3 a b c ⟨10,9,15⟩) case8Inverse1020) (
  Nat.add (scale (mul3 a b c ⟨0,11,15⟩) case8Inverse1021) (
  Nat.add (scale (mul3 a b c ⟨2,11,15⟩) case8Inverse1022) (
  Nat.add (scale (mul3 a b c ⟨4,11,15⟩) case8Inverse1023) (
  Nat.add (scale (mul3 a b c ⟨6,11,15⟩) case8Inverse1024) (
  Nat.add (scale (mul3 a b c ⟨0,13,15⟩) case8Inverse1025) (
  Nat.add (scale (mul3 a b c ⟨2,13,15⟩) case8Inverse1026) (
  Nat.add (scale (mul3 a b c ⟨0,1,16⟩) case8Inverse1027) (
  Nat.add (scale (mul3 a b c ⟨2,1,16⟩) case8Inverse1028) (
  Nat.add (scale (mul3 a b c ⟨4,1,16⟩) case8Inverse1029) (
  Nat.add (scale (mul3 a b c ⟨6,1,16⟩) case8Inverse1030) (
  Nat.add (scale (mul3 a b c ⟨8,1,16⟩) case8Inverse1031) (
  Nat.add (scale (mul3 a b c ⟨10,1,16⟩) case8Inverse1032) (
  Nat.add (scale (mul3 a b c ⟨12,1,16⟩) case8Inverse1033) (
  Nat.add (scale (mul3 a b c ⟨14,1,16⟩) case8Inverse1034) (
  Nat.add (scale (mul3 a b c ⟨16,1,16⟩) case8Inverse1035) (
  Nat.add (scale (mul3 a b c ⟨18,1,16⟩) case8Inverse1036) (
  Nat.add (scale (mul3 a b c ⟨20,1,16⟩) case8Inverse1037) (
  Nat.add (scale (mul3 a b c ⟨22,1,16⟩) case8Inverse1038) (
  Nat.add (scale (mul3 a b c ⟨24,1,16⟩) case8Inverse1039) (
  Nat.add (scale (mul3 a b c ⟨0,3,16⟩) case8Inverse1040) (
  Nat.add (scale (mul3 a b c ⟨2,3,16⟩) case8Inverse1041) (
  Nat.add (scale (mul3 a b c ⟨4,3,16⟩) case8Inverse1042) (
  Nat.add (scale (mul3 a b c ⟨6,3,16⟩) case8Inverse1043) (
  Nat.add (scale (mul3 a b c ⟨8,3,16⟩) case8Inverse1044) (
  Nat.add (scale (mul3 a b c ⟨10,3,16⟩) case8Inverse1045) (
  Nat.add (scale (mul3 a b c ⟨12,3,16⟩) case8Inverse1046) (
  Nat.add (scale (mul3 a b c ⟨14,3,16⟩) case8Inverse1047) (
  Nat.add (scale (mul3 a b c ⟨16,3,16⟩) case8Inverse1048) (
  Nat.add (scale (mul3 a b c ⟨18,3,16⟩) case8Inverse1049) (
  Nat.add (scale (mul3 a b c ⟨20,3,16⟩) case8Inverse1050) (
  Nat.add (scale (mul3 a b c ⟨0,5,16⟩) case8Inverse1051) (
  Nat.add (scale (mul3 a b c ⟨2,5,16⟩) case8Inverse1052) (
  Nat.add (scale (mul3 a b c ⟨4,5,16⟩) case8Inverse1053) (
  Nat.add (scale (mul3 a b c ⟨6,5,16⟩) case8Inverse1054) (
  Nat.add (scale (mul3 a b c ⟨8,5,16⟩) case8Inverse1055) (
    case8Dot1056 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case8Dot960 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨2,9,14⟩) case8Inverse960) (
  Nat.add (scale (mul3 a b c ⟨4,9,14⟩) case8Inverse961) (
  Nat.add (scale (mul3 a b c ⟨6,9,14⟩) case8Inverse962) (
  Nat.add (scale (mul3 a b c ⟨8,9,14⟩) case8Inverse963) (
  Nat.add (scale (mul3 a b c ⟨10,9,14⟩) case8Inverse964) (
  Nat.add (scale (mul3 a b c ⟨0,11,14⟩) case8Inverse965) (
  Nat.add (scale (mul3 a b c ⟨2,11,14⟩) case8Inverse966) (
  Nat.add (scale (mul3 a b c ⟨4,11,14⟩) case8Inverse967) (
  Nat.add (scale (mul3 a b c ⟨6,11,14⟩) case8Inverse968) (
  Nat.add (scale (mul3 a b c ⟨0,13,14⟩) case8Inverse969) (
  Nat.add (scale (mul3 a b c ⟨2,13,14⟩) case8Inverse970) (
  Nat.add (scale (mul3 a b c ⟨4,13,14⟩) case8Inverse971) (
  Nat.add (scale (mul3 a b c ⟨0,1,15⟩) case8Inverse972) (
  Nat.add (scale (mul3 a b c ⟨2,1,15⟩) case8Inverse973) (
  Nat.add (scale (mul3 a b c ⟨4,1,15⟩) case8Inverse974) (
  Nat.add (scale (mul3 a b c ⟨6,1,15⟩) case8Inverse975) (
  Nat.add (scale (mul3 a b c ⟨8,1,15⟩) case8Inverse976) (
  Nat.add (scale (mul3 a b c ⟨10,1,15⟩) case8Inverse977) (
  Nat.add (scale (mul3 a b c ⟨12,1,15⟩) case8Inverse978) (
  Nat.add (scale (mul3 a b c ⟨14,1,15⟩) case8Inverse979) (
  Nat.add (scale (mul3 a b c ⟨16,1,15⟩) case8Inverse980) (
  Nat.add (scale (mul3 a b c ⟨18,1,15⟩) case8Inverse981) (
  Nat.add (scale (mul3 a b c ⟨20,1,15⟩) case8Inverse982) (
  Nat.add (scale (mul3 a b c ⟨22,1,15⟩) case8Inverse983) (
  Nat.add (scale (mul3 a b c ⟨24,1,15⟩) case8Inverse984) (
  Nat.add (scale (mul3 a b c ⟨0,3,15⟩) case8Inverse985) (
  Nat.add (scale (mul3 a b c ⟨2,3,15⟩) case8Inverse986) (
  Nat.add (scale (mul3 a b c ⟨4,3,15⟩) case8Inverse987) (
  Nat.add (scale (mul3 a b c ⟨6,3,15⟩) case8Inverse988) (
  Nat.add (scale (mul3 a b c ⟨8,3,15⟩) case8Inverse989) (
  Nat.add (scale (mul3 a b c ⟨10,3,15⟩) case8Inverse990) (
  Nat.add (scale (mul3 a b c ⟨12,3,15⟩) case8Inverse991) (
  Nat.add (scale (mul3 a b c ⟨14,3,15⟩) case8Inverse992) (
  Nat.add (scale (mul3 a b c ⟨16,3,15⟩) case8Inverse993) (
  Nat.add (scale (mul3 a b c ⟨18,3,15⟩) case8Inverse994) (
  Nat.add (scale (mul3 a b c ⟨20,3,15⟩) case8Inverse995) (
  Nat.add (scale (mul3 a b c ⟨22,3,15⟩) case8Inverse996) (
  Nat.add (scale (mul3 a b c ⟨0,5,15⟩) case8Inverse997) (
  Nat.add (scale (mul3 a b c ⟨2,5,15⟩) case8Inverse998) (
  Nat.add (scale (mul3 a b c ⟨4,5,15⟩) case8Inverse999) (
  Nat.add (scale (mul3 a b c ⟨6,5,15⟩) case8Inverse1000) (
  Nat.add (scale (mul3 a b c ⟨8,5,15⟩) case8Inverse1001) (
  Nat.add (scale (mul3 a b c ⟨10,5,15⟩) case8Inverse1002) (
  Nat.add (scale (mul3 a b c ⟨12,5,15⟩) case8Inverse1003) (
  Nat.add (scale (mul3 a b c ⟨14,5,15⟩) case8Inverse1004) (
  Nat.add (scale (mul3 a b c ⟨16,5,15⟩) case8Inverse1005) (
  Nat.add (scale (mul3 a b c ⟨18,5,15⟩) case8Inverse1006) (
  Nat.add (scale (mul3 a b c ⟨0,7,15⟩) case8Inverse1007) (
    case8Dot1008 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case8Dot912 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨0,13,13⟩) case8Inverse912) (
  Nat.add (scale (mul3 a b c ⟨2,13,13⟩) case8Inverse913) (
  Nat.add (scale (mul3 a b c ⟨4,13,13⟩) case8Inverse914) (
  Nat.add (scale (mul3 a b c ⟨0,1,14⟩) case8Inverse915) (
  Nat.add (scale (mul3 a b c ⟨2,1,14⟩) case8Inverse916) (
  Nat.add (scale (mul3 a b c ⟨4,1,14⟩) case8Inverse917) (
  Nat.add (scale (mul3 a b c ⟨6,1,14⟩) case8Inverse918) (
  Nat.add (scale (mul3 a b c ⟨8,1,14⟩) case8Inverse919) (
  Nat.add (scale (mul3 a b c ⟨10,1,14⟩) case8Inverse920) (
  Nat.add (scale (mul3 a b c ⟨12,1,14⟩) case8Inverse921) (
  Nat.add (scale (mul3 a b c ⟨14,1,14⟩) case8Inverse922) (
  Nat.add (scale (mul3 a b c ⟨16,1,14⟩) case8Inverse923) (
  Nat.add (scale (mul3 a b c ⟨18,1,14⟩) case8Inverse924) (
  Nat.add (scale (mul3 a b c ⟨20,1,14⟩) case8Inverse925) (
  Nat.add (scale (mul3 a b c ⟨22,1,14⟩) case8Inverse926) (
  Nat.add (scale (mul3 a b c ⟨24,1,14⟩) case8Inverse927) (
  Nat.add (scale (mul3 a b c ⟨26,1,14⟩) case8Inverse928) (
  Nat.add (scale (mul3 a b c ⟨0,3,14⟩) case8Inverse929) (
  Nat.add (scale (mul3 a b c ⟨2,3,14⟩) case8Inverse930) (
  Nat.add (scale (mul3 a b c ⟨4,3,14⟩) case8Inverse931) (
  Nat.add (scale (mul3 a b c ⟨6,3,14⟩) case8Inverse932) (
  Nat.add (scale (mul3 a b c ⟨8,3,14⟩) case8Inverse933) (
  Nat.add (scale (mul3 a b c ⟨10,3,14⟩) case8Inverse934) (
  Nat.add (scale (mul3 a b c ⟨12,3,14⟩) case8Inverse935) (
  Nat.add (scale (mul3 a b c ⟨14,3,14⟩) case8Inverse936) (
  Nat.add (scale (mul3 a b c ⟨16,3,14⟩) case8Inverse937) (
  Nat.add (scale (mul3 a b c ⟨18,3,14⟩) case8Inverse938) (
  Nat.add (scale (mul3 a b c ⟨20,3,14⟩) case8Inverse939) (
  Nat.add (scale (mul3 a b c ⟨22,3,14⟩) case8Inverse940) (
  Nat.add (scale (mul3 a b c ⟨0,5,14⟩) case8Inverse941) (
  Nat.add (scale (mul3 a b c ⟨2,5,14⟩) case8Inverse942) (
  Nat.add (scale (mul3 a b c ⟨4,5,14⟩) case8Inverse943) (
  Nat.add (scale (mul3 a b c ⟨6,5,14⟩) case8Inverse944) (
  Nat.add (scale (mul3 a b c ⟨8,5,14⟩) case8Inverse945) (
  Nat.add (scale (mul3 a b c ⟨10,5,14⟩) case8Inverse946) (
  Nat.add (scale (mul3 a b c ⟨12,5,14⟩) case8Inverse947) (
  Nat.add (scale (mul3 a b c ⟨14,5,14⟩) case8Inverse948) (
  Nat.add (scale (mul3 a b c ⟨16,5,14⟩) case8Inverse949) (
  Nat.add (scale (mul3 a b c ⟨18,5,14⟩) case8Inverse950) (
  Nat.add (scale (mul3 a b c ⟨0,7,14⟩) case8Inverse951) (
  Nat.add (scale (mul3 a b c ⟨2,7,14⟩) case8Inverse952) (
  Nat.add (scale (mul3 a b c ⟨4,7,14⟩) case8Inverse953) (
  Nat.add (scale (mul3 a b c ⟨6,7,14⟩) case8Inverse954) (
  Nat.add (scale (mul3 a b c ⟨8,7,14⟩) case8Inverse955) (
  Nat.add (scale (mul3 a b c ⟨10,7,14⟩) case8Inverse956) (
  Nat.add (scale (mul3 a b c ⟨12,7,14⟩) case8Inverse957) (
  Nat.add (scale (mul3 a b c ⟨14,7,14⟩) case8Inverse958) (
  Nat.add (scale (mul3 a b c ⟨0,9,14⟩) case8Inverse959) (
    case8Dot960 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case8Dot864 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨14,1,13⟩) case8Inverse864) (
  Nat.add (scale (mul3 a b c ⟨16,1,13⟩) case8Inverse865) (
  Nat.add (scale (mul3 a b c ⟨18,1,13⟩) case8Inverse866) (
  Nat.add (scale (mul3 a b c ⟨20,1,13⟩) case8Inverse867) (
  Nat.add (scale (mul3 a b c ⟨22,1,13⟩) case8Inverse868) (
  Nat.add (scale (mul3 a b c ⟨24,1,13⟩) case8Inverse869) (
  Nat.add (scale (mul3 a b c ⟨26,1,13⟩) case8Inverse870) (
  Nat.add (scale (mul3 a b c ⟨0,3,13⟩) case8Inverse871) (
  Nat.add (scale (mul3 a b c ⟨2,3,13⟩) case8Inverse872) (
  Nat.add (scale (mul3 a b c ⟨4,3,13⟩) case8Inverse873) (
  Nat.add (scale (mul3 a b c ⟨6,3,13⟩) case8Inverse874) (
  Nat.add (scale (mul3 a b c ⟨8,3,13⟩) case8Inverse875) (
  Nat.add (scale (mul3 a b c ⟨10,3,13⟩) case8Inverse876) (
  Nat.add (scale (mul3 a b c ⟨12,3,13⟩) case8Inverse877) (
  Nat.add (scale (mul3 a b c ⟨14,3,13⟩) case8Inverse878) (
  Nat.add (scale (mul3 a b c ⟨16,3,13⟩) case8Inverse879) (
  Nat.add (scale (mul3 a b c ⟨18,3,13⟩) case8Inverse880) (
  Nat.add (scale (mul3 a b c ⟨20,3,13⟩) case8Inverse881) (
  Nat.add (scale (mul3 a b c ⟨22,3,13⟩) case8Inverse882) (
  Nat.add (scale (mul3 a b c ⟨0,5,13⟩) case8Inverse883) (
  Nat.add (scale (mul3 a b c ⟨2,5,13⟩) case8Inverse884) (
  Nat.add (scale (mul3 a b c ⟨4,5,13⟩) case8Inverse885) (
  Nat.add (scale (mul3 a b c ⟨6,5,13⟩) case8Inverse886) (
  Nat.add (scale (mul3 a b c ⟨8,5,13⟩) case8Inverse887) (
  Nat.add (scale (mul3 a b c ⟨10,5,13⟩) case8Inverse888) (
  Nat.add (scale (mul3 a b c ⟨12,5,13⟩) case8Inverse889) (
  Nat.add (scale (mul3 a b c ⟨14,5,13⟩) case8Inverse890) (
  Nat.add (scale (mul3 a b c ⟨16,5,13⟩) case8Inverse891) (
  Nat.add (scale (mul3 a b c ⟨18,5,13⟩) case8Inverse892) (
  Nat.add (scale (mul3 a b c ⟨0,7,13⟩) case8Inverse893) (
  Nat.add (scale (mul3 a b c ⟨2,7,13⟩) case8Inverse894) (
  Nat.add (scale (mul3 a b c ⟨4,7,13⟩) case8Inverse895) (
  Nat.add (scale (mul3 a b c ⟨6,7,13⟩) case8Inverse896) (
  Nat.add (scale (mul3 a b c ⟨8,7,13⟩) case8Inverse897) (
  Nat.add (scale (mul3 a b c ⟨10,7,13⟩) case8Inverse898) (
  Nat.add (scale (mul3 a b c ⟨12,7,13⟩) case8Inverse899) (
  Nat.add (scale (mul3 a b c ⟨14,7,13⟩) case8Inverse900) (
  Nat.add (scale (mul3 a b c ⟨0,9,13⟩) case8Inverse901) (
  Nat.add (scale (mul3 a b c ⟨2,9,13⟩) case8Inverse902) (
  Nat.add (scale (mul3 a b c ⟨4,9,13⟩) case8Inverse903) (
  Nat.add (scale (mul3 a b c ⟨6,9,13⟩) case8Inverse904) (
  Nat.add (scale (mul3 a b c ⟨8,9,13⟩) case8Inverse905) (
  Nat.add (scale (mul3 a b c ⟨10,9,13⟩) case8Inverse906) (
  Nat.add (scale (mul3 a b c ⟨0,11,13⟩) case8Inverse907) (
  Nat.add (scale (mul3 a b c ⟨2,11,13⟩) case8Inverse908) (
  Nat.add (scale (mul3 a b c ⟨4,11,13⟩) case8Inverse909) (
  Nat.add (scale (mul3 a b c ⟨6,11,13⟩) case8Inverse910) (
  Nat.add (scale (mul3 a b c ⟨8,11,13⟩) case8Inverse911) (
    case8Dot912 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case8Dot816 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨8,3,12⟩) case8Inverse816) (
  Nat.add (scale (mul3 a b c ⟨10,3,12⟩) case8Inverse817) (
  Nat.add (scale (mul3 a b c ⟨12,3,12⟩) case8Inverse818) (
  Nat.add (scale (mul3 a b c ⟨14,3,12⟩) case8Inverse819) (
  Nat.add (scale (mul3 a b c ⟨16,3,12⟩) case8Inverse820) (
  Nat.add (scale (mul3 a b c ⟨18,3,12⟩) case8Inverse821) (
  Nat.add (scale (mul3 a b c ⟨20,3,12⟩) case8Inverse822) (
  Nat.add (scale (mul3 a b c ⟨22,3,12⟩) case8Inverse823) (
  Nat.add (scale (mul3 a b c ⟨0,5,12⟩) case8Inverse824) (
  Nat.add (scale (mul3 a b c ⟨2,5,12⟩) case8Inverse825) (
  Nat.add (scale (mul3 a b c ⟨4,5,12⟩) case8Inverse826) (
  Nat.add (scale (mul3 a b c ⟨6,5,12⟩) case8Inverse827) (
  Nat.add (scale (mul3 a b c ⟨8,5,12⟩) case8Inverse828) (
  Nat.add (scale (mul3 a b c ⟨10,5,12⟩) case8Inverse829) (
  Nat.add (scale (mul3 a b c ⟨12,5,12⟩) case8Inverse830) (
  Nat.add (scale (mul3 a b c ⟨14,5,12⟩) case8Inverse831) (
  Nat.add (scale (mul3 a b c ⟨16,5,12⟩) case8Inverse832) (
  Nat.add (scale (mul3 a b c ⟨18,5,12⟩) case8Inverse833) (
  Nat.add (scale (mul3 a b c ⟨0,7,12⟩) case8Inverse834) (
  Nat.add (scale (mul3 a b c ⟨2,7,12⟩) case8Inverse835) (
  Nat.add (scale (mul3 a b c ⟨4,7,12⟩) case8Inverse836) (
  Nat.add (scale (mul3 a b c ⟨6,7,12⟩) case8Inverse837) (
  Nat.add (scale (mul3 a b c ⟨8,7,12⟩) case8Inverse838) (
  Nat.add (scale (mul3 a b c ⟨10,7,12⟩) case8Inverse839) (
  Nat.add (scale (mul3 a b c ⟨12,7,12⟩) case8Inverse840) (
  Nat.add (scale (mul3 a b c ⟨14,7,12⟩) case8Inverse841) (
  Nat.add (scale (mul3 a b c ⟨0,9,12⟩) case8Inverse842) (
  Nat.add (scale (mul3 a b c ⟨2,9,12⟩) case8Inverse843) (
  Nat.add (scale (mul3 a b c ⟨4,9,12⟩) case8Inverse844) (
  Nat.add (scale (mul3 a b c ⟨6,9,12⟩) case8Inverse845) (
  Nat.add (scale (mul3 a b c ⟨8,9,12⟩) case8Inverse846) (
  Nat.add (scale (mul3 a b c ⟨10,9,12⟩) case8Inverse847) (
  Nat.add (scale (mul3 a b c ⟨12,9,12⟩) case8Inverse848) (
  Nat.add (scale (mul3 a b c ⟨0,11,12⟩) case8Inverse849) (
  Nat.add (scale (mul3 a b c ⟨2,11,12⟩) case8Inverse850) (
  Nat.add (scale (mul3 a b c ⟨4,11,12⟩) case8Inverse851) (
  Nat.add (scale (mul3 a b c ⟨6,11,12⟩) case8Inverse852) (
  Nat.add (scale (mul3 a b c ⟨8,11,12⟩) case8Inverse853) (
  Nat.add (scale (mul3 a b c ⟨0,13,12⟩) case8Inverse854) (
  Nat.add (scale (mul3 a b c ⟨2,13,12⟩) case8Inverse855) (
  Nat.add (scale (mul3 a b c ⟨4,13,12⟩) case8Inverse856) (
  Nat.add (scale (mul3 a b c ⟨0,1,13⟩) case8Inverse857) (
  Nat.add (scale (mul3 a b c ⟨2,1,13⟩) case8Inverse858) (
  Nat.add (scale (mul3 a b c ⟨4,1,13⟩) case8Inverse859) (
  Nat.add (scale (mul3 a b c ⟨6,1,13⟩) case8Inverse860) (
  Nat.add (scale (mul3 a b c ⟨8,1,13⟩) case8Inverse861) (
  Nat.add (scale (mul3 a b c ⟨10,1,13⟩) case8Inverse862) (
  Nat.add (scale (mul3 a b c ⟨12,1,13⟩) case8Inverse863) (
    case8Dot864 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case8Dot768 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨8,5,11⟩) case8Inverse768) (
  Nat.add (scale (mul3 a b c ⟨10,5,11⟩) case8Inverse769) (
  Nat.add (scale (mul3 a b c ⟨12,5,11⟩) case8Inverse770) (
  Nat.add (scale (mul3 a b c ⟨14,5,11⟩) case8Inverse771) (
  Nat.add (scale (mul3 a b c ⟨16,5,11⟩) case8Inverse772) (
  Nat.add (scale (mul3 a b c ⟨18,5,11⟩) case8Inverse773) (
  Nat.add (scale (mul3 a b c ⟨0,7,11⟩) case8Inverse774) (
  Nat.add (scale (mul3 a b c ⟨2,7,11⟩) case8Inverse775) (
  Nat.add (scale (mul3 a b c ⟨4,7,11⟩) case8Inverse776) (
  Nat.add (scale (mul3 a b c ⟨6,7,11⟩) case8Inverse777) (
  Nat.add (scale (mul3 a b c ⟨8,7,11⟩) case8Inverse778) (
  Nat.add (scale (mul3 a b c ⟨10,7,11⟩) case8Inverse779) (
  Nat.add (scale (mul3 a b c ⟨12,7,11⟩) case8Inverse780) (
  Nat.add (scale (mul3 a b c ⟨14,7,11⟩) case8Inverse781) (
  Nat.add (scale (mul3 a b c ⟨16,7,11⟩) case8Inverse782) (
  Nat.add (scale (mul3 a b c ⟨0,9,11⟩) case8Inverse783) (
  Nat.add (scale (mul3 a b c ⟨2,9,11⟩) case8Inverse784) (
  Nat.add (scale (mul3 a b c ⟨4,9,11⟩) case8Inverse785) (
  Nat.add (scale (mul3 a b c ⟨6,9,11⟩) case8Inverse786) (
  Nat.add (scale (mul3 a b c ⟨8,9,11⟩) case8Inverse787) (
  Nat.add (scale (mul3 a b c ⟨10,9,11⟩) case8Inverse788) (
  Nat.add (scale (mul3 a b c ⟨12,9,11⟩) case8Inverse789) (
  Nat.add (scale (mul3 a b c ⟨0,11,11⟩) case8Inverse790) (
  Nat.add (scale (mul3 a b c ⟨2,11,11⟩) case8Inverse791) (
  Nat.add (scale (mul3 a b c ⟨4,11,11⟩) case8Inverse792) (
  Nat.add (scale (mul3 a b c ⟨6,11,11⟩) case8Inverse793) (
  Nat.add (scale (mul3 a b c ⟨8,11,11⟩) case8Inverse794) (
  Nat.add (scale (mul3 a b c ⟨0,13,11⟩) case8Inverse795) (
  Nat.add (scale (mul3 a b c ⟨2,13,11⟩) case8Inverse796) (
  Nat.add (scale (mul3 a b c ⟨4,13,11⟩) case8Inverse797) (
  Nat.add (scale (mul3 a b c ⟨0,1,12⟩) case8Inverse798) (
  Nat.add (scale (mul3 a b c ⟨2,1,12⟩) case8Inverse799) (
  Nat.add (scale (mul3 a b c ⟨4,1,12⟩) case8Inverse800) (
  Nat.add (scale (mul3 a b c ⟨6,1,12⟩) case8Inverse801) (
  Nat.add (scale (mul3 a b c ⟨8,1,12⟩) case8Inverse802) (
  Nat.add (scale (mul3 a b c ⟨10,1,12⟩) case8Inverse803) (
  Nat.add (scale (mul3 a b c ⟨12,1,12⟩) case8Inverse804) (
  Nat.add (scale (mul3 a b c ⟨14,1,12⟩) case8Inverse805) (
  Nat.add (scale (mul3 a b c ⟨16,1,12⟩) case8Inverse806) (
  Nat.add (scale (mul3 a b c ⟨18,1,12⟩) case8Inverse807) (
  Nat.add (scale (mul3 a b c ⟨20,1,12⟩) case8Inverse808) (
  Nat.add (scale (mul3 a b c ⟨22,1,12⟩) case8Inverse809) (
  Nat.add (scale (mul3 a b c ⟨24,1,12⟩) case8Inverse810) (
  Nat.add (scale (mul3 a b c ⟨26,1,12⟩) case8Inverse811) (
  Nat.add (scale (mul3 a b c ⟨0,3,12⟩) case8Inverse812) (
  Nat.add (scale (mul3 a b c ⟨2,3,12⟩) case8Inverse813) (
  Nat.add (scale (mul3 a b c ⟨4,3,12⟩) case8Inverse814) (
  Nat.add (scale (mul3 a b c ⟨6,3,12⟩) case8Inverse815) (
    case8Dot816 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case8Dot720 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨12,7,10⟩) case8Inverse720) (
  Nat.add (scale (mul3 a b c ⟨14,7,10⟩) case8Inverse721) (
  Nat.add (scale (mul3 a b c ⟨16,7,10⟩) case8Inverse722) (
  Nat.add (scale (mul3 a b c ⟨0,9,10⟩) case8Inverse723) (
  Nat.add (scale (mul3 a b c ⟨2,9,10⟩) case8Inverse724) (
  Nat.add (scale (mul3 a b c ⟨4,9,10⟩) case8Inverse725) (
  Nat.add (scale (mul3 a b c ⟨6,9,10⟩) case8Inverse726) (
  Nat.add (scale (mul3 a b c ⟨8,9,10⟩) case8Inverse727) (
  Nat.add (scale (mul3 a b c ⟨10,9,10⟩) case8Inverse728) (
  Nat.add (scale (mul3 a b c ⟨12,9,10⟩) case8Inverse729) (
  Nat.add (scale (mul3 a b c ⟨0,11,10⟩) case8Inverse730) (
  Nat.add (scale (mul3 a b c ⟨2,11,10⟩) case8Inverse731) (
  Nat.add (scale (mul3 a b c ⟨4,11,10⟩) case8Inverse732) (
  Nat.add (scale (mul3 a b c ⟨6,11,10⟩) case8Inverse733) (
  Nat.add (scale (mul3 a b c ⟨8,11,10⟩) case8Inverse734) (
  Nat.add (scale (mul3 a b c ⟨0,13,10⟩) case8Inverse735) (
  Nat.add (scale (mul3 a b c ⟨2,13,10⟩) case8Inverse736) (
  Nat.add (scale (mul3 a b c ⟨4,13,10⟩) case8Inverse737) (
  Nat.add (scale (mul3 a b c ⟨0,1,11⟩) case8Inverse738) (
  Nat.add (scale (mul3 a b c ⟨2,1,11⟩) case8Inverse739) (
  Nat.add (scale (mul3 a b c ⟨4,1,11⟩) case8Inverse740) (
  Nat.add (scale (mul3 a b c ⟨6,1,11⟩) case8Inverse741) (
  Nat.add (scale (mul3 a b c ⟨8,1,11⟩) case8Inverse742) (
  Nat.add (scale (mul3 a b c ⟨10,1,11⟩) case8Inverse743) (
  Nat.add (scale (mul3 a b c ⟨12,1,11⟩) case8Inverse744) (
  Nat.add (scale (mul3 a b c ⟨14,1,11⟩) case8Inverse745) (
  Nat.add (scale (mul3 a b c ⟨16,1,11⟩) case8Inverse746) (
  Nat.add (scale (mul3 a b c ⟨18,1,11⟩) case8Inverse747) (
  Nat.add (scale (mul3 a b c ⟨20,1,11⟩) case8Inverse748) (
  Nat.add (scale (mul3 a b c ⟨22,1,11⟩) case8Inverse749) (
  Nat.add (scale (mul3 a b c ⟨24,1,11⟩) case8Inverse750) (
  Nat.add (scale (mul3 a b c ⟨26,1,11⟩) case8Inverse751) (
  Nat.add (scale (mul3 a b c ⟨0,3,11⟩) case8Inverse752) (
  Nat.add (scale (mul3 a b c ⟨2,3,11⟩) case8Inverse753) (
  Nat.add (scale (mul3 a b c ⟨4,3,11⟩) case8Inverse754) (
  Nat.add (scale (mul3 a b c ⟨6,3,11⟩) case8Inverse755) (
  Nat.add (scale (mul3 a b c ⟨8,3,11⟩) case8Inverse756) (
  Nat.add (scale (mul3 a b c ⟨10,3,11⟩) case8Inverse757) (
  Nat.add (scale (mul3 a b c ⟨12,3,11⟩) case8Inverse758) (
  Nat.add (scale (mul3 a b c ⟨14,3,11⟩) case8Inverse759) (
  Nat.add (scale (mul3 a b c ⟨16,3,11⟩) case8Inverse760) (
  Nat.add (scale (mul3 a b c ⟨18,3,11⟩) case8Inverse761) (
  Nat.add (scale (mul3 a b c ⟨20,3,11⟩) case8Inverse762) (
  Nat.add (scale (mul3 a b c ⟨22,3,11⟩) case8Inverse763) (
  Nat.add (scale (mul3 a b c ⟨0,5,11⟩) case8Inverse764) (
  Nat.add (scale (mul3 a b c ⟨2,5,11⟩) case8Inverse765) (
  Nat.add (scale (mul3 a b c ⟨4,5,11⟩) case8Inverse766) (
  Nat.add (scale (mul3 a b c ⟨6,5,11⟩) case8Inverse767) (
    case8Dot768 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case8Dot672 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨6,11,9⟩) case8Inverse672) (
  Nat.add (scale (mul3 a b c ⟨8,11,9⟩) case8Inverse673) (
  Nat.add (scale (mul3 a b c ⟨0,13,9⟩) case8Inverse674) (
  Nat.add (scale (mul3 a b c ⟨2,13,9⟩) case8Inverse675) (
  Nat.add (scale (mul3 a b c ⟨4,13,9⟩) case8Inverse676) (
  Nat.add (scale (mul3 a b c ⟨0,1,10⟩) case8Inverse677) (
  Nat.add (scale (mul3 a b c ⟨2,1,10⟩) case8Inverse678) (
  Nat.add (scale (mul3 a b c ⟨4,1,10⟩) case8Inverse679) (
  Nat.add (scale (mul3 a b c ⟨6,1,10⟩) case8Inverse680) (
  Nat.add (scale (mul3 a b c ⟨8,1,10⟩) case8Inverse681) (
  Nat.add (scale (mul3 a b c ⟨10,1,10⟩) case8Inverse682) (
  Nat.add (scale (mul3 a b c ⟨12,1,10⟩) case8Inverse683) (
  Nat.add (scale (mul3 a b c ⟨14,1,10⟩) case8Inverse684) (
  Nat.add (scale (mul3 a b c ⟨16,1,10⟩) case8Inverse685) (
  Nat.add (scale (mul3 a b c ⟨18,1,10⟩) case8Inverse686) (
  Nat.add (scale (mul3 a b c ⟨20,1,10⟩) case8Inverse687) (
  Nat.add (scale (mul3 a b c ⟨22,1,10⟩) case8Inverse688) (
  Nat.add (scale (mul3 a b c ⟨24,1,10⟩) case8Inverse689) (
  Nat.add (scale (mul3 a b c ⟨26,1,10⟩) case8Inverse690) (
  Nat.add (scale (mul3 a b c ⟨0,3,10⟩) case8Inverse691) (
  Nat.add (scale (mul3 a b c ⟨2,3,10⟩) case8Inverse692) (
  Nat.add (scale (mul3 a b c ⟨4,3,10⟩) case8Inverse693) (
  Nat.add (scale (mul3 a b c ⟨6,3,10⟩) case8Inverse694) (
  Nat.add (scale (mul3 a b c ⟨8,3,10⟩) case8Inverse695) (
  Nat.add (scale (mul3 a b c ⟨10,3,10⟩) case8Inverse696) (
  Nat.add (scale (mul3 a b c ⟨12,3,10⟩) case8Inverse697) (
  Nat.add (scale (mul3 a b c ⟨14,3,10⟩) case8Inverse698) (
  Nat.add (scale (mul3 a b c ⟨16,3,10⟩) case8Inverse699) (
  Nat.add (scale (mul3 a b c ⟨18,3,10⟩) case8Inverse700) (
  Nat.add (scale (mul3 a b c ⟨20,3,10⟩) case8Inverse701) (
  Nat.add (scale (mul3 a b c ⟨22,3,10⟩) case8Inverse702) (
  Nat.add (scale (mul3 a b c ⟨0,5,10⟩) case8Inverse703) (
  Nat.add (scale (mul3 a b c ⟨2,5,10⟩) case8Inverse704) (
  Nat.add (scale (mul3 a b c ⟨4,5,10⟩) case8Inverse705) (
  Nat.add (scale (mul3 a b c ⟨6,5,10⟩) case8Inverse706) (
  Nat.add (scale (mul3 a b c ⟨8,5,10⟩) case8Inverse707) (
  Nat.add (scale (mul3 a b c ⟨10,5,10⟩) case8Inverse708) (
  Nat.add (scale (mul3 a b c ⟨12,5,10⟩) case8Inverse709) (
  Nat.add (scale (mul3 a b c ⟨14,5,10⟩) case8Inverse710) (
  Nat.add (scale (mul3 a b c ⟨16,5,10⟩) case8Inverse711) (
  Nat.add (scale (mul3 a b c ⟨18,5,10⟩) case8Inverse712) (
  Nat.add (scale (mul3 a b c ⟨20,5,10⟩) case8Inverse713) (
  Nat.add (scale (mul3 a b c ⟨0,7,10⟩) case8Inverse714) (
  Nat.add (scale (mul3 a b c ⟨2,7,10⟩) case8Inverse715) (
  Nat.add (scale (mul3 a b c ⟨4,7,10⟩) case8Inverse716) (
  Nat.add (scale (mul3 a b c ⟨6,7,10⟩) case8Inverse717) (
  Nat.add (scale (mul3 a b c ⟨8,7,10⟩) case8Inverse718) (
  Nat.add (scale (mul3 a b c ⟨10,7,10⟩) case8Inverse719) (
    case8Dot720 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case8Dot624 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨18,1,9⟩) case8Inverse624) (
  Nat.add (scale (mul3 a b c ⟨20,1,9⟩) case8Inverse625) (
  Nat.add (scale (mul3 a b c ⟨22,1,9⟩) case8Inverse626) (
  Nat.add (scale (mul3 a b c ⟨24,1,9⟩) case8Inverse627) (
  Nat.add (scale (mul3 a b c ⟨26,1,9⟩) case8Inverse628) (
  Nat.add (scale (mul3 a b c ⟨0,3,9⟩) case8Inverse629) (
  Nat.add (scale (mul3 a b c ⟨2,3,9⟩) case8Inverse630) (
  Nat.add (scale (mul3 a b c ⟨4,3,9⟩) case8Inverse631) (
  Nat.add (scale (mul3 a b c ⟨6,3,9⟩) case8Inverse632) (
  Nat.add (scale (mul3 a b c ⟨8,3,9⟩) case8Inverse633) (
  Nat.add (scale (mul3 a b c ⟨10,3,9⟩) case8Inverse634) (
  Nat.add (scale (mul3 a b c ⟨12,3,9⟩) case8Inverse635) (
  Nat.add (scale (mul3 a b c ⟨14,3,9⟩) case8Inverse636) (
  Nat.add (scale (mul3 a b c ⟨16,3,9⟩) case8Inverse637) (
  Nat.add (scale (mul3 a b c ⟨18,3,9⟩) case8Inverse638) (
  Nat.add (scale (mul3 a b c ⟨20,3,9⟩) case8Inverse639) (
  Nat.add (scale (mul3 a b c ⟨22,3,9⟩) case8Inverse640) (
  Nat.add (scale (mul3 a b c ⟨24,3,9⟩) case8Inverse641) (
  Nat.add (scale (mul3 a b c ⟨0,5,9⟩) case8Inverse642) (
  Nat.add (scale (mul3 a b c ⟨2,5,9⟩) case8Inverse643) (
  Nat.add (scale (mul3 a b c ⟨4,5,9⟩) case8Inverse644) (
  Nat.add (scale (mul3 a b c ⟨6,5,9⟩) case8Inverse645) (
  Nat.add (scale (mul3 a b c ⟨8,5,9⟩) case8Inverse646) (
  Nat.add (scale (mul3 a b c ⟨10,5,9⟩) case8Inverse647) (
  Nat.add (scale (mul3 a b c ⟨12,5,9⟩) case8Inverse648) (
  Nat.add (scale (mul3 a b c ⟨14,5,9⟩) case8Inverse649) (
  Nat.add (scale (mul3 a b c ⟨16,5,9⟩) case8Inverse650) (
  Nat.add (scale (mul3 a b c ⟨18,5,9⟩) case8Inverse651) (
  Nat.add (scale (mul3 a b c ⟨20,5,9⟩) case8Inverse652) (
  Nat.add (scale (mul3 a b c ⟨0,7,9⟩) case8Inverse653) (
  Nat.add (scale (mul3 a b c ⟨2,7,9⟩) case8Inverse654) (
  Nat.add (scale (mul3 a b c ⟨4,7,9⟩) case8Inverse655) (
  Nat.add (scale (mul3 a b c ⟨6,7,9⟩) case8Inverse656) (
  Nat.add (scale (mul3 a b c ⟨8,7,9⟩) case8Inverse657) (
  Nat.add (scale (mul3 a b c ⟨10,7,9⟩) case8Inverse658) (
  Nat.add (scale (mul3 a b c ⟨12,7,9⟩) case8Inverse659) (
  Nat.add (scale (mul3 a b c ⟨14,7,9⟩) case8Inverse660) (
  Nat.add (scale (mul3 a b c ⟨16,7,9⟩) case8Inverse661) (
  Nat.add (scale (mul3 a b c ⟨0,9,9⟩) case8Inverse662) (
  Nat.add (scale (mul3 a b c ⟨2,9,9⟩) case8Inverse663) (
  Nat.add (scale (mul3 a b c ⟨4,9,9⟩) case8Inverse664) (
  Nat.add (scale (mul3 a b c ⟨6,9,9⟩) case8Inverse665) (
  Nat.add (scale (mul3 a b c ⟨8,9,9⟩) case8Inverse666) (
  Nat.add (scale (mul3 a b c ⟨10,9,9⟩) case8Inverse667) (
  Nat.add (scale (mul3 a b c ⟨12,9,9⟩) case8Inverse668) (
  Nat.add (scale (mul3 a b c ⟨0,11,9⟩) case8Inverse669) (
  Nat.add (scale (mul3 a b c ⟨2,11,9⟩) case8Inverse670) (
  Nat.add (scale (mul3 a b c ⟨4,11,9⟩) case8Inverse671) (
    case8Dot672 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case8Dot576 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨20,3,8⟩) case8Inverse576) (
  Nat.add (scale (mul3 a b c ⟨22,3,8⟩) case8Inverse577) (
  Nat.add (scale (mul3 a b c ⟨24,3,8⟩) case8Inverse578) (
  Nat.add (scale (mul3 a b c ⟨0,5,8⟩) case8Inverse579) (
  Nat.add (scale (mul3 a b c ⟨2,5,8⟩) case8Inverse580) (
  Nat.add (scale (mul3 a b c ⟨4,5,8⟩) case8Inverse581) (
  Nat.add (scale (mul3 a b c ⟨6,5,8⟩) case8Inverse582) (
  Nat.add (scale (mul3 a b c ⟨8,5,8⟩) case8Inverse583) (
  Nat.add (scale (mul3 a b c ⟨10,5,8⟩) case8Inverse584) (
  Nat.add (scale (mul3 a b c ⟨12,5,8⟩) case8Inverse585) (
  Nat.add (scale (mul3 a b c ⟨14,5,8⟩) case8Inverse586) (
  Nat.add (scale (mul3 a b c ⟨16,5,8⟩) case8Inverse587) (
  Nat.add (scale (mul3 a b c ⟨18,5,8⟩) case8Inverse588) (
  Nat.add (scale (mul3 a b c ⟨20,5,8⟩) case8Inverse589) (
  Nat.add (scale (mul3 a b c ⟨0,7,8⟩) case8Inverse590) (
  Nat.add (scale (mul3 a b c ⟨2,7,8⟩) case8Inverse591) (
  Nat.add (scale (mul3 a b c ⟨4,7,8⟩) case8Inverse592) (
  Nat.add (scale (mul3 a b c ⟨6,7,8⟩) case8Inverse593) (
  Nat.add (scale (mul3 a b c ⟨8,7,8⟩) case8Inverse594) (
  Nat.add (scale (mul3 a b c ⟨10,7,8⟩) case8Inverse595) (
  Nat.add (scale (mul3 a b c ⟨12,7,8⟩) case8Inverse596) (
  Nat.add (scale (mul3 a b c ⟨14,7,8⟩) case8Inverse597) (
  Nat.add (scale (mul3 a b c ⟨16,7,8⟩) case8Inverse598) (
  Nat.add (scale (mul3 a b c ⟨0,9,8⟩) case8Inverse599) (
  Nat.add (scale (mul3 a b c ⟨2,9,8⟩) case8Inverse600) (
  Nat.add (scale (mul3 a b c ⟨4,9,8⟩) case8Inverse601) (
  Nat.add (scale (mul3 a b c ⟨6,9,8⟩) case8Inverse602) (
  Nat.add (scale (mul3 a b c ⟨8,9,8⟩) case8Inverse603) (
  Nat.add (scale (mul3 a b c ⟨10,9,8⟩) case8Inverse604) (
  Nat.add (scale (mul3 a b c ⟨12,9,8⟩) case8Inverse605) (
  Nat.add (scale (mul3 a b c ⟨0,11,8⟩) case8Inverse606) (
  Nat.add (scale (mul3 a b c ⟨2,11,8⟩) case8Inverse607) (
  Nat.add (scale (mul3 a b c ⟨4,11,8⟩) case8Inverse608) (
  Nat.add (scale (mul3 a b c ⟨6,11,8⟩) case8Inverse609) (
  Nat.add (scale (mul3 a b c ⟨8,11,8⟩) case8Inverse610) (
  Nat.add (scale (mul3 a b c ⟨0,13,8⟩) case8Inverse611) (
  Nat.add (scale (mul3 a b c ⟨2,13,8⟩) case8Inverse612) (
  Nat.add (scale (mul3 a b c ⟨4,13,8⟩) case8Inverse613) (
  Nat.add (scale (mul3 a b c ⟨6,13,8⟩) case8Inverse614) (
  Nat.add (scale (mul3 a b c ⟨0,1,9⟩) case8Inverse615) (
  Nat.add (scale (mul3 a b c ⟨2,1,9⟩) case8Inverse616) (
  Nat.add (scale (mul3 a b c ⟨4,1,9⟩) case8Inverse617) (
  Nat.add (scale (mul3 a b c ⟨6,1,9⟩) case8Inverse618) (
  Nat.add (scale (mul3 a b c ⟨8,1,9⟩) case8Inverse619) (
  Nat.add (scale (mul3 a b c ⟨10,1,9⟩) case8Inverse620) (
  Nat.add (scale (mul3 a b c ⟨12,1,9⟩) case8Inverse621) (
  Nat.add (scale (mul3 a b c ⟨14,1,9⟩) case8Inverse622) (
  Nat.add (scale (mul3 a b c ⟨16,1,9⟩) case8Inverse623) (
    case8Dot624 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case8Dot528 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨6,7,7⟩) case8Inverse528) (
  Nat.add (scale (mul3 a b c ⟨8,7,7⟩) case8Inverse529) (
  Nat.add (scale (mul3 a b c ⟨10,7,7⟩) case8Inverse530) (
  Nat.add (scale (mul3 a b c ⟨12,7,7⟩) case8Inverse531) (
  Nat.add (scale (mul3 a b c ⟨14,7,7⟩) case8Inverse532) (
  Nat.add (scale (mul3 a b c ⟨16,7,7⟩) case8Inverse533) (
  Nat.add (scale (mul3 a b c ⟨0,9,7⟩) case8Inverse534) (
  Nat.add (scale (mul3 a b c ⟨2,9,7⟩) case8Inverse535) (
  Nat.add (scale (mul3 a b c ⟨4,9,7⟩) case8Inverse536) (
  Nat.add (scale (mul3 a b c ⟨6,9,7⟩) case8Inverse537) (
  Nat.add (scale (mul3 a b c ⟨8,9,7⟩) case8Inverse538) (
  Nat.add (scale (mul3 a b c ⟨10,9,7⟩) case8Inverse539) (
  Nat.add (scale (mul3 a b c ⟨12,9,7⟩) case8Inverse540) (
  Nat.add (scale (mul3 a b c ⟨0,11,7⟩) case8Inverse541) (
  Nat.add (scale (mul3 a b c ⟨2,11,7⟩) case8Inverse542) (
  Nat.add (scale (mul3 a b c ⟨4,11,7⟩) case8Inverse543) (
  Nat.add (scale (mul3 a b c ⟨6,11,7⟩) case8Inverse544) (
  Nat.add (scale (mul3 a b c ⟨8,11,7⟩) case8Inverse545) (
  Nat.add (scale (mul3 a b c ⟨10,11,7⟩) case8Inverse546) (
  Nat.add (scale (mul3 a b c ⟨0,13,7⟩) case8Inverse547) (
  Nat.add (scale (mul3 a b c ⟨2,13,7⟩) case8Inverse548) (
  Nat.add (scale (mul3 a b c ⟨4,13,7⟩) case8Inverse549) (
  Nat.add (scale (mul3 a b c ⟨6,13,7⟩) case8Inverse550) (
  Nat.add (scale (mul3 a b c ⟨0,1,8⟩) case8Inverse551) (
  Nat.add (scale (mul3 a b c ⟨2,1,8⟩) case8Inverse552) (
  Nat.add (scale (mul3 a b c ⟨4,1,8⟩) case8Inverse553) (
  Nat.add (scale (mul3 a b c ⟨6,1,8⟩) case8Inverse554) (
  Nat.add (scale (mul3 a b c ⟨8,1,8⟩) case8Inverse555) (
  Nat.add (scale (mul3 a b c ⟨10,1,8⟩) case8Inverse556) (
  Nat.add (scale (mul3 a b c ⟨12,1,8⟩) case8Inverse557) (
  Nat.add (scale (mul3 a b c ⟨14,1,8⟩) case8Inverse558) (
  Nat.add (scale (mul3 a b c ⟨16,1,8⟩) case8Inverse559) (
  Nat.add (scale (mul3 a b c ⟨18,1,8⟩) case8Inverse560) (
  Nat.add (scale (mul3 a b c ⟨20,1,8⟩) case8Inverse561) (
  Nat.add (scale (mul3 a b c ⟨22,1,8⟩) case8Inverse562) (
  Nat.add (scale (mul3 a b c ⟨24,1,8⟩) case8Inverse563) (
  Nat.add (scale (mul3 a b c ⟨26,1,8⟩) case8Inverse564) (
  Nat.add (scale (mul3 a b c ⟨28,1,8⟩) case8Inverse565) (
  Nat.add (scale (mul3 a b c ⟨0,3,8⟩) case8Inverse566) (
  Nat.add (scale (mul3 a b c ⟨2,3,8⟩) case8Inverse567) (
  Nat.add (scale (mul3 a b c ⟨4,3,8⟩) case8Inverse568) (
  Nat.add (scale (mul3 a b c ⟨6,3,8⟩) case8Inverse569) (
  Nat.add (scale (mul3 a b c ⟨8,3,8⟩) case8Inverse570) (
  Nat.add (scale (mul3 a b c ⟨10,3,8⟩) case8Inverse571) (
  Nat.add (scale (mul3 a b c ⟨12,3,8⟩) case8Inverse572) (
  Nat.add (scale (mul3 a b c ⟨14,3,8⟩) case8Inverse573) (
  Nat.add (scale (mul3 a b c ⟨16,3,8⟩) case8Inverse574) (
  Nat.add (scale (mul3 a b c ⟨18,3,8⟩) case8Inverse575) (
    case8Dot576 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case8Dot480 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨8,11,6⟩) case8Inverse480) (
  Nat.add (scale (mul3 a b c ⟨10,11,6⟩) case8Inverse481) (
  Nat.add (scale (mul3 a b c ⟨0,13,6⟩) case8Inverse482) (
  Nat.add (scale (mul3 a b c ⟨2,13,6⟩) case8Inverse483) (
  Nat.add (scale (mul3 a b c ⟨4,13,6⟩) case8Inverse484) (
  Nat.add (scale (mul3 a b c ⟨6,13,6⟩) case8Inverse485) (
  Nat.add (scale (mul3 a b c ⟨0,1,7⟩) case8Inverse486) (
  Nat.add (scale (mul3 a b c ⟨2,1,7⟩) case8Inverse487) (
  Nat.add (scale (mul3 a b c ⟨4,1,7⟩) case8Inverse488) (
  Nat.add (scale (mul3 a b c ⟨6,1,7⟩) case8Inverse489) (
  Nat.add (scale (mul3 a b c ⟨8,1,7⟩) case8Inverse490) (
  Nat.add (scale (mul3 a b c ⟨10,1,7⟩) case8Inverse491) (
  Nat.add (scale (mul3 a b c ⟨12,1,7⟩) case8Inverse492) (
  Nat.add (scale (mul3 a b c ⟨14,1,7⟩) case8Inverse493) (
  Nat.add (scale (mul3 a b c ⟨16,1,7⟩) case8Inverse494) (
  Nat.add (scale (mul3 a b c ⟨18,1,7⟩) case8Inverse495) (
  Nat.add (scale (mul3 a b c ⟨20,1,7⟩) case8Inverse496) (
  Nat.add (scale (mul3 a b c ⟨22,1,7⟩) case8Inverse497) (
  Nat.add (scale (mul3 a b c ⟨24,1,7⟩) case8Inverse498) (
  Nat.add (scale (mul3 a b c ⟨26,1,7⟩) case8Inverse499) (
  Nat.add (scale (mul3 a b c ⟨28,1,7⟩) case8Inverse500) (
  Nat.add (scale (mul3 a b c ⟨0,3,7⟩) case8Inverse501) (
  Nat.add (scale (mul3 a b c ⟨2,3,7⟩) case8Inverse502) (
  Nat.add (scale (mul3 a b c ⟨4,3,7⟩) case8Inverse503) (
  Nat.add (scale (mul3 a b c ⟨6,3,7⟩) case8Inverse504) (
  Nat.add (scale (mul3 a b c ⟨8,3,7⟩) case8Inverse505) (
  Nat.add (scale (mul3 a b c ⟨10,3,7⟩) case8Inverse506) (
  Nat.add (scale (mul3 a b c ⟨12,3,7⟩) case8Inverse507) (
  Nat.add (scale (mul3 a b c ⟨14,3,7⟩) case8Inverse508) (
  Nat.add (scale (mul3 a b c ⟨16,3,7⟩) case8Inverse509) (
  Nat.add (scale (mul3 a b c ⟨18,3,7⟩) case8Inverse510) (
  Nat.add (scale (mul3 a b c ⟨20,3,7⟩) case8Inverse511) (
  Nat.add (scale (mul3 a b c ⟨22,3,7⟩) case8Inverse512) (
  Nat.add (scale (mul3 a b c ⟨24,3,7⟩) case8Inverse513) (
  Nat.add (scale (mul3 a b c ⟨0,5,7⟩) case8Inverse514) (
  Nat.add (scale (mul3 a b c ⟨2,5,7⟩) case8Inverse515) (
  Nat.add (scale (mul3 a b c ⟨4,5,7⟩) case8Inverse516) (
  Nat.add (scale (mul3 a b c ⟨6,5,7⟩) case8Inverse517) (
  Nat.add (scale (mul3 a b c ⟨8,5,7⟩) case8Inverse518) (
  Nat.add (scale (mul3 a b c ⟨10,5,7⟩) case8Inverse519) (
  Nat.add (scale (mul3 a b c ⟨12,5,7⟩) case8Inverse520) (
  Nat.add (scale (mul3 a b c ⟨14,5,7⟩) case8Inverse521) (
  Nat.add (scale (mul3 a b c ⟨16,5,7⟩) case8Inverse522) (
  Nat.add (scale (mul3 a b c ⟨18,5,7⟩) case8Inverse523) (
  Nat.add (scale (mul3 a b c ⟨20,5,7⟩) case8Inverse524) (
  Nat.add (scale (mul3 a b c ⟨0,7,7⟩) case8Inverse525) (
  Nat.add (scale (mul3 a b c ⟨2,7,7⟩) case8Inverse526) (
  Nat.add (scale (mul3 a b c ⟨4,7,7⟩) case8Inverse527) (
    case8Dot528 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case8Dot432 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨24,1,6⟩) case8Inverse432) (
  Nat.add (scale (mul3 a b c ⟨26,1,6⟩) case8Inverse433) (
  Nat.add (scale (mul3 a b c ⟨28,1,6⟩) case8Inverse434) (
  Nat.add (scale (mul3 a b c ⟨0,3,6⟩) case8Inverse435) (
  Nat.add (scale (mul3 a b c ⟨2,3,6⟩) case8Inverse436) (
  Nat.add (scale (mul3 a b c ⟨4,3,6⟩) case8Inverse437) (
  Nat.add (scale (mul3 a b c ⟨6,3,6⟩) case8Inverse438) (
  Nat.add (scale (mul3 a b c ⟨8,3,6⟩) case8Inverse439) (
  Nat.add (scale (mul3 a b c ⟨10,3,6⟩) case8Inverse440) (
  Nat.add (scale (mul3 a b c ⟨12,3,6⟩) case8Inverse441) (
  Nat.add (scale (mul3 a b c ⟨14,3,6⟩) case8Inverse442) (
  Nat.add (scale (mul3 a b c ⟨16,3,6⟩) case8Inverse443) (
  Nat.add (scale (mul3 a b c ⟨18,3,6⟩) case8Inverse444) (
  Nat.add (scale (mul3 a b c ⟨20,3,6⟩) case8Inverse445) (
  Nat.add (scale (mul3 a b c ⟨22,3,6⟩) case8Inverse446) (
  Nat.add (scale (mul3 a b c ⟨24,3,6⟩) case8Inverse447) (
  Nat.add (scale (mul3 a b c ⟨0,5,6⟩) case8Inverse448) (
  Nat.add (scale (mul3 a b c ⟨2,5,6⟩) case8Inverse449) (
  Nat.add (scale (mul3 a b c ⟨4,5,6⟩) case8Inverse450) (
  Nat.add (scale (mul3 a b c ⟨6,5,6⟩) case8Inverse451) (
  Nat.add (scale (mul3 a b c ⟨8,5,6⟩) case8Inverse452) (
  Nat.add (scale (mul3 a b c ⟨10,5,6⟩) case8Inverse453) (
  Nat.add (scale (mul3 a b c ⟨12,5,6⟩) case8Inverse454) (
  Nat.add (scale (mul3 a b c ⟨14,5,6⟩) case8Inverse455) (
  Nat.add (scale (mul3 a b c ⟨16,5,6⟩) case8Inverse456) (
  Nat.add (scale (mul3 a b c ⟨18,5,6⟩) case8Inverse457) (
  Nat.add (scale (mul3 a b c ⟨20,5,6⟩) case8Inverse458) (
  Nat.add (scale (mul3 a b c ⟨0,7,6⟩) case8Inverse459) (
  Nat.add (scale (mul3 a b c ⟨2,7,6⟩) case8Inverse460) (
  Nat.add (scale (mul3 a b c ⟨4,7,6⟩) case8Inverse461) (
  Nat.add (scale (mul3 a b c ⟨6,7,6⟩) case8Inverse462) (
  Nat.add (scale (mul3 a b c ⟨8,7,6⟩) case8Inverse463) (
  Nat.add (scale (mul3 a b c ⟨10,7,6⟩) case8Inverse464) (
  Nat.add (scale (mul3 a b c ⟨12,7,6⟩) case8Inverse465) (
  Nat.add (scale (mul3 a b c ⟨14,7,6⟩) case8Inverse466) (
  Nat.add (scale (mul3 a b c ⟨16,7,6⟩) case8Inverse467) (
  Nat.add (scale (mul3 a b c ⟨0,9,6⟩) case8Inverse468) (
  Nat.add (scale (mul3 a b c ⟨2,9,6⟩) case8Inverse469) (
  Nat.add (scale (mul3 a b c ⟨4,9,6⟩) case8Inverse470) (
  Nat.add (scale (mul3 a b c ⟨6,9,6⟩) case8Inverse471) (
  Nat.add (scale (mul3 a b c ⟨8,9,6⟩) case8Inverse472) (
  Nat.add (scale (mul3 a b c ⟨10,9,6⟩) case8Inverse473) (
  Nat.add (scale (mul3 a b c ⟨12,9,6⟩) case8Inverse474) (
  Nat.add (scale (mul3 a b c ⟨14,9,6⟩) case8Inverse475) (
  Nat.add (scale (mul3 a b c ⟨0,11,6⟩) case8Inverse476) (
  Nat.add (scale (mul3 a b c ⟨2,11,6⟩) case8Inverse477) (
  Nat.add (scale (mul3 a b c ⟨4,11,6⟩) case8Inverse478) (
  Nat.add (scale (mul3 a b c ⟨6,11,6⟩) case8Inverse479) (
    case8Dot480 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case8Dot384 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨6,5,5⟩) case8Inverse384) (
  Nat.add (scale (mul3 a b c ⟨8,5,5⟩) case8Inverse385) (
  Nat.add (scale (mul3 a b c ⟨10,5,5⟩) case8Inverse386) (
  Nat.add (scale (mul3 a b c ⟨12,5,5⟩) case8Inverse387) (
  Nat.add (scale (mul3 a b c ⟨14,5,5⟩) case8Inverse388) (
  Nat.add (scale (mul3 a b c ⟨16,5,5⟩) case8Inverse389) (
  Nat.add (scale (mul3 a b c ⟨18,5,5⟩) case8Inverse390) (
  Nat.add (scale (mul3 a b c ⟨20,5,5⟩) case8Inverse391) (
  Nat.add (scale (mul3 a b c ⟨0,7,5⟩) case8Inverse392) (
  Nat.add (scale (mul3 a b c ⟨2,7,5⟩) case8Inverse393) (
  Nat.add (scale (mul3 a b c ⟨4,7,5⟩) case8Inverse394) (
  Nat.add (scale (mul3 a b c ⟨6,7,5⟩) case8Inverse395) (
  Nat.add (scale (mul3 a b c ⟨8,7,5⟩) case8Inverse396) (
  Nat.add (scale (mul3 a b c ⟨10,7,5⟩) case8Inverse397) (
  Nat.add (scale (mul3 a b c ⟨12,7,5⟩) case8Inverse398) (
  Nat.add (scale (mul3 a b c ⟨14,7,5⟩) case8Inverse399) (
  Nat.add (scale (mul3 a b c ⟨16,7,5⟩) case8Inverse400) (
  Nat.add (scale (mul3 a b c ⟨18,7,5⟩) case8Inverse401) (
  Nat.add (scale (mul3 a b c ⟨0,9,5⟩) case8Inverse402) (
  Nat.add (scale (mul3 a b c ⟨2,9,5⟩) case8Inverse403) (
  Nat.add (scale (mul3 a b c ⟨4,9,5⟩) case8Inverse404) (
  Nat.add (scale (mul3 a b c ⟨6,9,5⟩) case8Inverse405) (
  Nat.add (scale (mul3 a b c ⟨8,9,5⟩) case8Inverse406) (
  Nat.add (scale (mul3 a b c ⟨10,9,5⟩) case8Inverse407) (
  Nat.add (scale (mul3 a b c ⟨12,9,5⟩) case8Inverse408) (
  Nat.add (scale (mul3 a b c ⟨14,9,5⟩) case8Inverse409) (
  Nat.add (scale (mul3 a b c ⟨0,11,5⟩) case8Inverse410) (
  Nat.add (scale (mul3 a b c ⟨2,11,5⟩) case8Inverse411) (
  Nat.add (scale (mul3 a b c ⟨4,11,5⟩) case8Inverse412) (
  Nat.add (scale (mul3 a b c ⟨6,11,5⟩) case8Inverse413) (
  Nat.add (scale (mul3 a b c ⟨8,11,5⟩) case8Inverse414) (
  Nat.add (scale (mul3 a b c ⟨10,11,5⟩) case8Inverse415) (
  Nat.add (scale (mul3 a b c ⟨0,13,5⟩) case8Inverse416) (
  Nat.add (scale (mul3 a b c ⟨2,13,5⟩) case8Inverse417) (
  Nat.add (scale (mul3 a b c ⟨4,13,5⟩) case8Inverse418) (
  Nat.add (scale (mul3 a b c ⟨6,13,5⟩) case8Inverse419) (
  Nat.add (scale (mul3 a b c ⟨0,1,6⟩) case8Inverse420) (
  Nat.add (scale (mul3 a b c ⟨2,1,6⟩) case8Inverse421) (
  Nat.add (scale (mul3 a b c ⟨4,1,6⟩) case8Inverse422) (
  Nat.add (scale (mul3 a b c ⟨6,1,6⟩) case8Inverse423) (
  Nat.add (scale (mul3 a b c ⟨8,1,6⟩) case8Inverse424) (
  Nat.add (scale (mul3 a b c ⟨10,1,6⟩) case8Inverse425) (
  Nat.add (scale (mul3 a b c ⟨12,1,6⟩) case8Inverse426) (
  Nat.add (scale (mul3 a b c ⟨14,1,6⟩) case8Inverse427) (
  Nat.add (scale (mul3 a b c ⟨16,1,6⟩) case8Inverse428) (
  Nat.add (scale (mul3 a b c ⟨18,1,6⟩) case8Inverse429) (
  Nat.add (scale (mul3 a b c ⟨20,1,6⟩) case8Inverse430) (
  Nat.add (scale (mul3 a b c ⟨22,1,6⟩) case8Inverse431) (
    case8Dot432 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case8Dot336 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨2,9,4⟩) case8Inverse336) (
  Nat.add (scale (mul3 a b c ⟨4,9,4⟩) case8Inverse337) (
  Nat.add (scale (mul3 a b c ⟨6,9,4⟩) case8Inverse338) (
  Nat.add (scale (mul3 a b c ⟨8,9,4⟩) case8Inverse339) (
  Nat.add (scale (mul3 a b c ⟨10,9,4⟩) case8Inverse340) (
  Nat.add (scale (mul3 a b c ⟨12,9,4⟩) case8Inverse341) (
  Nat.add (scale (mul3 a b c ⟨14,9,4⟩) case8Inverse342) (
  Nat.add (scale (mul3 a b c ⟨0,11,4⟩) case8Inverse343) (
  Nat.add (scale (mul3 a b c ⟨2,11,4⟩) case8Inverse344) (
  Nat.add (scale (mul3 a b c ⟨4,11,4⟩) case8Inverse345) (
  Nat.add (scale (mul3 a b c ⟨6,11,4⟩) case8Inverse346) (
  Nat.add (scale (mul3 a b c ⟨8,11,4⟩) case8Inverse347) (
  Nat.add (scale (mul3 a b c ⟨10,11,4⟩) case8Inverse348) (
  Nat.add (scale (mul3 a b c ⟨0,13,4⟩) case8Inverse349) (
  Nat.add (scale (mul3 a b c ⟨2,13,4⟩) case8Inverse350) (
  Nat.add (scale (mul3 a b c ⟨4,13,4⟩) case8Inverse351) (
  Nat.add (scale (mul3 a b c ⟨6,13,4⟩) case8Inverse352) (
  Nat.add (scale (mul3 a b c ⟨0,1,5⟩) case8Inverse353) (
  Nat.add (scale (mul3 a b c ⟨2,1,5⟩) case8Inverse354) (
  Nat.add (scale (mul3 a b c ⟨4,1,5⟩) case8Inverse355) (
  Nat.add (scale (mul3 a b c ⟨6,1,5⟩) case8Inverse356) (
  Nat.add (scale (mul3 a b c ⟨8,1,5⟩) case8Inverse357) (
  Nat.add (scale (mul3 a b c ⟨10,1,5⟩) case8Inverse358) (
  Nat.add (scale (mul3 a b c ⟨12,1,5⟩) case8Inverse359) (
  Nat.add (scale (mul3 a b c ⟨14,1,5⟩) case8Inverse360) (
  Nat.add (scale (mul3 a b c ⟨16,1,5⟩) case8Inverse361) (
  Nat.add (scale (mul3 a b c ⟨18,1,5⟩) case8Inverse362) (
  Nat.add (scale (mul3 a b c ⟨20,1,5⟩) case8Inverse363) (
  Nat.add (scale (mul3 a b c ⟨22,1,5⟩) case8Inverse364) (
  Nat.add (scale (mul3 a b c ⟨24,1,5⟩) case8Inverse365) (
  Nat.add (scale (mul3 a b c ⟨26,1,5⟩) case8Inverse366) (
  Nat.add (scale (mul3 a b c ⟨28,1,5⟩) case8Inverse367) (
  Nat.add (scale (mul3 a b c ⟨0,3,5⟩) case8Inverse368) (
  Nat.add (scale (mul3 a b c ⟨2,3,5⟩) case8Inverse369) (
  Nat.add (scale (mul3 a b c ⟨4,3,5⟩) case8Inverse370) (
  Nat.add (scale (mul3 a b c ⟨6,3,5⟩) case8Inverse371) (
  Nat.add (scale (mul3 a b c ⟨8,3,5⟩) case8Inverse372) (
  Nat.add (scale (mul3 a b c ⟨10,3,5⟩) case8Inverse373) (
  Nat.add (scale (mul3 a b c ⟨12,3,5⟩) case8Inverse374) (
  Nat.add (scale (mul3 a b c ⟨14,3,5⟩) case8Inverse375) (
  Nat.add (scale (mul3 a b c ⟨16,3,5⟩) case8Inverse376) (
  Nat.add (scale (mul3 a b c ⟨18,3,5⟩) case8Inverse377) (
  Nat.add (scale (mul3 a b c ⟨20,3,5⟩) case8Inverse378) (
  Nat.add (scale (mul3 a b c ⟨22,3,5⟩) case8Inverse379) (
  Nat.add (scale (mul3 a b c ⟨24,3,5⟩) case8Inverse380) (
  Nat.add (scale (mul3 a b c ⟨0,5,5⟩) case8Inverse381) (
  Nat.add (scale (mul3 a b c ⟨2,5,5⟩) case8Inverse382) (
  Nat.add (scale (mul3 a b c ⟨4,5,5⟩) case8Inverse383) (
    case8Dot384 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case8Dot288 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨6,1,4⟩) case8Inverse288) (
  Nat.add (scale (mul3 a b c ⟨8,1,4⟩) case8Inverse289) (
  Nat.add (scale (mul3 a b c ⟨10,1,4⟩) case8Inverse290) (
  Nat.add (scale (mul3 a b c ⟨12,1,4⟩) case8Inverse291) (
  Nat.add (scale (mul3 a b c ⟨14,1,4⟩) case8Inverse292) (
  Nat.add (scale (mul3 a b c ⟨16,1,4⟩) case8Inverse293) (
  Nat.add (scale (mul3 a b c ⟨18,1,4⟩) case8Inverse294) (
  Nat.add (scale (mul3 a b c ⟨20,1,4⟩) case8Inverse295) (
  Nat.add (scale (mul3 a b c ⟨22,1,4⟩) case8Inverse296) (
  Nat.add (scale (mul3 a b c ⟨24,1,4⟩) case8Inverse297) (
  Nat.add (scale (mul3 a b c ⟨26,1,4⟩) case8Inverse298) (
  Nat.add (scale (mul3 a b c ⟨28,1,4⟩) case8Inverse299) (
  Nat.add (scale (mul3 a b c ⟨0,3,4⟩) case8Inverse300) (
  Nat.add (scale (mul3 a b c ⟨2,3,4⟩) case8Inverse301) (
  Nat.add (scale (mul3 a b c ⟨4,3,4⟩) case8Inverse302) (
  Nat.add (scale (mul3 a b c ⟨6,3,4⟩) case8Inverse303) (
  Nat.add (scale (mul3 a b c ⟨8,3,4⟩) case8Inverse304) (
  Nat.add (scale (mul3 a b c ⟨10,3,4⟩) case8Inverse305) (
  Nat.add (scale (mul3 a b c ⟨12,3,4⟩) case8Inverse306) (
  Nat.add (scale (mul3 a b c ⟨14,3,4⟩) case8Inverse307) (
  Nat.add (scale (mul3 a b c ⟨16,3,4⟩) case8Inverse308) (
  Nat.add (scale (mul3 a b c ⟨18,3,4⟩) case8Inverse309) (
  Nat.add (scale (mul3 a b c ⟨20,3,4⟩) case8Inverse310) (
  Nat.add (scale (mul3 a b c ⟨22,3,4⟩) case8Inverse311) (
  Nat.add (scale (mul3 a b c ⟨24,3,4⟩) case8Inverse312) (
  Nat.add (scale (mul3 a b c ⟨0,5,4⟩) case8Inverse313) (
  Nat.add (scale (mul3 a b c ⟨2,5,4⟩) case8Inverse314) (
  Nat.add (scale (mul3 a b c ⟨4,5,4⟩) case8Inverse315) (
  Nat.add (scale (mul3 a b c ⟨6,5,4⟩) case8Inverse316) (
  Nat.add (scale (mul3 a b c ⟨8,5,4⟩) case8Inverse317) (
  Nat.add (scale (mul3 a b c ⟨10,5,4⟩) case8Inverse318) (
  Nat.add (scale (mul3 a b c ⟨12,5,4⟩) case8Inverse319) (
  Nat.add (scale (mul3 a b c ⟨14,5,4⟩) case8Inverse320) (
  Nat.add (scale (mul3 a b c ⟨16,5,4⟩) case8Inverse321) (
  Nat.add (scale (mul3 a b c ⟨18,5,4⟩) case8Inverse322) (
  Nat.add (scale (mul3 a b c ⟨20,5,4⟩) case8Inverse323) (
  Nat.add (scale (mul3 a b c ⟨22,5,4⟩) case8Inverse324) (
  Nat.add (scale (mul3 a b c ⟨0,7,4⟩) case8Inverse325) (
  Nat.add (scale (mul3 a b c ⟨2,7,4⟩) case8Inverse326) (
  Nat.add (scale (mul3 a b c ⟨4,7,4⟩) case8Inverse327) (
  Nat.add (scale (mul3 a b c ⟨6,7,4⟩) case8Inverse328) (
  Nat.add (scale (mul3 a b c ⟨8,7,4⟩) case8Inverse329) (
  Nat.add (scale (mul3 a b c ⟨10,7,4⟩) case8Inverse330) (
  Nat.add (scale (mul3 a b c ⟨12,7,4⟩) case8Inverse331) (
  Nat.add (scale (mul3 a b c ⟨14,7,4⟩) case8Inverse332) (
  Nat.add (scale (mul3 a b c ⟨16,7,4⟩) case8Inverse333) (
  Nat.add (scale (mul3 a b c ⟨18,7,4⟩) case8Inverse334) (
  Nat.add (scale (mul3 a b c ⟨0,9,4⟩) case8Inverse335) (
    case8Dot336 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case8Dot240 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨18,3,3⟩) case8Inverse240) (
  Nat.add (scale (mul3 a b c ⟨20,3,3⟩) case8Inverse241) (
  Nat.add (scale (mul3 a b c ⟨22,3,3⟩) case8Inverse242) (
  Nat.add (scale (mul3 a b c ⟨24,3,3⟩) case8Inverse243) (
  Nat.add (scale (mul3 a b c ⟨26,3,3⟩) case8Inverse244) (
  Nat.add (scale (mul3 a b c ⟨0,5,3⟩) case8Inverse245) (
  Nat.add (scale (mul3 a b c ⟨2,5,3⟩) case8Inverse246) (
  Nat.add (scale (mul3 a b c ⟨4,5,3⟩) case8Inverse247) (
  Nat.add (scale (mul3 a b c ⟨6,5,3⟩) case8Inverse248) (
  Nat.add (scale (mul3 a b c ⟨8,5,3⟩) case8Inverse249) (
  Nat.add (scale (mul3 a b c ⟨10,5,3⟩) case8Inverse250) (
  Nat.add (scale (mul3 a b c ⟨12,5,3⟩) case8Inverse251) (
  Nat.add (scale (mul3 a b c ⟨14,5,3⟩) case8Inverse252) (
  Nat.add (scale (mul3 a b c ⟨16,5,3⟩) case8Inverse253) (
  Nat.add (scale (mul3 a b c ⟨18,5,3⟩) case8Inverse254) (
  Nat.add (scale (mul3 a b c ⟨20,5,3⟩) case8Inverse255) (
  Nat.add (scale (mul3 a b c ⟨22,5,3⟩) case8Inverse256) (
  Nat.add (scale (mul3 a b c ⟨0,7,3⟩) case8Inverse257) (
  Nat.add (scale (mul3 a b c ⟨2,7,3⟩) case8Inverse258) (
  Nat.add (scale (mul3 a b c ⟨4,7,3⟩) case8Inverse259) (
  Nat.add (scale (mul3 a b c ⟨6,7,3⟩) case8Inverse260) (
  Nat.add (scale (mul3 a b c ⟨8,7,3⟩) case8Inverse261) (
  Nat.add (scale (mul3 a b c ⟨10,7,3⟩) case8Inverse262) (
  Nat.add (scale (mul3 a b c ⟨12,7,3⟩) case8Inverse263) (
  Nat.add (scale (mul3 a b c ⟨14,7,3⟩) case8Inverse264) (
  Nat.add (scale (mul3 a b c ⟨16,7,3⟩) case8Inverse265) (
  Nat.add (scale (mul3 a b c ⟨18,7,3⟩) case8Inverse266) (
  Nat.add (scale (mul3 a b c ⟨0,9,3⟩) case8Inverse267) (
  Nat.add (scale (mul3 a b c ⟨2,9,3⟩) case8Inverse268) (
  Nat.add (scale (mul3 a b c ⟨4,9,3⟩) case8Inverse269) (
  Nat.add (scale (mul3 a b c ⟨6,9,3⟩) case8Inverse270) (
  Nat.add (scale (mul3 a b c ⟨8,9,3⟩) case8Inverse271) (
  Nat.add (scale (mul3 a b c ⟨10,9,3⟩) case8Inverse272) (
  Nat.add (scale (mul3 a b c ⟨12,9,3⟩) case8Inverse273) (
  Nat.add (scale (mul3 a b c ⟨14,9,3⟩) case8Inverse274) (
  Nat.add (scale (mul3 a b c ⟨0,11,3⟩) case8Inverse275) (
  Nat.add (scale (mul3 a b c ⟨2,11,3⟩) case8Inverse276) (
  Nat.add (scale (mul3 a b c ⟨4,11,3⟩) case8Inverse277) (
  Nat.add (scale (mul3 a b c ⟨6,11,3⟩) case8Inverse278) (
  Nat.add (scale (mul3 a b c ⟨8,11,3⟩) case8Inverse279) (
  Nat.add (scale (mul3 a b c ⟨10,11,3⟩) case8Inverse280) (
  Nat.add (scale (mul3 a b c ⟨0,13,3⟩) case8Inverse281) (
  Nat.add (scale (mul3 a b c ⟨2,13,3⟩) case8Inverse282) (
  Nat.add (scale (mul3 a b c ⟨4,13,3⟩) case8Inverse283) (
  Nat.add (scale (mul3 a b c ⟨6,13,3⟩) case8Inverse284) (
  Nat.add (scale (mul3 a b c ⟨0,1,4⟩) case8Inverse285) (
  Nat.add (scale (mul3 a b c ⟨2,1,4⟩) case8Inverse286) (
  Nat.add (scale (mul3 a b c ⟨4,1,4⟩) case8Inverse287) (
    case8Dot288 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case8Dot192 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨10,7,2⟩) case8Inverse192) (
  Nat.add (scale (mul3 a b c ⟨12,7,2⟩) case8Inverse193) (
  Nat.add (scale (mul3 a b c ⟨14,7,2⟩) case8Inverse194) (
  Nat.add (scale (mul3 a b c ⟨16,7,2⟩) case8Inverse195) (
  Nat.add (scale (mul3 a b c ⟨18,7,2⟩) case8Inverse196) (
  Nat.add (scale (mul3 a b c ⟨0,9,2⟩) case8Inverse197) (
  Nat.add (scale (mul3 a b c ⟨2,9,2⟩) case8Inverse198) (
  Nat.add (scale (mul3 a b c ⟨4,9,2⟩) case8Inverse199) (
  Nat.add (scale (mul3 a b c ⟨6,9,2⟩) case8Inverse200) (
  Nat.add (scale (mul3 a b c ⟨8,9,2⟩) case8Inverse201) (
  Nat.add (scale (mul3 a b c ⟨10,9,2⟩) case8Inverse202) (
  Nat.add (scale (mul3 a b c ⟨12,9,2⟩) case8Inverse203) (
  Nat.add (scale (mul3 a b c ⟨14,9,2⟩) case8Inverse204) (
  Nat.add (scale (mul3 a b c ⟨0,11,2⟩) case8Inverse205) (
  Nat.add (scale (mul3 a b c ⟨2,11,2⟩) case8Inverse206) (
  Nat.add (scale (mul3 a b c ⟨4,11,2⟩) case8Inverse207) (
  Nat.add (scale (mul3 a b c ⟨6,11,2⟩) case8Inverse208) (
  Nat.add (scale (mul3 a b c ⟨8,11,2⟩) case8Inverse209) (
  Nat.add (scale (mul3 a b c ⟨10,11,2⟩) case8Inverse210) (
  Nat.add (scale (mul3 a b c ⟨0,13,2⟩) case8Inverse211) (
  Nat.add (scale (mul3 a b c ⟨2,13,2⟩) case8Inverse212) (
  Nat.add (scale (mul3 a b c ⟨4,13,2⟩) case8Inverse213) (
  Nat.add (scale (mul3 a b c ⟨6,13,2⟩) case8Inverse214) (
  Nat.add (scale (mul3 a b c ⟨8,13,2⟩) case8Inverse215) (
  Nat.add (scale (mul3 a b c ⟨0,1,3⟩) case8Inverse216) (
  Nat.add (scale (mul3 a b c ⟨2,1,3⟩) case8Inverse217) (
  Nat.add (scale (mul3 a b c ⟨4,1,3⟩) case8Inverse218) (
  Nat.add (scale (mul3 a b c ⟨6,1,3⟩) case8Inverse219) (
  Nat.add (scale (mul3 a b c ⟨8,1,3⟩) case8Inverse220) (
  Nat.add (scale (mul3 a b c ⟨10,1,3⟩) case8Inverse221) (
  Nat.add (scale (mul3 a b c ⟨12,1,3⟩) case8Inverse222) (
  Nat.add (scale (mul3 a b c ⟨14,1,3⟩) case8Inverse223) (
  Nat.add (scale (mul3 a b c ⟨16,1,3⟩) case8Inverse224) (
  Nat.add (scale (mul3 a b c ⟨18,1,3⟩) case8Inverse225) (
  Nat.add (scale (mul3 a b c ⟨20,1,3⟩) case8Inverse226) (
  Nat.add (scale (mul3 a b c ⟨22,1,3⟩) case8Inverse227) (
  Nat.add (scale (mul3 a b c ⟨24,1,3⟩) case8Inverse228) (
  Nat.add (scale (mul3 a b c ⟨26,1,3⟩) case8Inverse229) (
  Nat.add (scale (mul3 a b c ⟨28,1,3⟩) case8Inverse230) (
  Nat.add (scale (mul3 a b c ⟨0,3,3⟩) case8Inverse231) (
  Nat.add (scale (mul3 a b c ⟨2,3,3⟩) case8Inverse232) (
  Nat.add (scale (mul3 a b c ⟨4,3,3⟩) case8Inverse233) (
  Nat.add (scale (mul3 a b c ⟨6,3,3⟩) case8Inverse234) (
  Nat.add (scale (mul3 a b c ⟨8,3,3⟩) case8Inverse235) (
  Nat.add (scale (mul3 a b c ⟨10,3,3⟩) case8Inverse236) (
  Nat.add (scale (mul3 a b c ⟨12,3,3⟩) case8Inverse237) (
  Nat.add (scale (mul3 a b c ⟨14,3,3⟩) case8Inverse238) (
  Nat.add (scale (mul3 a b c ⟨16,3,3⟩) case8Inverse239) (
    case8Dot240 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case8Dot144 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨8,13,1⟩) case8Inverse144) (
  Nat.add (scale (mul3 a b c ⟨0,1,2⟩) case8Inverse145) (
  Nat.add (scale (mul3 a b c ⟨2,1,2⟩) case8Inverse146) (
  Nat.add (scale (mul3 a b c ⟨4,1,2⟩) case8Inverse147) (
  Nat.add (scale (mul3 a b c ⟨6,1,2⟩) case8Inverse148) (
  Nat.add (scale (mul3 a b c ⟨8,1,2⟩) case8Inverse149) (
  Nat.add (scale (mul3 a b c ⟨10,1,2⟩) case8Inverse150) (
  Nat.add (scale (mul3 a b c ⟨12,1,2⟩) case8Inverse151) (
  Nat.add (scale (mul3 a b c ⟨14,1,2⟩) case8Inverse152) (
  Nat.add (scale (mul3 a b c ⟨16,1,2⟩) case8Inverse153) (
  Nat.add (scale (mul3 a b c ⟨18,1,2⟩) case8Inverse154) (
  Nat.add (scale (mul3 a b c ⟨20,1,2⟩) case8Inverse155) (
  Nat.add (scale (mul3 a b c ⟨22,1,2⟩) case8Inverse156) (
  Nat.add (scale (mul3 a b c ⟨24,1,2⟩) case8Inverse157) (
  Nat.add (scale (mul3 a b c ⟨26,1,2⟩) case8Inverse158) (
  Nat.add (scale (mul3 a b c ⟨28,1,2⟩) case8Inverse159) (
  Nat.add (scale (mul3 a b c ⟨30,1,2⟩) case8Inverse160) (
  Nat.add (scale (mul3 a b c ⟨0,3,2⟩) case8Inverse161) (
  Nat.add (scale (mul3 a b c ⟨2,3,2⟩) case8Inverse162) (
  Nat.add (scale (mul3 a b c ⟨4,3,2⟩) case8Inverse163) (
  Nat.add (scale (mul3 a b c ⟨6,3,2⟩) case8Inverse164) (
  Nat.add (scale (mul3 a b c ⟨8,3,2⟩) case8Inverse165) (
  Nat.add (scale (mul3 a b c ⟨10,3,2⟩) case8Inverse166) (
  Nat.add (scale (mul3 a b c ⟨12,3,2⟩) case8Inverse167) (
  Nat.add (scale (mul3 a b c ⟨14,3,2⟩) case8Inverse168) (
  Nat.add (scale (mul3 a b c ⟨16,3,2⟩) case8Inverse169) (
  Nat.add (scale (mul3 a b c ⟨18,3,2⟩) case8Inverse170) (
  Nat.add (scale (mul3 a b c ⟨20,3,2⟩) case8Inverse171) (
  Nat.add (scale (mul3 a b c ⟨22,3,2⟩) case8Inverse172) (
  Nat.add (scale (mul3 a b c ⟨24,3,2⟩) case8Inverse173) (
  Nat.add (scale (mul3 a b c ⟨26,3,2⟩) case8Inverse174) (
  Nat.add (scale (mul3 a b c ⟨0,5,2⟩) case8Inverse175) (
  Nat.add (scale (mul3 a b c ⟨2,5,2⟩) case8Inverse176) (
  Nat.add (scale (mul3 a b c ⟨4,5,2⟩) case8Inverse177) (
  Nat.add (scale (mul3 a b c ⟨6,5,2⟩) case8Inverse178) (
  Nat.add (scale (mul3 a b c ⟨8,5,2⟩) case8Inverse179) (
  Nat.add (scale (mul3 a b c ⟨10,5,2⟩) case8Inverse180) (
  Nat.add (scale (mul3 a b c ⟨12,5,2⟩) case8Inverse181) (
  Nat.add (scale (mul3 a b c ⟨14,5,2⟩) case8Inverse182) (
  Nat.add (scale (mul3 a b c ⟨16,5,2⟩) case8Inverse183) (
  Nat.add (scale (mul3 a b c ⟨18,5,2⟩) case8Inverse184) (
  Nat.add (scale (mul3 a b c ⟨20,5,2⟩) case8Inverse185) (
  Nat.add (scale (mul3 a b c ⟨22,5,2⟩) case8Inverse186) (
  Nat.add (scale (mul3 a b c ⟨0,7,2⟩) case8Inverse187) (
  Nat.add (scale (mul3 a b c ⟨2,7,2⟩) case8Inverse188) (
  Nat.add (scale (mul3 a b c ⟨4,7,2⟩) case8Inverse189) (
  Nat.add (scale (mul3 a b c ⟨6,7,2⟩) case8Inverse190) (
  Nat.add (scale (mul3 a b c ⟨8,7,2⟩) case8Inverse191) (
    case8Dot192 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case8Dot96 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨14,3,1⟩) case8Inverse96) (
  Nat.add (scale (mul3 a b c ⟨16,3,1⟩) case8Inverse97) (
  Nat.add (scale (mul3 a b c ⟨18,3,1⟩) case8Inverse98) (
  Nat.add (scale (mul3 a b c ⟨20,3,1⟩) case8Inverse99) (
  Nat.add (scale (mul3 a b c ⟨22,3,1⟩) case8Inverse100) (
  Nat.add (scale (mul3 a b c ⟨24,3,1⟩) case8Inverse101) (
  Nat.add (scale (mul3 a b c ⟨26,3,1⟩) case8Inverse102) (
  Nat.add (scale (mul3 a b c ⟨0,5,1⟩) case8Inverse103) (
  Nat.add (scale (mul3 a b c ⟨2,5,1⟩) case8Inverse104) (
  Nat.add (scale (mul3 a b c ⟨4,5,1⟩) case8Inverse105) (
  Nat.add (scale (mul3 a b c ⟨6,5,1⟩) case8Inverse106) (
  Nat.add (scale (mul3 a b c ⟨8,5,1⟩) case8Inverse107) (
  Nat.add (scale (mul3 a b c ⟨10,5,1⟩) case8Inverse108) (
  Nat.add (scale (mul3 a b c ⟨12,5,1⟩) case8Inverse109) (
  Nat.add (scale (mul3 a b c ⟨14,5,1⟩) case8Inverse110) (
  Nat.add (scale (mul3 a b c ⟨16,5,1⟩) case8Inverse111) (
  Nat.add (scale (mul3 a b c ⟨18,5,1⟩) case8Inverse112) (
  Nat.add (scale (mul3 a b c ⟨20,5,1⟩) case8Inverse113) (
  Nat.add (scale (mul3 a b c ⟨22,5,1⟩) case8Inverse114) (
  Nat.add (scale (mul3 a b c ⟨0,7,1⟩) case8Inverse115) (
  Nat.add (scale (mul3 a b c ⟨2,7,1⟩) case8Inverse116) (
  Nat.add (scale (mul3 a b c ⟨4,7,1⟩) case8Inverse117) (
  Nat.add (scale (mul3 a b c ⟨6,7,1⟩) case8Inverse118) (
  Nat.add (scale (mul3 a b c ⟨8,7,1⟩) case8Inverse119) (
  Nat.add (scale (mul3 a b c ⟨10,7,1⟩) case8Inverse120) (
  Nat.add (scale (mul3 a b c ⟨12,7,1⟩) case8Inverse121) (
  Nat.add (scale (mul3 a b c ⟨14,7,1⟩) case8Inverse122) (
  Nat.add (scale (mul3 a b c ⟨16,7,1⟩) case8Inverse123) (
  Nat.add (scale (mul3 a b c ⟨18,7,1⟩) case8Inverse124) (
  Nat.add (scale (mul3 a b c ⟨0,9,1⟩) case8Inverse125) (
  Nat.add (scale (mul3 a b c ⟨2,9,1⟩) case8Inverse126) (
  Nat.add (scale (mul3 a b c ⟨4,9,1⟩) case8Inverse127) (
  Nat.add (scale (mul3 a b c ⟨6,9,1⟩) case8Inverse128) (
  Nat.add (scale (mul3 a b c ⟨8,9,1⟩) case8Inverse129) (
  Nat.add (scale (mul3 a b c ⟨10,9,1⟩) case8Inverse130) (
  Nat.add (scale (mul3 a b c ⟨12,9,1⟩) case8Inverse131) (
  Nat.add (scale (mul3 a b c ⟨14,9,1⟩) case8Inverse132) (
  Nat.add (scale (mul3 a b c ⟨0,11,1⟩) case8Inverse133) (
  Nat.add (scale (mul3 a b c ⟨2,11,1⟩) case8Inverse134) (
  Nat.add (scale (mul3 a b c ⟨4,11,1⟩) case8Inverse135) (
  Nat.add (scale (mul3 a b c ⟨6,11,1⟩) case8Inverse136) (
  Nat.add (scale (mul3 a b c ⟨8,11,1⟩) case8Inverse137) (
  Nat.add (scale (mul3 a b c ⟨10,11,1⟩) case8Inverse138) (
  Nat.add (scale (mul3 a b c ⟨12,11,1⟩) case8Inverse139) (
  Nat.add (scale (mul3 a b c ⟨0,13,1⟩) case8Inverse140) (
  Nat.add (scale (mul3 a b c ⟨2,13,1⟩) case8Inverse141) (
  Nat.add (scale (mul3 a b c ⟨4,13,1⟩) case8Inverse142) (
  Nat.add (scale (mul3 a b c ⟨6,13,1⟩) case8Inverse143) (
    case8Dot144 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case8Dot48 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨12,7,0⟩) case8Inverse48) (
  Nat.add (scale (mul3 a b c ⟨14,7,0⟩) case8Inverse49) (
  Nat.add (scale (mul3 a b c ⟨16,7,0⟩) case8Inverse50) (
  Nat.add (scale (mul3 a b c ⟨18,7,0⟩) case8Inverse51) (
  Nat.add (scale (mul3 a b c ⟨0,9,0⟩) case8Inverse52) (
  Nat.add (scale (mul3 a b c ⟨2,9,0⟩) case8Inverse53) (
  Nat.add (scale (mul3 a b c ⟨4,9,0⟩) case8Inverse54) (
  Nat.add (scale (mul3 a b c ⟨6,9,0⟩) case8Inverse55) (
  Nat.add (scale (mul3 a b c ⟨8,9,0⟩) case8Inverse56) (
  Nat.add (scale (mul3 a b c ⟨10,9,0⟩) case8Inverse57) (
  Nat.add (scale (mul3 a b c ⟨12,9,0⟩) case8Inverse58) (
  Nat.add (scale (mul3 a b c ⟨14,9,0⟩) case8Inverse59) (
  Nat.add (scale (mul3 a b c ⟨16,9,0⟩) case8Inverse60) (
  Nat.add (scale (mul3 a b c ⟨0,11,0⟩) case8Inverse61) (
  Nat.add (scale (mul3 a b c ⟨2,11,0⟩) case8Inverse62) (
  Nat.add (scale (mul3 a b c ⟨4,11,0⟩) case8Inverse63) (
  Nat.add (scale (mul3 a b c ⟨6,11,0⟩) case8Inverse64) (
  Nat.add (scale (mul3 a b c ⟨8,11,0⟩) case8Inverse65) (
  Nat.add (scale (mul3 a b c ⟨10,11,0⟩) case8Inverse66) (
  Nat.add (scale (mul3 a b c ⟨12,11,0⟩) case8Inverse67) (
  Nat.add (scale (mul3 a b c ⟨0,13,0⟩) case8Inverse68) (
  Nat.add (scale (mul3 a b c ⟨2,13,0⟩) case8Inverse69) (
  Nat.add (scale (mul3 a b c ⟨4,13,0⟩) case8Inverse70) (
  Nat.add (scale (mul3 a b c ⟨6,13,0⟩) case8Inverse71) (
  Nat.add (scale (mul3 a b c ⟨8,13,0⟩) case8Inverse72) (
  Nat.add (scale (mul3 a b c ⟨0,1,1⟩) case8Inverse73) (
  Nat.add (scale (mul3 a b c ⟨2,1,1⟩) case8Inverse74) (
  Nat.add (scale (mul3 a b c ⟨4,1,1⟩) case8Inverse75) (
  Nat.add (scale (mul3 a b c ⟨6,1,1⟩) case8Inverse76) (
  Nat.add (scale (mul3 a b c ⟨8,1,1⟩) case8Inverse77) (
  Nat.add (scale (mul3 a b c ⟨10,1,1⟩) case8Inverse78) (
  Nat.add (scale (mul3 a b c ⟨12,1,1⟩) case8Inverse79) (
  Nat.add (scale (mul3 a b c ⟨14,1,1⟩) case8Inverse80) (
  Nat.add (scale (mul3 a b c ⟨16,1,1⟩) case8Inverse81) (
  Nat.add (scale (mul3 a b c ⟨18,1,1⟩) case8Inverse82) (
  Nat.add (scale (mul3 a b c ⟨20,1,1⟩) case8Inverse83) (
  Nat.add (scale (mul3 a b c ⟨22,1,1⟩) case8Inverse84) (
  Nat.add (scale (mul3 a b c ⟨24,1,1⟩) case8Inverse85) (
  Nat.add (scale (mul3 a b c ⟨26,1,1⟩) case8Inverse86) (
  Nat.add (scale (mul3 a b c ⟨28,1,1⟩) case8Inverse87) (
  Nat.add (scale (mul3 a b c ⟨30,1,1⟩) case8Inverse88) (
  Nat.add (scale (mul3 a b c ⟨0,3,1⟩) case8Inverse89) (
  Nat.add (scale (mul3 a b c ⟨2,3,1⟩) case8Inverse90) (
  Nat.add (scale (mul3 a b c ⟨4,3,1⟩) case8Inverse91) (
  Nat.add (scale (mul3 a b c ⟨6,3,1⟩) case8Inverse92) (
  Nat.add (scale (mul3 a b c ⟨8,3,1⟩) case8Inverse93) (
  Nat.add (scale (mul3 a b c ⟨10,3,1⟩) case8Inverse94) (
  Nat.add (scale (mul3 a b c ⟨12,3,1⟩) case8Inverse95) (
    case8Dot96 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case8Dot0 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨0,1,0⟩) case8Inverse0) (
  Nat.add (scale (mul3 a b c ⟨2,1,0⟩) case8Inverse1) (
  Nat.add (scale (mul3 a b c ⟨4,1,0⟩) case8Inverse2) (
  Nat.add (scale (mul3 a b c ⟨6,1,0⟩) case8Inverse3) (
  Nat.add (scale (mul3 a b c ⟨8,1,0⟩) case8Inverse4) (
  Nat.add (scale (mul3 a b c ⟨10,1,0⟩) case8Inverse5) (
  Nat.add (scale (mul3 a b c ⟨12,1,0⟩) case8Inverse6) (
  Nat.add (scale (mul3 a b c ⟨14,1,0⟩) case8Inverse7) (
  Nat.add (scale (mul3 a b c ⟨16,1,0⟩) case8Inverse8) (
  Nat.add (scale (mul3 a b c ⟨18,1,0⟩) case8Inverse9) (
  Nat.add (scale (mul3 a b c ⟨20,1,0⟩) case8Inverse10) (
  Nat.add (scale (mul3 a b c ⟨22,1,0⟩) case8Inverse11) (
  Nat.add (scale (mul3 a b c ⟨24,1,0⟩) case8Inverse12) (
  Nat.add (scale (mul3 a b c ⟨26,1,0⟩) case8Inverse13) (
  Nat.add (scale (mul3 a b c ⟨28,1,0⟩) case8Inverse14) (
  Nat.add (scale (mul3 a b c ⟨30,1,0⟩) case8Inverse15) (
  Nat.add (scale (mul3 a b c ⟨0,3,0⟩) case8Inverse16) (
  Nat.add (scale (mul3 a b c ⟨2,3,0⟩) case8Inverse17) (
  Nat.add (scale (mul3 a b c ⟨4,3,0⟩) case8Inverse18) (
  Nat.add (scale (mul3 a b c ⟨6,3,0⟩) case8Inverse19) (
  Nat.add (scale (mul3 a b c ⟨8,3,0⟩) case8Inverse20) (
  Nat.add (scale (mul3 a b c ⟨10,3,0⟩) case8Inverse21) (
  Nat.add (scale (mul3 a b c ⟨12,3,0⟩) case8Inverse22) (
  Nat.add (scale (mul3 a b c ⟨14,3,0⟩) case8Inverse23) (
  Nat.add (scale (mul3 a b c ⟨16,3,0⟩) case8Inverse24) (
  Nat.add (scale (mul3 a b c ⟨18,3,0⟩) case8Inverse25) (
  Nat.add (scale (mul3 a b c ⟨20,3,0⟩) case8Inverse26) (
  Nat.add (scale (mul3 a b c ⟨22,3,0⟩) case8Inverse27) (
  Nat.add (scale (mul3 a b c ⟨24,3,0⟩) case8Inverse28) (
  Nat.add (scale (mul3 a b c ⟨26,3,0⟩) case8Inverse29) (
  Nat.add (scale (mul3 a b c ⟨0,5,0⟩) case8Inverse30) (
  Nat.add (scale (mul3 a b c ⟨2,5,0⟩) case8Inverse31) (
  Nat.add (scale (mul3 a b c ⟨4,5,0⟩) case8Inverse32) (
  Nat.add (scale (mul3 a b c ⟨6,5,0⟩) case8Inverse33) (
  Nat.add (scale (mul3 a b c ⟨8,5,0⟩) case8Inverse34) (
  Nat.add (scale (mul3 a b c ⟨10,5,0⟩) case8Inverse35) (
  Nat.add (scale (mul3 a b c ⟨12,5,0⟩) case8Inverse36) (
  Nat.add (scale (mul3 a b c ⟨14,5,0⟩) case8Inverse37) (
  Nat.add (scale (mul3 a b c ⟨16,5,0⟩) case8Inverse38) (
  Nat.add (scale (mul3 a b c ⟨18,5,0⟩) case8Inverse39) (
  Nat.add (scale (mul3 a b c ⟨20,5,0⟩) case8Inverse40) (
  Nat.add (scale (mul3 a b c ⟨22,5,0⟩) case8Inverse41) (
  Nat.add (scale (mul3 a b c ⟨0,7,0⟩) case8Inverse42) (
  Nat.add (scale (mul3 a b c ⟨2,7,0⟩) case8Inverse43) (
  Nat.add (scale (mul3 a b c ⟨4,7,0⟩) case8Inverse44) (
  Nat.add (scale (mul3 a b c ⟨6,7,0⟩) case8Inverse45) (
  Nat.add (scale (mul3 a b c ⟨8,7,0⟩) case8Inverse46) (
  Nat.add (scale (mul3 a b c ⟨10,7,0⟩) case8Inverse47) (
    case8Dot48 a b c))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem case8Dot_eq (a b c : ℕ) :
    dot a b c case8PivLow case8NPacked = case8Dot0 a b c := by rfl

theorem case8PivFits : case8PivLow.all fits = true := by decide +kernel

theorem case8InverseBounds : case8NPacked.all (bound 1286) = true := by decide +kernel

theorem case8Product {i : ℕ} {r : RowSpec53}
    (he : product 1286 i (case8Dot0 (table 64 (U r)) (table 32 (V 6 r)) (table 32 (S 20 r))) = true) :
    checkLimbsB 32 4294967296 1009 1286 i 0
      (spComb 0 (case8PivLow.map (entryMod53 1009 20 6 r)) case8NPacked) = true := by
  apply product_dot case8PivFits
  rwa [case8Dot_eq]


open Packed53

theorem case8BatchSplit {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

theorem case8ProductAt {start len : ℕ} {ys : List RowSpec53}
    (h : (case8Rows.drop start).take len = ys)
    (j : ℕ) (hj : j < len) (r : RowSpec53)
    (hr : ys.getD j ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩ = r)
    {a b e : ℕ}
    (hu : table 64 (U r) = a)
    (hv : table 32 (V 6 r) = b)
    (hs : table 32 (S 20 r) = e)
    (he : product 1286 (start + j) (case8Dot0 a b e) = true) :
    checkLimbsB 32 4294967296 1009 1286 (start + j) 0
      (spComb 0 (case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD (start + j) ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))) case8NPacked) = true := by
  apply case8Product
  rw [← h, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj, List.getElem?_drop,
      ← List.getD_eq_getElem?_getD] at hr
  rw [hr, hu, hv, hs]
  exact he

set_option maxRecDepth 5000 in
theorem case8Segment0 : (case8Rows.drop 0).take 160 = case8Rows_p0 := by rfl
set_option maxRecDepth 5000 in
theorem case8Segment1 : (case8Rows.drop 160).take 160 = case8Rows_p1 := by rfl
set_option maxRecDepth 5000 in
theorem case8Segment2 : (case8Rows.drop 320).take 160 = case8Rows_p2 := by rfl
set_option maxRecDepth 5000 in
theorem case8Segment3 : (case8Rows.drop 480).take 160 = case8Rows_p3 := by rfl
set_option maxRecDepth 5000 in
theorem case8Segment4 : (case8Rows.drop 640).take 160 = case8Rows_p4 := by rfl
set_option maxRecDepth 5000 in
theorem case8Segment5 : (case8Rows.drop 800).take 160 = case8Rows_p5 := by rfl
set_option maxRecDepth 5000 in
theorem case8Segment6 : (case8Rows.drop 960).take 160 = case8Rows_p6 := by rfl
set_option maxRecDepth 5000 in
theorem case8Segment7 : (case8Rows.drop 1120).take 160 = case8Rows_p7 := by rfl
set_option maxRecDepth 5000 in
theorem case8Segment8 : (case8Rows.drop 1280).take 6 = case8Rows_p8 := by rfl
theorem case8Factor0_0 : table 64 (U ⟨0, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x1 := by decide +kernel
theorem case8Factor1_0 : table 32 (V 6 ⟨0, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x401 := by decide +kernel
theorem case8Factor2_0 : table 32 (S 20 ⟨0, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x1 := by decide +kernel
theorem case8Factor2_1 : table 32 (S 20 ⟨0, 0, 0, false, 0, 0, 0, 1, 1⟩) = 0x400 := by decide +kernel
theorem case8Factor2_2 : table 32 (S 20 ⟨0, 0, 0, false, 0, 0, 0, 1, 2⟩) = 0x100000 := by decide +kernel
theorem case8Factor2_3 : table 32 (S 20 ⟨0, 0, 0, false, 0, 0, 0, 1, 3⟩) = 0x40000000 := by decide +kernel
theorem case8Factor2_4 : table 32 (S 20 ⟨0, 0, 0, false, 0, 0, 0, 1, 4⟩) = 0x10000000000 := by decide +kernel
theorem case8Factor2_5 : table 32 (S 20 ⟨0, 0, 0, false, 0, 0, 0, 1, 5⟩) = 0x4000000000000 := by decide +kernel
theorem case8Factor2_6 : table 32 (S 20 ⟨0, 0, 0, false, 0, 0, 0, 1, 6⟩) = 0x1000000000000000 := by decide +kernel
theorem case8Factor2_7 : table 32 (S 20 ⟨0, 0, 0, false, 0, 0, 0, 1, 7⟩) = 0x400000000000000000 := by decide +kernel
theorem case8Factor2_8 : table 32 (S 20 ⟨0, 0, 0, false, 0, 0, 0, 1, 8⟩) = 0x100000000000000000000 := by decide +kernel
theorem case8Factor2_9 : table 32 (S 20 ⟨0, 0, 0, false, 0, 0, 0, 1, 9⟩) = 0x40000000000000000000000 := by decide +kernel
theorem case8Factor2_10 : table 32 (S 20 ⟨0, 0, 0, false, 0, 0, 0, 1, 10⟩) = 0x10000000000000000000000000 := by decide +kernel
theorem case8Factor2_11 : table 32 (S 20 ⟨0, 0, 0, false, 0, 0, 0, 1, 11⟩) = 0x4000000000000000000000000000 := by decide +kernel
theorem case8Factor2_12 : table 32 (S 20 ⟨0, 0, 0, false, 0, 0, 0, 1, 12⟩) = 0x1000000000000000000000000000000 := by decide +kernel
theorem case8Factor2_13 : table 32 (S 20 ⟨0, 0, 0, false, 0, 0, 0, 1, 13⟩) = 0x400000000000000000000000000000000 := by decide +kernel
theorem case8Factor2_14 : table 32 (S 20 ⟨0, 0, 0, false, 0, 0, 0, 1, 14⟩) = 0x100000000000000000000000000000000000 := by decide +kernel
theorem case8Factor2_15 : table 32 (S 20 ⟨0, 0, 0, false, 0, 0, 0, 1, 15⟩) = 0x40000000000000000000000000000000000000 := by decide +kernel
theorem case8Factor2_16 : table 32 (S 20 ⟨0, 0, 0, false, 0, 0, 0, 1, 16⟩) = 0x10000000000000000000000000000000000000000 := by decide +kernel
theorem case8Factor2_17 : table 32 (S 20 ⟨0, 0, 0, false, 0, 0, 0, 1, 17⟩) = 0x4000000000000000000000000000000000000000000 := by decide +kernel
theorem case8Factor2_18 : table 32 (S 20 ⟨0, 0, 0, false, 0, 0, 0, 1, 18⟩) = 0x1000000000000000000000000000000000000000000000 := by decide +kernel
theorem case8Factor2_19 : table 32 (S 20 ⟨0, 0, 0, false, 0, 0, 0, 1, 19⟩) = 0x400000000000000000000000000000000000000000000000 := by decide +kernel
theorem case8Factor2_20 : table 32 (S 20 ⟨0, 0, 0, false, 0, 0, 0, 1, 20⟩) = 0x100000000000000000000000000000000000000000000000000 := by decide +kernel
theorem case8Factor1_21 : table 32 (V 6 ⟨0, 0, 1, false, 1, 1, -16, 1, 0⟩) = 0x100401806 := by decide +kernel
theorem case8Factor2_21 : table 32 (S 20 ⟨0, 0, 1, false, 1, 1, -16, 1, 0⟩) = 0xdaa40f36f762a5ed36ffe08465d96329dafe5d80f65fa95d9438cafe9d7fe6a3dc43c0ed500f8401 := by decide +kernel
theorem case8Factor2_22 : table 32 (S 20 ⟨0, 0, 1, false, 1, 1, -16, 1, 1⟩) = 0xaffaacdbae36b0d0116b9649c621391d58e76a7183d3a33ec2e510d69139f629cbf301c03d100400 := by decide +kernel
theorem case8Factor2_23 : table 32 (S 20 ⟨0, 0, 1, false, 1, 1, -16, 1, 2⟩) = 0x674de87819ef834fb895c4514bf0a1bc8e6c10b4545b88a5c3f3c52e238d501126660ff040100000 := by decide +kernel
theorem case8Factor2_24 : table 32 (S 20 ⟨0, 0, 1, false, 1, 1, -16, 1, 3⟩) = 0x4517790a15753d78e4e218b7e1d93ec425402dc42db83987699f693b16054bf3287bb10040000000 := by decide +kernel
theorem case8Factor2_25 : table 32 (S 20 ⟨0, 0, 1, false, 1, 1, -16, 1, 4⟩) = 0x9f12b924f9524a7e324c962892737dcb62ae42d81726a8df8689d03e3e5ee7f2de84010000000000 := by decide +kernel
theorem case8Factor2_26 : table 32 (S 20 ⟨0, 0, 1, false, 1, 1, -16, 1, 5⟩) = 0xa0de39f4e4af11ae6b5e5a851500e1485caa4ebad34af846cd5c32dde6a452f91004000000000000 := by decide +kernel
theorem case8Factor2_27 : table 32 (S 20 ⟨0, 0, 1, false, 1, 1, -16, 1, 6⟩) = 0xf589e1764041278e15b7cbf4546e731a7c84a38cebb820a2e0f6b2901469e0401000000000000000 := by decide +kernel
theorem case8Factor2_28 : table 32 (S 20 ⟨0, 0, 1, false, 1, 1, -16, 1, 7⟩) = 0xf733f1401fb12f0afde8931c9da12c2c6690afe89cc507d989f5f6821f7100400000000000000000 := by decide +kernel
theorem case8Factor2_29 : table 32 (S 20 ⟨0, 0, 1, false, 1, 2, -32, 1, 0⟩) = 0xdda9ac7dc0f8e38b8e40f7dbac98a41e518bb163931683c418bd25f718aff315cda0e18440ff4401 := by decide +kernel
theorem case8Factor2_30 : table 32 (S 20 ⟨0, 0, 1, false, 2, 1, -8, 1, 0⟩) = 0xc4d18f3a7b4ad55931afcf60fcc418fba77c919471abc6844a3cd5c7363d8bf2d8443c7c440fa401 := by decide +kernel
theorem case8Factor2_31 : table 32 (S 20 ⟨0, 0, 1, false, 2, 1, -8, 1, 1⟩) = 0x983c83f52c1f899ab6d5037357e3b5de95acb8c966b19f0b82c863e1c1b4a18934b3d3303e100400 := by decide +kernel
theorem case8Factor2_32 : table 32 (S 20 ⟨0, 0, 1, false, 2, 1, -8, 1, 2⟩) = 0xdbb004eaf38a3417989cd85f35ef3c4110730cfd63aa8c630220a30ee63602b84e9980f640100000 := by decide +kernel
theorem case8Factor2_33 : table 32 (S 20 ⟨0, 0, 1, true, 1, 1, 8, 1, 0⟩) = 0x3791808e7bb1955695af2d20f3001800e77335948aebc9404abf95c8923d70b2d7803c8004002001 := by decide +kernel
theorem case8Factor2_34 : table 32 (S 20 ⟨0, 0, 1, true, 1, 1, 8, 1, 1⟩) = 0x980293f6c51fb58ab51c034bc7e03cdea97cbb28668d8f086fc85b31c23da1b5e4b01e3001000400 := by decide +kernel
theorem case8Factor2_35 : table 32 (S 20 ⟨0, 0, 1, true, 1, 1, 8, 1, 2⟩) = 0x20f00adef37274182c9c241f39db3cbb507cb8fd98ea836702dbe300e236f9f8412d800600100000 := by decide +kernel
theorem case8Factor2_36 : table 32 (S 20 ⟨0, 0, 1, true, 1, 1, 8, 1, 3⟩) = 0xda780e33866cb4148c8f1fa48bbe6df8750be6385d554a19e9b120bac68614896a00200040000000 := by decide +kernel
theorem case8Factor2_37 : table 32 (S 20 ⟨0, 0, 1, true, 1, 1, 8, 1, 4⟩) = 0xdeaf4f780bcf97a226f452e57f7ba1fa786631e3428f35206a2c4d1ed4a4bffc00a0010000000000 := by decide +kernel
theorem case8Factor2_38 : table 32 (S 20 ⟨0, 0, 1, true, 1, 1, 8, 1, 5⟩) = 0xd577fd9e643846bbc57a21140a87d1fb80dd0c2cb6539dc4df40b797c5a453c30004000000000000 := by decide +kernel
theorem case8Factor2_39 : table 32 (S 20 ⟨0, 0, 1, true, 2, 1, 4, 1, 0⟩) = 0x18018019fa9dd9a97d941970eaf0af4a04a82d7f5705744a3de10e1cb7c03c03c03d001001001001 := by decide +kernel
theorem case8Factor1_40 : table 32 (V 6 ⟨0, 0, 2, false, 1, 1, -16, 1, 0⟩) = 0x40100501403c0f := by decide +kernel
theorem case8Factor2_53 : table 32 (S 20 ⟨0, 0, 2, true, 1, 1, 8, 1, 6⟩) = 0x6913feb029f68ec8da108ab12e07e7dc9e7737a7459764ee04c55ec9db0f0e001000000000000000 := by decide +kernel
theorem case8Factor2_55 : table 32 (S 20 ⟨0, 0, 2, true, 2, 1, 4, 1, 1⟩) = 0xba0b489203f528702996d0509a236b6354d7260b4a32960ac67243a8e38f6905a43d000c00800400 := by decide +kernel
theorem case8Factor1_56 : table 32 (V 6 ⟨0, 0, 3, false, 1, 1, -16, 1, 0⟩) = 0x10040100400a02805014 := by decide +kernel
theorem case8Factor2_67 : table 32 (S 20 ⟨0, 0, 3, true, 1, 1, 8, 1, 7⟩) = 0xad1a94eb959bb25271caf9691f4df6726f1874cb5c676a7b089d7844784000400000000000000000 := by decide +kernel
theorem case8Factor2_68 : table 32 (S 20 ⟨0, 0, 3, true, 1, 2, 16, 1, 0⟩) = 0x21e40092f799e5e292ff1bc469ed63d29af16980061fa66994c38af1297f15e3d387c00f10004001 := by decide +kernel
theorem case8Factor2_71 : table 32 (S 20 ⟨0, 0, 3, true, 2, 1, 4, 1, 2⟩) = 0xc1094e365b2788207b938344198fafa044de495e81aac90ed44ff368e29f4ef2da00600300100000 := by decide +kernel
theorem case8Factor1_72 : table 32 (V 6 ⟨0, 0, 4, false, 1, 1, -16, 1, 0⟩) = 0x40100300c0180600a02803c0f := by decide +kernel
theorem case8Factor2_82 : table 32 (S 20 ⟨0, 0, 4, true, 1, 1, 8, 1, 8⟩) = 0xbf2a12ac9fce5fb2abcdfb9a68c67e647c50d6e2e869c3f1b7b775e1200100000000000000000000 := by decide +kernel
theorem case8Factor2_84 : table 32 (S 20 ⟨0, 0, 4, true, 1, 2, 16, 1, 1⟩) = 0xafc47cd843368e40128696755622b81d6637698083eb733d2fe52e4692b8f6155bf0f0c002000400 := by decide +kernel
theorem case8Factor2_85 : table 32 (S 20 ⟨0, 0, 4, true, 1, 2, 16, 1, 2⟩) = 0x950de74c190cc3400c95381143d4a13fce63b4b4a81b8721c3088521a78dac5129620f0c00100000 := by decide +kernel
theorem case8Factor2_89 : table 32 (S 20 ⟨0, 0, 4, true, 2, 1, 4, 1, 3⟩) = 0x2e009c4322285048c8a428b0d88f8ece1b79f848626acc3d0bf9224fb348de10f280100040000000 := by decide +kernel
theorem case8Factor1_90 : table 32 (V 6 ⟨0, 0, 5, true, 1, 1, 8, 1, 0⟩) = 0x3c0f80200300c0100400501401806 := by decide +kernel
theorem case8Factor2_99 : table 32 (S 20 ⟨0, 0, 5, true, 1, 1, 8, 1, 9⟩) = 0x2f23a2c3758017be37e99d81acc30bc906a60452c258882a817b4500040000000000000000000000 := by decide +kernel
theorem case8Factor2_103 : table 32 (S 20 ⟨0, 0, 5, true, 1, 2, 16, 1, 3⟩) = 0x4527a909dc7501a8e70f188731dab3c419d02e2d2d86e984889f55eb15ec4bcbf878400040000000 := by decide +kernel
theorem case8Factor2_104 : table 32 (S 20 ⟨0, 0, 5, true, 1, 2, 16, 1, 4⟩) = 0x5d52b6a0f9aa0a71964c66689d577d3122a186d8e566a6eb867290318a5e14b2d140010000000000 := by decide +kernel
theorem case8Factor2_109 : table 32 (S 20 ⟨0, 0, 5, true, 2, 1, 4, 1, 4⟩) = 0x50b4342476baa72043ccb0de63b454ce3554ca3388cda1bfca7c9ecdc6ff378f0050010000000000 := by decide +kernel
theorem case8Factor1_110 : table 32 (V 6 ⟨0, 0, 6, false, 0, 0, 0, 1, 0⟩) = 0xf03c03c0f4010010040040100100400401 := by decide +kernel
theorem case8Factor0_131 : table 64 (U ⟨0, 2, 0, false, 1, 1, -16, 1, 0⟩) = 0x100000 := by decide +kernel
theorem case8Factor2_140 : table 32 (S 20 ⟨0, 2, 0, false, 1, 2, -32, 1, 1⟩) = 0x74afbdd2693242b44a41132436859244d5bf794758d5b4e3e89bdf88dac9688bb1d0620b7b100400 := by decide +kernel
theorem case8Factor2_141 : table 32 (S 20 ⟨0, 2, 0, false, 1, 2, -32, 1, 2⟩) = 0x37c8f5cb1c13217a3b90192272e6dcc1b4640736140a66fac7bcb2caba972595c3d45ae440100000 := by decide +kernel
theorem case8Factor2_207 : table 32 (S 20 ⟨0, 2, 6, true, 1, 3, 24, 1, 0⟩) = 0x3cba71467a99d942e52e6c7d9fc02a3f9af0f1fbe21766d35b3daff12ba05dd8a97738b0e4006001 := by decide +kernel
theorem case8Factor0_210 : table 64 (U ⟨0, 4, 0, false, 1, 1, -16, 1, 0⟩) = 0x10000000000 := by decide +kernel
theorem case8Factor0_255 : table 64 (U ⟨0, 6, 0, false, 1, 1, -16, 1, 0⟩) = 0x1000000000000000 := by decide +kernel
theorem case8Factor0_277 : table 64 (U ⟨0, 8, 0, false, 1, 1, -16, 1, 0⟩) = 0x100000000000000000000 := by decide +kernel
theorem case8Factor0_285 : table 64 (U ⟨0, 10, 6, true, 1, 1, 8, 1, 0⟩) = 0x10000000000000000000000000 := by decide +kernel
theorem case8Factor0_286 : table 64 (U ⟨1, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 := by decide +kernel
theorem case8Factor2_308 : table 32 (S 20 ⟨1, 0, 1, false, 1, 1, 24, 1, 1⟩) = 0xb759c38043ccb0679d2e727dbdc8231d44788d528d432113a65b6e4463d6b925b1532ab3c3000400 := by decide +kernel
theorem case8Factor2_309 : table 32 (S 20 ⟨1, 0, 1, false, 1, 1, 24, 1, 2⟩) = 0x5314d74d6159d15bb1b7bd26dda0a12ab77d5de45dddc044ac089875ffae954fc01dad1200100000 := by decide +kernel
theorem case8Factor2_310 : table 32 (S 20 ⟨1, 0, 1, false, 1, 1, 24, 1, 3⟩) = 0x67a7a0c69476efd49febb56a51db1de34550d3df5aaf066488be65cca2479300eb2c600040000000 := by decide +kernel
theorem case8Factor2_311 : table 32 (S 20 ⟨1, 0, 1, false, 1, 1, 24, 1, 4⟩) = 0x5d768bb52a5cd9474d3a1b689e25fda40ea6b1b7c8b9f6e909a30028aca7846381e0010000000000 := by decide +kernel
theorem case8Factor2_312 : table 32 (S 20 ⟨1, 0, 1, false, 1, 1, 24, 1, 5⟩) = 0xbf5ca1ca99c072e8c6d55abbbe7e5e1494a143b8bef42ac56266065e28f1f9490004000000000000 := by decide +kernel
theorem case8Factor2_313 : table 32 (S 20 ⟨1, 0, 1, false, 1, 1, 24, 1, 6⟩) = 0x323a04f829f19d289b7c897419fb2090f055d6110fa7bff30045f5d8be12a001000000000000000 := by decide +kernel
theorem case8Factor2_314 : table 32 (S 20 ⟨1, 0, 1, false, 1, 1, 24, 1, 7⟩) = 0x36a926560e9237aafc0be9a64cd0f736f728e40968a0d12b7e7cc548b0c000400000000000000000 := by decide +kernel
theorem case8Factor2_315 : table 32 (S 20 ⟨1, 0, 1, false, 1, 2, 48, 1, 0⟩) = 0xea9e2f46a003acb1e1fb712568bd7150d182b97e0cbc8d74514f5968adc5907e82f44398d1e0c001 := by decide +kernel
theorem case8Factor2_316 : table 32 (S 20 ⟨1, 0, 1, false, 2, 1, 12, 1, 0⟩) = 0x3c7b152dc0b1b8412efb792c9a20367f67776674b5689f4df634a0a8917e321619aa2cb3c9003001 := by decide +kernel
theorem case8Factor2_317 : table 32 (S 20 ⟨1, 0, 1, false, 2, 1, 12, 1, 1⟩) = 0x8b51dd2c5153ade46053fc821f45ade9ba929f5a3a4d761f6ae5b366e4f716a9beb5a6c01800400 := by decide +kernel
theorem case8Factor2_318 : table 32 (S 20 ⟨1, 0, 1, false, 2, 1, 12, 1, 2⟩) = 0x88c8fadca716f02e44217996eec73c28ce5b5cbbdd9153b092dbc2522723d990c1ff600900100000 := by decide +kernel
theorem case8Factor2_319 : table 32 (S 20 ⟨1, 0, 1, true, 1, 1, -12, 1, 0⟩) = 0xc03b1a99c04af84e9afb836c95a4367d2778627447289079f6c7e0a7357eca56161e2c48890f9401 := by decide +kernel
theorem case8Factor2_320 : table 32 (S 20 ⟨1, 0, 1, true, 1, 1, -12, 1, 1⟩) = 0x88a0dd12c15044e45ec3ff6f1f797dea37929fca39a4761fbae63e66da271548be8976c3d900400 := by decide +kernel
theorem case8Factor2_321 : table 32 (S 20 ⟨1, 0, 1, true, 1, 1, -12, 1, 2⟩) = 0x7388f4e8a7e5b021802182d6e1033cd38e5468bb1ed15c149220825da32322d0cdcb60f340100000 := by decide +kernel
theorem case8Factor2_322 : table 32 (S 20 ⟨1, 0, 1, true, 1, 1, -12, 1, 3⟩) = 0xc9471435f0db34044c94c5085bbe531a6ab60e905e0f4f2608760d861ec3486f36bfc10040000000 := by decide +kernel
theorem case8Factor2_323 : table 32 (S 20 ⟨1, 0, 1, true, 1, 1, -12, 1, 4⟩) = 0x1ddf88e44e8ed12e76b4022575760df38e4c09efe4f65aa597949d9d0a420f08eed4010000000000 := by decide +kernel
theorem case8Factor2_324 : table 32 (S 20 ⟨1, 0, 1, true, 1, 1, -12, 1, 5⟩) = 0xe2583d630810f066c5ba2107b2ef65416f2a8b8e936b83ec0d9f6936cc60fbba9004000000000000 := by decide +kernel
theorem case8Factor2_325 : table 32 (S 20 ⟨1, 0, 1, true, 2, 1, -6, 1, 0⟩) = 0x82c517aef75ebb280ef3b2c31282868d44a513bb025f7bd42afab4a312808d8f24a11fc6424fac01 := by decide +kernel
theorem case8Factor2_339 : table 32 (S 20 ⟨1, 0, 2, true, 1, 1, -12, 1, 6⟩) = 0x798f40ce897221328210f400d81f66b080438382b6f9ad950907ed5243ede7401000000000000000 := by decide +kernel
theorem case8Factor2_341 : table 32 (S 20 ⟨1, 0, 2, true, 2, 1, -6, 1, 1⟩) = 0x7b65ccd9ee4f511b24071d9ed704c96371316c90789fc88b9d2d7b7b2decab6ff6a8911b3e500400 := by decide +kernel
theorem case8Factor2_353 : table 32 (S 20 ⟨1, 0, 3, true, 1, 1, -12, 1, 7⟩) = 0x7e28beff2fdfd322701f52dde9436026e404cf263dad957396d4dee22f9100400000000000000000 := by decide +kernel
theorem case8Factor2_354 : table 32 (S 20 ⟨1, 0, 3, true, 1, 2, -24, 1, 0⟩) = 0xbffa7e827a62994ce12e903d90042abcdafed5fb1a5768f75bbeeffe9fa09e98a653384ba40f6401 := by decide +kernel
theorem case8Factor2_357 : table 32 (S 20 ⟨1, 0, 3, true, 2, 1, -6, 1, 2⟩) = 0x464de19192268bc941971e387957afe5b3335f3dc3f1b73c4daca24312d22890dd8cd8f7c0100000 := by decide +kernel
theorem case8Factor2_368 : table 32 (S 20 ⟨1, 0, 4, true, 1, 1, -12, 1, 8⟩) = 0xdcd3d8ba62451fb37fe11c66b3eb7c59fafef1ec79261b7f046adaae140100000000000000000000 := by decide +kernel
theorem case8Factor2_370 : table 32 (S 20 ⟨1, 0, 4, true, 1, 2, -24, 1, 1⟩) = 0xb7655383aecc8eb79ec372416dcbce1d7aa88e9f8d7bf1104b5b50d4601bb9196150c7b3fc100400 := by decide +kernel
theorem case8Factor2_371 : table 32 (S 20 ⟨1, 0, 4, true, 1, 2, -24, 1, 2⟩) = 0xa954d87961a2915415b73f66d224a1d1f77269e49e9dcf80acf3d879cbae670fcfa9adea40100000 := by decide +kernel
theorem case8Factor2_375 : table 32 (S 20 ⟨1, 0, 4, true, 2, 1, -6, 1, 3⟩) = 0x453e8d6c5caada6af7c0d955688c4223919f988ced1dfa7ae6a613d251b0f12d55a3d90040000000 := by decide +kernel
theorem case8Factor2_385 : table 32 (S 20 ⟨1, 0, 5, true, 1, 1, -12, 1, 9⟩) = 0x30f53630ba801a4653ceab5f3b800d317879459c01b27face9d67790040000000000000000000000 := by decide +kernel
theorem case8Factor2_389 : table 32 (S 20 ⟨1, 0, 5, true, 1, 2, -24, 1, 3⟩) = 0x679770c55d76cf449c06b554c1d8d4e379c0d0125a90166769be595ca1aa933e3b2f910040000000 := by decide +kernel
theorem case8Factor2_390 : table 32 (S 20 ⟨1, 0, 5, true, 1, 2, -24, 1, 4⟩) = 0x9f3684112a9f9948793ae12891a1fd584ea915b733f9f8dd0959402718a778238de4010000000000 := by decide +kernel
theorem case8Factor2_395 : table 32 (S 20 ⟨1, 0, 5, true, 2, 1, -6, 1, 4⟩) = 0xabf7da6ee951810eeca9715e6d4ec6909c794efd85d47e0bd71cd72f33978021cf4c010000000000 := by decide +kernel
theorem case8Factor0_417 : table 64 (U ⟨1, 1, 0, false, 1, 1, 24, 1, 0⟩) = 0xfafbe71ed0588ae9382a63f7d8763aabc289c667b1d31dd033d1e3e1c1d96f643b414323f3384c4aae8af7e4d153e1731f3682333ac4e84e0fe2c2698f69fc31682944b4780f700c0140200300400400 := by decide +kernel
theorem case8Factor2_425 : table 32 (S 20 ⟨1, 1, 0, false, 1, 1, 24, 1, 8⟩) = 0xc42fa2341a39607a67103d8ed4382b52413e1b4497a7aae0f49b2b73600100000000000000000000 := by decide +kernel
theorem case8Factor2_427 : table 32 (S 20 ⟨1, 1, 0, false, 1, 2, 48, 1, 1⟩) = 0xcc0314f5882185d8def69f4beab99644c696e32062bbb0b3096b9f90a644ec87d53daad686000400 := by decide +kernel
theorem case8Factor2_428 : table 32 (S 20 ⟨1, 1, 0, false, 1, 2, 48, 1, 2⟩) = 0x3fecf9ff63bbd3462a4529de338edc7b7a5ba87d971347fa323fccd942f5ebbed0e2c32400100000 := by decide +kernel
theorem case8Factor2_429 : table 32 (S 20 ⟨1, 1, 0, false, 1, 2, 48, 1, 3⟩) = 0xafd504d66bbcad421547a93e013e54d81b85d36384d6a1440b13e743f5ee51c70d28c00040000000 := by decide +kernel
theorem case8Factor0_522 : table 64 (U ⟨1, 2, 0, false, 1, 1, 24, 1, 0⟩) = 0xe53dcc0e12163c62f049d39e1f4ec502dea6d79898498a0d283a54e1bf3cae2336aa2cb1fbb350452fa007f28ea62392e4bad2a046885d62e3fb02247b19f50bdee55a58f30fa80f0140180180100000 := by decide +kernel
theorem case8Factor2_598 : table 32 (S 20 ⟨1, 2, 6, true, 1, 3, -36, 1, 0⟩) = 0xe5dfb11bb762bae23bb55497f9ea579d1aff2782e82f70fef3f0286e9fbb7e82a29e80bfd1ff3401 := by decide +kernel
theorem case8Factor0_601 : table 64 (U ⟨1, 3, 0, false, 1, 1, 24, 1, 0⟩) = 0x8e31f03aefd13b05ea91669d5bca0f40b7d3929706dba6503667e21364c74015f74dcc5eed1bdd59918234333013102876aae86c7a2d17edcbcbbe5e0e73e3fa81d9ce152f0f8c0a00a0080040000000 := by decide +kernel
theorem case8Factor0_660 : table 64 (U ⟨1, 4, 0, false, 1, 1, 24, 1, 0⟩) = 0x380d9979b0c9db4076b7a1c592b14786f404b944a366219e110e6fd44a1e23f8936d807ef869026c04fe9d9e14393e2b6e11ca431b12cfdf7590d4e493b79cda53d9d43fb46f4603c028010000000000 := by decide +kernel
theorem case8Factor0_705 : table 64 (U ⟨1, 5, 0, false, 1, 1, 24, 1, 0⟩) = 0xe5b579d65be2ee4d724bf4dbda049dccbea5780dac620b546283779cb087fb43269012412b00e2d7588b5a6042e83d09cc319d522c8221d0fe6f476fa2779869dc4cfe9fbdc01500c004000000000000 := by decide +kernel
theorem case8Factor0_737 : table 64 (U ⟨1, 6, 0, false, 1, 1, 24, 1, 0⟩) = 0x6470e917e689b9206ed9dd2d488abb6f4e2ecdd3e08b1b7f372567f68a86516821be27a2bde74f6fbfd254fe77592bb091f26de43629adc9b91f4431b1797ade66a494da807003801000000000000000 := by decide +kernel
theorem case8Factor0_759 : table 64 (U ⟨1, 7, 0, false, 1, 1, 24, 1, 0⟩) = 0xf6065c0586e8600bac0910cb0ce2370f5a63c988bd31a85968989ea092c0ad81a739cce4bcb3f0bfb44d67119f859a630560737b6459ad4f0ce1dc23a817dd50773afc02401000400000000000000000 := by decide +kernel
theorem case8Factor0_773 : table 64 (U ⟨1, 8, 0, false, 1, 1, 24, 1, 0⟩) = 0x6849e31d99bb66fecdd53260557f85693f05fdf4dc62401d48d90bd915bb5eea99984d1583ee4b62906ae1d75c28d7716d7673504fa3163b608b054f541e2ce3594dcb40480100000000000000000000 := by decide +kernel
theorem case8Factor0_781 : table 64 (U ⟨1, 9, 0, false, 1, 1, 24, 1, 0⟩) = 0x185daa0a6dec4a19a242ad4585d6e9a6d4e783e70ed049de90e1d65e04e3e947ebf5582061acd5e272586a058b1d17723b7d363db7cb5f4e591d650574df1556ef370140040000000000000000000000 := by decide +kernel
theorem case8Factor0_785 : table 64 (U ⟨1, 10, 6, true, 1, 1, -12, 1, 0⟩) = 0x2855cd7a71d4558da68c790c66874d1657ef01e5355e1e988b9cc879d2c1dff790fb64da8a82cb5932392a047b7f23bb3f9a586b418672a5482237b53c77143908058010000000000000000000000000 := by decide +kernel
theorem case8Factor0_786 : table 64 (U ⟨2, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x8708747a4024024026f76ea6765a5ea40a40a6ff6f06f4604682a7b66d635574ab2daf5a05a83d8018018019fa9dd9a97d941970eaf0af4a04a82d7f5705744a3de10e1cb7c03c03c03d001001001001 := by decide +kernel
theorem case8Factor2_807 : table 32 (S 20 ⟨2, 0, 1, false, 1, 1, -96, 1, 0⟩) = 0xf60f282fb7640a4b27a0a5d93af11f7ae67e31c5360fa97f38910245ebaeca9b10183f27487e4401 := by decide +kernel
theorem case8Factor2_808 : table 32 (S 20 ⟨2, 0, 1, false, 1, 1, -96, 1, 1⟩) = 0x6de2b5406562178fab092f109f5ae3928c89f9adb4daa9bb8a632f1659aa010244ee746573100400 := by decide +kernel
theorem case8Factor2_809 : table 32 (S 20 ⟨2, 0, 1, false, 1, 1, -96, 1, 2⟩) = 0x6becf01bb07f961fcee836c83032fdeeb91cee32a13ed31669880ce30101fbb18c72ab440100000 := by decide +kernel
theorem case8Factor2_810 : table 32 (S 20 ⟨2, 0, 1, false, 1, 1, -96, 1, 3⟩) = 0x9b607e5fc22f9ac9f8a4bb98fa537f0aab27a380914ef339a60b1500c1502ec71556710040000000 := by decide +kernel
theorem case8Factor2_811 : table 32 (S 20 ⟨2, 0, 1, false, 1, 1, -96, 1, 4⟩) = 0xb9d4e68141d9c6f041d00625be4cd2bccb2c3532a12d1d8c84e7078bd17670807844010000000000 := by decide +kernel
theorem case8Factor2_812 : table 32 (S 20 ⟨2, 0, 1, false, 1, 1, -96, 1, 5⟩) = 0xd71dea2db6fad1d4b93d8abe7dcbea11d866cf522440688725421f7daed0cc5b1004000000000000 := by decide +kernel
theorem case8Factor2_813 : table 32 (S 20 ⟨2, 0, 1, false, 1, 1, -96, 1, 6⟩) = 0xc50e418fd5c2a7c780c64a8cf7823d389280dad303e578de10bc87111ef154401000000000000000 := by decide +kernel
theorem case8Factor2_814 : table 32 (S 20 ⟨2, 0, 1, false, 1, 1, -96, 1, 7⟩) = 0x48488df45548f968cd2d863a4b1ba65cd1bdeef3b0c7d652cc98aa6ce0f100400000000000000000 := by decide +kernel
theorem case8Factor2_815 : table 32 (S 20 ⟨2, 0, 1, false, 1, 2, -192, 1, 0⟩) = 0xbe9d5303f03de1ccc401be9d5303f03de1ccc401be9d5303f03de1ccc401be9d5303f03de1ccc401 := by decide +kernel
theorem case8Factor2_816 : table 32 (S 20 ⟨2, 0, 1, false, 2, 1, -48, 1, 0⟩) = 0x11de2082a0f8ecbde5fb8b65670971ab918d0d7eeffc825051ad196719c56c3e8cd0436391ef0401 := by decide +kernel
theorem case8Factor2_817 : table 32 (S 20 ⟨2, 0, 1, false, 2, 1, -48, 1, 1⟩) = 0xcc3c04f66921b948dcfb9f733aba5b44f886e0d1628360b0e86b9f80a5adecb7453e47d6b9100400 := by decide +kernel
theorem case8Factor2_818 : table 32 (S 20 ⟨2, 0, 1, false, 2, 1, -48, 1, 2⟩) = 0xbcacf5cb634093499e45d29e3c3adc813a541c7d655347ce32bc8cd686f510fedee6c3d840100000 := by decide +kernel
theorem case8Factor2_823 : table 32 (S 20 ⟨2, 0, 1, true, 1, 1, 48, 1, 4⟩) = 0x92b24b00e9d4d6845814a4fab1991c12299e386ad5714480edb388097e8e310fe3c0010000000000 := by decide +kernel
theorem case8Factor2_824 : table 32 (S 20 ⟨2, 0, 1, true, 1, 1, 48, 1, 5⟩) = 0xbacbcba946e9c2119152abcf7f7d207f4f9bf134568c9ccb94ddccd5cb97f0520004000000000000 := by decide +kernel
theorem case8Factor2_839 : table 32 (S 20 ⟨2, 0, 2, true, 1, 1, 48, 1, 6⟩) = 0x9eebfe1fe8a34610feda1abaffc00f47112320fafbce34befd883b9dabb154001000000000000000 := by decide +kernel
theorem case8Factor2_853 : table 32 (S 20 ⟨2, 0, 3, true, 1, 1, 48, 1, 7⟩) = 0xc9f4b3ee52398ea6f7aca208d0b57b05ce273e3c0da5eaf164e66a03398000400000000000000000 := by decide +kernel
theorem case8Factor2_854 : table 32 (S 20 ⟨2, 0, 3, true, 1, 2, 96, 1, 0⟩) = 0x64f279bb7984a44a3a0569934d51f81a67195c5c64fa64b386b4249dfae31db1fac3fd508718001 := by decide +kernel
theorem case8Factor2_868 : table 32 (S 20 ⟨2, 0, 4, true, 1, 1, 48, 1, 8⟩) = 0x9aab1df325084b967fa706d781c232c551db1c6cdd0d812b6de72fa6c00100000000000000000000 := by decide +kernel
theorem case8Factor2_870 : table 32 (S 20 ⟨2, 0, 4, true, 1, 2, 96, 1, 1⟩) = 0x6ddc65438c62279fa8e82f2e8f590e92b299fa44b4e479b8676310065a47013cd4ed7d654c000400 := by decide +kernel
theorem case8Factor2_871 : table 32 (S 20 ⟨2, 0, 4, true, 1, 2, 96, 1, 2⟩) = 0xf5fec0c5bbf4b96dc8ee792c8cc72f1dab9dfae3d253e2956663c0c19410dcfb17032a4800100000 := by decide +kernel
theorem case8Factor2_885 : table 32 (S 20 ⟨2, 0, 5, true, 1, 1, 48, 1, 9⟩) = 0x20e6bac1b78ad2e58c48101f2f3d98ea99d330025a003788df94de00040000000000000000000000 := by decide +kernel
theorem case8Factor2_889 : table 32 (S 20 ⟨2, 0, 5, true, 1, 2, 96, 1, 3⟩) = 0x9b5eae5c2f2fa459fb4dbba62a50720a93f7a0719170233a4b0b2a10c2a12ef80555800040000000 := by decide +kernel
theorem case8Factor2_890 : table 32 (S 20 ⟨2, 0, 5, true, 1, 2, 96, 1, 4⟩) = 0x4294e945412286ff85d0f665b178d23f8b2391325b6d123884154783f5768bc07780010000000000 := by decide +kernel
theorem case8Factor0_917 : table 64 (U ⟨2, 1, 0, false, 1, 1, -96, 1, 0⟩) = 0x6c643cfa381aa0add618842dfd1f2f490203e87b2b3041ef020f86d6b60b89ba8cb3541eefd8d02dba0b489203f528702996d0509a236b6354d7260b4a32960ac67243a8e38f6905a43d000c00800400 := by decide +kernel
theorem case8Factor2_925 : table 32 (S 20 ⟨2, 1, 0, false, 1, 1, -96, 1, 8⟩) = 0x83e3e2da02cf0404da57275b7ab9a7888ef36595d86c3a4f93aa0152440100000000000000000000 := by decide +kernel
theorem case8Factor2_927 : table 32 (S 20 ⟨2, 1, 0, false, 1, 2, -192, 1, 1⟩) = 0x676cbf535e718350647eae4bcf73882aa4404454f569ef93b2dfc620242a4008ffb3dc98e7100400 := by decide +kernel
theorem case8Factor2_928 : table 32 (S 20 ⟨2, 1, 0, false, 1, 2, -192, 1, 2⟩) = 0x7a23e61d2e34d458d9242430a66eb374499b2b11f779617d4586c2d2f40ffb7e2710d56c40100000 := by decide +kernel
theorem case8Factor2_929 : table 32 (S 20 ⟨2, 1, 0, false, 1, 2, -192, 1, 3⟩) = 0x89b738d670e2e1513c8f3dfe4c8449f24f8132368a86b0fc8a296760b696f3b8858cf10040000000 := by decide +kernel
theorem case8Factor0_1022 : table 64 (U ⟨2, 2, 0, false, 1, 1, -96, 1, 0⟩) = 0x915f92ac99421b823692865c7e4611cc0c47ac5cf772b2b163cfba91ff8e169259ccc4c1dfb3bb25c1094e365b2788207b938344198fafa044de495e81aac90ed44ff368e29f4ef2da00600300100000 := by decide +kernel
theorem case8Factor2_1098 : table 32 (S 20 ⟨2, 2, 6, true, 1, 3, 144, 1, 0⟩) = 0x8e03c9379a9870e913d92a34a28382c2667b936aec5c0e12fbb24369de74a25f68297e5862c24001 := by decide +kernel
theorem case8Factor0_1101 : table 64 (U ⟨2, 3, 0, false, 1, 1, -96, 1, 0⟩) = 0x80dfb150eb3d6c462baf97922964124c710cfab1e991b462e2f6b01a64bfc3b6f0fcdbd9957c3df32e009c4322285048c8a428b0d88f8ece1b79f848626acc3d0bf9224fb348de10f280100040000000 := by decide +kernel
theorem case8Factor0_1160 : table 64 (U ⟨2, 4, 0, false, 1, 1, -96, 1, 0⟩) = 0xa7925ca6885869c8f59c72222b9faae4d1d1d06d0b8c1b7ef46fda8302f53d85e412ffb6c61535cf50b4342476baa72043ccb0de63b454ce3554ca3388cda1bfca7c9ecdc6ff378f0050010000000000 := by decide +kernel
theorem case8Factor0_1205 : table 64 (U ⟨2, 5, 0, false, 1, 1, -96, 1, 0⟩) = 0x73e236dcc83598772d08f0564a51b3de49741426fbec4bb9f7039928b7bfe9fc76b5a4a9e8ad13522124513eebbd51dce3cccdf4925d0d9aaba18888a386d7e184776f1f462d54018004000000000000 := by decide +kernel
theorem case8Factor0_1237 : table 64 (U ⟨2, 6, 0, false, 1, 1, -96, 1, 0⟩) = 0x308a4ac07af69917aa31e377f4dfd2c2c9df5fe17d6c13c5b7d7f6852f54b82bb8f0261716d9fec023d8b13f4ac2b70039095b77a6d42ad85260c6dfc24a72a3badb11b52dc007001000000000000000 := by decide +kernel
theorem case8Factor0_1259 : table 64 (U ⟨2, 7, 0, false, 1, 1, -96, 1, 0⟩) = 0x74d48e5fbc7c418610d1d08ed79b7645e17e07d91e75fa532cba3d1a69ca6cfaf56549cc16d6d3ae713032b45513c3480b339abad1f815c787ec22ff7d9500ab0db76699002000400000000000000000 := by decide +kernel
theorem case8Factor0_1273 : table 64 (U ⟨2, 8, 0, false, 1, 1, -96, 1, 0⟩) = 0x8d730b6cc42c71b58b193caf61112cbe935d7ad6e330006c38d17ce1349d6cf72dee85b2b4c19b1f54f852db0daa09d28f4d4d753eabda0bee1bafec9da4221a5375ad00900100000000000000000000 := by decide +kernel
theorem case8Factor0_1281 : table 64 (U ⟨2, 9, 0, false, 1, 1, -96, 1, 0⟩) = 0xa6cd7dc0ab7dfa8a2ad15d198156bfb9b613f4864dc8a460380e4177ae4cc6edff2b4607c313bf659f7afece2275e471a7385f5839ae99a4de56dc6f9cf0166fc3dc0280040000000000000000000000 := by decide +kernel
theorem case8Factor0_1285 : table 64 (U ⟨2, 10, 6, true, 1, 1, 48, 1, 0⟩) = 0xd499b21fe8dc6e7c310b389cb958e2dc1003f51a3d5173f031fbcf62fc9956293a9ecda919988da831f37f486ca69110a935f7c97df135687e0dfcc4a27d32382f0b0010000000000000000000000000 := by decide +kernel

end
end Conjectures.Erdos.P931
