module
public import Erdos931.FiveThree.Case5.FiveThreeCase5N0
public import Erdos931.FiveThree.Case5.FiveThreeCase5N1
public import Erdos931.FiveThree.Case5.FiveThreeCase5N2
public import Erdos931.FiveThree.Case5.FiveThreeCase5N3

@[expose] public section
namespace Conjectures.Erdos.P931
noncomputable section
def case5NTree_0_2 : List ℕ := case5NShard_0 ++ case5NShard_1
theorem case5NTree_0_2_len : case5NTree_0_2.length = 700 := by simp only [case5NTree_0_2, List.length_append, case5NShard_0_length, case5NShard_1_length]
def case5NTree_2_4 : List ℕ := case5NShard_2 ++ case5NShard_3
theorem case5NTree_2_4_len : case5NTree_2_4.length = 697 := by simp only [case5NTree_2_4, List.length_append, case5NShard_2_length, case5NShard_3_length]
def case5NTree_0_4 : List ℕ := case5NTree_0_2 ++ case5NTree_2_4
theorem case5NTree_0_4_len : case5NTree_0_4.length = 1397 := by simp only [case5NTree_0_4, List.length_append, case5NTree_0_2_len, case5NTree_2_4_len]
abbrev case5NPacked : List ℕ := case5NTree_0_4
theorem case5NPacked_length : case5NPacked.length = 1397 := case5NTree_0_4_len
def case5N : List (List ℕ) := case5NPacked.map (fun x => (List.range 1397).map (getLimb 32 x))
theorem case5N_length : case5N.length = 1397 := by simp [case5N, case5NPacked_length]

open Packed53

/- Specialize dot to this case once. The equality below checks all coordinates,
inverse rows, and their order by definitional equality. -/
noncomputable def case5Dot1392 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨0,8,21⟩) case5Inverse1392) (
  Nat.add (scale (mul3 a b c ⟨2,8,21⟩) case5Inverse1393) (
  Nat.add (scale (mul3 a b c ⟨4,8,21⟩) case5Inverse1394) (
  Nat.add (scale (mul3 a b c ⟨6,8,21⟩) case5Inverse1395) (
  Nat.add (scale (mul3 a b c ⟨0,10,21⟩) case5Inverse1396) (
    0)))))

noncomputable def case5Dot1344 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨14,4,20⟩) case5Inverse1344) (
  Nat.add (scale (mul3 a b c ⟨0,6,20⟩) case5Inverse1345) (
  Nat.add (scale (mul3 a b c ⟨2,6,20⟩) case5Inverse1346) (
  Nat.add (scale (mul3 a b c ⟨4,6,20⟩) case5Inverse1347) (
  Nat.add (scale (mul3 a b c ⟨6,6,20⟩) case5Inverse1348) (
  Nat.add (scale (mul3 a b c ⟨8,6,20⟩) case5Inverse1349) (
  Nat.add (scale (mul3 a b c ⟨10,6,20⟩) case5Inverse1350) (
  Nat.add (scale (mul3 a b c ⟨0,8,20⟩) case5Inverse1351) (
  Nat.add (scale (mul3 a b c ⟨2,8,20⟩) case5Inverse1352) (
  Nat.add (scale (mul3 a b c ⟨4,8,20⟩) case5Inverse1353) (
  Nat.add (scale (mul3 a b c ⟨6,8,20⟩) case5Inverse1354) (
  Nat.add (scale (mul3 a b c ⟨0,10,20⟩) case5Inverse1355) (
  Nat.add (scale (mul3 a b c ⟨2,10,20⟩) case5Inverse1356) (
  Nat.add (scale (mul3 a b c ⟨4,10,20⟩) case5Inverse1357) (
  Nat.add (scale (mul3 a b c ⟨0,12,20⟩) case5Inverse1358) (
  Nat.add (scale (mul3 a b c ⟨0,0,21⟩) case5Inverse1359) (
  Nat.add (scale (mul3 a b c ⟨2,0,21⟩) case5Inverse1360) (
  Nat.add (scale (mul3 a b c ⟨4,0,21⟩) case5Inverse1361) (
  Nat.add (scale (mul3 a b c ⟨6,0,21⟩) case5Inverse1362) (
  Nat.add (scale (mul3 a b c ⟨8,0,21⟩) case5Inverse1363) (
  Nat.add (scale (mul3 a b c ⟨10,0,21⟩) case5Inverse1364) (
  Nat.add (scale (mul3 a b c ⟨12,0,21⟩) case5Inverse1365) (
  Nat.add (scale (mul3 a b c ⟨14,0,21⟩) case5Inverse1366) (
  Nat.add (scale (mul3 a b c ⟨16,0,21⟩) case5Inverse1367) (
  Nat.add (scale (mul3 a b c ⟨18,0,21⟩) case5Inverse1368) (
  Nat.add (scale (mul3 a b c ⟨20,0,21⟩) case5Inverse1369) (
  Nat.add (scale (mul3 a b c ⟨0,2,21⟩) case5Inverse1370) (
  Nat.add (scale (mul3 a b c ⟨2,2,21⟩) case5Inverse1371) (
  Nat.add (scale (mul3 a b c ⟨4,2,21⟩) case5Inverse1372) (
  Nat.add (scale (mul3 a b c ⟨6,2,21⟩) case5Inverse1373) (
  Nat.add (scale (mul3 a b c ⟨8,2,21⟩) case5Inverse1374) (
  Nat.add (scale (mul3 a b c ⟨10,2,21⟩) case5Inverse1375) (
  Nat.add (scale (mul3 a b c ⟨12,2,21⟩) case5Inverse1376) (
  Nat.add (scale (mul3 a b c ⟨14,2,21⟩) case5Inverse1377) (
  Nat.add (scale (mul3 a b c ⟨16,2,21⟩) case5Inverse1378) (
  Nat.add (scale (mul3 a b c ⟨0,4,21⟩) case5Inverse1379) (
  Nat.add (scale (mul3 a b c ⟨2,4,21⟩) case5Inverse1380) (
  Nat.add (scale (mul3 a b c ⟨4,4,21⟩) case5Inverse1381) (
  Nat.add (scale (mul3 a b c ⟨6,4,21⟩) case5Inverse1382) (
  Nat.add (scale (mul3 a b c ⟨8,4,21⟩) case5Inverse1383) (
  Nat.add (scale (mul3 a b c ⟨10,4,21⟩) case5Inverse1384) (
  Nat.add (scale (mul3 a b c ⟨12,4,21⟩) case5Inverse1385) (
  Nat.add (scale (mul3 a b c ⟨0,6,21⟩) case5Inverse1386) (
  Nat.add (scale (mul3 a b c ⟨2,6,21⟩) case5Inverse1387) (
  Nat.add (scale (mul3 a b c ⟨4,6,21⟩) case5Inverse1388) (
  Nat.add (scale (mul3 a b c ⟨6,6,21⟩) case5Inverse1389) (
  Nat.add (scale (mul3 a b c ⟨8,6,21⟩) case5Inverse1390) (
  Nat.add (scale (mul3 a b c ⟨10,6,21⟩) case5Inverse1391) (
    case5Dot1392 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot1296 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨4,4,19⟩) case5Inverse1296) (
  Nat.add (scale (mul3 a b c ⟨6,4,19⟩) case5Inverse1297) (
  Nat.add (scale (mul3 a b c ⟨8,4,19⟩) case5Inverse1298) (
  Nat.add (scale (mul3 a b c ⟨10,4,19⟩) case5Inverse1299) (
  Nat.add (scale (mul3 a b c ⟨12,4,19⟩) case5Inverse1300) (
  Nat.add (scale (mul3 a b c ⟨14,4,19⟩) case5Inverse1301) (
  Nat.add (scale (mul3 a b c ⟨0,6,19⟩) case5Inverse1302) (
  Nat.add (scale (mul3 a b c ⟨2,6,19⟩) case5Inverse1303) (
  Nat.add (scale (mul3 a b c ⟨4,6,19⟩) case5Inverse1304) (
  Nat.add (scale (mul3 a b c ⟨6,6,19⟩) case5Inverse1305) (
  Nat.add (scale (mul3 a b c ⟨8,6,19⟩) case5Inverse1306) (
  Nat.add (scale (mul3 a b c ⟨10,6,19⟩) case5Inverse1307) (
  Nat.add (scale (mul3 a b c ⟨0,8,19⟩) case5Inverse1308) (
  Nat.add (scale (mul3 a b c ⟨2,8,19⟩) case5Inverse1309) (
  Nat.add (scale (mul3 a b c ⟨4,8,19⟩) case5Inverse1310) (
  Nat.add (scale (mul3 a b c ⟨6,8,19⟩) case5Inverse1311) (
  Nat.add (scale (mul3 a b c ⟨8,8,19⟩) case5Inverse1312) (
  Nat.add (scale (mul3 a b c ⟨0,10,19⟩) case5Inverse1313) (
  Nat.add (scale (mul3 a b c ⟨2,10,19⟩) case5Inverse1314) (
  Nat.add (scale (mul3 a b c ⟨4,10,19⟩) case5Inverse1315) (
  Nat.add (scale (mul3 a b c ⟨0,12,19⟩) case5Inverse1316) (
  Nat.add (scale (mul3 a b c ⟨0,0,20⟩) case5Inverse1317) (
  Nat.add (scale (mul3 a b c ⟨2,0,20⟩) case5Inverse1318) (
  Nat.add (scale (mul3 a b c ⟨4,0,20⟩) case5Inverse1319) (
  Nat.add (scale (mul3 a b c ⟨6,0,20⟩) case5Inverse1320) (
  Nat.add (scale (mul3 a b c ⟨8,0,20⟩) case5Inverse1321) (
  Nat.add (scale (mul3 a b c ⟨10,0,20⟩) case5Inverse1322) (
  Nat.add (scale (mul3 a b c ⟨12,0,20⟩) case5Inverse1323) (
  Nat.add (scale (mul3 a b c ⟨14,0,20⟩) case5Inverse1324) (
  Nat.add (scale (mul3 a b c ⟨16,0,20⟩) case5Inverse1325) (
  Nat.add (scale (mul3 a b c ⟨18,0,20⟩) case5Inverse1326) (
  Nat.add (scale (mul3 a b c ⟨20,0,20⟩) case5Inverse1327) (
  Nat.add (scale (mul3 a b c ⟨0,2,20⟩) case5Inverse1328) (
  Nat.add (scale (mul3 a b c ⟨2,2,20⟩) case5Inverse1329) (
  Nat.add (scale (mul3 a b c ⟨4,2,20⟩) case5Inverse1330) (
  Nat.add (scale (mul3 a b c ⟨6,2,20⟩) case5Inverse1331) (
  Nat.add (scale (mul3 a b c ⟨8,2,20⟩) case5Inverse1332) (
  Nat.add (scale (mul3 a b c ⟨10,2,20⟩) case5Inverse1333) (
  Nat.add (scale (mul3 a b c ⟨12,2,20⟩) case5Inverse1334) (
  Nat.add (scale (mul3 a b c ⟨14,2,20⟩) case5Inverse1335) (
  Nat.add (scale (mul3 a b c ⟨16,2,20⟩) case5Inverse1336) (
  Nat.add (scale (mul3 a b c ⟨0,4,20⟩) case5Inverse1337) (
  Nat.add (scale (mul3 a b c ⟨2,4,20⟩) case5Inverse1338) (
  Nat.add (scale (mul3 a b c ⟨4,4,20⟩) case5Inverse1339) (
  Nat.add (scale (mul3 a b c ⟨6,4,20⟩) case5Inverse1340) (
  Nat.add (scale (mul3 a b c ⟨8,4,20⟩) case5Inverse1341) (
  Nat.add (scale (mul3 a b c ⟨10,4,20⟩) case5Inverse1342) (
  Nat.add (scale (mul3 a b c ⟨12,4,20⟩) case5Inverse1343) (
    case5Dot1344 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot1248 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨0,4,18⟩) case5Inverse1248) (
  Nat.add (scale (mul3 a b c ⟨2,4,18⟩) case5Inverse1249) (
  Nat.add (scale (mul3 a b c ⟨4,4,18⟩) case5Inverse1250) (
  Nat.add (scale (mul3 a b c ⟨6,4,18⟩) case5Inverse1251) (
  Nat.add (scale (mul3 a b c ⟨8,4,18⟩) case5Inverse1252) (
  Nat.add (scale (mul3 a b c ⟨10,4,18⟩) case5Inverse1253) (
  Nat.add (scale (mul3 a b c ⟨12,4,18⟩) case5Inverse1254) (
  Nat.add (scale (mul3 a b c ⟨14,4,18⟩) case5Inverse1255) (
  Nat.add (scale (mul3 a b c ⟨0,6,18⟩) case5Inverse1256) (
  Nat.add (scale (mul3 a b c ⟨2,6,18⟩) case5Inverse1257) (
  Nat.add (scale (mul3 a b c ⟨4,6,18⟩) case5Inverse1258) (
  Nat.add (scale (mul3 a b c ⟨6,6,18⟩) case5Inverse1259) (
  Nat.add (scale (mul3 a b c ⟨8,6,18⟩) case5Inverse1260) (
  Nat.add (scale (mul3 a b c ⟨10,6,18⟩) case5Inverse1261) (
  Nat.add (scale (mul3 a b c ⟨12,6,18⟩) case5Inverse1262) (
  Nat.add (scale (mul3 a b c ⟨0,8,18⟩) case5Inverse1263) (
  Nat.add (scale (mul3 a b c ⟨2,8,18⟩) case5Inverse1264) (
  Nat.add (scale (mul3 a b c ⟨4,8,18⟩) case5Inverse1265) (
  Nat.add (scale (mul3 a b c ⟨6,8,18⟩) case5Inverse1266) (
  Nat.add (scale (mul3 a b c ⟨8,8,18⟩) case5Inverse1267) (
  Nat.add (scale (mul3 a b c ⟨0,10,18⟩) case5Inverse1268) (
  Nat.add (scale (mul3 a b c ⟨2,10,18⟩) case5Inverse1269) (
  Nat.add (scale (mul3 a b c ⟨4,10,18⟩) case5Inverse1270) (
  Nat.add (scale (mul3 a b c ⟨0,12,18⟩) case5Inverse1271) (
  Nat.add (scale (mul3 a b c ⟨2,12,18⟩) case5Inverse1272) (
  Nat.add (scale (mul3 a b c ⟨0,0,19⟩) case5Inverse1273) (
  Nat.add (scale (mul3 a b c ⟨2,0,19⟩) case5Inverse1274) (
  Nat.add (scale (mul3 a b c ⟨4,0,19⟩) case5Inverse1275) (
  Nat.add (scale (mul3 a b c ⟨6,0,19⟩) case5Inverse1276) (
  Nat.add (scale (mul3 a b c ⟨8,0,19⟩) case5Inverse1277) (
  Nat.add (scale (mul3 a b c ⟨10,0,19⟩) case5Inverse1278) (
  Nat.add (scale (mul3 a b c ⟨12,0,19⟩) case5Inverse1279) (
  Nat.add (scale (mul3 a b c ⟨14,0,19⟩) case5Inverse1280) (
  Nat.add (scale (mul3 a b c ⟨16,0,19⟩) case5Inverse1281) (
  Nat.add (scale (mul3 a b c ⟨18,0,19⟩) case5Inverse1282) (
  Nat.add (scale (mul3 a b c ⟨20,0,19⟩) case5Inverse1283) (
  Nat.add (scale (mul3 a b c ⟨0,2,19⟩) case5Inverse1284) (
  Nat.add (scale (mul3 a b c ⟨2,2,19⟩) case5Inverse1285) (
  Nat.add (scale (mul3 a b c ⟨4,2,19⟩) case5Inverse1286) (
  Nat.add (scale (mul3 a b c ⟨6,2,19⟩) case5Inverse1287) (
  Nat.add (scale (mul3 a b c ⟨8,2,19⟩) case5Inverse1288) (
  Nat.add (scale (mul3 a b c ⟨10,2,19⟩) case5Inverse1289) (
  Nat.add (scale (mul3 a b c ⟨12,2,19⟩) case5Inverse1290) (
  Nat.add (scale (mul3 a b c ⟨14,2,19⟩) case5Inverse1291) (
  Nat.add (scale (mul3 a b c ⟨16,2,19⟩) case5Inverse1292) (
  Nat.add (scale (mul3 a b c ⟨18,2,19⟩) case5Inverse1293) (
  Nat.add (scale (mul3 a b c ⟨0,4,19⟩) case5Inverse1294) (
  Nat.add (scale (mul3 a b c ⟨2,4,19⟩) case5Inverse1295) (
    case5Dot1296 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot1200 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨2,4,17⟩) case5Inverse1200) (
  Nat.add (scale (mul3 a b c ⟨4,4,17⟩) case5Inverse1201) (
  Nat.add (scale (mul3 a b c ⟨6,4,17⟩) case5Inverse1202) (
  Nat.add (scale (mul3 a b c ⟨8,4,17⟩) case5Inverse1203) (
  Nat.add (scale (mul3 a b c ⟨10,4,17⟩) case5Inverse1204) (
  Nat.add (scale (mul3 a b c ⟨12,4,17⟩) case5Inverse1205) (
  Nat.add (scale (mul3 a b c ⟨14,4,17⟩) case5Inverse1206) (
  Nat.add (scale (mul3 a b c ⟨16,4,17⟩) case5Inverse1207) (
  Nat.add (scale (mul3 a b c ⟨0,6,17⟩) case5Inverse1208) (
  Nat.add (scale (mul3 a b c ⟨2,6,17⟩) case5Inverse1209) (
  Nat.add (scale (mul3 a b c ⟨4,6,17⟩) case5Inverse1210) (
  Nat.add (scale (mul3 a b c ⟨6,6,17⟩) case5Inverse1211) (
  Nat.add (scale (mul3 a b c ⟨8,6,17⟩) case5Inverse1212) (
  Nat.add (scale (mul3 a b c ⟨10,6,17⟩) case5Inverse1213) (
  Nat.add (scale (mul3 a b c ⟨12,6,17⟩) case5Inverse1214) (
  Nat.add (scale (mul3 a b c ⟨0,8,17⟩) case5Inverse1215) (
  Nat.add (scale (mul3 a b c ⟨2,8,17⟩) case5Inverse1216) (
  Nat.add (scale (mul3 a b c ⟨4,8,17⟩) case5Inverse1217) (
  Nat.add (scale (mul3 a b c ⟨6,8,17⟩) case5Inverse1218) (
  Nat.add (scale (mul3 a b c ⟨8,8,17⟩) case5Inverse1219) (
  Nat.add (scale (mul3 a b c ⟨0,10,17⟩) case5Inverse1220) (
  Nat.add (scale (mul3 a b c ⟨2,10,17⟩) case5Inverse1221) (
  Nat.add (scale (mul3 a b c ⟨4,10,17⟩) case5Inverse1222) (
  Nat.add (scale (mul3 a b c ⟨6,10,17⟩) case5Inverse1223) (
  Nat.add (scale (mul3 a b c ⟨0,12,17⟩) case5Inverse1224) (
  Nat.add (scale (mul3 a b c ⟨2,12,17⟩) case5Inverse1225) (
  Nat.add (scale (mul3 a b c ⟨0,0,18⟩) case5Inverse1226) (
  Nat.add (scale (mul3 a b c ⟨2,0,18⟩) case5Inverse1227) (
  Nat.add (scale (mul3 a b c ⟨4,0,18⟩) case5Inverse1228) (
  Nat.add (scale (mul3 a b c ⟨6,0,18⟩) case5Inverse1229) (
  Nat.add (scale (mul3 a b c ⟨8,0,18⟩) case5Inverse1230) (
  Nat.add (scale (mul3 a b c ⟨10,0,18⟩) case5Inverse1231) (
  Nat.add (scale (mul3 a b c ⟨12,0,18⟩) case5Inverse1232) (
  Nat.add (scale (mul3 a b c ⟨14,0,18⟩) case5Inverse1233) (
  Nat.add (scale (mul3 a b c ⟨16,0,18⟩) case5Inverse1234) (
  Nat.add (scale (mul3 a b c ⟨18,0,18⟩) case5Inverse1235) (
  Nat.add (scale (mul3 a b c ⟨20,0,18⟩) case5Inverse1236) (
  Nat.add (scale (mul3 a b c ⟨22,0,18⟩) case5Inverse1237) (
  Nat.add (scale (mul3 a b c ⟨0,2,18⟩) case5Inverse1238) (
  Nat.add (scale (mul3 a b c ⟨2,2,18⟩) case5Inverse1239) (
  Nat.add (scale (mul3 a b c ⟨4,2,18⟩) case5Inverse1240) (
  Nat.add (scale (mul3 a b c ⟨6,2,18⟩) case5Inverse1241) (
  Nat.add (scale (mul3 a b c ⟨8,2,18⟩) case5Inverse1242) (
  Nat.add (scale (mul3 a b c ⟨10,2,18⟩) case5Inverse1243) (
  Nat.add (scale (mul3 a b c ⟨12,2,18⟩) case5Inverse1244) (
  Nat.add (scale (mul3 a b c ⟨14,2,18⟩) case5Inverse1245) (
  Nat.add (scale (mul3 a b c ⟨16,2,18⟩) case5Inverse1246) (
  Nat.add (scale (mul3 a b c ⟨18,2,18⟩) case5Inverse1247) (
    case5Dot1248 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot1152 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨6,4,16⟩) case5Inverse1152) (
  Nat.add (scale (mul3 a b c ⟨8,4,16⟩) case5Inverse1153) (
  Nat.add (scale (mul3 a b c ⟨10,4,16⟩) case5Inverse1154) (
  Nat.add (scale (mul3 a b c ⟨12,4,16⟩) case5Inverse1155) (
  Nat.add (scale (mul3 a b c ⟨14,4,16⟩) case5Inverse1156) (
  Nat.add (scale (mul3 a b c ⟨16,4,16⟩) case5Inverse1157) (
  Nat.add (scale (mul3 a b c ⟨0,6,16⟩) case5Inverse1158) (
  Nat.add (scale (mul3 a b c ⟨2,6,16⟩) case5Inverse1159) (
  Nat.add (scale (mul3 a b c ⟨4,6,16⟩) case5Inverse1160) (
  Nat.add (scale (mul3 a b c ⟨6,6,16⟩) case5Inverse1161) (
  Nat.add (scale (mul3 a b c ⟨8,6,16⟩) case5Inverse1162) (
  Nat.add (scale (mul3 a b c ⟨10,6,16⟩) case5Inverse1163) (
  Nat.add (scale (mul3 a b c ⟨12,6,16⟩) case5Inverse1164) (
  Nat.add (scale (mul3 a b c ⟨0,8,16⟩) case5Inverse1165) (
  Nat.add (scale (mul3 a b c ⟨2,8,16⟩) case5Inverse1166) (
  Nat.add (scale (mul3 a b c ⟨4,8,16⟩) case5Inverse1167) (
  Nat.add (scale (mul3 a b c ⟨6,8,16⟩) case5Inverse1168) (
  Nat.add (scale (mul3 a b c ⟨8,8,16⟩) case5Inverse1169) (
  Nat.add (scale (mul3 a b c ⟨10,8,16⟩) case5Inverse1170) (
  Nat.add (scale (mul3 a b c ⟨0,10,16⟩) case5Inverse1171) (
  Nat.add (scale (mul3 a b c ⟨2,10,16⟩) case5Inverse1172) (
  Nat.add (scale (mul3 a b c ⟨4,10,16⟩) case5Inverse1173) (
  Nat.add (scale (mul3 a b c ⟨6,10,16⟩) case5Inverse1174) (
  Nat.add (scale (mul3 a b c ⟨0,12,16⟩) case5Inverse1175) (
  Nat.add (scale (mul3 a b c ⟨2,12,16⟩) case5Inverse1176) (
  Nat.add (scale (mul3 a b c ⟨0,0,17⟩) case5Inverse1177) (
  Nat.add (scale (mul3 a b c ⟨2,0,17⟩) case5Inverse1178) (
  Nat.add (scale (mul3 a b c ⟨4,0,17⟩) case5Inverse1179) (
  Nat.add (scale (mul3 a b c ⟨6,0,17⟩) case5Inverse1180) (
  Nat.add (scale (mul3 a b c ⟨8,0,17⟩) case5Inverse1181) (
  Nat.add (scale (mul3 a b c ⟨10,0,17⟩) case5Inverse1182) (
  Nat.add (scale (mul3 a b c ⟨12,0,17⟩) case5Inverse1183) (
  Nat.add (scale (mul3 a b c ⟨14,0,17⟩) case5Inverse1184) (
  Nat.add (scale (mul3 a b c ⟨16,0,17⟩) case5Inverse1185) (
  Nat.add (scale (mul3 a b c ⟨18,0,17⟩) case5Inverse1186) (
  Nat.add (scale (mul3 a b c ⟨20,0,17⟩) case5Inverse1187) (
  Nat.add (scale (mul3 a b c ⟨22,0,17⟩) case5Inverse1188) (
  Nat.add (scale (mul3 a b c ⟨0,2,17⟩) case5Inverse1189) (
  Nat.add (scale (mul3 a b c ⟨2,2,17⟩) case5Inverse1190) (
  Nat.add (scale (mul3 a b c ⟨4,2,17⟩) case5Inverse1191) (
  Nat.add (scale (mul3 a b c ⟨6,2,17⟩) case5Inverse1192) (
  Nat.add (scale (mul3 a b c ⟨8,2,17⟩) case5Inverse1193) (
  Nat.add (scale (mul3 a b c ⟨10,2,17⟩) case5Inverse1194) (
  Nat.add (scale (mul3 a b c ⟨12,2,17⟩) case5Inverse1195) (
  Nat.add (scale (mul3 a b c ⟨14,2,17⟩) case5Inverse1196) (
  Nat.add (scale (mul3 a b c ⟨16,2,17⟩) case5Inverse1197) (
  Nat.add (scale (mul3 a b c ⟨18,2,17⟩) case5Inverse1198) (
  Nat.add (scale (mul3 a b c ⟨0,4,17⟩) case5Inverse1199) (
    case5Dot1200 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot1104 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨16,4,15⟩) case5Inverse1104) (
  Nat.add (scale (mul3 a b c ⟨0,6,15⟩) case5Inverse1105) (
  Nat.add (scale (mul3 a b c ⟨2,6,15⟩) case5Inverse1106) (
  Nat.add (scale (mul3 a b c ⟨4,6,15⟩) case5Inverse1107) (
  Nat.add (scale (mul3 a b c ⟨6,6,15⟩) case5Inverse1108) (
  Nat.add (scale (mul3 a b c ⟨8,6,15⟩) case5Inverse1109) (
  Nat.add (scale (mul3 a b c ⟨10,6,15⟩) case5Inverse1110) (
  Nat.add (scale (mul3 a b c ⟨12,6,15⟩) case5Inverse1111) (
  Nat.add (scale (mul3 a b c ⟨14,6,15⟩) case5Inverse1112) (
  Nat.add (scale (mul3 a b c ⟨0,8,15⟩) case5Inverse1113) (
  Nat.add (scale (mul3 a b c ⟨2,8,15⟩) case5Inverse1114) (
  Nat.add (scale (mul3 a b c ⟨4,8,15⟩) case5Inverse1115) (
  Nat.add (scale (mul3 a b c ⟨6,8,15⟩) case5Inverse1116) (
  Nat.add (scale (mul3 a b c ⟨8,8,15⟩) case5Inverse1117) (
  Nat.add (scale (mul3 a b c ⟨10,8,15⟩) case5Inverse1118) (
  Nat.add (scale (mul3 a b c ⟨0,10,15⟩) case5Inverse1119) (
  Nat.add (scale (mul3 a b c ⟨2,10,15⟩) case5Inverse1120) (
  Nat.add (scale (mul3 a b c ⟨4,10,15⟩) case5Inverse1121) (
  Nat.add (scale (mul3 a b c ⟨6,10,15⟩) case5Inverse1122) (
  Nat.add (scale (mul3 a b c ⟨0,12,15⟩) case5Inverse1123) (
  Nat.add (scale (mul3 a b c ⟨2,12,15⟩) case5Inverse1124) (
  Nat.add (scale (mul3 a b c ⟨0,14,15⟩) case5Inverse1125) (
  Nat.add (scale (mul3 a b c ⟨0,0,16⟩) case5Inverse1126) (
  Nat.add (scale (mul3 a b c ⟨2,0,16⟩) case5Inverse1127) (
  Nat.add (scale (mul3 a b c ⟨4,0,16⟩) case5Inverse1128) (
  Nat.add (scale (mul3 a b c ⟨6,0,16⟩) case5Inverse1129) (
  Nat.add (scale (mul3 a b c ⟨8,0,16⟩) case5Inverse1130) (
  Nat.add (scale (mul3 a b c ⟨10,0,16⟩) case5Inverse1131) (
  Nat.add (scale (mul3 a b c ⟨12,0,16⟩) case5Inverse1132) (
  Nat.add (scale (mul3 a b c ⟨14,0,16⟩) case5Inverse1133) (
  Nat.add (scale (mul3 a b c ⟨16,0,16⟩) case5Inverse1134) (
  Nat.add (scale (mul3 a b c ⟨18,0,16⟩) case5Inverse1135) (
  Nat.add (scale (mul3 a b c ⟨20,0,16⟩) case5Inverse1136) (
  Nat.add (scale (mul3 a b c ⟨22,0,16⟩) case5Inverse1137) (
  Nat.add (scale (mul3 a b c ⟨0,2,16⟩) case5Inverse1138) (
  Nat.add (scale (mul3 a b c ⟨2,2,16⟩) case5Inverse1139) (
  Nat.add (scale (mul3 a b c ⟨4,2,16⟩) case5Inverse1140) (
  Nat.add (scale (mul3 a b c ⟨6,2,16⟩) case5Inverse1141) (
  Nat.add (scale (mul3 a b c ⟨8,2,16⟩) case5Inverse1142) (
  Nat.add (scale (mul3 a b c ⟨10,2,16⟩) case5Inverse1143) (
  Nat.add (scale (mul3 a b c ⟨12,2,16⟩) case5Inverse1144) (
  Nat.add (scale (mul3 a b c ⟨14,2,16⟩) case5Inverse1145) (
  Nat.add (scale (mul3 a b c ⟨16,2,16⟩) case5Inverse1146) (
  Nat.add (scale (mul3 a b c ⟨18,2,16⟩) case5Inverse1147) (
  Nat.add (scale (mul3 a b c ⟨20,2,16⟩) case5Inverse1148) (
  Nat.add (scale (mul3 a b c ⟨0,4,16⟩) case5Inverse1149) (
  Nat.add (scale (mul3 a b c ⟨2,4,16⟩) case5Inverse1150) (
  Nat.add (scale (mul3 a b c ⟨4,4,16⟩) case5Inverse1151) (
    case5Dot1152 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot1056 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨12,6,14⟩) case5Inverse1056) (
  Nat.add (scale (mul3 a b c ⟨14,6,14⟩) case5Inverse1057) (
  Nat.add (scale (mul3 a b c ⟨0,8,14⟩) case5Inverse1058) (
  Nat.add (scale (mul3 a b c ⟨2,8,14⟩) case5Inverse1059) (
  Nat.add (scale (mul3 a b c ⟨4,8,14⟩) case5Inverse1060) (
  Nat.add (scale (mul3 a b c ⟨6,8,14⟩) case5Inverse1061) (
  Nat.add (scale (mul3 a b c ⟨8,8,14⟩) case5Inverse1062) (
  Nat.add (scale (mul3 a b c ⟨10,8,14⟩) case5Inverse1063) (
  Nat.add (scale (mul3 a b c ⟨0,10,14⟩) case5Inverse1064) (
  Nat.add (scale (mul3 a b c ⟨2,10,14⟩) case5Inverse1065) (
  Nat.add (scale (mul3 a b c ⟨4,10,14⟩) case5Inverse1066) (
  Nat.add (scale (mul3 a b c ⟨6,10,14⟩) case5Inverse1067) (
  Nat.add (scale (mul3 a b c ⟨0,12,14⟩) case5Inverse1068) (
  Nat.add (scale (mul3 a b c ⟨2,12,14⟩) case5Inverse1069) (
  Nat.add (scale (mul3 a b c ⟨4,12,14⟩) case5Inverse1070) (
  Nat.add (scale (mul3 a b c ⟨0,14,14⟩) case5Inverse1071) (
  Nat.add (scale (mul3 a b c ⟨0,0,15⟩) case5Inverse1072) (
  Nat.add (scale (mul3 a b c ⟨2,0,15⟩) case5Inverse1073) (
  Nat.add (scale (mul3 a b c ⟨4,0,15⟩) case5Inverse1074) (
  Nat.add (scale (mul3 a b c ⟨6,0,15⟩) case5Inverse1075) (
  Nat.add (scale (mul3 a b c ⟨8,0,15⟩) case5Inverse1076) (
  Nat.add (scale (mul3 a b c ⟨10,0,15⟩) case5Inverse1077) (
  Nat.add (scale (mul3 a b c ⟨12,0,15⟩) case5Inverse1078) (
  Nat.add (scale (mul3 a b c ⟨14,0,15⟩) case5Inverse1079) (
  Nat.add (scale (mul3 a b c ⟨16,0,15⟩) case5Inverse1080) (
  Nat.add (scale (mul3 a b c ⟨18,0,15⟩) case5Inverse1081) (
  Nat.add (scale (mul3 a b c ⟨20,0,15⟩) case5Inverse1082) (
  Nat.add (scale (mul3 a b c ⟨22,0,15⟩) case5Inverse1083) (
  Nat.add (scale (mul3 a b c ⟨24,0,15⟩) case5Inverse1084) (
  Nat.add (scale (mul3 a b c ⟨0,2,15⟩) case5Inverse1085) (
  Nat.add (scale (mul3 a b c ⟨2,2,15⟩) case5Inverse1086) (
  Nat.add (scale (mul3 a b c ⟨4,2,15⟩) case5Inverse1087) (
  Nat.add (scale (mul3 a b c ⟨6,2,15⟩) case5Inverse1088) (
  Nat.add (scale (mul3 a b c ⟨8,2,15⟩) case5Inverse1089) (
  Nat.add (scale (mul3 a b c ⟨10,2,15⟩) case5Inverse1090) (
  Nat.add (scale (mul3 a b c ⟨12,2,15⟩) case5Inverse1091) (
  Nat.add (scale (mul3 a b c ⟨14,2,15⟩) case5Inverse1092) (
  Nat.add (scale (mul3 a b c ⟨16,2,15⟩) case5Inverse1093) (
  Nat.add (scale (mul3 a b c ⟨18,2,15⟩) case5Inverse1094) (
  Nat.add (scale (mul3 a b c ⟨20,2,15⟩) case5Inverse1095) (
  Nat.add (scale (mul3 a b c ⟨0,4,15⟩) case5Inverse1096) (
  Nat.add (scale (mul3 a b c ⟨2,4,15⟩) case5Inverse1097) (
  Nat.add (scale (mul3 a b c ⟨4,4,15⟩) case5Inverse1098) (
  Nat.add (scale (mul3 a b c ⟨6,4,15⟩) case5Inverse1099) (
  Nat.add (scale (mul3 a b c ⟨8,4,15⟩) case5Inverse1100) (
  Nat.add (scale (mul3 a b c ⟨10,4,15⟩) case5Inverse1101) (
  Nat.add (scale (mul3 a b c ⟨12,4,15⟩) case5Inverse1102) (
  Nat.add (scale (mul3 a b c ⟨14,4,15⟩) case5Inverse1103) (
    case5Dot1104 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot1008 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨2,10,13⟩) case5Inverse1008) (
  Nat.add (scale (mul3 a b c ⟨4,10,13⟩) case5Inverse1009) (
  Nat.add (scale (mul3 a b c ⟨6,10,13⟩) case5Inverse1010) (
  Nat.add (scale (mul3 a b c ⟨8,10,13⟩) case5Inverse1011) (
  Nat.add (scale (mul3 a b c ⟨0,12,13⟩) case5Inverse1012) (
  Nat.add (scale (mul3 a b c ⟨2,12,13⟩) case5Inverse1013) (
  Nat.add (scale (mul3 a b c ⟨4,12,13⟩) case5Inverse1014) (
  Nat.add (scale (mul3 a b c ⟨0,14,13⟩) case5Inverse1015) (
  Nat.add (scale (mul3 a b c ⟨0,0,14⟩) case5Inverse1016) (
  Nat.add (scale (mul3 a b c ⟨2,0,14⟩) case5Inverse1017) (
  Nat.add (scale (mul3 a b c ⟨4,0,14⟩) case5Inverse1018) (
  Nat.add (scale (mul3 a b c ⟨6,0,14⟩) case5Inverse1019) (
  Nat.add (scale (mul3 a b c ⟨8,0,14⟩) case5Inverse1020) (
  Nat.add (scale (mul3 a b c ⟨10,0,14⟩) case5Inverse1021) (
  Nat.add (scale (mul3 a b c ⟨12,0,14⟩) case5Inverse1022) (
  Nat.add (scale (mul3 a b c ⟨14,0,14⟩) case5Inverse1023) (
  Nat.add (scale (mul3 a b c ⟨16,0,14⟩) case5Inverse1024) (
  Nat.add (scale (mul3 a b c ⟨18,0,14⟩) case5Inverse1025) (
  Nat.add (scale (mul3 a b c ⟨20,0,14⟩) case5Inverse1026) (
  Nat.add (scale (mul3 a b c ⟨22,0,14⟩) case5Inverse1027) (
  Nat.add (scale (mul3 a b c ⟨24,0,14⟩) case5Inverse1028) (
  Nat.add (scale (mul3 a b c ⟨0,2,14⟩) case5Inverse1029) (
  Nat.add (scale (mul3 a b c ⟨2,2,14⟩) case5Inverse1030) (
  Nat.add (scale (mul3 a b c ⟨4,2,14⟩) case5Inverse1031) (
  Nat.add (scale (mul3 a b c ⟨6,2,14⟩) case5Inverse1032) (
  Nat.add (scale (mul3 a b c ⟨8,2,14⟩) case5Inverse1033) (
  Nat.add (scale (mul3 a b c ⟨10,2,14⟩) case5Inverse1034) (
  Nat.add (scale (mul3 a b c ⟨12,2,14⟩) case5Inverse1035) (
  Nat.add (scale (mul3 a b c ⟨14,2,14⟩) case5Inverse1036) (
  Nat.add (scale (mul3 a b c ⟨16,2,14⟩) case5Inverse1037) (
  Nat.add (scale (mul3 a b c ⟨18,2,14⟩) case5Inverse1038) (
  Nat.add (scale (mul3 a b c ⟨20,2,14⟩) case5Inverse1039) (
  Nat.add (scale (mul3 a b c ⟨0,4,14⟩) case5Inverse1040) (
  Nat.add (scale (mul3 a b c ⟨2,4,14⟩) case5Inverse1041) (
  Nat.add (scale (mul3 a b c ⟨4,4,14⟩) case5Inverse1042) (
  Nat.add (scale (mul3 a b c ⟨6,4,14⟩) case5Inverse1043) (
  Nat.add (scale (mul3 a b c ⟨8,4,14⟩) case5Inverse1044) (
  Nat.add (scale (mul3 a b c ⟨10,4,14⟩) case5Inverse1045) (
  Nat.add (scale (mul3 a b c ⟨12,4,14⟩) case5Inverse1046) (
  Nat.add (scale (mul3 a b c ⟨14,4,14⟩) case5Inverse1047) (
  Nat.add (scale (mul3 a b c ⟨16,4,14⟩) case5Inverse1048) (
  Nat.add (scale (mul3 a b c ⟨18,4,14⟩) case5Inverse1049) (
  Nat.add (scale (mul3 a b c ⟨0,6,14⟩) case5Inverse1050) (
  Nat.add (scale (mul3 a b c ⟨2,6,14⟩) case5Inverse1051) (
  Nat.add (scale (mul3 a b c ⟨4,6,14⟩) case5Inverse1052) (
  Nat.add (scale (mul3 a b c ⟨6,6,14⟩) case5Inverse1053) (
  Nat.add (scale (mul3 a b c ⟨8,6,14⟩) case5Inverse1054) (
  Nat.add (scale (mul3 a b c ⟨10,6,14⟩) case5Inverse1055) (
    case5Dot1056 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot960 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨4,0,13⟩) case5Inverse960) (
  Nat.add (scale (mul3 a b c ⟨6,0,13⟩) case5Inverse961) (
  Nat.add (scale (mul3 a b c ⟨8,0,13⟩) case5Inverse962) (
  Nat.add (scale (mul3 a b c ⟨10,0,13⟩) case5Inverse963) (
  Nat.add (scale (mul3 a b c ⟨12,0,13⟩) case5Inverse964) (
  Nat.add (scale (mul3 a b c ⟨14,0,13⟩) case5Inverse965) (
  Nat.add (scale (mul3 a b c ⟨16,0,13⟩) case5Inverse966) (
  Nat.add (scale (mul3 a b c ⟨18,0,13⟩) case5Inverse967) (
  Nat.add (scale (mul3 a b c ⟨20,0,13⟩) case5Inverse968) (
  Nat.add (scale (mul3 a b c ⟨22,0,13⟩) case5Inverse969) (
  Nat.add (scale (mul3 a b c ⟨24,0,13⟩) case5Inverse970) (
  Nat.add (scale (mul3 a b c ⟨0,2,13⟩) case5Inverse971) (
  Nat.add (scale (mul3 a b c ⟨2,2,13⟩) case5Inverse972) (
  Nat.add (scale (mul3 a b c ⟨4,2,13⟩) case5Inverse973) (
  Nat.add (scale (mul3 a b c ⟨6,2,13⟩) case5Inverse974) (
  Nat.add (scale (mul3 a b c ⟨8,2,13⟩) case5Inverse975) (
  Nat.add (scale (mul3 a b c ⟨10,2,13⟩) case5Inverse976) (
  Nat.add (scale (mul3 a b c ⟨12,2,13⟩) case5Inverse977) (
  Nat.add (scale (mul3 a b c ⟨14,2,13⟩) case5Inverse978) (
  Nat.add (scale (mul3 a b c ⟨16,2,13⟩) case5Inverse979) (
  Nat.add (scale (mul3 a b c ⟨18,2,13⟩) case5Inverse980) (
  Nat.add (scale (mul3 a b c ⟨20,2,13⟩) case5Inverse981) (
  Nat.add (scale (mul3 a b c ⟨22,2,13⟩) case5Inverse982) (
  Nat.add (scale (mul3 a b c ⟨0,4,13⟩) case5Inverse983) (
  Nat.add (scale (mul3 a b c ⟨2,4,13⟩) case5Inverse984) (
  Nat.add (scale (mul3 a b c ⟨4,4,13⟩) case5Inverse985) (
  Nat.add (scale (mul3 a b c ⟨6,4,13⟩) case5Inverse986) (
  Nat.add (scale (mul3 a b c ⟨8,4,13⟩) case5Inverse987) (
  Nat.add (scale (mul3 a b c ⟨10,4,13⟩) case5Inverse988) (
  Nat.add (scale (mul3 a b c ⟨12,4,13⟩) case5Inverse989) (
  Nat.add (scale (mul3 a b c ⟨14,4,13⟩) case5Inverse990) (
  Nat.add (scale (mul3 a b c ⟨16,4,13⟩) case5Inverse991) (
  Nat.add (scale (mul3 a b c ⟨18,4,13⟩) case5Inverse992) (
  Nat.add (scale (mul3 a b c ⟨0,6,13⟩) case5Inverse993) (
  Nat.add (scale (mul3 a b c ⟨2,6,13⟩) case5Inverse994) (
  Nat.add (scale (mul3 a b c ⟨4,6,13⟩) case5Inverse995) (
  Nat.add (scale (mul3 a b c ⟨6,6,13⟩) case5Inverse996) (
  Nat.add (scale (mul3 a b c ⟨8,6,13⟩) case5Inverse997) (
  Nat.add (scale (mul3 a b c ⟨10,6,13⟩) case5Inverse998) (
  Nat.add (scale (mul3 a b c ⟨12,6,13⟩) case5Inverse999) (
  Nat.add (scale (mul3 a b c ⟨14,6,13⟩) case5Inverse1000) (
  Nat.add (scale (mul3 a b c ⟨0,8,13⟩) case5Inverse1001) (
  Nat.add (scale (mul3 a b c ⟨2,8,13⟩) case5Inverse1002) (
  Nat.add (scale (mul3 a b c ⟨4,8,13⟩) case5Inverse1003) (
  Nat.add (scale (mul3 a b c ⟨6,8,13⟩) case5Inverse1004) (
  Nat.add (scale (mul3 a b c ⟨8,8,13⟩) case5Inverse1005) (
  Nat.add (scale (mul3 a b c ⟨10,8,13⟩) case5Inverse1006) (
  Nat.add (scale (mul3 a b c ⟨0,10,13⟩) case5Inverse1007) (
    case5Dot1008 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot912 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨2,2,12⟩) case5Inverse912) (
  Nat.add (scale (mul3 a b c ⟨4,2,12⟩) case5Inverse913) (
  Nat.add (scale (mul3 a b c ⟨6,2,12⟩) case5Inverse914) (
  Nat.add (scale (mul3 a b c ⟨8,2,12⟩) case5Inverse915) (
  Nat.add (scale (mul3 a b c ⟨10,2,12⟩) case5Inverse916) (
  Nat.add (scale (mul3 a b c ⟨12,2,12⟩) case5Inverse917) (
  Nat.add (scale (mul3 a b c ⟨14,2,12⟩) case5Inverse918) (
  Nat.add (scale (mul3 a b c ⟨16,2,12⟩) case5Inverse919) (
  Nat.add (scale (mul3 a b c ⟨18,2,12⟩) case5Inverse920) (
  Nat.add (scale (mul3 a b c ⟨20,2,12⟩) case5Inverse921) (
  Nat.add (scale (mul3 a b c ⟨22,2,12⟩) case5Inverse922) (
  Nat.add (scale (mul3 a b c ⟨0,4,12⟩) case5Inverse923) (
  Nat.add (scale (mul3 a b c ⟨2,4,12⟩) case5Inverse924) (
  Nat.add (scale (mul3 a b c ⟨4,4,12⟩) case5Inverse925) (
  Nat.add (scale (mul3 a b c ⟨6,4,12⟩) case5Inverse926) (
  Nat.add (scale (mul3 a b c ⟨8,4,12⟩) case5Inverse927) (
  Nat.add (scale (mul3 a b c ⟨10,4,12⟩) case5Inverse928) (
  Nat.add (scale (mul3 a b c ⟨12,4,12⟩) case5Inverse929) (
  Nat.add (scale (mul3 a b c ⟨14,4,12⟩) case5Inverse930) (
  Nat.add (scale (mul3 a b c ⟨16,4,12⟩) case5Inverse931) (
  Nat.add (scale (mul3 a b c ⟨18,4,12⟩) case5Inverse932) (
  Nat.add (scale (mul3 a b c ⟨0,6,12⟩) case5Inverse933) (
  Nat.add (scale (mul3 a b c ⟨2,6,12⟩) case5Inverse934) (
  Nat.add (scale (mul3 a b c ⟨4,6,12⟩) case5Inverse935) (
  Nat.add (scale (mul3 a b c ⟨6,6,12⟩) case5Inverse936) (
  Nat.add (scale (mul3 a b c ⟨8,6,12⟩) case5Inverse937) (
  Nat.add (scale (mul3 a b c ⟨10,6,12⟩) case5Inverse938) (
  Nat.add (scale (mul3 a b c ⟨12,6,12⟩) case5Inverse939) (
  Nat.add (scale (mul3 a b c ⟨14,6,12⟩) case5Inverse940) (
  Nat.add (scale (mul3 a b c ⟨0,8,12⟩) case5Inverse941) (
  Nat.add (scale (mul3 a b c ⟨2,8,12⟩) case5Inverse942) (
  Nat.add (scale (mul3 a b c ⟨4,8,12⟩) case5Inverse943) (
  Nat.add (scale (mul3 a b c ⟨6,8,12⟩) case5Inverse944) (
  Nat.add (scale (mul3 a b c ⟨8,8,12⟩) case5Inverse945) (
  Nat.add (scale (mul3 a b c ⟨10,8,12⟩) case5Inverse946) (
  Nat.add (scale (mul3 a b c ⟨12,8,12⟩) case5Inverse947) (
  Nat.add (scale (mul3 a b c ⟨0,10,12⟩) case5Inverse948) (
  Nat.add (scale (mul3 a b c ⟨2,10,12⟩) case5Inverse949) (
  Nat.add (scale (mul3 a b c ⟨4,10,12⟩) case5Inverse950) (
  Nat.add (scale (mul3 a b c ⟨6,10,12⟩) case5Inverse951) (
  Nat.add (scale (mul3 a b c ⟨8,10,12⟩) case5Inverse952) (
  Nat.add (scale (mul3 a b c ⟨0,12,12⟩) case5Inverse953) (
  Nat.add (scale (mul3 a b c ⟨2,12,12⟩) case5Inverse954) (
  Nat.add (scale (mul3 a b c ⟨4,12,12⟩) case5Inverse955) (
  Nat.add (scale (mul3 a b c ⟨0,14,12⟩) case5Inverse956) (
  Nat.add (scale (mul3 a b c ⟨2,14,12⟩) case5Inverse957) (
  Nat.add (scale (mul3 a b c ⟨0,0,13⟩) case5Inverse958) (
  Nat.add (scale (mul3 a b c ⟨2,0,13⟩) case5Inverse959) (
    case5Dot960 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot864 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨8,4,11⟩) case5Inverse864) (
  Nat.add (scale (mul3 a b c ⟨10,4,11⟩) case5Inverse865) (
  Nat.add (scale (mul3 a b c ⟨12,4,11⟩) case5Inverse866) (
  Nat.add (scale (mul3 a b c ⟨14,4,11⟩) case5Inverse867) (
  Nat.add (scale (mul3 a b c ⟨16,4,11⟩) case5Inverse868) (
  Nat.add (scale (mul3 a b c ⟨18,4,11⟩) case5Inverse869) (
  Nat.add (scale (mul3 a b c ⟨0,6,11⟩) case5Inverse870) (
  Nat.add (scale (mul3 a b c ⟨2,6,11⟩) case5Inverse871) (
  Nat.add (scale (mul3 a b c ⟨4,6,11⟩) case5Inverse872) (
  Nat.add (scale (mul3 a b c ⟨6,6,11⟩) case5Inverse873) (
  Nat.add (scale (mul3 a b c ⟨8,6,11⟩) case5Inverse874) (
  Nat.add (scale (mul3 a b c ⟨10,6,11⟩) case5Inverse875) (
  Nat.add (scale (mul3 a b c ⟨12,6,11⟩) case5Inverse876) (
  Nat.add (scale (mul3 a b c ⟨14,6,11⟩) case5Inverse877) (
  Nat.add (scale (mul3 a b c ⟨16,6,11⟩) case5Inverse878) (
  Nat.add (scale (mul3 a b c ⟨0,8,11⟩) case5Inverse879) (
  Nat.add (scale (mul3 a b c ⟨2,8,11⟩) case5Inverse880) (
  Nat.add (scale (mul3 a b c ⟨4,8,11⟩) case5Inverse881) (
  Nat.add (scale (mul3 a b c ⟨6,8,11⟩) case5Inverse882) (
  Nat.add (scale (mul3 a b c ⟨8,8,11⟩) case5Inverse883) (
  Nat.add (scale (mul3 a b c ⟨10,8,11⟩) case5Inverse884) (
  Nat.add (scale (mul3 a b c ⟨12,8,11⟩) case5Inverse885) (
  Nat.add (scale (mul3 a b c ⟨0,10,11⟩) case5Inverse886) (
  Nat.add (scale (mul3 a b c ⟨2,10,11⟩) case5Inverse887) (
  Nat.add (scale (mul3 a b c ⟨4,10,11⟩) case5Inverse888) (
  Nat.add (scale (mul3 a b c ⟨6,10,11⟩) case5Inverse889) (
  Nat.add (scale (mul3 a b c ⟨8,10,11⟩) case5Inverse890) (
  Nat.add (scale (mul3 a b c ⟨0,12,11⟩) case5Inverse891) (
  Nat.add (scale (mul3 a b c ⟨2,12,11⟩) case5Inverse892) (
  Nat.add (scale (mul3 a b c ⟨4,12,11⟩) case5Inverse893) (
  Nat.add (scale (mul3 a b c ⟨6,12,11⟩) case5Inverse894) (
  Nat.add (scale (mul3 a b c ⟨0,14,11⟩) case5Inverse895) (
  Nat.add (scale (mul3 a b c ⟨2,14,11⟩) case5Inverse896) (
  Nat.add (scale (mul3 a b c ⟨0,0,12⟩) case5Inverse897) (
  Nat.add (scale (mul3 a b c ⟨2,0,12⟩) case5Inverse898) (
  Nat.add (scale (mul3 a b c ⟨4,0,12⟩) case5Inverse899) (
  Nat.add (scale (mul3 a b c ⟨6,0,12⟩) case5Inverse900) (
  Nat.add (scale (mul3 a b c ⟨8,0,12⟩) case5Inverse901) (
  Nat.add (scale (mul3 a b c ⟨10,0,12⟩) case5Inverse902) (
  Nat.add (scale (mul3 a b c ⟨12,0,12⟩) case5Inverse903) (
  Nat.add (scale (mul3 a b c ⟨14,0,12⟩) case5Inverse904) (
  Nat.add (scale (mul3 a b c ⟨16,0,12⟩) case5Inverse905) (
  Nat.add (scale (mul3 a b c ⟨18,0,12⟩) case5Inverse906) (
  Nat.add (scale (mul3 a b c ⟨20,0,12⟩) case5Inverse907) (
  Nat.add (scale (mul3 a b c ⟨22,0,12⟩) case5Inverse908) (
  Nat.add (scale (mul3 a b c ⟨24,0,12⟩) case5Inverse909) (
  Nat.add (scale (mul3 a b c ⟨26,0,12⟩) case5Inverse910) (
  Nat.add (scale (mul3 a b c ⟨0,2,12⟩) case5Inverse911) (
    case5Dot912 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot816 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨2,8,10⟩) case5Inverse816) (
  Nat.add (scale (mul3 a b c ⟨4,8,10⟩) case5Inverse817) (
  Nat.add (scale (mul3 a b c ⟨6,8,10⟩) case5Inverse818) (
  Nat.add (scale (mul3 a b c ⟨8,8,10⟩) case5Inverse819) (
  Nat.add (scale (mul3 a b c ⟨10,8,10⟩) case5Inverse820) (
  Nat.add (scale (mul3 a b c ⟨12,8,10⟩) case5Inverse821) (
  Nat.add (scale (mul3 a b c ⟨0,10,10⟩) case5Inverse822) (
  Nat.add (scale (mul3 a b c ⟨2,10,10⟩) case5Inverse823) (
  Nat.add (scale (mul3 a b c ⟨4,10,10⟩) case5Inverse824) (
  Nat.add (scale (mul3 a b c ⟨6,10,10⟩) case5Inverse825) (
  Nat.add (scale (mul3 a b c ⟨8,10,10⟩) case5Inverse826) (
  Nat.add (scale (mul3 a b c ⟨10,10,10⟩) case5Inverse827) (
  Nat.add (scale (mul3 a b c ⟨0,12,10⟩) case5Inverse828) (
  Nat.add (scale (mul3 a b c ⟨2,12,10⟩) case5Inverse829) (
  Nat.add (scale (mul3 a b c ⟨4,12,10⟩) case5Inverse830) (
  Nat.add (scale (mul3 a b c ⟨6,12,10⟩) case5Inverse831) (
  Nat.add (scale (mul3 a b c ⟨0,14,10⟩) case5Inverse832) (
  Nat.add (scale (mul3 a b c ⟨2,14,10⟩) case5Inverse833) (
  Nat.add (scale (mul3 a b c ⟨0,0,11⟩) case5Inverse834) (
  Nat.add (scale (mul3 a b c ⟨2,0,11⟩) case5Inverse835) (
  Nat.add (scale (mul3 a b c ⟨4,0,11⟩) case5Inverse836) (
  Nat.add (scale (mul3 a b c ⟨6,0,11⟩) case5Inverse837) (
  Nat.add (scale (mul3 a b c ⟨8,0,11⟩) case5Inverse838) (
  Nat.add (scale (mul3 a b c ⟨10,0,11⟩) case5Inverse839) (
  Nat.add (scale (mul3 a b c ⟨12,0,11⟩) case5Inverse840) (
  Nat.add (scale (mul3 a b c ⟨14,0,11⟩) case5Inverse841) (
  Nat.add (scale (mul3 a b c ⟨16,0,11⟩) case5Inverse842) (
  Nat.add (scale (mul3 a b c ⟨18,0,11⟩) case5Inverse843) (
  Nat.add (scale (mul3 a b c ⟨20,0,11⟩) case5Inverse844) (
  Nat.add (scale (mul3 a b c ⟨22,0,11⟩) case5Inverse845) (
  Nat.add (scale (mul3 a b c ⟨24,0,11⟩) case5Inverse846) (
  Nat.add (scale (mul3 a b c ⟨26,0,11⟩) case5Inverse847) (
  Nat.add (scale (mul3 a b c ⟨0,2,11⟩) case5Inverse848) (
  Nat.add (scale (mul3 a b c ⟨2,2,11⟩) case5Inverse849) (
  Nat.add (scale (mul3 a b c ⟨4,2,11⟩) case5Inverse850) (
  Nat.add (scale (mul3 a b c ⟨6,2,11⟩) case5Inverse851) (
  Nat.add (scale (mul3 a b c ⟨8,2,11⟩) case5Inverse852) (
  Nat.add (scale (mul3 a b c ⟨10,2,11⟩) case5Inverse853) (
  Nat.add (scale (mul3 a b c ⟨12,2,11⟩) case5Inverse854) (
  Nat.add (scale (mul3 a b c ⟨14,2,11⟩) case5Inverse855) (
  Nat.add (scale (mul3 a b c ⟨16,2,11⟩) case5Inverse856) (
  Nat.add (scale (mul3 a b c ⟨18,2,11⟩) case5Inverse857) (
  Nat.add (scale (mul3 a b c ⟨20,2,11⟩) case5Inverse858) (
  Nat.add (scale (mul3 a b c ⟨22,2,11⟩) case5Inverse859) (
  Nat.add (scale (mul3 a b c ⟨0,4,11⟩) case5Inverse860) (
  Nat.add (scale (mul3 a b c ⟨2,4,11⟩) case5Inverse861) (
  Nat.add (scale (mul3 a b c ⟨4,4,11⟩) case5Inverse862) (
  Nat.add (scale (mul3 a b c ⟨6,4,11⟩) case5Inverse863) (
    case5Dot864 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot768 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨2,14,9⟩) case5Inverse768) (
  Nat.add (scale (mul3 a b c ⟨0,0,10⟩) case5Inverse769) (
  Nat.add (scale (mul3 a b c ⟨2,0,10⟩) case5Inverse770) (
  Nat.add (scale (mul3 a b c ⟨4,0,10⟩) case5Inverse771) (
  Nat.add (scale (mul3 a b c ⟨6,0,10⟩) case5Inverse772) (
  Nat.add (scale (mul3 a b c ⟨8,0,10⟩) case5Inverse773) (
  Nat.add (scale (mul3 a b c ⟨10,0,10⟩) case5Inverse774) (
  Nat.add (scale (mul3 a b c ⟨12,0,10⟩) case5Inverse775) (
  Nat.add (scale (mul3 a b c ⟨14,0,10⟩) case5Inverse776) (
  Nat.add (scale (mul3 a b c ⟨16,0,10⟩) case5Inverse777) (
  Nat.add (scale (mul3 a b c ⟨18,0,10⟩) case5Inverse778) (
  Nat.add (scale (mul3 a b c ⟨20,0,10⟩) case5Inverse779) (
  Nat.add (scale (mul3 a b c ⟨22,0,10⟩) case5Inverse780) (
  Nat.add (scale (mul3 a b c ⟨24,0,10⟩) case5Inverse781) (
  Nat.add (scale (mul3 a b c ⟨26,0,10⟩) case5Inverse782) (
  Nat.add (scale (mul3 a b c ⟨0,2,10⟩) case5Inverse783) (
  Nat.add (scale (mul3 a b c ⟨2,2,10⟩) case5Inverse784) (
  Nat.add (scale (mul3 a b c ⟨4,2,10⟩) case5Inverse785) (
  Nat.add (scale (mul3 a b c ⟨6,2,10⟩) case5Inverse786) (
  Nat.add (scale (mul3 a b c ⟨8,2,10⟩) case5Inverse787) (
  Nat.add (scale (mul3 a b c ⟨10,2,10⟩) case5Inverse788) (
  Nat.add (scale (mul3 a b c ⟨12,2,10⟩) case5Inverse789) (
  Nat.add (scale (mul3 a b c ⟨14,2,10⟩) case5Inverse790) (
  Nat.add (scale (mul3 a b c ⟨16,2,10⟩) case5Inverse791) (
  Nat.add (scale (mul3 a b c ⟨18,2,10⟩) case5Inverse792) (
  Nat.add (scale (mul3 a b c ⟨20,2,10⟩) case5Inverse793) (
  Nat.add (scale (mul3 a b c ⟨22,2,10⟩) case5Inverse794) (
  Nat.add (scale (mul3 a b c ⟨0,4,10⟩) case5Inverse795) (
  Nat.add (scale (mul3 a b c ⟨2,4,10⟩) case5Inverse796) (
  Nat.add (scale (mul3 a b c ⟨4,4,10⟩) case5Inverse797) (
  Nat.add (scale (mul3 a b c ⟨6,4,10⟩) case5Inverse798) (
  Nat.add (scale (mul3 a b c ⟨8,4,10⟩) case5Inverse799) (
  Nat.add (scale (mul3 a b c ⟨10,4,10⟩) case5Inverse800) (
  Nat.add (scale (mul3 a b c ⟨12,4,10⟩) case5Inverse801) (
  Nat.add (scale (mul3 a b c ⟨14,4,10⟩) case5Inverse802) (
  Nat.add (scale (mul3 a b c ⟨16,4,10⟩) case5Inverse803) (
  Nat.add (scale (mul3 a b c ⟨18,4,10⟩) case5Inverse804) (
  Nat.add (scale (mul3 a b c ⟨20,4,10⟩) case5Inverse805) (
  Nat.add (scale (mul3 a b c ⟨0,6,10⟩) case5Inverse806) (
  Nat.add (scale (mul3 a b c ⟨2,6,10⟩) case5Inverse807) (
  Nat.add (scale (mul3 a b c ⟨4,6,10⟩) case5Inverse808) (
  Nat.add (scale (mul3 a b c ⟨6,6,10⟩) case5Inverse809) (
  Nat.add (scale (mul3 a b c ⟨8,6,10⟩) case5Inverse810) (
  Nat.add (scale (mul3 a b c ⟨10,6,10⟩) case5Inverse811) (
  Nat.add (scale (mul3 a b c ⟨12,6,10⟩) case5Inverse812) (
  Nat.add (scale (mul3 a b c ⟨14,6,10⟩) case5Inverse813) (
  Nat.add (scale (mul3 a b c ⟨16,6,10⟩) case5Inverse814) (
  Nat.add (scale (mul3 a b c ⟨0,8,10⟩) case5Inverse815) (
    case5Dot816 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot720 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨8,2,9⟩) case5Inverse720) (
  Nat.add (scale (mul3 a b c ⟨10,2,9⟩) case5Inverse721) (
  Nat.add (scale (mul3 a b c ⟨12,2,9⟩) case5Inverse722) (
  Nat.add (scale (mul3 a b c ⟨14,2,9⟩) case5Inverse723) (
  Nat.add (scale (mul3 a b c ⟨16,2,9⟩) case5Inverse724) (
  Nat.add (scale (mul3 a b c ⟨18,2,9⟩) case5Inverse725) (
  Nat.add (scale (mul3 a b c ⟨20,2,9⟩) case5Inverse726) (
  Nat.add (scale (mul3 a b c ⟨22,2,9⟩) case5Inverse727) (
  Nat.add (scale (mul3 a b c ⟨24,2,9⟩) case5Inverse728) (
  Nat.add (scale (mul3 a b c ⟨0,4,9⟩) case5Inverse729) (
  Nat.add (scale (mul3 a b c ⟨2,4,9⟩) case5Inverse730) (
  Nat.add (scale (mul3 a b c ⟨4,4,9⟩) case5Inverse731) (
  Nat.add (scale (mul3 a b c ⟨6,4,9⟩) case5Inverse732) (
  Nat.add (scale (mul3 a b c ⟨8,4,9⟩) case5Inverse733) (
  Nat.add (scale (mul3 a b c ⟨10,4,9⟩) case5Inverse734) (
  Nat.add (scale (mul3 a b c ⟨12,4,9⟩) case5Inverse735) (
  Nat.add (scale (mul3 a b c ⟨14,4,9⟩) case5Inverse736) (
  Nat.add (scale (mul3 a b c ⟨16,4,9⟩) case5Inverse737) (
  Nat.add (scale (mul3 a b c ⟨18,4,9⟩) case5Inverse738) (
  Nat.add (scale (mul3 a b c ⟨20,4,9⟩) case5Inverse739) (
  Nat.add (scale (mul3 a b c ⟨0,6,9⟩) case5Inverse740) (
  Nat.add (scale (mul3 a b c ⟨2,6,9⟩) case5Inverse741) (
  Nat.add (scale (mul3 a b c ⟨4,6,9⟩) case5Inverse742) (
  Nat.add (scale (mul3 a b c ⟨6,6,9⟩) case5Inverse743) (
  Nat.add (scale (mul3 a b c ⟨8,6,9⟩) case5Inverse744) (
  Nat.add (scale (mul3 a b c ⟨10,6,9⟩) case5Inverse745) (
  Nat.add (scale (mul3 a b c ⟨12,6,9⟩) case5Inverse746) (
  Nat.add (scale (mul3 a b c ⟨14,6,9⟩) case5Inverse747) (
  Nat.add (scale (mul3 a b c ⟨16,6,9⟩) case5Inverse748) (
  Nat.add (scale (mul3 a b c ⟨0,8,9⟩) case5Inverse749) (
  Nat.add (scale (mul3 a b c ⟨2,8,9⟩) case5Inverse750) (
  Nat.add (scale (mul3 a b c ⟨4,8,9⟩) case5Inverse751) (
  Nat.add (scale (mul3 a b c ⟨6,8,9⟩) case5Inverse752) (
  Nat.add (scale (mul3 a b c ⟨8,8,9⟩) case5Inverse753) (
  Nat.add (scale (mul3 a b c ⟨10,8,9⟩) case5Inverse754) (
  Nat.add (scale (mul3 a b c ⟨12,8,9⟩) case5Inverse755) (
  Nat.add (scale (mul3 a b c ⟨14,8,9⟩) case5Inverse756) (
  Nat.add (scale (mul3 a b c ⟨0,10,9⟩) case5Inverse757) (
  Nat.add (scale (mul3 a b c ⟨2,10,9⟩) case5Inverse758) (
  Nat.add (scale (mul3 a b c ⟨4,10,9⟩) case5Inverse759) (
  Nat.add (scale (mul3 a b c ⟨6,10,9⟩) case5Inverse760) (
  Nat.add (scale (mul3 a b c ⟨8,10,9⟩) case5Inverse761) (
  Nat.add (scale (mul3 a b c ⟨10,10,9⟩) case5Inverse762) (
  Nat.add (scale (mul3 a b c ⟨0,12,9⟩) case5Inverse763) (
  Nat.add (scale (mul3 a b c ⟨2,12,9⟩) case5Inverse764) (
  Nat.add (scale (mul3 a b c ⟨4,12,9⟩) case5Inverse765) (
  Nat.add (scale (mul3 a b c ⟨6,12,9⟩) case5Inverse766) (
  Nat.add (scale (mul3 a b c ⟨0,14,9⟩) case5Inverse767) (
    case5Dot768 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot672 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨2,6,8⟩) case5Inverse672) (
  Nat.add (scale (mul3 a b c ⟨4,6,8⟩) case5Inverse673) (
  Nat.add (scale (mul3 a b c ⟨6,6,8⟩) case5Inverse674) (
  Nat.add (scale (mul3 a b c ⟨8,6,8⟩) case5Inverse675) (
  Nat.add (scale (mul3 a b c ⟨10,6,8⟩) case5Inverse676) (
  Nat.add (scale (mul3 a b c ⟨12,6,8⟩) case5Inverse677) (
  Nat.add (scale (mul3 a b c ⟨14,6,8⟩) case5Inverse678) (
  Nat.add (scale (mul3 a b c ⟨16,6,8⟩) case5Inverse679) (
  Nat.add (scale (mul3 a b c ⟨18,6,8⟩) case5Inverse680) (
  Nat.add (scale (mul3 a b c ⟨0,8,8⟩) case5Inverse681) (
  Nat.add (scale (mul3 a b c ⟨2,8,8⟩) case5Inverse682) (
  Nat.add (scale (mul3 a b c ⟨4,8,8⟩) case5Inverse683) (
  Nat.add (scale (mul3 a b c ⟨6,8,8⟩) case5Inverse684) (
  Nat.add (scale (mul3 a b c ⟨8,8,8⟩) case5Inverse685) (
  Nat.add (scale (mul3 a b c ⟨10,8,8⟩) case5Inverse686) (
  Nat.add (scale (mul3 a b c ⟨12,8,8⟩) case5Inverse687) (
  Nat.add (scale (mul3 a b c ⟨14,8,8⟩) case5Inverse688) (
  Nat.add (scale (mul3 a b c ⟨0,10,8⟩) case5Inverse689) (
  Nat.add (scale (mul3 a b c ⟨2,10,8⟩) case5Inverse690) (
  Nat.add (scale (mul3 a b c ⟨4,10,8⟩) case5Inverse691) (
  Nat.add (scale (mul3 a b c ⟨6,10,8⟩) case5Inverse692) (
  Nat.add (scale (mul3 a b c ⟨8,10,8⟩) case5Inverse693) (
  Nat.add (scale (mul3 a b c ⟨10,10,8⟩) case5Inverse694) (
  Nat.add (scale (mul3 a b c ⟨0,12,8⟩) case5Inverse695) (
  Nat.add (scale (mul3 a b c ⟨2,12,8⟩) case5Inverse696) (
  Nat.add (scale (mul3 a b c ⟨4,12,8⟩) case5Inverse697) (
  Nat.add (scale (mul3 a b c ⟨6,12,8⟩) case5Inverse698) (
  Nat.add (scale (mul3 a b c ⟨0,14,8⟩) case5Inverse699) (
  Nat.add (scale (mul3 a b c ⟨2,14,8⟩) case5Inverse700) (
  Nat.add (scale (mul3 a b c ⟨4,14,8⟩) case5Inverse701) (
  Nat.add (scale (mul3 a b c ⟨0,0,9⟩) case5Inverse702) (
  Nat.add (scale (mul3 a b c ⟨2,0,9⟩) case5Inverse703) (
  Nat.add (scale (mul3 a b c ⟨4,0,9⟩) case5Inverse704) (
  Nat.add (scale (mul3 a b c ⟨6,0,9⟩) case5Inverse705) (
  Nat.add (scale (mul3 a b c ⟨8,0,9⟩) case5Inverse706) (
  Nat.add (scale (mul3 a b c ⟨10,0,9⟩) case5Inverse707) (
  Nat.add (scale (mul3 a b c ⟨12,0,9⟩) case5Inverse708) (
  Nat.add (scale (mul3 a b c ⟨14,0,9⟩) case5Inverse709) (
  Nat.add (scale (mul3 a b c ⟨16,0,9⟩) case5Inverse710) (
  Nat.add (scale (mul3 a b c ⟨18,0,9⟩) case5Inverse711) (
  Nat.add (scale (mul3 a b c ⟨20,0,9⟩) case5Inverse712) (
  Nat.add (scale (mul3 a b c ⟨22,0,9⟩) case5Inverse713) (
  Nat.add (scale (mul3 a b c ⟨24,0,9⟩) case5Inverse714) (
  Nat.add (scale (mul3 a b c ⟨26,0,9⟩) case5Inverse715) (
  Nat.add (scale (mul3 a b c ⟨0,2,9⟩) case5Inverse716) (
  Nat.add (scale (mul3 a b c ⟨2,2,9⟩) case5Inverse717) (
  Nat.add (scale (mul3 a b c ⟨4,2,9⟩) case5Inverse718) (
  Nat.add (scale (mul3 a b c ⟨6,2,9⟩) case5Inverse719) (
    case5Dot720 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot624 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨0,12,7⟩) case5Inverse624) (
  Nat.add (scale (mul3 a b c ⟨2,12,7⟩) case5Inverse625) (
  Nat.add (scale (mul3 a b c ⟨4,12,7⟩) case5Inverse626) (
  Nat.add (scale (mul3 a b c ⟨6,12,7⟩) case5Inverse627) (
  Nat.add (scale (mul3 a b c ⟨8,12,7⟩) case5Inverse628) (
  Nat.add (scale (mul3 a b c ⟨0,14,7⟩) case5Inverse629) (
  Nat.add (scale (mul3 a b c ⟨2,14,7⟩) case5Inverse630) (
  Nat.add (scale (mul3 a b c ⟨4,14,7⟩) case5Inverse631) (
  Nat.add (scale (mul3 a b c ⟨0,0,8⟩) case5Inverse632) (
  Nat.add (scale (mul3 a b c ⟨2,0,8⟩) case5Inverse633) (
  Nat.add (scale (mul3 a b c ⟨4,0,8⟩) case5Inverse634) (
  Nat.add (scale (mul3 a b c ⟨6,0,8⟩) case5Inverse635) (
  Nat.add (scale (mul3 a b c ⟨8,0,8⟩) case5Inverse636) (
  Nat.add (scale (mul3 a b c ⟨10,0,8⟩) case5Inverse637) (
  Nat.add (scale (mul3 a b c ⟨12,0,8⟩) case5Inverse638) (
  Nat.add (scale (mul3 a b c ⟨14,0,8⟩) case5Inverse639) (
  Nat.add (scale (mul3 a b c ⟨16,0,8⟩) case5Inverse640) (
  Nat.add (scale (mul3 a b c ⟨18,0,8⟩) case5Inverse641) (
  Nat.add (scale (mul3 a b c ⟨20,0,8⟩) case5Inverse642) (
  Nat.add (scale (mul3 a b c ⟨22,0,8⟩) case5Inverse643) (
  Nat.add (scale (mul3 a b c ⟨24,0,8⟩) case5Inverse644) (
  Nat.add (scale (mul3 a b c ⟨26,0,8⟩) case5Inverse645) (
  Nat.add (scale (mul3 a b c ⟨28,0,8⟩) case5Inverse646) (
  Nat.add (scale (mul3 a b c ⟨0,2,8⟩) case5Inverse647) (
  Nat.add (scale (mul3 a b c ⟨2,2,8⟩) case5Inverse648) (
  Nat.add (scale (mul3 a b c ⟨4,2,8⟩) case5Inverse649) (
  Nat.add (scale (mul3 a b c ⟨6,2,8⟩) case5Inverse650) (
  Nat.add (scale (mul3 a b c ⟨8,2,8⟩) case5Inverse651) (
  Nat.add (scale (mul3 a b c ⟨10,2,8⟩) case5Inverse652) (
  Nat.add (scale (mul3 a b c ⟨12,2,8⟩) case5Inverse653) (
  Nat.add (scale (mul3 a b c ⟨14,2,8⟩) case5Inverse654) (
  Nat.add (scale (mul3 a b c ⟨16,2,8⟩) case5Inverse655) (
  Nat.add (scale (mul3 a b c ⟨18,2,8⟩) case5Inverse656) (
  Nat.add (scale (mul3 a b c ⟨20,2,8⟩) case5Inverse657) (
  Nat.add (scale (mul3 a b c ⟨22,2,8⟩) case5Inverse658) (
  Nat.add (scale (mul3 a b c ⟨24,2,8⟩) case5Inverse659) (
  Nat.add (scale (mul3 a b c ⟨0,4,8⟩) case5Inverse660) (
  Nat.add (scale (mul3 a b c ⟨2,4,8⟩) case5Inverse661) (
  Nat.add (scale (mul3 a b c ⟨4,4,8⟩) case5Inverse662) (
  Nat.add (scale (mul3 a b c ⟨6,4,8⟩) case5Inverse663) (
  Nat.add (scale (mul3 a b c ⟨8,4,8⟩) case5Inverse664) (
  Nat.add (scale (mul3 a b c ⟨10,4,8⟩) case5Inverse665) (
  Nat.add (scale (mul3 a b c ⟨12,4,8⟩) case5Inverse666) (
  Nat.add (scale (mul3 a b c ⟨14,4,8⟩) case5Inverse667) (
  Nat.add (scale (mul3 a b c ⟨16,4,8⟩) case5Inverse668) (
  Nat.add (scale (mul3 a b c ⟨18,4,8⟩) case5Inverse669) (
  Nat.add (scale (mul3 a b c ⟨20,4,8⟩) case5Inverse670) (
  Nat.add (scale (mul3 a b c ⟨0,6,8⟩) case5Inverse671) (
    case5Dot672 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot576 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨2,2,7⟩) case5Inverse576) (
  Nat.add (scale (mul3 a b c ⟨4,2,7⟩) case5Inverse577) (
  Nat.add (scale (mul3 a b c ⟨6,2,7⟩) case5Inverse578) (
  Nat.add (scale (mul3 a b c ⟨8,2,7⟩) case5Inverse579) (
  Nat.add (scale (mul3 a b c ⟨10,2,7⟩) case5Inverse580) (
  Nat.add (scale (mul3 a b c ⟨12,2,7⟩) case5Inverse581) (
  Nat.add (scale (mul3 a b c ⟨14,2,7⟩) case5Inverse582) (
  Nat.add (scale (mul3 a b c ⟨16,2,7⟩) case5Inverse583) (
  Nat.add (scale (mul3 a b c ⟨18,2,7⟩) case5Inverse584) (
  Nat.add (scale (mul3 a b c ⟨20,2,7⟩) case5Inverse585) (
  Nat.add (scale (mul3 a b c ⟨22,2,7⟩) case5Inverse586) (
  Nat.add (scale (mul3 a b c ⟨24,2,7⟩) case5Inverse587) (
  Nat.add (scale (mul3 a b c ⟨0,4,7⟩) case5Inverse588) (
  Nat.add (scale (mul3 a b c ⟨2,4,7⟩) case5Inverse589) (
  Nat.add (scale (mul3 a b c ⟨4,4,7⟩) case5Inverse590) (
  Nat.add (scale (mul3 a b c ⟨6,4,7⟩) case5Inverse591) (
  Nat.add (scale (mul3 a b c ⟨8,4,7⟩) case5Inverse592) (
  Nat.add (scale (mul3 a b c ⟨10,4,7⟩) case5Inverse593) (
  Nat.add (scale (mul3 a b c ⟨12,4,7⟩) case5Inverse594) (
  Nat.add (scale (mul3 a b c ⟨14,4,7⟩) case5Inverse595) (
  Nat.add (scale (mul3 a b c ⟨16,4,7⟩) case5Inverse596) (
  Nat.add (scale (mul3 a b c ⟨18,4,7⟩) case5Inverse597) (
  Nat.add (scale (mul3 a b c ⟨20,4,7⟩) case5Inverse598) (
  Nat.add (scale (mul3 a b c ⟨22,4,7⟩) case5Inverse599) (
  Nat.add (scale (mul3 a b c ⟨0,6,7⟩) case5Inverse600) (
  Nat.add (scale (mul3 a b c ⟨2,6,7⟩) case5Inverse601) (
  Nat.add (scale (mul3 a b c ⟨4,6,7⟩) case5Inverse602) (
  Nat.add (scale (mul3 a b c ⟨6,6,7⟩) case5Inverse603) (
  Nat.add (scale (mul3 a b c ⟨8,6,7⟩) case5Inverse604) (
  Nat.add (scale (mul3 a b c ⟨10,6,7⟩) case5Inverse605) (
  Nat.add (scale (mul3 a b c ⟨12,6,7⟩) case5Inverse606) (
  Nat.add (scale (mul3 a b c ⟨14,6,7⟩) case5Inverse607) (
  Nat.add (scale (mul3 a b c ⟨16,6,7⟩) case5Inverse608) (
  Nat.add (scale (mul3 a b c ⟨18,6,7⟩) case5Inverse609) (
  Nat.add (scale (mul3 a b c ⟨0,8,7⟩) case5Inverse610) (
  Nat.add (scale (mul3 a b c ⟨2,8,7⟩) case5Inverse611) (
  Nat.add (scale (mul3 a b c ⟨4,8,7⟩) case5Inverse612) (
  Nat.add (scale (mul3 a b c ⟨6,8,7⟩) case5Inverse613) (
  Nat.add (scale (mul3 a b c ⟨8,8,7⟩) case5Inverse614) (
  Nat.add (scale (mul3 a b c ⟨10,8,7⟩) case5Inverse615) (
  Nat.add (scale (mul3 a b c ⟨12,8,7⟩) case5Inverse616) (
  Nat.add (scale (mul3 a b c ⟨14,8,7⟩) case5Inverse617) (
  Nat.add (scale (mul3 a b c ⟨0,10,7⟩) case5Inverse618) (
  Nat.add (scale (mul3 a b c ⟨2,10,7⟩) case5Inverse619) (
  Nat.add (scale (mul3 a b c ⟨4,10,7⟩) case5Inverse620) (
  Nat.add (scale (mul3 a b c ⟨6,10,7⟩) case5Inverse621) (
  Nat.add (scale (mul3 a b c ⟨8,10,7⟩) case5Inverse622) (
  Nat.add (scale (mul3 a b c ⟨10,10,7⟩) case5Inverse623) (
    case5Dot624 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot528 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨2,6,6⟩) case5Inverse528) (
  Nat.add (scale (mul3 a b c ⟨4,6,6⟩) case5Inverse529) (
  Nat.add (scale (mul3 a b c ⟨6,6,6⟩) case5Inverse530) (
  Nat.add (scale (mul3 a b c ⟨8,6,6⟩) case5Inverse531) (
  Nat.add (scale (mul3 a b c ⟨10,6,6⟩) case5Inverse532) (
  Nat.add (scale (mul3 a b c ⟨12,6,6⟩) case5Inverse533) (
  Nat.add (scale (mul3 a b c ⟨14,6,6⟩) case5Inverse534) (
  Nat.add (scale (mul3 a b c ⟨16,6,6⟩) case5Inverse535) (
  Nat.add (scale (mul3 a b c ⟨18,6,6⟩) case5Inverse536) (
  Nat.add (scale (mul3 a b c ⟨0,8,6⟩) case5Inverse537) (
  Nat.add (scale (mul3 a b c ⟨2,8,6⟩) case5Inverse538) (
  Nat.add (scale (mul3 a b c ⟨4,8,6⟩) case5Inverse539) (
  Nat.add (scale (mul3 a b c ⟨6,8,6⟩) case5Inverse540) (
  Nat.add (scale (mul3 a b c ⟨8,8,6⟩) case5Inverse541) (
  Nat.add (scale (mul3 a b c ⟨10,8,6⟩) case5Inverse542) (
  Nat.add (scale (mul3 a b c ⟨12,8,6⟩) case5Inverse543) (
  Nat.add (scale (mul3 a b c ⟨14,8,6⟩) case5Inverse544) (
  Nat.add (scale (mul3 a b c ⟨0,10,6⟩) case5Inverse545) (
  Nat.add (scale (mul3 a b c ⟨2,10,6⟩) case5Inverse546) (
  Nat.add (scale (mul3 a b c ⟨4,10,6⟩) case5Inverse547) (
  Nat.add (scale (mul3 a b c ⟨6,10,6⟩) case5Inverse548) (
  Nat.add (scale (mul3 a b c ⟨8,10,6⟩) case5Inverse549) (
  Nat.add (scale (mul3 a b c ⟨10,10,6⟩) case5Inverse550) (
  Nat.add (scale (mul3 a b c ⟨12,10,6⟩) case5Inverse551) (
  Nat.add (scale (mul3 a b c ⟨0,12,6⟩) case5Inverse552) (
  Nat.add (scale (mul3 a b c ⟨2,12,6⟩) case5Inverse553) (
  Nat.add (scale (mul3 a b c ⟨4,12,6⟩) case5Inverse554) (
  Nat.add (scale (mul3 a b c ⟨6,12,6⟩) case5Inverse555) (
  Nat.add (scale (mul3 a b c ⟨8,12,6⟩) case5Inverse556) (
  Nat.add (scale (mul3 a b c ⟨0,14,6⟩) case5Inverse557) (
  Nat.add (scale (mul3 a b c ⟨2,14,6⟩) case5Inverse558) (
  Nat.add (scale (mul3 a b c ⟨4,14,6⟩) case5Inverse559) (
  Nat.add (scale (mul3 a b c ⟨0,0,7⟩) case5Inverse560) (
  Nat.add (scale (mul3 a b c ⟨2,0,7⟩) case5Inverse561) (
  Nat.add (scale (mul3 a b c ⟨4,0,7⟩) case5Inverse562) (
  Nat.add (scale (mul3 a b c ⟨6,0,7⟩) case5Inverse563) (
  Nat.add (scale (mul3 a b c ⟨8,0,7⟩) case5Inverse564) (
  Nat.add (scale (mul3 a b c ⟨10,0,7⟩) case5Inverse565) (
  Nat.add (scale (mul3 a b c ⟨12,0,7⟩) case5Inverse566) (
  Nat.add (scale (mul3 a b c ⟨14,0,7⟩) case5Inverse567) (
  Nat.add (scale (mul3 a b c ⟨16,0,7⟩) case5Inverse568) (
  Nat.add (scale (mul3 a b c ⟨18,0,7⟩) case5Inverse569) (
  Nat.add (scale (mul3 a b c ⟨20,0,7⟩) case5Inverse570) (
  Nat.add (scale (mul3 a b c ⟨22,0,7⟩) case5Inverse571) (
  Nat.add (scale (mul3 a b c ⟨24,0,7⟩) case5Inverse572) (
  Nat.add (scale (mul3 a b c ⟨26,0,7⟩) case5Inverse573) (
  Nat.add (scale (mul3 a b c ⟨28,0,7⟩) case5Inverse574) (
  Nat.add (scale (mul3 a b c ⟨0,2,7⟩) case5Inverse575) (
    case5Dot576 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot480 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨4,12,5⟩) case5Inverse480) (
  Nat.add (scale (mul3 a b c ⟨6,12,5⟩) case5Inverse481) (
  Nat.add (scale (mul3 a b c ⟨8,12,5⟩) case5Inverse482) (
  Nat.add (scale (mul3 a b c ⟨0,14,5⟩) case5Inverse483) (
  Nat.add (scale (mul3 a b c ⟨2,14,5⟩) case5Inverse484) (
  Nat.add (scale (mul3 a b c ⟨4,14,5⟩) case5Inverse485) (
  Nat.add (scale (mul3 a b c ⟨0,0,6⟩) case5Inverse486) (
  Nat.add (scale (mul3 a b c ⟨2,0,6⟩) case5Inverse487) (
  Nat.add (scale (mul3 a b c ⟨4,0,6⟩) case5Inverse488) (
  Nat.add (scale (mul3 a b c ⟨6,0,6⟩) case5Inverse489) (
  Nat.add (scale (mul3 a b c ⟨8,0,6⟩) case5Inverse490) (
  Nat.add (scale (mul3 a b c ⟨10,0,6⟩) case5Inverse491) (
  Nat.add (scale (mul3 a b c ⟨12,0,6⟩) case5Inverse492) (
  Nat.add (scale (mul3 a b c ⟨14,0,6⟩) case5Inverse493) (
  Nat.add (scale (mul3 a b c ⟨16,0,6⟩) case5Inverse494) (
  Nat.add (scale (mul3 a b c ⟨18,0,6⟩) case5Inverse495) (
  Nat.add (scale (mul3 a b c ⟨20,0,6⟩) case5Inverse496) (
  Nat.add (scale (mul3 a b c ⟨22,0,6⟩) case5Inverse497) (
  Nat.add (scale (mul3 a b c ⟨24,0,6⟩) case5Inverse498) (
  Nat.add (scale (mul3 a b c ⟨26,0,6⟩) case5Inverse499) (
  Nat.add (scale (mul3 a b c ⟨28,0,6⟩) case5Inverse500) (
  Nat.add (scale (mul3 a b c ⟨0,2,6⟩) case5Inverse501) (
  Nat.add (scale (mul3 a b c ⟨2,2,6⟩) case5Inverse502) (
  Nat.add (scale (mul3 a b c ⟨4,2,6⟩) case5Inverse503) (
  Nat.add (scale (mul3 a b c ⟨6,2,6⟩) case5Inverse504) (
  Nat.add (scale (mul3 a b c ⟨8,2,6⟩) case5Inverse505) (
  Nat.add (scale (mul3 a b c ⟨10,2,6⟩) case5Inverse506) (
  Nat.add (scale (mul3 a b c ⟨12,2,6⟩) case5Inverse507) (
  Nat.add (scale (mul3 a b c ⟨14,2,6⟩) case5Inverse508) (
  Nat.add (scale (mul3 a b c ⟨16,2,6⟩) case5Inverse509) (
  Nat.add (scale (mul3 a b c ⟨18,2,6⟩) case5Inverse510) (
  Nat.add (scale (mul3 a b c ⟨20,2,6⟩) case5Inverse511) (
  Nat.add (scale (mul3 a b c ⟨22,2,6⟩) case5Inverse512) (
  Nat.add (scale (mul3 a b c ⟨24,2,6⟩) case5Inverse513) (
  Nat.add (scale (mul3 a b c ⟨26,2,6⟩) case5Inverse514) (
  Nat.add (scale (mul3 a b c ⟨0,4,6⟩) case5Inverse515) (
  Nat.add (scale (mul3 a b c ⟨2,4,6⟩) case5Inverse516) (
  Nat.add (scale (mul3 a b c ⟨4,4,6⟩) case5Inverse517) (
  Nat.add (scale (mul3 a b c ⟨6,4,6⟩) case5Inverse518) (
  Nat.add (scale (mul3 a b c ⟨8,4,6⟩) case5Inverse519) (
  Nat.add (scale (mul3 a b c ⟨10,4,6⟩) case5Inverse520) (
  Nat.add (scale (mul3 a b c ⟨12,4,6⟩) case5Inverse521) (
  Nat.add (scale (mul3 a b c ⟨14,4,6⟩) case5Inverse522) (
  Nat.add (scale (mul3 a b c ⟨16,4,6⟩) case5Inverse523) (
  Nat.add (scale (mul3 a b c ⟨18,4,6⟩) case5Inverse524) (
  Nat.add (scale (mul3 a b c ⟨20,4,6⟩) case5Inverse525) (
  Nat.add (scale (mul3 a b c ⟨22,4,6⟩) case5Inverse526) (
  Nat.add (scale (mul3 a b c ⟨0,6,6⟩) case5Inverse527) (
    case5Dot528 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot432 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨12,2,5⟩) case5Inverse432) (
  Nat.add (scale (mul3 a b c ⟨14,2,5⟩) case5Inverse433) (
  Nat.add (scale (mul3 a b c ⟨16,2,5⟩) case5Inverse434) (
  Nat.add (scale (mul3 a b c ⟨18,2,5⟩) case5Inverse435) (
  Nat.add (scale (mul3 a b c ⟨20,2,5⟩) case5Inverse436) (
  Nat.add (scale (mul3 a b c ⟨22,2,5⟩) case5Inverse437) (
  Nat.add (scale (mul3 a b c ⟨24,2,5⟩) case5Inverse438) (
  Nat.add (scale (mul3 a b c ⟨26,2,5⟩) case5Inverse439) (
  Nat.add (scale (mul3 a b c ⟨0,4,5⟩) case5Inverse440) (
  Nat.add (scale (mul3 a b c ⟨2,4,5⟩) case5Inverse441) (
  Nat.add (scale (mul3 a b c ⟨4,4,5⟩) case5Inverse442) (
  Nat.add (scale (mul3 a b c ⟨6,4,5⟩) case5Inverse443) (
  Nat.add (scale (mul3 a b c ⟨8,4,5⟩) case5Inverse444) (
  Nat.add (scale (mul3 a b c ⟨10,4,5⟩) case5Inverse445) (
  Nat.add (scale (mul3 a b c ⟨12,4,5⟩) case5Inverse446) (
  Nat.add (scale (mul3 a b c ⟨14,4,5⟩) case5Inverse447) (
  Nat.add (scale (mul3 a b c ⟨16,4,5⟩) case5Inverse448) (
  Nat.add (scale (mul3 a b c ⟨18,4,5⟩) case5Inverse449) (
  Nat.add (scale (mul3 a b c ⟨20,4,5⟩) case5Inverse450) (
  Nat.add (scale (mul3 a b c ⟨22,4,5⟩) case5Inverse451) (
  Nat.add (scale (mul3 a b c ⟨0,6,5⟩) case5Inverse452) (
  Nat.add (scale (mul3 a b c ⟨2,6,5⟩) case5Inverse453) (
  Nat.add (scale (mul3 a b c ⟨4,6,5⟩) case5Inverse454) (
  Nat.add (scale (mul3 a b c ⟨6,6,5⟩) case5Inverse455) (
  Nat.add (scale (mul3 a b c ⟨8,6,5⟩) case5Inverse456) (
  Nat.add (scale (mul3 a b c ⟨10,6,5⟩) case5Inverse457) (
  Nat.add (scale (mul3 a b c ⟨12,6,5⟩) case5Inverse458) (
  Nat.add (scale (mul3 a b c ⟨14,6,5⟩) case5Inverse459) (
  Nat.add (scale (mul3 a b c ⟨16,6,5⟩) case5Inverse460) (
  Nat.add (scale (mul3 a b c ⟨18,6,5⟩) case5Inverse461) (
  Nat.add (scale (mul3 a b c ⟨0,8,5⟩) case5Inverse462) (
  Nat.add (scale (mul3 a b c ⟨2,8,5⟩) case5Inverse463) (
  Nat.add (scale (mul3 a b c ⟨4,8,5⟩) case5Inverse464) (
  Nat.add (scale (mul3 a b c ⟨6,8,5⟩) case5Inverse465) (
  Nat.add (scale (mul3 a b c ⟨8,8,5⟩) case5Inverse466) (
  Nat.add (scale (mul3 a b c ⟨10,8,5⟩) case5Inverse467) (
  Nat.add (scale (mul3 a b c ⟨12,8,5⟩) case5Inverse468) (
  Nat.add (scale (mul3 a b c ⟨14,8,5⟩) case5Inverse469) (
  Nat.add (scale (mul3 a b c ⟨16,8,5⟩) case5Inverse470) (
  Nat.add (scale (mul3 a b c ⟨0,10,5⟩) case5Inverse471) (
  Nat.add (scale (mul3 a b c ⟨2,10,5⟩) case5Inverse472) (
  Nat.add (scale (mul3 a b c ⟨4,10,5⟩) case5Inverse473) (
  Nat.add (scale (mul3 a b c ⟨6,10,5⟩) case5Inverse474) (
  Nat.add (scale (mul3 a b c ⟨8,10,5⟩) case5Inverse475) (
  Nat.add (scale (mul3 a b c ⟨10,10,5⟩) case5Inverse476) (
  Nat.add (scale (mul3 a b c ⟨12,10,5⟩) case5Inverse477) (
  Nat.add (scale (mul3 a b c ⟨0,12,5⟩) case5Inverse478) (
  Nat.add (scale (mul3 a b c ⟨2,12,5⟩) case5Inverse479) (
    case5Dot480 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot384 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨20,6,4⟩) case5Inverse384) (
  Nat.add (scale (mul3 a b c ⟨0,8,4⟩) case5Inverse385) (
  Nat.add (scale (mul3 a b c ⟨2,8,4⟩) case5Inverse386) (
  Nat.add (scale (mul3 a b c ⟨4,8,4⟩) case5Inverse387) (
  Nat.add (scale (mul3 a b c ⟨6,8,4⟩) case5Inverse388) (
  Nat.add (scale (mul3 a b c ⟨8,8,4⟩) case5Inverse389) (
  Nat.add (scale (mul3 a b c ⟨10,8,4⟩) case5Inverse390) (
  Nat.add (scale (mul3 a b c ⟨12,8,4⟩) case5Inverse391) (
  Nat.add (scale (mul3 a b c ⟨14,8,4⟩) case5Inverse392) (
  Nat.add (scale (mul3 a b c ⟨16,8,4⟩) case5Inverse393) (
  Nat.add (scale (mul3 a b c ⟨0,10,4⟩) case5Inverse394) (
  Nat.add (scale (mul3 a b c ⟨2,10,4⟩) case5Inverse395) (
  Nat.add (scale (mul3 a b c ⟨4,10,4⟩) case5Inverse396) (
  Nat.add (scale (mul3 a b c ⟨6,10,4⟩) case5Inverse397) (
  Nat.add (scale (mul3 a b c ⟨8,10,4⟩) case5Inverse398) (
  Nat.add (scale (mul3 a b c ⟨10,10,4⟩) case5Inverse399) (
  Nat.add (scale (mul3 a b c ⟨12,10,4⟩) case5Inverse400) (
  Nat.add (scale (mul3 a b c ⟨0,12,4⟩) case5Inverse401) (
  Nat.add (scale (mul3 a b c ⟨2,12,4⟩) case5Inverse402) (
  Nat.add (scale (mul3 a b c ⟨4,12,4⟩) case5Inverse403) (
  Nat.add (scale (mul3 a b c ⟨6,12,4⟩) case5Inverse404) (
  Nat.add (scale (mul3 a b c ⟨8,12,4⟩) case5Inverse405) (
  Nat.add (scale (mul3 a b c ⟨0,14,4⟩) case5Inverse406) (
  Nat.add (scale (mul3 a b c ⟨2,14,4⟩) case5Inverse407) (
  Nat.add (scale (mul3 a b c ⟨4,14,4⟩) case5Inverse408) (
  Nat.add (scale (mul3 a b c ⟨6,14,4⟩) case5Inverse409) (
  Nat.add (scale (mul3 a b c ⟨0,0,5⟩) case5Inverse410) (
  Nat.add (scale (mul3 a b c ⟨2,0,5⟩) case5Inverse411) (
  Nat.add (scale (mul3 a b c ⟨4,0,5⟩) case5Inverse412) (
  Nat.add (scale (mul3 a b c ⟨6,0,5⟩) case5Inverse413) (
  Nat.add (scale (mul3 a b c ⟨8,0,5⟩) case5Inverse414) (
  Nat.add (scale (mul3 a b c ⟨10,0,5⟩) case5Inverse415) (
  Nat.add (scale (mul3 a b c ⟨12,0,5⟩) case5Inverse416) (
  Nat.add (scale (mul3 a b c ⟨14,0,5⟩) case5Inverse417) (
  Nat.add (scale (mul3 a b c ⟨16,0,5⟩) case5Inverse418) (
  Nat.add (scale (mul3 a b c ⟨18,0,5⟩) case5Inverse419) (
  Nat.add (scale (mul3 a b c ⟨20,0,5⟩) case5Inverse420) (
  Nat.add (scale (mul3 a b c ⟨22,0,5⟩) case5Inverse421) (
  Nat.add (scale (mul3 a b c ⟨24,0,5⟩) case5Inverse422) (
  Nat.add (scale (mul3 a b c ⟨26,0,5⟩) case5Inverse423) (
  Nat.add (scale (mul3 a b c ⟨28,0,5⟩) case5Inverse424) (
  Nat.add (scale (mul3 a b c ⟨30,0,5⟩) case5Inverse425) (
  Nat.add (scale (mul3 a b c ⟨0,2,5⟩) case5Inverse426) (
  Nat.add (scale (mul3 a b c ⟨2,2,5⟩) case5Inverse427) (
  Nat.add (scale (mul3 a b c ⟨4,2,5⟩) case5Inverse428) (
  Nat.add (scale (mul3 a b c ⟨6,2,5⟩) case5Inverse429) (
  Nat.add (scale (mul3 a b c ⟨8,2,5⟩) case5Inverse430) (
  Nat.add (scale (mul3 a b c ⟨10,2,5⟩) case5Inverse431) (
    case5Dot432 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot336 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨8,0,4⟩) case5Inverse336) (
  Nat.add (scale (mul3 a b c ⟨10,0,4⟩) case5Inverse337) (
  Nat.add (scale (mul3 a b c ⟨12,0,4⟩) case5Inverse338) (
  Nat.add (scale (mul3 a b c ⟨14,0,4⟩) case5Inverse339) (
  Nat.add (scale (mul3 a b c ⟨16,0,4⟩) case5Inverse340) (
  Nat.add (scale (mul3 a b c ⟨18,0,4⟩) case5Inverse341) (
  Nat.add (scale (mul3 a b c ⟨20,0,4⟩) case5Inverse342) (
  Nat.add (scale (mul3 a b c ⟨22,0,4⟩) case5Inverse343) (
  Nat.add (scale (mul3 a b c ⟨24,0,4⟩) case5Inverse344) (
  Nat.add (scale (mul3 a b c ⟨26,0,4⟩) case5Inverse345) (
  Nat.add (scale (mul3 a b c ⟨28,0,4⟩) case5Inverse346) (
  Nat.add (scale (mul3 a b c ⟨30,0,4⟩) case5Inverse347) (
  Nat.add (scale (mul3 a b c ⟨0,2,4⟩) case5Inverse348) (
  Nat.add (scale (mul3 a b c ⟨2,2,4⟩) case5Inverse349) (
  Nat.add (scale (mul3 a b c ⟨4,2,4⟩) case5Inverse350) (
  Nat.add (scale (mul3 a b c ⟨6,2,4⟩) case5Inverse351) (
  Nat.add (scale (mul3 a b c ⟨8,2,4⟩) case5Inverse352) (
  Nat.add (scale (mul3 a b c ⟨10,2,4⟩) case5Inverse353) (
  Nat.add (scale (mul3 a b c ⟨12,2,4⟩) case5Inverse354) (
  Nat.add (scale (mul3 a b c ⟨14,2,4⟩) case5Inverse355) (
  Nat.add (scale (mul3 a b c ⟨16,2,4⟩) case5Inverse356) (
  Nat.add (scale (mul3 a b c ⟨18,2,4⟩) case5Inverse357) (
  Nat.add (scale (mul3 a b c ⟨20,2,4⟩) case5Inverse358) (
  Nat.add (scale (mul3 a b c ⟨22,2,4⟩) case5Inverse359) (
  Nat.add (scale (mul3 a b c ⟨24,2,4⟩) case5Inverse360) (
  Nat.add (scale (mul3 a b c ⟨26,2,4⟩) case5Inverse361) (
  Nat.add (scale (mul3 a b c ⟨0,4,4⟩) case5Inverse362) (
  Nat.add (scale (mul3 a b c ⟨2,4,4⟩) case5Inverse363) (
  Nat.add (scale (mul3 a b c ⟨4,4,4⟩) case5Inverse364) (
  Nat.add (scale (mul3 a b c ⟨6,4,4⟩) case5Inverse365) (
  Nat.add (scale (mul3 a b c ⟨8,4,4⟩) case5Inverse366) (
  Nat.add (scale (mul3 a b c ⟨10,4,4⟩) case5Inverse367) (
  Nat.add (scale (mul3 a b c ⟨12,4,4⟩) case5Inverse368) (
  Nat.add (scale (mul3 a b c ⟨14,4,4⟩) case5Inverse369) (
  Nat.add (scale (mul3 a b c ⟨16,4,4⟩) case5Inverse370) (
  Nat.add (scale (mul3 a b c ⟨18,4,4⟩) case5Inverse371) (
  Nat.add (scale (mul3 a b c ⟨20,4,4⟩) case5Inverse372) (
  Nat.add (scale (mul3 a b c ⟨22,4,4⟩) case5Inverse373) (
  Nat.add (scale (mul3 a b c ⟨0,6,4⟩) case5Inverse374) (
  Nat.add (scale (mul3 a b c ⟨2,6,4⟩) case5Inverse375) (
  Nat.add (scale (mul3 a b c ⟨4,6,4⟩) case5Inverse376) (
  Nat.add (scale (mul3 a b c ⟨6,6,4⟩) case5Inverse377) (
  Nat.add (scale (mul3 a b c ⟨8,6,4⟩) case5Inverse378) (
  Nat.add (scale (mul3 a b c ⟨10,6,4⟩) case5Inverse379) (
  Nat.add (scale (mul3 a b c ⟨12,6,4⟩) case5Inverse380) (
  Nat.add (scale (mul3 a b c ⟨14,6,4⟩) case5Inverse381) (
  Nat.add (scale (mul3 a b c ⟨16,6,4⟩) case5Inverse382) (
  Nat.add (scale (mul3 a b c ⟨18,6,4⟩) case5Inverse383) (
    case5Dot384 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot288 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨12,4,3⟩) case5Inverse288) (
  Nat.add (scale (mul3 a b c ⟨14,4,3⟩) case5Inverse289) (
  Nat.add (scale (mul3 a b c ⟨16,4,3⟩) case5Inverse290) (
  Nat.add (scale (mul3 a b c ⟨18,4,3⟩) case5Inverse291) (
  Nat.add (scale (mul3 a b c ⟨20,4,3⟩) case5Inverse292) (
  Nat.add (scale (mul3 a b c ⟨22,4,3⟩) case5Inverse293) (
  Nat.add (scale (mul3 a b c ⟨24,4,3⟩) case5Inverse294) (
  Nat.add (scale (mul3 a b c ⟨0,6,3⟩) case5Inverse295) (
  Nat.add (scale (mul3 a b c ⟨2,6,3⟩) case5Inverse296) (
  Nat.add (scale (mul3 a b c ⟨4,6,3⟩) case5Inverse297) (
  Nat.add (scale (mul3 a b c ⟨6,6,3⟩) case5Inverse298) (
  Nat.add (scale (mul3 a b c ⟨8,6,3⟩) case5Inverse299) (
  Nat.add (scale (mul3 a b c ⟨10,6,3⟩) case5Inverse300) (
  Nat.add (scale (mul3 a b c ⟨12,6,3⟩) case5Inverse301) (
  Nat.add (scale (mul3 a b c ⟨14,6,3⟩) case5Inverse302) (
  Nat.add (scale (mul3 a b c ⟨16,6,3⟩) case5Inverse303) (
  Nat.add (scale (mul3 a b c ⟨18,6,3⟩) case5Inverse304) (
  Nat.add (scale (mul3 a b c ⟨20,6,3⟩) case5Inverse305) (
  Nat.add (scale (mul3 a b c ⟨0,8,3⟩) case5Inverse306) (
  Nat.add (scale (mul3 a b c ⟨2,8,3⟩) case5Inverse307) (
  Nat.add (scale (mul3 a b c ⟨4,8,3⟩) case5Inverse308) (
  Nat.add (scale (mul3 a b c ⟨6,8,3⟩) case5Inverse309) (
  Nat.add (scale (mul3 a b c ⟨8,8,3⟩) case5Inverse310) (
  Nat.add (scale (mul3 a b c ⟨10,8,3⟩) case5Inverse311) (
  Nat.add (scale (mul3 a b c ⟨12,8,3⟩) case5Inverse312) (
  Nat.add (scale (mul3 a b c ⟨14,8,3⟩) case5Inverse313) (
  Nat.add (scale (mul3 a b c ⟨16,8,3⟩) case5Inverse314) (
  Nat.add (scale (mul3 a b c ⟨0,10,3⟩) case5Inverse315) (
  Nat.add (scale (mul3 a b c ⟨2,10,3⟩) case5Inverse316) (
  Nat.add (scale (mul3 a b c ⟨4,10,3⟩) case5Inverse317) (
  Nat.add (scale (mul3 a b c ⟨6,10,3⟩) case5Inverse318) (
  Nat.add (scale (mul3 a b c ⟨8,10,3⟩) case5Inverse319) (
  Nat.add (scale (mul3 a b c ⟨10,10,3⟩) case5Inverse320) (
  Nat.add (scale (mul3 a b c ⟨12,10,3⟩) case5Inverse321) (
  Nat.add (scale (mul3 a b c ⟨0,12,3⟩) case5Inverse322) (
  Nat.add (scale (mul3 a b c ⟨2,12,3⟩) case5Inverse323) (
  Nat.add (scale (mul3 a b c ⟨4,12,3⟩) case5Inverse324) (
  Nat.add (scale (mul3 a b c ⟨6,12,3⟩) case5Inverse325) (
  Nat.add (scale (mul3 a b c ⟨8,12,3⟩) case5Inverse326) (
  Nat.add (scale (mul3 a b c ⟨10,12,3⟩) case5Inverse327) (
  Nat.add (scale (mul3 a b c ⟨0,14,3⟩) case5Inverse328) (
  Nat.add (scale (mul3 a b c ⟨2,14,3⟩) case5Inverse329) (
  Nat.add (scale (mul3 a b c ⟨4,14,3⟩) case5Inverse330) (
  Nat.add (scale (mul3 a b c ⟨6,14,3⟩) case5Inverse331) (
  Nat.add (scale (mul3 a b c ⟨0,0,4⟩) case5Inverse332) (
  Nat.add (scale (mul3 a b c ⟨2,0,4⟩) case5Inverse333) (
  Nat.add (scale (mul3 a b c ⟨4,0,4⟩) case5Inverse334) (
  Nat.add (scale (mul3 a b c ⟨6,0,4⟩) case5Inverse335) (
    case5Dot336 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot240 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨12,10,2⟩) case5Inverse240) (
  Nat.add (scale (mul3 a b c ⟨14,10,2⟩) case5Inverse241) (
  Nat.add (scale (mul3 a b c ⟨0,12,2⟩) case5Inverse242) (
  Nat.add (scale (mul3 a b c ⟨2,12,2⟩) case5Inverse243) (
  Nat.add (scale (mul3 a b c ⟨4,12,2⟩) case5Inverse244) (
  Nat.add (scale (mul3 a b c ⟨6,12,2⟩) case5Inverse245) (
  Nat.add (scale (mul3 a b c ⟨8,12,2⟩) case5Inverse246) (
  Nat.add (scale (mul3 a b c ⟨10,12,2⟩) case5Inverse247) (
  Nat.add (scale (mul3 a b c ⟨0,14,2⟩) case5Inverse248) (
  Nat.add (scale (mul3 a b c ⟨2,14,2⟩) case5Inverse249) (
  Nat.add (scale (mul3 a b c ⟨4,14,2⟩) case5Inverse250) (
  Nat.add (scale (mul3 a b c ⟨6,14,2⟩) case5Inverse251) (
  Nat.add (scale (mul3 a b c ⟨0,0,3⟩) case5Inverse252) (
  Nat.add (scale (mul3 a b c ⟨2,0,3⟩) case5Inverse253) (
  Nat.add (scale (mul3 a b c ⟨4,0,3⟩) case5Inverse254) (
  Nat.add (scale (mul3 a b c ⟨6,0,3⟩) case5Inverse255) (
  Nat.add (scale (mul3 a b c ⟨8,0,3⟩) case5Inverse256) (
  Nat.add (scale (mul3 a b c ⟨10,0,3⟩) case5Inverse257) (
  Nat.add (scale (mul3 a b c ⟨12,0,3⟩) case5Inverse258) (
  Nat.add (scale (mul3 a b c ⟨14,0,3⟩) case5Inverse259) (
  Nat.add (scale (mul3 a b c ⟨16,0,3⟩) case5Inverse260) (
  Nat.add (scale (mul3 a b c ⟨18,0,3⟩) case5Inverse261) (
  Nat.add (scale (mul3 a b c ⟨20,0,3⟩) case5Inverse262) (
  Nat.add (scale (mul3 a b c ⟨22,0,3⟩) case5Inverse263) (
  Nat.add (scale (mul3 a b c ⟨24,0,3⟩) case5Inverse264) (
  Nat.add (scale (mul3 a b c ⟨26,0,3⟩) case5Inverse265) (
  Nat.add (scale (mul3 a b c ⟨28,0,3⟩) case5Inverse266) (
  Nat.add (scale (mul3 a b c ⟨30,0,3⟩) case5Inverse267) (
  Nat.add (scale (mul3 a b c ⟨0,2,3⟩) case5Inverse268) (
  Nat.add (scale (mul3 a b c ⟨2,2,3⟩) case5Inverse269) (
  Nat.add (scale (mul3 a b c ⟨4,2,3⟩) case5Inverse270) (
  Nat.add (scale (mul3 a b c ⟨6,2,3⟩) case5Inverse271) (
  Nat.add (scale (mul3 a b c ⟨8,2,3⟩) case5Inverse272) (
  Nat.add (scale (mul3 a b c ⟨10,2,3⟩) case5Inverse273) (
  Nat.add (scale (mul3 a b c ⟨12,2,3⟩) case5Inverse274) (
  Nat.add (scale (mul3 a b c ⟨14,2,3⟩) case5Inverse275) (
  Nat.add (scale (mul3 a b c ⟨16,2,3⟩) case5Inverse276) (
  Nat.add (scale (mul3 a b c ⟨18,2,3⟩) case5Inverse277) (
  Nat.add (scale (mul3 a b c ⟨20,2,3⟩) case5Inverse278) (
  Nat.add (scale (mul3 a b c ⟨22,2,3⟩) case5Inverse279) (
  Nat.add (scale (mul3 a b c ⟨24,2,3⟩) case5Inverse280) (
  Nat.add (scale (mul3 a b c ⟨26,2,3⟩) case5Inverse281) (
  Nat.add (scale (mul3 a b c ⟨0,4,3⟩) case5Inverse282) (
  Nat.add (scale (mul3 a b c ⟨2,4,3⟩) case5Inverse283) (
  Nat.add (scale (mul3 a b c ⟨4,4,3⟩) case5Inverse284) (
  Nat.add (scale (mul3 a b c ⟨6,4,3⟩) case5Inverse285) (
  Nat.add (scale (mul3 a b c ⟨8,4,3⟩) case5Inverse286) (
  Nat.add (scale (mul3 a b c ⟨10,4,3⟩) case5Inverse287) (
    case5Dot288 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot192 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨12,2,2⟩) case5Inverse192) (
  Nat.add (scale (mul3 a b c ⟨14,2,2⟩) case5Inverse193) (
  Nat.add (scale (mul3 a b c ⟨16,2,2⟩) case5Inverse194) (
  Nat.add (scale (mul3 a b c ⟨18,2,2⟩) case5Inverse195) (
  Nat.add (scale (mul3 a b c ⟨20,2,2⟩) case5Inverse196) (
  Nat.add (scale (mul3 a b c ⟨22,2,2⟩) case5Inverse197) (
  Nat.add (scale (mul3 a b c ⟨24,2,2⟩) case5Inverse198) (
  Nat.add (scale (mul3 a b c ⟨26,2,2⟩) case5Inverse199) (
  Nat.add (scale (mul3 a b c ⟨28,2,2⟩) case5Inverse200) (
  Nat.add (scale (mul3 a b c ⟨0,4,2⟩) case5Inverse201) (
  Nat.add (scale (mul3 a b c ⟨2,4,2⟩) case5Inverse202) (
  Nat.add (scale (mul3 a b c ⟨4,4,2⟩) case5Inverse203) (
  Nat.add (scale (mul3 a b c ⟨6,4,2⟩) case5Inverse204) (
  Nat.add (scale (mul3 a b c ⟨8,4,2⟩) case5Inverse205) (
  Nat.add (scale (mul3 a b c ⟨10,4,2⟩) case5Inverse206) (
  Nat.add (scale (mul3 a b c ⟨12,4,2⟩) case5Inverse207) (
  Nat.add (scale (mul3 a b c ⟨14,4,2⟩) case5Inverse208) (
  Nat.add (scale (mul3 a b c ⟨16,4,2⟩) case5Inverse209) (
  Nat.add (scale (mul3 a b c ⟨18,4,2⟩) case5Inverse210) (
  Nat.add (scale (mul3 a b c ⟨20,4,2⟩) case5Inverse211) (
  Nat.add (scale (mul3 a b c ⟨22,4,2⟩) case5Inverse212) (
  Nat.add (scale (mul3 a b c ⟨24,4,2⟩) case5Inverse213) (
  Nat.add (scale (mul3 a b c ⟨0,6,2⟩) case5Inverse214) (
  Nat.add (scale (mul3 a b c ⟨2,6,2⟩) case5Inverse215) (
  Nat.add (scale (mul3 a b c ⟨4,6,2⟩) case5Inverse216) (
  Nat.add (scale (mul3 a b c ⟨6,6,2⟩) case5Inverse217) (
  Nat.add (scale (mul3 a b c ⟨8,6,2⟩) case5Inverse218) (
  Nat.add (scale (mul3 a b c ⟨10,6,2⟩) case5Inverse219) (
  Nat.add (scale (mul3 a b c ⟨12,6,2⟩) case5Inverse220) (
  Nat.add (scale (mul3 a b c ⟨14,6,2⟩) case5Inverse221) (
  Nat.add (scale (mul3 a b c ⟨16,6,2⟩) case5Inverse222) (
  Nat.add (scale (mul3 a b c ⟨18,6,2⟩) case5Inverse223) (
  Nat.add (scale (mul3 a b c ⟨20,6,2⟩) case5Inverse224) (
  Nat.add (scale (mul3 a b c ⟨0,8,2⟩) case5Inverse225) (
  Nat.add (scale (mul3 a b c ⟨2,8,2⟩) case5Inverse226) (
  Nat.add (scale (mul3 a b c ⟨4,8,2⟩) case5Inverse227) (
  Nat.add (scale (mul3 a b c ⟨6,8,2⟩) case5Inverse228) (
  Nat.add (scale (mul3 a b c ⟨8,8,2⟩) case5Inverse229) (
  Nat.add (scale (mul3 a b c ⟨10,8,2⟩) case5Inverse230) (
  Nat.add (scale (mul3 a b c ⟨12,8,2⟩) case5Inverse231) (
  Nat.add (scale (mul3 a b c ⟨14,8,2⟩) case5Inverse232) (
  Nat.add (scale (mul3 a b c ⟨16,8,2⟩) case5Inverse233) (
  Nat.add (scale (mul3 a b c ⟨0,10,2⟩) case5Inverse234) (
  Nat.add (scale (mul3 a b c ⟨2,10,2⟩) case5Inverse235) (
  Nat.add (scale (mul3 a b c ⟨4,10,2⟩) case5Inverse236) (
  Nat.add (scale (mul3 a b c ⟨6,10,2⟩) case5Inverse237) (
  Nat.add (scale (mul3 a b c ⟨8,10,2⟩) case5Inverse238) (
  Nat.add (scale (mul3 a b c ⟨10,10,2⟩) case5Inverse239) (
    case5Dot240 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot144 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨4,8,1⟩) case5Inverse144) (
  Nat.add (scale (mul3 a b c ⟨6,8,1⟩) case5Inverse145) (
  Nat.add (scale (mul3 a b c ⟨8,8,1⟩) case5Inverse146) (
  Nat.add (scale (mul3 a b c ⟨10,8,1⟩) case5Inverse147) (
  Nat.add (scale (mul3 a b c ⟨12,8,1⟩) case5Inverse148) (
  Nat.add (scale (mul3 a b c ⟨14,8,1⟩) case5Inverse149) (
  Nat.add (scale (mul3 a b c ⟨16,8,1⟩) case5Inverse150) (
  Nat.add (scale (mul3 a b c ⟨18,8,1⟩) case5Inverse151) (
  Nat.add (scale (mul3 a b c ⟨0,10,1⟩) case5Inverse152) (
  Nat.add (scale (mul3 a b c ⟨2,10,1⟩) case5Inverse153) (
  Nat.add (scale (mul3 a b c ⟨4,10,1⟩) case5Inverse154) (
  Nat.add (scale (mul3 a b c ⟨6,10,1⟩) case5Inverse155) (
  Nat.add (scale (mul3 a b c ⟨8,10,1⟩) case5Inverse156) (
  Nat.add (scale (mul3 a b c ⟨10,10,1⟩) case5Inverse157) (
  Nat.add (scale (mul3 a b c ⟨12,10,1⟩) case5Inverse158) (
  Nat.add (scale (mul3 a b c ⟨14,10,1⟩) case5Inverse159) (
  Nat.add (scale (mul3 a b c ⟨0,12,1⟩) case5Inverse160) (
  Nat.add (scale (mul3 a b c ⟨2,12,1⟩) case5Inverse161) (
  Nat.add (scale (mul3 a b c ⟨4,12,1⟩) case5Inverse162) (
  Nat.add (scale (mul3 a b c ⟨6,12,1⟩) case5Inverse163) (
  Nat.add (scale (mul3 a b c ⟨8,12,1⟩) case5Inverse164) (
  Nat.add (scale (mul3 a b c ⟨10,12,1⟩) case5Inverse165) (
  Nat.add (scale (mul3 a b c ⟨0,14,1⟩) case5Inverse166) (
  Nat.add (scale (mul3 a b c ⟨2,14,1⟩) case5Inverse167) (
  Nat.add (scale (mul3 a b c ⟨4,14,1⟩) case5Inverse168) (
  Nat.add (scale (mul3 a b c ⟨6,14,1⟩) case5Inverse169) (
  Nat.add (scale (mul3 a b c ⟨0,0,2⟩) case5Inverse170) (
  Nat.add (scale (mul3 a b c ⟨2,0,2⟩) case5Inverse171) (
  Nat.add (scale (mul3 a b c ⟨4,0,2⟩) case5Inverse172) (
  Nat.add (scale (mul3 a b c ⟨6,0,2⟩) case5Inverse173) (
  Nat.add (scale (mul3 a b c ⟨8,0,2⟩) case5Inverse174) (
  Nat.add (scale (mul3 a b c ⟨10,0,2⟩) case5Inverse175) (
  Nat.add (scale (mul3 a b c ⟨12,0,2⟩) case5Inverse176) (
  Nat.add (scale (mul3 a b c ⟨14,0,2⟩) case5Inverse177) (
  Nat.add (scale (mul3 a b c ⟨16,0,2⟩) case5Inverse178) (
  Nat.add (scale (mul3 a b c ⟨18,0,2⟩) case5Inverse179) (
  Nat.add (scale (mul3 a b c ⟨20,0,2⟩) case5Inverse180) (
  Nat.add (scale (mul3 a b c ⟨22,0,2⟩) case5Inverse181) (
  Nat.add (scale (mul3 a b c ⟨24,0,2⟩) case5Inverse182) (
  Nat.add (scale (mul3 a b c ⟨26,0,2⟩) case5Inverse183) (
  Nat.add (scale (mul3 a b c ⟨28,0,2⟩) case5Inverse184) (
  Nat.add (scale (mul3 a b c ⟨30,0,2⟩) case5Inverse185) (
  Nat.add (scale (mul3 a b c ⟨0,2,2⟩) case5Inverse186) (
  Nat.add (scale (mul3 a b c ⟨2,2,2⟩) case5Inverse187) (
  Nat.add (scale (mul3 a b c ⟨4,2,2⟩) case5Inverse188) (
  Nat.add (scale (mul3 a b c ⟨6,2,2⟩) case5Inverse189) (
  Nat.add (scale (mul3 a b c ⟨8,2,2⟩) case5Inverse190) (
  Nat.add (scale (mul3 a b c ⟨10,2,2⟩) case5Inverse191) (
    case5Dot192 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot96 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨20,0,1⟩) case5Inverse96) (
  Nat.add (scale (mul3 a b c ⟨22,0,1⟩) case5Inverse97) (
  Nat.add (scale (mul3 a b c ⟨24,0,1⟩) case5Inverse98) (
  Nat.add (scale (mul3 a b c ⟨26,0,1⟩) case5Inverse99) (
  Nat.add (scale (mul3 a b c ⟨28,0,1⟩) case5Inverse100) (
  Nat.add (scale (mul3 a b c ⟨30,0,1⟩) case5Inverse101) (
  Nat.add (scale (mul3 a b c ⟨32,0,1⟩) case5Inverse102) (
  Nat.add (scale (mul3 a b c ⟨0,2,1⟩) case5Inverse103) (
  Nat.add (scale (mul3 a b c ⟨2,2,1⟩) case5Inverse104) (
  Nat.add (scale (mul3 a b c ⟨4,2,1⟩) case5Inverse105) (
  Nat.add (scale (mul3 a b c ⟨6,2,1⟩) case5Inverse106) (
  Nat.add (scale (mul3 a b c ⟨8,2,1⟩) case5Inverse107) (
  Nat.add (scale (mul3 a b c ⟨10,2,1⟩) case5Inverse108) (
  Nat.add (scale (mul3 a b c ⟨12,2,1⟩) case5Inverse109) (
  Nat.add (scale (mul3 a b c ⟨14,2,1⟩) case5Inverse110) (
  Nat.add (scale (mul3 a b c ⟨16,2,1⟩) case5Inverse111) (
  Nat.add (scale (mul3 a b c ⟨18,2,1⟩) case5Inverse112) (
  Nat.add (scale (mul3 a b c ⟨20,2,1⟩) case5Inverse113) (
  Nat.add (scale (mul3 a b c ⟨22,2,1⟩) case5Inverse114) (
  Nat.add (scale (mul3 a b c ⟨24,2,1⟩) case5Inverse115) (
  Nat.add (scale (mul3 a b c ⟨26,2,1⟩) case5Inverse116) (
  Nat.add (scale (mul3 a b c ⟨28,2,1⟩) case5Inverse117) (
  Nat.add (scale (mul3 a b c ⟨0,4,1⟩) case5Inverse118) (
  Nat.add (scale (mul3 a b c ⟨2,4,1⟩) case5Inverse119) (
  Nat.add (scale (mul3 a b c ⟨4,4,1⟩) case5Inverse120) (
  Nat.add (scale (mul3 a b c ⟨6,4,1⟩) case5Inverse121) (
  Nat.add (scale (mul3 a b c ⟨8,4,1⟩) case5Inverse122) (
  Nat.add (scale (mul3 a b c ⟨10,4,1⟩) case5Inverse123) (
  Nat.add (scale (mul3 a b c ⟨12,4,1⟩) case5Inverse124) (
  Nat.add (scale (mul3 a b c ⟨14,4,1⟩) case5Inverse125) (
  Nat.add (scale (mul3 a b c ⟨16,4,1⟩) case5Inverse126) (
  Nat.add (scale (mul3 a b c ⟨18,4,1⟩) case5Inverse127) (
  Nat.add (scale (mul3 a b c ⟨20,4,1⟩) case5Inverse128) (
  Nat.add (scale (mul3 a b c ⟨22,4,1⟩) case5Inverse129) (
  Nat.add (scale (mul3 a b c ⟨24,4,1⟩) case5Inverse130) (
  Nat.add (scale (mul3 a b c ⟨0,6,1⟩) case5Inverse131) (
  Nat.add (scale (mul3 a b c ⟨2,6,1⟩) case5Inverse132) (
  Nat.add (scale (mul3 a b c ⟨4,6,1⟩) case5Inverse133) (
  Nat.add (scale (mul3 a b c ⟨6,6,1⟩) case5Inverse134) (
  Nat.add (scale (mul3 a b c ⟨8,6,1⟩) case5Inverse135) (
  Nat.add (scale (mul3 a b c ⟨10,6,1⟩) case5Inverse136) (
  Nat.add (scale (mul3 a b c ⟨12,6,1⟩) case5Inverse137) (
  Nat.add (scale (mul3 a b c ⟨14,6,1⟩) case5Inverse138) (
  Nat.add (scale (mul3 a b c ⟨16,6,1⟩) case5Inverse139) (
  Nat.add (scale (mul3 a b c ⟨18,6,1⟩) case5Inverse140) (
  Nat.add (scale (mul3 a b c ⟨20,6,1⟩) case5Inverse141) (
  Nat.add (scale (mul3 a b c ⟨0,8,1⟩) case5Inverse142) (
  Nat.add (scale (mul3 a b c ⟨2,8,1⟩) case5Inverse143) (
    case5Dot144 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot48 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨6,6,0⟩) case5Inverse48) (
  Nat.add (scale (mul3 a b c ⟨8,6,0⟩) case5Inverse49) (
  Nat.add (scale (mul3 a b c ⟨10,6,0⟩) case5Inverse50) (
  Nat.add (scale (mul3 a b c ⟨12,6,0⟩) case5Inverse51) (
  Nat.add (scale (mul3 a b c ⟨14,6,0⟩) case5Inverse52) (
  Nat.add (scale (mul3 a b c ⟨16,6,0⟩) case5Inverse53) (
  Nat.add (scale (mul3 a b c ⟨18,6,0⟩) case5Inverse54) (
  Nat.add (scale (mul3 a b c ⟨20,6,0⟩) case5Inverse55) (
  Nat.add (scale (mul3 a b c ⟨22,6,0⟩) case5Inverse56) (
  Nat.add (scale (mul3 a b c ⟨0,8,0⟩) case5Inverse57) (
  Nat.add (scale (mul3 a b c ⟨2,8,0⟩) case5Inverse58) (
  Nat.add (scale (mul3 a b c ⟨4,8,0⟩) case5Inverse59) (
  Nat.add (scale (mul3 a b c ⟨6,8,0⟩) case5Inverse60) (
  Nat.add (scale (mul3 a b c ⟨8,8,0⟩) case5Inverse61) (
  Nat.add (scale (mul3 a b c ⟨10,8,0⟩) case5Inverse62) (
  Nat.add (scale (mul3 a b c ⟨12,8,0⟩) case5Inverse63) (
  Nat.add (scale (mul3 a b c ⟨14,8,0⟩) case5Inverse64) (
  Nat.add (scale (mul3 a b c ⟨16,8,0⟩) case5Inverse65) (
  Nat.add (scale (mul3 a b c ⟨18,8,0⟩) case5Inverse66) (
  Nat.add (scale (mul3 a b c ⟨0,10,0⟩) case5Inverse67) (
  Nat.add (scale (mul3 a b c ⟨2,10,0⟩) case5Inverse68) (
  Nat.add (scale (mul3 a b c ⟨4,10,0⟩) case5Inverse69) (
  Nat.add (scale (mul3 a b c ⟨6,10,0⟩) case5Inverse70) (
  Nat.add (scale (mul3 a b c ⟨8,10,0⟩) case5Inverse71) (
  Nat.add (scale (mul3 a b c ⟨10,10,0⟩) case5Inverse72) (
  Nat.add (scale (mul3 a b c ⟨12,10,0⟩) case5Inverse73) (
  Nat.add (scale (mul3 a b c ⟨14,10,0⟩) case5Inverse74) (
  Nat.add (scale (mul3 a b c ⟨0,12,0⟩) case5Inverse75) (
  Nat.add (scale (mul3 a b c ⟨2,12,0⟩) case5Inverse76) (
  Nat.add (scale (mul3 a b c ⟨4,12,0⟩) case5Inverse77) (
  Nat.add (scale (mul3 a b c ⟨6,12,0⟩) case5Inverse78) (
  Nat.add (scale (mul3 a b c ⟨8,12,0⟩) case5Inverse79) (
  Nat.add (scale (mul3 a b c ⟨10,12,0⟩) case5Inverse80) (
  Nat.add (scale (mul3 a b c ⟨0,14,0⟩) case5Inverse81) (
  Nat.add (scale (mul3 a b c ⟨2,14,0⟩) case5Inverse82) (
  Nat.add (scale (mul3 a b c ⟨4,14,0⟩) case5Inverse83) (
  Nat.add (scale (mul3 a b c ⟨6,14,0⟩) case5Inverse84) (
  Nat.add (scale (mul3 a b c ⟨8,14,0⟩) case5Inverse85) (
  Nat.add (scale (mul3 a b c ⟨0,0,1⟩) case5Inverse86) (
  Nat.add (scale (mul3 a b c ⟨2,0,1⟩) case5Inverse87) (
  Nat.add (scale (mul3 a b c ⟨4,0,1⟩) case5Inverse88) (
  Nat.add (scale (mul3 a b c ⟨6,0,1⟩) case5Inverse89) (
  Nat.add (scale (mul3 a b c ⟨8,0,1⟩) case5Inverse90) (
  Nat.add (scale (mul3 a b c ⟨10,0,1⟩) case5Inverse91) (
  Nat.add (scale (mul3 a b c ⟨12,0,1⟩) case5Inverse92) (
  Nat.add (scale (mul3 a b c ⟨14,0,1⟩) case5Inverse93) (
  Nat.add (scale (mul3 a b c ⟨16,0,1⟩) case5Inverse94) (
  Nat.add (scale (mul3 a b c ⟨18,0,1⟩) case5Inverse95) (
    case5Dot96 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case5Dot0 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨0,0,0⟩) case5Inverse0) (
  Nat.add (scale (mul3 a b c ⟨2,0,0⟩) case5Inverse1) (
  Nat.add (scale (mul3 a b c ⟨4,0,0⟩) case5Inverse2) (
  Nat.add (scale (mul3 a b c ⟨6,0,0⟩) case5Inverse3) (
  Nat.add (scale (mul3 a b c ⟨8,0,0⟩) case5Inverse4) (
  Nat.add (scale (mul3 a b c ⟨10,0,0⟩) case5Inverse5) (
  Nat.add (scale (mul3 a b c ⟨12,0,0⟩) case5Inverse6) (
  Nat.add (scale (mul3 a b c ⟨14,0,0⟩) case5Inverse7) (
  Nat.add (scale (mul3 a b c ⟨16,0,0⟩) case5Inverse8) (
  Nat.add (scale (mul3 a b c ⟨18,0,0⟩) case5Inverse9) (
  Nat.add (scale (mul3 a b c ⟨20,0,0⟩) case5Inverse10) (
  Nat.add (scale (mul3 a b c ⟨22,0,0⟩) case5Inverse11) (
  Nat.add (scale (mul3 a b c ⟨24,0,0⟩) case5Inverse12) (
  Nat.add (scale (mul3 a b c ⟨26,0,0⟩) case5Inverse13) (
  Nat.add (scale (mul3 a b c ⟨28,0,0⟩) case5Inverse14) (
  Nat.add (scale (mul3 a b c ⟨30,0,0⟩) case5Inverse15) (
  Nat.add (scale (mul3 a b c ⟨32,0,0⟩) case5Inverse16) (
  Nat.add (scale (mul3 a b c ⟨0,2,0⟩) case5Inverse17) (
  Nat.add (scale (mul3 a b c ⟨2,2,0⟩) case5Inverse18) (
  Nat.add (scale (mul3 a b c ⟨4,2,0⟩) case5Inverse19) (
  Nat.add (scale (mul3 a b c ⟨6,2,0⟩) case5Inverse20) (
  Nat.add (scale (mul3 a b c ⟨8,2,0⟩) case5Inverse21) (
  Nat.add (scale (mul3 a b c ⟨10,2,0⟩) case5Inverse22) (
  Nat.add (scale (mul3 a b c ⟨12,2,0⟩) case5Inverse23) (
  Nat.add (scale (mul3 a b c ⟨14,2,0⟩) case5Inverse24) (
  Nat.add (scale (mul3 a b c ⟨16,2,0⟩) case5Inverse25) (
  Nat.add (scale (mul3 a b c ⟨18,2,0⟩) case5Inverse26) (
  Nat.add (scale (mul3 a b c ⟨20,2,0⟩) case5Inverse27) (
  Nat.add (scale (mul3 a b c ⟨22,2,0⟩) case5Inverse28) (
  Nat.add (scale (mul3 a b c ⟨24,2,0⟩) case5Inverse29) (
  Nat.add (scale (mul3 a b c ⟨26,2,0⟩) case5Inverse30) (
  Nat.add (scale (mul3 a b c ⟨28,2,0⟩) case5Inverse31) (
  Nat.add (scale (mul3 a b c ⟨0,4,0⟩) case5Inverse32) (
  Nat.add (scale (mul3 a b c ⟨2,4,0⟩) case5Inverse33) (
  Nat.add (scale (mul3 a b c ⟨4,4,0⟩) case5Inverse34) (
  Nat.add (scale (mul3 a b c ⟨6,4,0⟩) case5Inverse35) (
  Nat.add (scale (mul3 a b c ⟨8,4,0⟩) case5Inverse36) (
  Nat.add (scale (mul3 a b c ⟨10,4,0⟩) case5Inverse37) (
  Nat.add (scale (mul3 a b c ⟨12,4,0⟩) case5Inverse38) (
  Nat.add (scale (mul3 a b c ⟨14,4,0⟩) case5Inverse39) (
  Nat.add (scale (mul3 a b c ⟨16,4,0⟩) case5Inverse40) (
  Nat.add (scale (mul3 a b c ⟨18,4,0⟩) case5Inverse41) (
  Nat.add (scale (mul3 a b c ⟨20,4,0⟩) case5Inverse42) (
  Nat.add (scale (mul3 a b c ⟨22,4,0⟩) case5Inverse43) (
  Nat.add (scale (mul3 a b c ⟨24,4,0⟩) case5Inverse44) (
  Nat.add (scale (mul3 a b c ⟨0,6,0⟩) case5Inverse45) (
  Nat.add (scale (mul3 a b c ⟨2,6,0⟩) case5Inverse46) (
  Nat.add (scale (mul3 a b c ⟨4,6,0⟩) case5Inverse47) (
    case5Dot48 a b c))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem case5Dot_eq (a b c : ℕ) :
    dot a b c case5PivLow case5NPacked = case5Dot0 a b c := by rfl

theorem case5PivFits : case5PivLow.all fits = true := by decide +kernel

theorem case5InverseBounds : case5NPacked.all (bound 1397) = true := by decide +kernel

theorem case5Product {i : ℕ} {r : RowSpec53}
    (he : product 1397 i (case5Dot0 (table 64 (U r)) (table 32 (V 7 r)) (table 32 (S 21 r))) = true) :
    checkLimbsB 32 4294967296 1009 1397 i 0
      (spComb 0 (case5PivLow.map (entryMod53 1009 21 7 r)) case5NPacked) = true := by
  apply product_dot case5PivFits
  rwa [case5Dot_eq]


open Packed53

theorem case5BatchSplit {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

theorem case5ProductAt {start len : ℕ} {ys : List RowSpec53}
    (h : (case5Rows.drop start).take len = ys)
    (j : ℕ) (hj : j < len) (r : RowSpec53)
    (hr : ys.getD j ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩ = r)
    {a b e : ℕ}
    (hu : table 64 (U r) = a)
    (hv : table 32 (V 7 r) = b)
    (hs : table 32 (S 21 r) = e)
    (he : product 1397 (start + j) (case5Dot0 a b e) = true) :
    checkLimbsB 32 4294967296 1009 1397 (start + j) 0
      (spComb 0 (case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD (start + j) ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))) case5NPacked) = true := by
  apply case5Product
  rw [← h, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj, List.getElem?_drop,
      ← List.getD_eq_getElem?_getD] at hr
  rw [hr, hu, hv, hs]
  exact he

set_option maxRecDepth 5000 in
theorem case5Segment0 : (case5Rows.drop 0).take 160 = case5Rows_p0 := by rfl
set_option maxRecDepth 5000 in
theorem case5Segment1 : (case5Rows.drop 160).take 160 = case5Rows_p1 := by rfl
set_option maxRecDepth 5000 in
theorem case5Segment2 : (case5Rows.drop 320).take 160 = case5Rows_p2 := by rfl
set_option maxRecDepth 5000 in
theorem case5Segment3 : (case5Rows.drop 480).take 160 = case5Rows_p3 := by rfl
set_option maxRecDepth 5000 in
theorem case5Segment4 : (case5Rows.drop 640).take 160 = case5Rows_p4 := by rfl
set_option maxRecDepth 5000 in
theorem case5Segment5 : (case5Rows.drop 800).take 160 = case5Rows_p5 := by rfl
set_option maxRecDepth 5000 in
theorem case5Segment6 : (case5Rows.drop 960).take 160 = case5Rows_p6 := by rfl
set_option maxRecDepth 5000 in
theorem case5Segment7 : (case5Rows.drop 1120).take 160 = case5Rows_p7 := by rfl
set_option maxRecDepth 5000 in
theorem case5Segment8 : (case5Rows.drop 1280).take 117 = case5Rows_p8 := by rfl
theorem case5Factor0_0 : table 64 (U ⟨0, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x1 := by decide +kernel
theorem case5Factor1_0 : table 32 (V 7 ⟨0, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x401 := by decide +kernel
theorem case5Factor2_0 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x1 := by decide +kernel
theorem case5Factor2_1 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 1⟩) = 0x400 := by decide +kernel
theorem case5Factor2_2 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 2⟩) = 0x100000 := by decide +kernel
theorem case5Factor2_3 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 3⟩) = 0x40000000 := by decide +kernel
theorem case5Factor2_4 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 4⟩) = 0x10000000000 := by decide +kernel
theorem case5Factor2_5 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 5⟩) = 0x4000000000000 := by decide +kernel
theorem case5Factor2_6 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 6⟩) = 0x1000000000000000 := by decide +kernel
theorem case5Factor2_7 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 7⟩) = 0x400000000000000000 := by decide +kernel
theorem case5Factor2_8 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 8⟩) = 0x100000000000000000000 := by decide +kernel
theorem case5Factor2_9 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 9⟩) = 0x40000000000000000000000 := by decide +kernel
theorem case5Factor2_10 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 10⟩) = 0x10000000000000000000000000 := by decide +kernel
theorem case5Factor2_11 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 11⟩) = 0x4000000000000000000000000000 := by decide +kernel
theorem case5Factor2_12 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 12⟩) = 0x1000000000000000000000000000000 := by decide +kernel
theorem case5Factor2_13 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 13⟩) = 0x400000000000000000000000000000000 := by decide +kernel
theorem case5Factor2_14 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 14⟩) = 0x100000000000000000000000000000000000 := by decide +kernel
theorem case5Factor2_15 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 15⟩) = 0x40000000000000000000000000000000000000 := by decide +kernel
theorem case5Factor2_16 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 16⟩) = 0x10000000000000000000000000000000000000000 := by decide +kernel
theorem case5Factor2_17 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 17⟩) = 0x4000000000000000000000000000000000000000000 := by decide +kernel
theorem case5Factor2_18 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 18⟩) = 0x1000000000000000000000000000000000000000000000 := by decide +kernel
theorem case5Factor2_19 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 19⟩) = 0x400000000000000000000000000000000000000000000000 := by decide +kernel
theorem case5Factor2_20 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 20⟩) = 0x100000000000000000000000000000000000000000000000000 := by decide +kernel
theorem case5Factor2_21 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 21⟩) = 0x40000000000000000000000000000000000000000000000000000 := by decide +kernel
theorem case5Factor1_22 : table 32 (V 7 ⟨0, 0, 1, false, 1, 1, -16, 1, 0⟩) = 0x100401c07 := by decide +kernel
theorem case5Factor2_22 : table 32 (S 21 ⟨0, 0, 1, false, 1, 1, -16, 1, 0⟩) = 0xdaa40f36f762a5ed36ffe08465d96329dafe5d80f65fa95d9438cafe9d7fe6a3dc43c0ed500f8401 := by decide +kernel
theorem case5Factor2_23 : table 32 (S 21 ⟨0, 0, 1, false, 1, 1, -16, 1, 1⟩) = 0xaffaacdbae36b0d0116b9649c621391d58e76a7183d3a33ec2e510d69139f629cbf301c03d100400 := by decide +kernel
theorem case5Factor2_24 : table 32 (S 21 ⟨0, 0, 1, false, 1, 1, -16, 1, 2⟩) = 0x674de87819ef834fb895c4514bf0a1bc8e6c10b4545b88a5c3f3c52e238d501126660ff040100000 := by decide +kernel
theorem case5Factor2_25 : table 32 (S 21 ⟨0, 0, 1, false, 1, 1, -16, 1, 3⟩) = 0x4517790a15753d78e4e218b7e1d93ec425402dc42db83987699f693b16054bf3287bb10040000000 := by decide +kernel
theorem case5Factor2_26 : table 32 (S 21 ⟨0, 0, 1, false, 1, 1, -16, 1, 4⟩) = 0x9f12b924f9524a7e324c962892737dcb62ae42d81726a8df8689d03e3e5ee7f2de84010000000000 := by decide +kernel
theorem case5Factor2_27 : table 32 (S 21 ⟨0, 0, 1, false, 1, 1, -16, 1, 5⟩) = 0xa0de39f4e4af11ae6b5e5a851500e1485caa4ebad34af846cd5c32dde6a452f91004000000000000 := by decide +kernel
theorem case5Factor2_28 : table 32 (S 21 ⟨0, 0, 1, false, 1, 1, -16, 1, 6⟩) = 0xf589e1764041278e15b7cbf4546e731a7c84a38cebb820a2e0f6b2901469e0401000000000000000 := by decide +kernel
theorem case5Factor2_29 : table 32 (S 21 ⟨0, 0, 1, false, 1, 1, -16, 1, 7⟩) = 0xf733f1401fb12f0afde8931c9da12c2c6690afe89cc507d989f5f6821f7100400000000000000000 := by decide +kernel
theorem case5Factor2_30 : table 32 (S 21 ⟨0, 0, 1, false, 1, 1, -16, 1, 8⟩) = 0x10d2cb9dcc82207812f36bd7c46fb31395d1acf525976023ca2f9a5d840100000000000000000000 := by decide +kernel
theorem case5Factor2_31 : table 32 (S 21 ⟨0, 0, 1, false, 1, 2, -32, 1, 0⟩) = 0xdda9ac7dc0f8e38b8e40f7dbac98a41e518bb163931683c418bd25f718aff315cda0e18440ff4401 := by decide +kernel
theorem case5Factor2_32 : table 32 (S 21 ⟨0, 0, 1, false, 1, 2, -32, 1, 1⟩) = 0x74afbdd2693242b44a41132436859244d5bf794758d5b4e3e89bdf88dac9688bb1d0620b7b100400 := by decide +kernel
theorem case5Factor2_33 : table 32 (S 21 ⟨0, 0, 1, false, 2, 1, -8, 1, 0⟩) = 0xc4d18f3a7b4ad55931afcf60fcc418fba77c919471abc6844a3cd5c7363d8bf2d8443c7c440fa401 := by decide +kernel
theorem case5Factor2_34 : table 32 (S 21 ⟨0, 0, 1, false, 2, 1, -8, 1, 1⟩) = 0x983c83f52c1f899ab6d5037357e3b5de95acb8c966b19f0b82c863e1c1b4a18934b3d3303e100400 := by decide +kernel
theorem case5Factor2_35 : table 32 (S 21 ⟨0, 0, 1, false, 2, 1, -8, 1, 2⟩) = 0xdbb004eaf38a3417989cd85f35ef3c4110730cfd63aa8c630220a30ee63602b84e9980f640100000 := by decide +kernel
theorem case5Factor2_36 : table 32 (S 21 ⟨0, 0, 1, false, 2, 1, -8, 1, 3⟩) = 0xda471e306b6c8b048f621f9a9bbd84f84a1be5b95d69da1a08b11e6ac56b14b5ba03d10040000000 := by decide +kernel
theorem case5Factor2_37 : table 32 (S 21 ⟨0, 0, 1, true, 1, 1, 8, 1, 0⟩) = 0x3791808e7bb1955695af2d20f3001800e77335948aebc9404abf95c8923d70b2d7803c8004002001 := by decide +kernel
theorem case5Factor2_38 : table 32 (S 21 ⟨0, 0, 1, true, 1, 1, 8, 1, 1⟩) = 0x980293f6c51fb58ab51c034bc7e03cdea97cbb28668d8f086fc85b31c23da1b5e4b01e3001000400 := by decide +kernel
theorem case5Factor2_39 : table 32 (S 21 ⟨0, 0, 1, true, 1, 1, 8, 1, 2⟩) = 0x20f00adef37274182c9c241f39db3cbb507cb8fd98ea836702dbe300e236f9f8412d800600100000 := by decide +kernel
theorem case5Factor2_40 : table 32 (S 21 ⟨0, 0, 1, true, 1, 1, 8, 1, 3⟩) = 0xda780e33866cb4148c8f1fa48bbe6df8750be6385d554a19e9b120bac68614896a00200040000000 := by decide +kernel
theorem case5Factor2_41 : table 32 (S 21 ⟨0, 0, 1, true, 1, 1, 8, 1, 4⟩) = 0xdeaf4f780bcf97a226f452e57f7ba1fa786631e3428f35206a2c4d1ed4a4bffc00a0010000000000 := by decide +kernel
theorem case5Factor1_42 : table 32 (V 7 ⟨0, 0, 2, false, 1, 1, -16, 1, 0⟩) = 0x40100601805415 := by decide +kernel
theorem case5Factor2_56 : table 32 (S 21 ⟨0, 0, 2, true, 1, 1, 8, 1, 5⟩) = 0xd577fd9e643846bbc57a21140a87d1fb80dd0c2cb6539dc4df40b797c5a453c30004000000000000 := by decide +kernel
theorem case5Factor2_57 : table 32 (S 21 ⟨0, 0, 2, true, 2, 1, 4, 1, 0⟩) = 0x18018019fa9dd9a97d941970eaf0af4a04a82d7f5705744a3de10e1cb7c03c03c03d001001001001 := by decide +kernel
theorem case5Factor1_58 : table 32 (V 7 ⟨0, 0, 3, false, 1, 1, -16, 1, 0⟩) = 0x10040140500f03c08c23 := by decide +kernel
theorem case5Factor2_69 : table 32 (S 21 ⟨0, 0, 3, true, 1, 1, 8, 1, 6⟩) = 0x6913feb029f68ec8da108ab12e07e7dc9e7737a7459764ee04c55ec9db0f0e001000000000000000 := by decide +kernel
theorem case5Factor2_71 : table 32 (S 21 ⟨0, 0, 3, true, 2, 1, 4, 1, 1⟩) = 0xba0b489203f528702996d0509a236b6354d7260b4a32960ac67243a8e38f6905a43d000c00800400 := by decide +kernel
theorem case5Factor1_72 : table 32 (V 7 ⟨0, 0, 4, false, 1, 1, -16, 1, 0⟩) = 0x4010040100280a01405008c23 := by decide +kernel
theorem case5Factor2_82 : table 32 (S 21 ⟨0, 0, 4, true, 1, 1, 8, 1, 7⟩) = 0xad1a94eb959bb25271caf9691f4df6726f1874cb5c676a7b089d7844784000400000000000000000 := by decide +kernel
theorem case5Factor2_85 : table 32 (S 21 ⟨0, 0, 4, true, 2, 1, 4, 1, 2⟩) = 0xc1094e365b2788207b938344198fafa044de495e81aac90ed44ff368e29f4ef2da00600300100000 := by decide +kernel
theorem case5Factor1_86 : table 32 (V 7 ⟨0, 0, 5, false, 1, 1, -16, 1, 0⟩) = 0x3c0fc030060180280a00f03c05415 := by decide +kernel
theorem case5Factor2_95 : table 32 (S 21 ⟨0, 0, 5, true, 1, 1, 8, 1, 8⟩) = 0xbf2a12ac9fce5fb2abcdfb9a68c67e647c50d6e2e869c3f1b7b775e1200100000000000000000000 := by decide +kernel
theorem case5Factor2_96 : table 32 (S 21 ⟨0, 0, 5, true, 1, 2, 16, 1, 0⟩) = 0x21e40092f799e5e292ff1bc469ed63d29af16980061fa66994c38af1297f15e3d387c00f10004001 := by decide +kernel
theorem case5Factor2_97 : table 32 (S 21 ⟨0, 0, 5, true, 1, 2, 16, 1, 1⟩) = 0xafc47cd843368e40128696755622b81d6637698083eb733d2fe52e4692b8f6155bf0f0c002000400 := by decide +kernel
theorem case5Factor2_101 : table 32 (S 21 ⟨0, 0, 5, true, 2, 1, 4, 1, 3⟩) = 0x2e009c4322285048c8a428b0d88f8ece1b79f848626acc3d0bf9224fb348de10f280100040000000 := by decide +kernel
theorem case5Factor1_102 : table 32 (V 7 ⟨0, 0, 6, true, 1, 1, 8, 1, 0⟩) = 0xf03c0781ec030040100140500601801c07 := by decide +kernel
theorem case5Factor2_111 : table 32 (S 21 ⟨0, 0, 6, true, 1, 1, 8, 1, 9⟩) = 0x2f23a2c3758017be37e99d81acc30bc906a60452c258882a817b4500040000000000000000000000 := by decide +kernel
theorem case5Factor2_114 : table 32 (S 21 ⟨0, 0, 6, true, 1, 2, 16, 1, 2⟩) = 0x950de74c190cc3400c95381143d4a13fce63b4b4a81b8721c3088521a78dac5129620f0c00100000 := by decide +kernel
theorem case5Factor2_115 : table 32 (S 21 ⟨0, 0, 6, true, 1, 2, 16, 1, 3⟩) = 0x4527a909dc7501a8e70f188731dab3c419d02e2d2d86e984889f55eb15ec4bcbf878400040000000 := by decide +kernel
theorem case5Factor2_120 : table 32 (S 21 ⟨0, 0, 6, true, 2, 1, 4, 1, 4⟩) = 0x50b4342476baa72043ccb0de63b454ce3554ca3388cda1bfca7c9ecdc6ff378f0050010000000000 := by decide +kernel
theorem case5Factor1_121 : table 32 (V 7 ⟨0, 0, 7, false, 0, 0, 0, 1, 0⟩) = 0x3c0f00f03c03c0f4010010040040100100400401 := by decide +kernel
theorem case5Factor0_143 : table 64 (U ⟨0, 2, 0, false, 1, 1, -16, 1, 0⟩) = 0x100000 := by decide +kernel
theorem case5Factor2_154 : table 32 (S 21 ⟨0, 2, 0, false, 1, 2, -32, 1, 2⟩) = 0x37c8f5cb1c13217a3b90192272e6dcc1b4640736140a66fac7bcb2caba972595c3d45ae440100000 := by decide +kernel
theorem case5Factor2_155 : table 32 (S 21 ⟨0, 2, 0, false, 1, 2, -32, 1, 3⟩) = 0xc96a1f2175c2e6f86720d76ac13c73e9e159bafbcfae00dbe69be5df5190cb1ea25b710040000000 := by decide +kernel
theorem case5Factor0_227 : table 64 (U ⟨0, 4, 0, false, 1, 1, -16, 1, 0⟩) = 0x10000000000 := by decide +kernel
theorem case5Factor0_275 : table 64 (U ⟨0, 6, 0, false, 1, 1, -16, 1, 0⟩) = 0x1000000000000000 := by decide +kernel
theorem case5Factor0_299 : table 64 (U ⟨0, 8, 0, false, 1, 1, -16, 1, 0⟩) = 0x100000000000000000000 := by decide +kernel
theorem case5Factor0_309 : table 64 (U ⟨0, 10, 0, false, 1, 1, -16, 1, 0⟩) = 0x10000000000000000000000000 := by decide +kernel
theorem case5Factor0_311 : table 64 (U ⟨1, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 := by decide +kernel
theorem case5Factor2_333 : table 32 (S 21 ⟨1, 0, 1, false, 1, 1, 24, 1, 0⟩) = 0x3cba71467a99d942e52e6c7d9fc02a3f9af0f1fbe21766d35b3daff12ba05dd8a97738b0e4006001 := by decide +kernel
theorem case5Factor2_334 : table 32 (S 21 ⟨1, 0, 1, false, 1, 1, 24, 1, 1⟩) = 0xb759c38043ccb0679d2e727dbdc8231d44788d528d432113a65b6e4463d6b925b1532ab3c3000400 := by decide +kernel
theorem case5Factor2_335 : table 32 (S 21 ⟨1, 0, 1, false, 1, 1, 24, 1, 2⟩) = 0x5314d74d6159d15bb1b7bd26dda0a12ab77d5de45dddc044ac089875ffae954fc01dad1200100000 := by decide +kernel
theorem case5Factor2_336 : table 32 (S 21 ⟨1, 0, 1, false, 1, 1, 24, 1, 3⟩) = 0x67a7a0c69476efd49febb56a51db1de34550d3df5aaf066488be65cca2479300eb2c600040000000 := by decide +kernel
theorem case5Factor2_337 : table 32 (S 21 ⟨1, 0, 1, false, 1, 1, 24, 1, 4⟩) = 0x5d768bb52a5cd9474d3a1b689e25fda40ea6b1b7c8b9f6e909a30028aca7846381e0010000000000 := by decide +kernel
theorem case5Factor2_338 : table 32 (S 21 ⟨1, 0, 1, false, 1, 1, 24, 1, 5⟩) = 0xbf5ca1ca99c072e8c6d55abbbe7e5e1494a143b8bef42ac56266065e28f1f9490004000000000000 := by decide +kernel
theorem case5Factor2_339 : table 32 (S 21 ⟨1, 0, 1, false, 1, 1, 24, 1, 6⟩) = 0x323a04f829f19d289b7c897419fb2090f055d6110fa7bff30045f5d8be12a001000000000000000 := by decide +kernel
theorem case5Factor2_340 : table 32 (S 21 ⟨1, 0, 1, false, 1, 1, 24, 1, 7⟩) = 0x36a926560e9237aafc0be9a64cd0f736f728e40968a0d12b7e7cc548b0c000400000000000000000 := by decide +kernel
theorem case5Factor2_341 : table 32 (S 21 ⟨1, 0, 1, false, 1, 1, 24, 1, 8⟩) = 0xc42fa2341a39607a67103d8ed4382b52413e1b4497a7aae0f49b2b73600100000000000000000000 := by decide +kernel
theorem case5Factor2_342 : table 32 (S 21 ⟨1, 0, 1, false, 1, 2, 48, 1, 0⟩) = 0xea9e2f46a003acb1e1fb712568bd7150d182b97e0cbc8d74514f5968adc5907e82f44398d1e0c001 := by decide +kernel
theorem case5Factor2_343 : table 32 (S 21 ⟨1, 0, 1, false, 1, 2, 48, 1, 1⟩) = 0xcc0314f5882185d8def69f4beab99644c696e32062bbb0b3096b9f90a644ec87d53daad686000400 := by decide +kernel
theorem case5Factor2_344 : table 32 (S 21 ⟨1, 0, 1, false, 2, 1, 12, 1, 0⟩) = 0x3c7b152dc0b1b8412efb792c9a20367f67776674b5689f4df634a0a8917e321619aa2cb3c9003001 := by decide +kernel
theorem case5Factor2_345 : table 32 (S 21 ⟨1, 0, 1, false, 2, 1, 12, 1, 1⟩) = 0x8b51dd2c5153ade46053fc821f45ade9ba929f5a3a4d761f6ae5b366e4f716a9beb5a6c01800400 := by decide +kernel
theorem case5Factor2_346 : table 32 (S 21 ⟨1, 0, 1, false, 2, 1, 12, 1, 2⟩) = 0x88c8fadca716f02e44217996eec73c28ce5b5cbbdd9153b092dbc2522723d990c1ff600900100000 := by decide +kernel
theorem case5Factor2_347 : table 32 (S 21 ⟨1, 0, 1, false, 2, 1, 12, 1, 3⟩) = 0xc978043601db0b144f5dc536cbbd9e1a54660d615e2fdf25e97631961d2e484fe6bc300040000000 := by decide +kernel
theorem case5Factor2_348 : table 32 (S 21 ⟨1, 0, 1, true, 1, 1, -12, 1, 0⟩) = 0xc03b1a99c04af84e9afb836c95a4367d2778627447289079f6c7e0a7357eca56161e2c48890f9401 := by decide +kernel
theorem case5Factor2_349 : table 32 (S 21 ⟨1, 0, 1, true, 1, 1, -12, 1, 1⟩) = 0x88a0dd12c15044e45ec3ff6f1f797dea37929fca39a4761fbae63e66da271548be8976c3d900400 := by decide +kernel
theorem case5Factor2_350 : table 32 (S 21 ⟨1, 0, 1, true, 1, 1, -12, 1, 2⟩) = 0x7388f4e8a7e5b021802182d6e1033cd38e5468bb1ed15c149220825da32322d0cdcb60f340100000 := by decide +kernel
theorem case5Factor2_351 : table 32 (S 21 ⟨1, 0, 1, true, 1, 1, -12, 1, 3⟩) = 0xc9471435f0db34044c94c5085bbe531a6ab60e905e0f4f2608760d861ec3486f36bfc10040000000 := by decide +kernel
theorem case5Factor2_352 : table 32 (S 21 ⟨1, 0, 1, true, 1, 1, -12, 1, 4⟩) = 0x1ddf88e44e8ed12e76b4022575760df38e4c09efe4f65aa597949d9d0a420f08eed4010000000000 := by decide +kernel
theorem case5Factor2_367 : table 32 (S 21 ⟨1, 0, 2, true, 1, 1, -12, 1, 5⟩) = 0xe2583d630810f066c5ba2107b2ef65416f2a8b8e936b83ec0d9f6936cc60fbba9004000000000000 := by decide +kernel
theorem case5Factor2_368 : table 32 (S 21 ⟨1, 0, 2, true, 2, 1, -6, 1, 0⟩) = 0x82c517aef75ebb280ef3b2c31282868d44a513bb025f7bd42afab4a312808d8f24a11fc6424fac01 := by decide +kernel
theorem case5Factor2_380 : table 32 (S 21 ⟨1, 0, 3, true, 1, 1, -12, 1, 6⟩) = 0x798f40ce897221328210f400d81f66b080438382b6f9ad950907ed5243ede7401000000000000000 := by decide +kernel
theorem case5Factor2_382 : table 32 (S 21 ⟨1, 0, 3, true, 2, 1, -6, 1, 1⟩) = 0x7b65ccd9ee4f511b24071d9ed704c96371316c90789fc88b9d2d7b7b2decab6ff6a8911b3e500400 := by decide +kernel
theorem case5Factor2_393 : table 32 (S 21 ⟨1, 0, 4, true, 1, 1, -12, 1, 7⟩) = 0x7e28beff2fdfd322701f52dde9436026e404cf263dad957396d4dee22f9100400000000000000000 := by decide +kernel
theorem case5Factor2_396 : table 32 (S 21 ⟨1, 0, 4, true, 2, 1, -6, 1, 2⟩) = 0x464de19192268bc941971e387957afe5b3335f3dc3f1b73c4daca24312d22890dd8cd8f7c0100000 := by decide +kernel
theorem case5Factor2_406 : table 32 (S 21 ⟨1, 0, 5, true, 1, 1, -12, 1, 8⟩) = 0xdcd3d8ba62451fb37fe11c66b3eb7c59fafef1ec79261b7f046adaae140100000000000000000000 := by decide +kernel
theorem case5Factor2_407 : table 32 (S 21 ⟨1, 0, 5, true, 1, 2, -24, 1, 0⟩) = 0xbffa7e827a62994ce12e903d90042abcdafed5fb1a5768f75bbeeffe9fa09e98a653384ba40f6401 := by decide +kernel
theorem case5Factor2_408 : table 32 (S 21 ⟨1, 0, 5, true, 1, 2, -24, 1, 1⟩) = 0xb7655383aecc8eb79ec372416dcbce1d7aa88e9f8d7bf1104b5b50d4601bb9196150c7b3fc100400 := by decide +kernel
theorem case5Factor2_412 : table 32 (S 21 ⟨1, 0, 5, true, 2, 1, -6, 1, 3⟩) = 0x453e8d6c5caada6af7c0d955688c4223919f988ced1dfa7ae6a613d251b0f12d55a3d90040000000 := by decide +kernel
theorem case5Factor2_422 : table 32 (S 21 ⟨1, 0, 6, true, 1, 1, -12, 1, 9⟩) = 0x30f53630ba801a4653ceab5f3b800d317879459c01b27face9d67790040000000000000000000000 := by decide +kernel
theorem case5Factor2_425 : table 32 (S 21 ⟨1, 0, 6, true, 1, 2, -24, 1, 2⟩) = 0xa954d87961a2915415b73f66d224a1d1f77269e49e9dcf80acf3d879cbae670fcfa9adea40100000 := by decide +kernel
theorem case5Factor2_426 : table 32 (S 21 ⟨1, 0, 6, true, 1, 2, -24, 1, 3⟩) = 0x679770c55d76cf449c06b554c1d8d4e379c0d0125a90166769be595ca1aa933e3b2f910040000000 := by decide +kernel
theorem case5Factor2_431 : table 32 (S 21 ⟨1, 0, 6, true, 2, 1, -6, 1, 4⟩) = 0xabf7da6ee951810eeca9715e6d4ec6909c794efd85d47e0bd71cd72f33978021cf4c010000000000 := by decide +kernel
theorem case5Factor0_454 : table 64 (U ⟨1, 1, 0, false, 0, 0, 0, 1, 0⟩) = 0xfafbe71ed0588ae9382a63f7d8763aabc289c667b1d31dd033d1e3e1c1d96f643b414323f3384c4aae8af7e4d153e1731f3682333ac4e84e0fe2c2698f69fc31682944b4780f700c0140200300400400 := by decide +kernel
theorem case5Factor2_562 : table 32 (S 21 ⟨1, 1, 7, true, 1, 2, -24, 1, 4⟩) = 0x9f3684112a9f9948793ae12891a1fd584ea915b733f9f8dd0959402718a778238de4010000000000 := by decide +kernel
theorem case5Factor0_567 : table 64 (U ⟨1, 2, 0, false, 1, 1, 24, 1, 0⟩) = 0xe53dcc0e12163c62f049d39e1f4ec502dea6d79898498a0d283a54e1bf3cae2336aa2cb1fbb350452fa007f28ea62392e4bad2a046885d62e3fb02247b19f50bdee55a58f30fa80f0140180180100000 := by decide +kernel
theorem case5Factor2_578 : table 32 (S 21 ⟨1, 2, 0, false, 1, 2, 48, 1, 2⟩) = 0x3fecf9ff63bbd3462a4529de338edc7b7a5ba87d971347fa323fccd942f5ebbed0e2c32400100000 := by decide +kernel
theorem case5Factor2_579 : table 32 (S 21 ⟨1, 2, 0, false, 1, 2, 48, 1, 3⟩) = 0xafd504d66bbcad421547a93e013e54d81b85d36384d6a1440b13e743f5ee51c70d28c00040000000 := by decide +kernel
theorem case5Factor0_651 : table 64 (U ⟨1, 3, 0, false, 1, 1, 24, 1, 0⟩) = 0x8e31f03aefd13b05ea91669d5bca0f40b7d3929706dba6503667e21364c74015f74dcc5eed1bdd59918234333013102876aae86c7a2d17edcbcbbe5e0e73e3fa81d9ce152f0f8c0a00a0080040000000 := by decide +kernel
theorem case5Factor0_714 : table 64 (U ⟨1, 4, 0, false, 1, 1, 24, 1, 0⟩) = 0x380d9979b0c9db4076b7a1c592b14786f404b944a366219e110e6fd44a1e23f8936d807ef869026c04fe9d9e14393e2b6e11ca431b12cfdf7590d4e493b79cda53d9d43fb46f4603c028010000000000 := by decide +kernel
theorem case5Factor0_762 : table 64 (U ⟨1, 5, 0, false, 1, 1, 24, 1, 0⟩) = 0xe5b579d65be2ee4d724bf4dbda049dccbea5780dac620b546283779cb087fb43269012412b00e2d7588b5a6042e83d09cc319d522c8221d0fe6f476fa2779869dc4cfe9fbdc01500c004000000000000 := by decide +kernel
theorem case5Factor0_797 : table 64 (U ⟨1, 6, 0, false, 1, 1, 24, 1, 0⟩) = 0x6470e917e689b9206ed9dd2d488abb6f4e2ecdd3e08b1b7f372567f68a86516821be27a2bde74f6fbfd254fe77592bb091f26de43629adc9b91f4431b1797ade66a494da807003801000000000000000 := by decide +kernel
theorem case5Factor0_821 : table 64 (U ⟨1, 7, 0, false, 1, 1, 24, 1, 0⟩) = 0xf6065c0586e8600bac0910cb0ce2370f5a63c988bd31a85968989ea092c0ad81a739cce4bcb3f0bfb44d67119f859a630560737b6459ad4f0ce1dc23a817dd50773afc02401000400000000000000000 := by decide +kernel
theorem case5Factor0_837 : table 64 (U ⟨1, 8, 0, false, 1, 1, 24, 1, 0⟩) = 0x6849e31d99bb66fecdd53260557f85693f05fdf4dc62401d48d90bd915bb5eea99984d1583ee4b62906ae1d75c28d7716d7673504fa3163b608b054f541e2ce3594dcb40480100000000000000000000 := by decide +kernel
theorem case5Factor0_847 : table 64 (U ⟨1, 9, 0, false, 1, 1, 24, 1, 0⟩) = 0x185daa0a6dec4a19a242ad4585d6e9a6d4e783e70ed049de90e1d65e04e3e947ebf5582061acd5e272586a058b1d17723b7d363db7cb5f4e591d650574df1556ef370140040000000000000000000000 := by decide +kernel
theorem case5Factor0_852 : table 64 (U ⟨1, 10, 0, false, 1, 1, 24, 1, 0⟩) = 0x2855cd7a71d4558da68c790c66874d1657ef01e5355e1e988b9cc879d2c1dff790fb64da8a82cb5932392a047b7f23bb3f9a586b418672a5482237b53c77143908058010000000000000000000000000 := by decide +kernel
theorem case5Factor0_854 : table 64 (U ⟨2, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x8708747a4024024026f76ea6765a5ea40a40a6ff6f06f4604682a7b66d635574ab2daf5a05a83d8018018019fa9dd9a97d941970eaf0af4a04a82d7f5705744a3de10e1cb7c03c03c03d001001001001 := by decide +kernel
theorem case5Factor2_876 : table 32 (S 21 ⟨2, 0, 1, false, 1, 1, -96, 1, 0⟩) = 0xf60f282fb7640a4b27a0a5d93af11f7ae67e31c5360fa97f38910245ebaeca9b10183f27487e4401 := by decide +kernel
theorem case5Factor2_877 : table 32 (S 21 ⟨2, 0, 1, false, 1, 1, -96, 1, 1⟩) = 0x6de2b5406562178fab092f109f5ae3928c89f9adb4daa9bb8a632f1659aa010244ee746573100400 := by decide +kernel
theorem case5Factor2_878 : table 32 (S 21 ⟨2, 0, 1, false, 1, 1, -96, 1, 2⟩) = 0x6becf01bb07f961fcee836c83032fdeeb91cee32a13ed31669880ce30101fbb18c72ab440100000 := by decide +kernel
theorem case5Factor2_879 : table 32 (S 21 ⟨2, 0, 1, false, 1, 1, -96, 1, 3⟩) = 0x9b607e5fc22f9ac9f8a4bb98fa537f0aab27a380914ef339a60b1500c1502ec71556710040000000 := by decide +kernel
theorem case5Factor2_880 : table 32 (S 21 ⟨2, 0, 1, false, 1, 1, -96, 1, 4⟩) = 0xb9d4e68141d9c6f041d00625be4cd2bccb2c3532a12d1d8c84e7078bd17670807844010000000000 := by decide +kernel
theorem case5Factor2_881 : table 32 (S 21 ⟨2, 0, 1, false, 1, 1, -96, 1, 5⟩) = 0xd71dea2db6fad1d4b93d8abe7dcbea11d866cf522440688725421f7daed0cc5b1004000000000000 := by decide +kernel
theorem case5Factor2_882 : table 32 (S 21 ⟨2, 0, 1, false, 1, 1, -96, 1, 6⟩) = 0xc50e418fd5c2a7c780c64a8cf7823d389280dad303e578de10bc87111ef154401000000000000000 := by decide +kernel
theorem case5Factor2_883 : table 32 (S 21 ⟨2, 0, 1, false, 1, 1, -96, 1, 7⟩) = 0x48488df45548f968cd2d863a4b1ba65cd1bdeef3b0c7d652cc98aa6ce0f100400000000000000000 := by decide +kernel
theorem case5Factor2_884 : table 32 (S 21 ⟨2, 0, 1, false, 1, 1, -96, 1, 8⟩) = 0x83e3e2da02cf0404da57275b7ab9a7888ef36595d86c3a4f93aa0152440100000000000000000000 := by decide +kernel
theorem case5Factor2_885 : table 32 (S 21 ⟨2, 0, 1, false, 1, 2, -192, 1, 0⟩) = 0xbe9d5303f03de1ccc401be9d5303f03de1ccc401be9d5303f03de1ccc401be9d5303f03de1ccc401 := by decide +kernel
theorem case5Factor2_886 : table 32 (S 21 ⟨2, 0, 1, false, 1, 2, -192, 1, 1⟩) = 0x676cbf535e718350647eae4bcf73882aa4404454f569ef93b2dfc620242a4008ffb3dc98e7100400 := by decide +kernel
theorem case5Factor2_887 : table 32 (S 21 ⟨2, 0, 1, false, 2, 1, -48, 1, 0⟩) = 0x11de2082a0f8ecbde5fb8b65670971ab918d0d7eeffc825051ad196719c56c3e8cd0436391ef0401 := by decide +kernel
theorem case5Factor2_888 : table 32 (S 21 ⟨2, 0, 1, false, 2, 1, -48, 1, 1⟩) = 0xcc3c04f66921b948dcfb9f733aba5b44f886e0d1628360b0e86b9f80a5adecb7453e47d6b9100400 := by decide +kernel
theorem case5Factor2_889 : table 32 (S 21 ⟨2, 0, 1, false, 2, 1, -48, 1, 2⟩) = 0xbcacf5cb634093499e45d29e3c3adc813a541c7d655347ce32bc8cd686f510fedee6c3d840100000 := by decide +kernel
theorem case5Factor2_890 : table 32 (S 21 ⟨2, 0, 1, false, 2, 1, -48, 1, 3⟩) = 0xafea14d586bc91d216aaa901113d9dd82395d08e84e87147e613d7d3f60351f81d2b310040000000 := by decide +kernel
theorem case5Factor2_895 : table 32 (S 21 ⟨2, 0, 1, true, 1, 1, 48, 1, 4⟩) = 0x92b24b00e9d4d6845814a4fab1991c12299e386ad5714480edb388097e8e310fe3c0010000000000 := by decide +kernel
theorem case5Factor2_910 : table 32 (S 21 ⟨2, 0, 2, true, 1, 1, 48, 1, 5⟩) = 0xbacbcba946e9c2119152abcf7f7d207f4f9bf134568c9ccb94ddccd5cb97f0520004000000000000 := by decide +kernel
theorem case5Factor2_923 : table 32 (S 21 ⟨2, 0, 3, true, 1, 1, 48, 1, 6⟩) = 0x9eebfe1fe8a34610feda1abaffc00f47112320fafbce34befd883b9dabb154001000000000000000 := by decide +kernel
theorem case5Factor2_936 : table 32 (S 21 ⟨2, 0, 4, true, 1, 1, 48, 1, 7⟩) = 0xc9f4b3ee52398ea6f7aca208d0b57b05ce273e3c0da5eaf164e66a03398000400000000000000000 := by decide +kernel
theorem case5Factor2_949 : table 32 (S 21 ⟨2, 0, 5, true, 1, 1, 48, 1, 8⟩) = 0x9aab1df325084b967fa706d781c232c551db1c6cdd0d812b6de72fa6c00100000000000000000000 := by decide +kernel
theorem case5Factor2_950 : table 32 (S 21 ⟨2, 0, 5, true, 1, 2, 96, 1, 0⟩) = 0x64f279bb7984a44a3a0569934d51f81a67195c5c64fa64b386b4249dfae31db1fac3fd508718001 := by decide +kernel
theorem case5Factor2_951 : table 32 (S 21 ⟨2, 0, 5, true, 1, 2, 96, 1, 1⟩) = 0x6ddc65438c62279fa8e82f2e8f590e92b299fa44b4e479b8676310065a47013cd4ed7d654c000400 := by decide +kernel
theorem case5Factor2_965 : table 32 (S 21 ⟨2, 0, 6, true, 1, 1, 48, 1, 9⟩) = 0x20e6bac1b78ad2e58c48101f2f3d98ea99d330025a003788df94de00040000000000000000000000 := by decide +kernel
theorem case5Factor2_968 : table 32 (S 21 ⟨2, 0, 6, true, 1, 2, 96, 1, 2⟩) = 0xf5fec0c5bbf4b96dc8ee792c8cc72f1dab9dfae3d253e2956663c0c19410dcfb17032a4800100000 := by decide +kernel
theorem case5Factor2_969 : table 32 (S 21 ⟨2, 0, 6, true, 1, 2, 96, 1, 3⟩) = 0x9b5eae5c2f2fa459fb4dbba62a50720a93f7a0719170233a4b0b2a10c2a12ef80555800040000000 := by decide +kernel
theorem case5Factor0_997 : table 64 (U ⟨2, 1, 0, false, 0, 0, 0, 1, 0⟩) = 0x6c643cfa381aa0add618842dfd1f2f490203e87b2b3041ef020f86d6b60b89ba8cb3541eefd8d02dba0b489203f528702996d0509a236b6354d7260b4a32960ac67243a8e38f6905a43d000c00800400 := by decide +kernel
theorem case5Factor2_1105 : table 32 (S 21 ⟨2, 1, 7, true, 1, 2, 96, 1, 4⟩) = 0x4294e945412286ff85d0f665b178d23f8b2391325b6d123884154783f5768bc07780010000000000 := by decide +kernel
theorem case5Factor0_1110 : table 64 (U ⟨2, 2, 0, false, 1, 1, -96, 1, 0⟩) = 0x915f92ac99421b823692865c7e4611cc0c47ac5cf772b2b163cfba91ff8e169259ccc4c1dfb3bb25c1094e365b2788207b938344198fafa044de495e81aac90ed44ff368e29f4ef2da00600300100000 := by decide +kernel
theorem case5Factor2_1121 : table 32 (S 21 ⟨2, 2, 0, false, 1, 2, -192, 1, 2⟩) = 0x7a23e61d2e34d458d9242430a66eb374499b2b11f779617d4586c2d2f40ffb7e2710d56c40100000 := by decide +kernel
theorem case5Factor2_1122 : table 32 (S 21 ⟨2, 2, 0, false, 1, 2, -192, 1, 3⟩) = 0x89b738d670e2e1513c8f3dfe4c8449f24f8132368a86b0fc8a296760b696f3b8858cf10040000000 := by decide +kernel
theorem case5Factor0_1194 : table 64 (U ⟨2, 3, 0, false, 1, 1, -96, 1, 0⟩) = 0x80dfb150eb3d6c462baf97922964124c710cfab1e991b462e2f6b01a64bfc3b6f0fcdbd9957c3df32e009c4322285048c8a428b0d88f8ece1b79f848626acc3d0bf9224fb348de10f280100040000000 := by decide +kernel
theorem case5Factor0_1257 : table 64 (U ⟨2, 4, 0, false, 1, 1, -96, 1, 0⟩) = 0xa7925ca6885869c8f59c72222b9faae4d1d1d06d0b8c1b7ef46fda8302f53d85e412ffb6c61535cf50b4342476baa72043ccb0de63b454ce3554ca3388cda1bfca7c9ecdc6ff378f0050010000000000 := by decide +kernel
theorem case5Factor0_1305 : table 64 (U ⟨2, 5, 0, false, 1, 1, -96, 1, 0⟩) = 0x73e236dcc83598772d08f0564a51b3de49741426fbec4bb9f7039928b7bfe9fc76b5a4a9e8ad13522124513eebbd51dce3cccdf4925d0d9aaba18888a386d7e184776f1f462d54018004000000000000 := by decide +kernel
theorem case5Factor0_1340 : table 64 (U ⟨2, 6, 0, false, 1, 1, -96, 1, 0⟩) = 0x308a4ac07af69917aa31e377f4dfd2c2c9df5fe17d6c13c5b7d7f6852f54b82bb8f0261716d9fec023d8b13f4ac2b70039095b77a6d42ad85260c6dfc24a72a3badb11b52dc007001000000000000000 := by decide +kernel
theorem case5Factor0_1364 : table 64 (U ⟨2, 7, 0, false, 1, 1, -96, 1, 0⟩) = 0x74d48e5fbc7c418610d1d08ed79b7645e17e07d91e75fa532cba3d1a69ca6cfaf56549cc16d6d3ae713032b45513c3480b339abad1f815c787ec22ff7d9500ab0db76699002000400000000000000000 := by decide +kernel
theorem case5Factor0_1380 : table 64 (U ⟨2, 8, 0, false, 1, 1, -96, 1, 0⟩) = 0x8d730b6cc42c71b58b193caf61112cbe935d7ad6e330006c38d17ce1349d6cf72dee85b2b4c19b1f54f852db0daa09d28f4d4d753eabda0bee1bafec9da4221a5375ad00900100000000000000000000 := by decide +kernel
theorem case5Factor0_1390 : table 64 (U ⟨2, 9, 0, false, 1, 1, -96, 1, 0⟩) = 0xa6cd7dc0ab7dfa8a2ad15d198156bfb9b613f4864dc8a460380e4177ae4cc6edff2b4607c313bf659f7afece2275e471a7385f5839ae99a4de56dc6f9cf0166fc3dc0280040000000000000000000000 := by decide +kernel
theorem case5Factor0_1395 : table 64 (U ⟨2, 10, 0, false, 1, 1, -96, 1, 0⟩) = 0xd499b21fe8dc6e7c310b389cb958e2dc1003f51a3d5173f031fbcf62fc9956293a9ecda919988da831f37f486ca69110a935f7c97df135687e0dfcc4a27d32382f0b0010000000000000000000000000 := by decide +kernel

end
end Conjectures.Erdos.P931
