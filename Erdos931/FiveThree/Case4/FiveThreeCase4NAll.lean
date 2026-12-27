module
public import Erdos931.FiveThree.Case4.FiveThreeCase4N0
public import Erdos931.FiveThree.Case4.FiveThreeCase4N1
public import Erdos931.FiveThree.Case4.FiveThreeCase4N2
public import Erdos931.FiveThree.Case4.FiveThreeCase4N3
public import Erdos931.FiveThree.Case4.FiveThreeCase4N4

@[expose] public section
namespace Conjectures.Erdos.P931
noncomputable section
def case4NTree_0_2 : List ℕ := case4NShard_0 ++ case4NShard_1
theorem case4NTree_0_2_len : case4NTree_0_2.length = 666 := by simp only [case4NTree_0_2, List.length_append, case4NShard_0_length, case4NShard_1_length]
def case4NTree_3_5 : List ℕ := case4NShard_3 ++ case4NShard_4
theorem case4NTree_3_5_len : case4NTree_3_5.length = 665 := by simp only [case4NTree_3_5, List.length_append, case4NShard_3_length, case4NShard_4_length]
def case4NTree_2_5 : List ℕ := case4NShard_2 ++ case4NTree_3_5
theorem case4NTree_2_5_len : case4NTree_2_5.length = 998 := by simp only [case4NTree_2_5, List.length_append, case4NShard_2_length, case4NTree_3_5_len]
def case4NTree_0_5 : List ℕ := case4NTree_0_2 ++ case4NTree_2_5
theorem case4NTree_0_5_len : case4NTree_0_5.length = 1664 := by simp only [case4NTree_0_5, List.length_append, case4NTree_0_2_len, case4NTree_2_5_len]
abbrev case4NPacked : List ℕ := case4NTree_0_5
theorem case4NPacked_length : case4NPacked.length = 1664 := case4NTree_0_5_len
def case4N : List (List ℕ) := case4NPacked.map (fun x => (List.range 1664).map (getLimb 32 x))
theorem case4N_length : case4N.length = 1664 := by simp [case4N, case4NPacked_length]

open Packed53

/- Specialize dot to this case once. The equality below checks all coordinates,
inverse rows, and their order by definitional equality. -/
noncomputable def case4Dot1632 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨16,1,22⟩) case4Inverse1632) (
  Nat.add (scale (mul3 a b c ⟨18,1,22⟩) case4Inverse1633) (
  Nat.add (scale (mul3 a b c ⟨20,1,22⟩) case4Inverse1634) (
  Nat.add (scale (mul3 a b c ⟨0,3,22⟩) case4Inverse1635) (
  Nat.add (scale (mul3 a b c ⟨2,3,22⟩) case4Inverse1636) (
  Nat.add (scale (mul3 a b c ⟨4,3,22⟩) case4Inverse1637) (
  Nat.add (scale (mul3 a b c ⟨6,3,22⟩) case4Inverse1638) (
  Nat.add (scale (mul3 a b c ⟨8,3,22⟩) case4Inverse1639) (
  Nat.add (scale (mul3 a b c ⟨10,3,22⟩) case4Inverse1640) (
  Nat.add (scale (mul3 a b c ⟨12,3,22⟩) case4Inverse1641) (
  Nat.add (scale (mul3 a b c ⟨14,3,22⟩) case4Inverse1642) (
  Nat.add (scale (mul3 a b c ⟨16,3,22⟩) case4Inverse1643) (
  Nat.add (scale (mul3 a b c ⟨0,5,22⟩) case4Inverse1644) (
  Nat.add (scale (mul3 a b c ⟨2,5,22⟩) case4Inverse1645) (
  Nat.add (scale (mul3 a b c ⟨4,5,22⟩) case4Inverse1646) (
  Nat.add (scale (mul3 a b c ⟨6,5,22⟩) case4Inverse1647) (
  Nat.add (scale (mul3 a b c ⟨8,5,22⟩) case4Inverse1648) (
  Nat.add (scale (mul3 a b c ⟨10,5,22⟩) case4Inverse1649) (
  Nat.add (scale (mul3 a b c ⟨12,5,22⟩) case4Inverse1650) (
  Nat.add (scale (mul3 a b c ⟨14,5,22⟩) case4Inverse1651) (
  Nat.add (scale (mul3 a b c ⟨0,7,22⟩) case4Inverse1652) (
  Nat.add (scale (mul3 a b c ⟨2,7,22⟩) case4Inverse1653) (
  Nat.add (scale (mul3 a b c ⟨4,7,22⟩) case4Inverse1654) (
  Nat.add (scale (mul3 a b c ⟨6,7,22⟩) case4Inverse1655) (
  Nat.add (scale (mul3 a b c ⟨8,7,22⟩) case4Inverse1656) (
  Nat.add (scale (mul3 a b c ⟨10,7,22⟩) case4Inverse1657) (
  Nat.add (scale (mul3 a b c ⟨0,9,22⟩) case4Inverse1658) (
  Nat.add (scale (mul3 a b c ⟨2,9,22⟩) case4Inverse1659) (
  Nat.add (scale (mul3 a b c ⟨4,9,22⟩) case4Inverse1660) (
  Nat.add (scale (mul3 a b c ⟨6,9,22⟩) case4Inverse1661) (
  Nat.add (scale (mul3 a b c ⟨0,11,22⟩) case4Inverse1662) (
  Nat.add (scale (mul3 a b c ⟨2,11,22⟩) case4Inverse1663) (
    0))))))))))))))))))))))))))))))))

noncomputable def case4Dot1584 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨8,1,21⟩) case4Inverse1584) (
  Nat.add (scale (mul3 a b c ⟨10,1,21⟩) case4Inverse1585) (
  Nat.add (scale (mul3 a b c ⟨12,1,21⟩) case4Inverse1586) (
  Nat.add (scale (mul3 a b c ⟨14,1,21⟩) case4Inverse1587) (
  Nat.add (scale (mul3 a b c ⟨16,1,21⟩) case4Inverse1588) (
  Nat.add (scale (mul3 a b c ⟨18,1,21⟩) case4Inverse1589) (
  Nat.add (scale (mul3 a b c ⟨20,1,21⟩) case4Inverse1590) (
  Nat.add (scale (mul3 a b c ⟨0,3,21⟩) case4Inverse1591) (
  Nat.add (scale (mul3 a b c ⟨2,3,21⟩) case4Inverse1592) (
  Nat.add (scale (mul3 a b c ⟨4,3,21⟩) case4Inverse1593) (
  Nat.add (scale (mul3 a b c ⟨6,3,21⟩) case4Inverse1594) (
  Nat.add (scale (mul3 a b c ⟨8,3,21⟩) case4Inverse1595) (
  Nat.add (scale (mul3 a b c ⟨10,3,21⟩) case4Inverse1596) (
  Nat.add (scale (mul3 a b c ⟨12,3,21⟩) case4Inverse1597) (
  Nat.add (scale (mul3 a b c ⟨14,3,21⟩) case4Inverse1598) (
  Nat.add (scale (mul3 a b c ⟨16,3,21⟩) case4Inverse1599) (
  Nat.add (scale (mul3 a b c ⟨18,3,21⟩) case4Inverse1600) (
  Nat.add (scale (mul3 a b c ⟨0,5,21⟩) case4Inverse1601) (
  Nat.add (scale (mul3 a b c ⟨2,5,21⟩) case4Inverse1602) (
  Nat.add (scale (mul3 a b c ⟨4,5,21⟩) case4Inverse1603) (
  Nat.add (scale (mul3 a b c ⟨6,5,21⟩) case4Inverse1604) (
  Nat.add (scale (mul3 a b c ⟨8,5,21⟩) case4Inverse1605) (
  Nat.add (scale (mul3 a b c ⟨10,5,21⟩) case4Inverse1606) (
  Nat.add (scale (mul3 a b c ⟨12,5,21⟩) case4Inverse1607) (
  Nat.add (scale (mul3 a b c ⟨14,5,21⟩) case4Inverse1608) (
  Nat.add (scale (mul3 a b c ⟨0,7,21⟩) case4Inverse1609) (
  Nat.add (scale (mul3 a b c ⟨2,7,21⟩) case4Inverse1610) (
  Nat.add (scale (mul3 a b c ⟨4,7,21⟩) case4Inverse1611) (
  Nat.add (scale (mul3 a b c ⟨6,7,21⟩) case4Inverse1612) (
  Nat.add (scale (mul3 a b c ⟨8,7,21⟩) case4Inverse1613) (
  Nat.add (scale (mul3 a b c ⟨10,7,21⟩) case4Inverse1614) (
  Nat.add (scale (mul3 a b c ⟨0,9,21⟩) case4Inverse1615) (
  Nat.add (scale (mul3 a b c ⟨2,9,21⟩) case4Inverse1616) (
  Nat.add (scale (mul3 a b c ⟨4,9,21⟩) case4Inverse1617) (
  Nat.add (scale (mul3 a b c ⟨6,9,21⟩) case4Inverse1618) (
  Nat.add (scale (mul3 a b c ⟨8,9,21⟩) case4Inverse1619) (
  Nat.add (scale (mul3 a b c ⟨0,11,21⟩) case4Inverse1620) (
  Nat.add (scale (mul3 a b c ⟨2,11,21⟩) case4Inverse1621) (
  Nat.add (scale (mul3 a b c ⟨4,11,21⟩) case4Inverse1622) (
  Nat.add (scale (mul3 a b c ⟨0,13,21⟩) case4Inverse1623) (
  Nat.add (scale (mul3 a b c ⟨0,1,22⟩) case4Inverse1624) (
  Nat.add (scale (mul3 a b c ⟨2,1,22⟩) case4Inverse1625) (
  Nat.add (scale (mul3 a b c ⟨4,1,22⟩) case4Inverse1626) (
  Nat.add (scale (mul3 a b c ⟨6,1,22⟩) case4Inverse1627) (
  Nat.add (scale (mul3 a b c ⟨8,1,22⟩) case4Inverse1628) (
  Nat.add (scale (mul3 a b c ⟨10,1,22⟩) case4Inverse1629) (
  Nat.add (scale (mul3 a b c ⟨12,1,22⟩) case4Inverse1630) (
  Nat.add (scale (mul3 a b c ⟨14,1,22⟩) case4Inverse1631) (
    case4Dot1632 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot1536 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨6,1,20⟩) case4Inverse1536) (
  Nat.add (scale (mul3 a b c ⟨8,1,20⟩) case4Inverse1537) (
  Nat.add (scale (mul3 a b c ⟨10,1,20⟩) case4Inverse1538) (
  Nat.add (scale (mul3 a b c ⟨12,1,20⟩) case4Inverse1539) (
  Nat.add (scale (mul3 a b c ⟨14,1,20⟩) case4Inverse1540) (
  Nat.add (scale (mul3 a b c ⟨16,1,20⟩) case4Inverse1541) (
  Nat.add (scale (mul3 a b c ⟨18,1,20⟩) case4Inverse1542) (
  Nat.add (scale (mul3 a b c ⟨20,1,20⟩) case4Inverse1543) (
  Nat.add (scale (mul3 a b c ⟨22,1,20⟩) case4Inverse1544) (
  Nat.add (scale (mul3 a b c ⟨0,3,20⟩) case4Inverse1545) (
  Nat.add (scale (mul3 a b c ⟨2,3,20⟩) case4Inverse1546) (
  Nat.add (scale (mul3 a b c ⟨4,3,20⟩) case4Inverse1547) (
  Nat.add (scale (mul3 a b c ⟨6,3,20⟩) case4Inverse1548) (
  Nat.add (scale (mul3 a b c ⟨8,3,20⟩) case4Inverse1549) (
  Nat.add (scale (mul3 a b c ⟨10,3,20⟩) case4Inverse1550) (
  Nat.add (scale (mul3 a b c ⟨12,3,20⟩) case4Inverse1551) (
  Nat.add (scale (mul3 a b c ⟨14,3,20⟩) case4Inverse1552) (
  Nat.add (scale (mul3 a b c ⟨16,3,20⟩) case4Inverse1553) (
  Nat.add (scale (mul3 a b c ⟨18,3,20⟩) case4Inverse1554) (
  Nat.add (scale (mul3 a b c ⟨0,5,20⟩) case4Inverse1555) (
  Nat.add (scale (mul3 a b c ⟨2,5,20⟩) case4Inverse1556) (
  Nat.add (scale (mul3 a b c ⟨4,5,20⟩) case4Inverse1557) (
  Nat.add (scale (mul3 a b c ⟨6,5,20⟩) case4Inverse1558) (
  Nat.add (scale (mul3 a b c ⟨8,5,20⟩) case4Inverse1559) (
  Nat.add (scale (mul3 a b c ⟨10,5,20⟩) case4Inverse1560) (
  Nat.add (scale (mul3 a b c ⟨12,5,20⟩) case4Inverse1561) (
  Nat.add (scale (mul3 a b c ⟨14,5,20⟩) case4Inverse1562) (
  Nat.add (scale (mul3 a b c ⟨0,7,20⟩) case4Inverse1563) (
  Nat.add (scale (mul3 a b c ⟨2,7,20⟩) case4Inverse1564) (
  Nat.add (scale (mul3 a b c ⟨4,7,20⟩) case4Inverse1565) (
  Nat.add (scale (mul3 a b c ⟨6,7,20⟩) case4Inverse1566) (
  Nat.add (scale (mul3 a b c ⟨8,7,20⟩) case4Inverse1567) (
  Nat.add (scale (mul3 a b c ⟨10,7,20⟩) case4Inverse1568) (
  Nat.add (scale (mul3 a b c ⟨12,7,20⟩) case4Inverse1569) (
  Nat.add (scale (mul3 a b c ⟨0,9,20⟩) case4Inverse1570) (
  Nat.add (scale (mul3 a b c ⟨2,9,20⟩) case4Inverse1571) (
  Nat.add (scale (mul3 a b c ⟨4,9,20⟩) case4Inverse1572) (
  Nat.add (scale (mul3 a b c ⟨6,9,20⟩) case4Inverse1573) (
  Nat.add (scale (mul3 a b c ⟨8,9,20⟩) case4Inverse1574) (
  Nat.add (scale (mul3 a b c ⟨0,11,20⟩) case4Inverse1575) (
  Nat.add (scale (mul3 a b c ⟨2,11,20⟩) case4Inverse1576) (
  Nat.add (scale (mul3 a b c ⟨4,11,20⟩) case4Inverse1577) (
  Nat.add (scale (mul3 a b c ⟨0,13,20⟩) case4Inverse1578) (
  Nat.add (scale (mul3 a b c ⟨2,13,20⟩) case4Inverse1579) (
  Nat.add (scale (mul3 a b c ⟨0,1,21⟩) case4Inverse1580) (
  Nat.add (scale (mul3 a b c ⟨2,1,21⟩) case4Inverse1581) (
  Nat.add (scale (mul3 a b c ⟨4,1,21⟩) case4Inverse1582) (
  Nat.add (scale (mul3 a b c ⟨6,1,21⟩) case4Inverse1583) (
    case4Dot1584 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot1488 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨8,1,19⟩) case4Inverse1488) (
  Nat.add (scale (mul3 a b c ⟨10,1,19⟩) case4Inverse1489) (
  Nat.add (scale (mul3 a b c ⟨12,1,19⟩) case4Inverse1490) (
  Nat.add (scale (mul3 a b c ⟨14,1,19⟩) case4Inverse1491) (
  Nat.add (scale (mul3 a b c ⟨16,1,19⟩) case4Inverse1492) (
  Nat.add (scale (mul3 a b c ⟨18,1,19⟩) case4Inverse1493) (
  Nat.add (scale (mul3 a b c ⟨20,1,19⟩) case4Inverse1494) (
  Nat.add (scale (mul3 a b c ⟨22,1,19⟩) case4Inverse1495) (
  Nat.add (scale (mul3 a b c ⟨0,3,19⟩) case4Inverse1496) (
  Nat.add (scale (mul3 a b c ⟨2,3,19⟩) case4Inverse1497) (
  Nat.add (scale (mul3 a b c ⟨4,3,19⟩) case4Inverse1498) (
  Nat.add (scale (mul3 a b c ⟨6,3,19⟩) case4Inverse1499) (
  Nat.add (scale (mul3 a b c ⟨8,3,19⟩) case4Inverse1500) (
  Nat.add (scale (mul3 a b c ⟨10,3,19⟩) case4Inverse1501) (
  Nat.add (scale (mul3 a b c ⟨12,3,19⟩) case4Inverse1502) (
  Nat.add (scale (mul3 a b c ⟨14,3,19⟩) case4Inverse1503) (
  Nat.add (scale (mul3 a b c ⟨16,3,19⟩) case4Inverse1504) (
  Nat.add (scale (mul3 a b c ⟨18,3,19⟩) case4Inverse1505) (
  Nat.add (scale (mul3 a b c ⟨0,5,19⟩) case4Inverse1506) (
  Nat.add (scale (mul3 a b c ⟨2,5,19⟩) case4Inverse1507) (
  Nat.add (scale (mul3 a b c ⟨4,5,19⟩) case4Inverse1508) (
  Nat.add (scale (mul3 a b c ⟨6,5,19⟩) case4Inverse1509) (
  Nat.add (scale (mul3 a b c ⟨8,5,19⟩) case4Inverse1510) (
  Nat.add (scale (mul3 a b c ⟨10,5,19⟩) case4Inverse1511) (
  Nat.add (scale (mul3 a b c ⟨12,5,19⟩) case4Inverse1512) (
  Nat.add (scale (mul3 a b c ⟨14,5,19⟩) case4Inverse1513) (
  Nat.add (scale (mul3 a b c ⟨16,5,19⟩) case4Inverse1514) (
  Nat.add (scale (mul3 a b c ⟨0,7,19⟩) case4Inverse1515) (
  Nat.add (scale (mul3 a b c ⟨2,7,19⟩) case4Inverse1516) (
  Nat.add (scale (mul3 a b c ⟨4,7,19⟩) case4Inverse1517) (
  Nat.add (scale (mul3 a b c ⟨6,7,19⟩) case4Inverse1518) (
  Nat.add (scale (mul3 a b c ⟨8,7,19⟩) case4Inverse1519) (
  Nat.add (scale (mul3 a b c ⟨10,7,19⟩) case4Inverse1520) (
  Nat.add (scale (mul3 a b c ⟨12,7,19⟩) case4Inverse1521) (
  Nat.add (scale (mul3 a b c ⟨0,9,19⟩) case4Inverse1522) (
  Nat.add (scale (mul3 a b c ⟨2,9,19⟩) case4Inverse1523) (
  Nat.add (scale (mul3 a b c ⟨4,9,19⟩) case4Inverse1524) (
  Nat.add (scale (mul3 a b c ⟨6,9,19⟩) case4Inverse1525) (
  Nat.add (scale (mul3 a b c ⟨8,9,19⟩) case4Inverse1526) (
  Nat.add (scale (mul3 a b c ⟨0,11,19⟩) case4Inverse1527) (
  Nat.add (scale (mul3 a b c ⟨2,11,19⟩) case4Inverse1528) (
  Nat.add (scale (mul3 a b c ⟨4,11,19⟩) case4Inverse1529) (
  Nat.add (scale (mul3 a b c ⟨6,11,19⟩) case4Inverse1530) (
  Nat.add (scale (mul3 a b c ⟨0,13,19⟩) case4Inverse1531) (
  Nat.add (scale (mul3 a b c ⟨2,13,19⟩) case4Inverse1532) (
  Nat.add (scale (mul3 a b c ⟨0,1,20⟩) case4Inverse1533) (
  Nat.add (scale (mul3 a b c ⟨2,1,20⟩) case4Inverse1534) (
  Nat.add (scale (mul3 a b c ⟨4,1,20⟩) case4Inverse1535) (
    case4Dot1536 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot1440 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨16,1,18⟩) case4Inverse1440) (
  Nat.add (scale (mul3 a b c ⟨18,1,18⟩) case4Inverse1441) (
  Nat.add (scale (mul3 a b c ⟨20,1,18⟩) case4Inverse1442) (
  Nat.add (scale (mul3 a b c ⟨22,1,18⟩) case4Inverse1443) (
  Nat.add (scale (mul3 a b c ⟨0,3,18⟩) case4Inverse1444) (
  Nat.add (scale (mul3 a b c ⟨2,3,18⟩) case4Inverse1445) (
  Nat.add (scale (mul3 a b c ⟨4,3,18⟩) case4Inverse1446) (
  Nat.add (scale (mul3 a b c ⟨6,3,18⟩) case4Inverse1447) (
  Nat.add (scale (mul3 a b c ⟨8,3,18⟩) case4Inverse1448) (
  Nat.add (scale (mul3 a b c ⟨10,3,18⟩) case4Inverse1449) (
  Nat.add (scale (mul3 a b c ⟨12,3,18⟩) case4Inverse1450) (
  Nat.add (scale (mul3 a b c ⟨14,3,18⟩) case4Inverse1451) (
  Nat.add (scale (mul3 a b c ⟨16,3,18⟩) case4Inverse1452) (
  Nat.add (scale (mul3 a b c ⟨18,3,18⟩) case4Inverse1453) (
  Nat.add (scale (mul3 a b c ⟨20,3,18⟩) case4Inverse1454) (
  Nat.add (scale (mul3 a b c ⟨0,5,18⟩) case4Inverse1455) (
  Nat.add (scale (mul3 a b c ⟨2,5,18⟩) case4Inverse1456) (
  Nat.add (scale (mul3 a b c ⟨4,5,18⟩) case4Inverse1457) (
  Nat.add (scale (mul3 a b c ⟨6,5,18⟩) case4Inverse1458) (
  Nat.add (scale (mul3 a b c ⟨8,5,18⟩) case4Inverse1459) (
  Nat.add (scale (mul3 a b c ⟨10,5,18⟩) case4Inverse1460) (
  Nat.add (scale (mul3 a b c ⟨12,5,18⟩) case4Inverse1461) (
  Nat.add (scale (mul3 a b c ⟨14,5,18⟩) case4Inverse1462) (
  Nat.add (scale (mul3 a b c ⟨16,5,18⟩) case4Inverse1463) (
  Nat.add (scale (mul3 a b c ⟨0,7,18⟩) case4Inverse1464) (
  Nat.add (scale (mul3 a b c ⟨2,7,18⟩) case4Inverse1465) (
  Nat.add (scale (mul3 a b c ⟨4,7,18⟩) case4Inverse1466) (
  Nat.add (scale (mul3 a b c ⟨6,7,18⟩) case4Inverse1467) (
  Nat.add (scale (mul3 a b c ⟨8,7,18⟩) case4Inverse1468) (
  Nat.add (scale (mul3 a b c ⟨10,7,18⟩) case4Inverse1469) (
  Nat.add (scale (mul3 a b c ⟨12,7,18⟩) case4Inverse1470) (
  Nat.add (scale (mul3 a b c ⟨0,9,18⟩) case4Inverse1471) (
  Nat.add (scale (mul3 a b c ⟨2,9,18⟩) case4Inverse1472) (
  Nat.add (scale (mul3 a b c ⟨4,9,18⟩) case4Inverse1473) (
  Nat.add (scale (mul3 a b c ⟨6,9,18⟩) case4Inverse1474) (
  Nat.add (scale (mul3 a b c ⟨8,9,18⟩) case4Inverse1475) (
  Nat.add (scale (mul3 a b c ⟨10,9,18⟩) case4Inverse1476) (
  Nat.add (scale (mul3 a b c ⟨0,11,18⟩) case4Inverse1477) (
  Nat.add (scale (mul3 a b c ⟨2,11,18⟩) case4Inverse1478) (
  Nat.add (scale (mul3 a b c ⟨4,11,18⟩) case4Inverse1479) (
  Nat.add (scale (mul3 a b c ⟨6,11,18⟩) case4Inverse1480) (
  Nat.add (scale (mul3 a b c ⟨0,13,18⟩) case4Inverse1481) (
  Nat.add (scale (mul3 a b c ⟨2,13,18⟩) case4Inverse1482) (
  Nat.add (scale (mul3 a b c ⟨0,15,18⟩) case4Inverse1483) (
  Nat.add (scale (mul3 a b c ⟨0,1,19⟩) case4Inverse1484) (
  Nat.add (scale (mul3 a b c ⟨2,1,19⟩) case4Inverse1485) (
  Nat.add (scale (mul3 a b c ⟨4,1,19⟩) case4Inverse1486) (
  Nat.add (scale (mul3 a b c ⟨6,1,19⟩) case4Inverse1487) (
    case4Dot1488 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot1392 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨4,3,17⟩) case4Inverse1392) (
  Nat.add (scale (mul3 a b c ⟨6,3,17⟩) case4Inverse1393) (
  Nat.add (scale (mul3 a b c ⟨8,3,17⟩) case4Inverse1394) (
  Nat.add (scale (mul3 a b c ⟨10,3,17⟩) case4Inverse1395) (
  Nat.add (scale (mul3 a b c ⟨12,3,17⟩) case4Inverse1396) (
  Nat.add (scale (mul3 a b c ⟨14,3,17⟩) case4Inverse1397) (
  Nat.add (scale (mul3 a b c ⟨16,3,17⟩) case4Inverse1398) (
  Nat.add (scale (mul3 a b c ⟨18,3,17⟩) case4Inverse1399) (
  Nat.add (scale (mul3 a b c ⟨20,3,17⟩) case4Inverse1400) (
  Nat.add (scale (mul3 a b c ⟨0,5,17⟩) case4Inverse1401) (
  Nat.add (scale (mul3 a b c ⟨2,5,17⟩) case4Inverse1402) (
  Nat.add (scale (mul3 a b c ⟨4,5,17⟩) case4Inverse1403) (
  Nat.add (scale (mul3 a b c ⟨6,5,17⟩) case4Inverse1404) (
  Nat.add (scale (mul3 a b c ⟨8,5,17⟩) case4Inverse1405) (
  Nat.add (scale (mul3 a b c ⟨10,5,17⟩) case4Inverse1406) (
  Nat.add (scale (mul3 a b c ⟨12,5,17⟩) case4Inverse1407) (
  Nat.add (scale (mul3 a b c ⟨14,5,17⟩) case4Inverse1408) (
  Nat.add (scale (mul3 a b c ⟨16,5,17⟩) case4Inverse1409) (
  Nat.add (scale (mul3 a b c ⟨0,7,17⟩) case4Inverse1410) (
  Nat.add (scale (mul3 a b c ⟨2,7,17⟩) case4Inverse1411) (
  Nat.add (scale (mul3 a b c ⟨4,7,17⟩) case4Inverse1412) (
  Nat.add (scale (mul3 a b c ⟨6,7,17⟩) case4Inverse1413) (
  Nat.add (scale (mul3 a b c ⟨8,7,17⟩) case4Inverse1414) (
  Nat.add (scale (mul3 a b c ⟨10,7,17⟩) case4Inverse1415) (
  Nat.add (scale (mul3 a b c ⟨12,7,17⟩) case4Inverse1416) (
  Nat.add (scale (mul3 a b c ⟨14,7,17⟩) case4Inverse1417) (
  Nat.add (scale (mul3 a b c ⟨0,9,17⟩) case4Inverse1418) (
  Nat.add (scale (mul3 a b c ⟨2,9,17⟩) case4Inverse1419) (
  Nat.add (scale (mul3 a b c ⟨4,9,17⟩) case4Inverse1420) (
  Nat.add (scale (mul3 a b c ⟨6,9,17⟩) case4Inverse1421) (
  Nat.add (scale (mul3 a b c ⟨8,9,17⟩) case4Inverse1422) (
  Nat.add (scale (mul3 a b c ⟨10,9,17⟩) case4Inverse1423) (
  Nat.add (scale (mul3 a b c ⟨0,11,17⟩) case4Inverse1424) (
  Nat.add (scale (mul3 a b c ⟨2,11,17⟩) case4Inverse1425) (
  Nat.add (scale (mul3 a b c ⟨4,11,17⟩) case4Inverse1426) (
  Nat.add (scale (mul3 a b c ⟨6,11,17⟩) case4Inverse1427) (
  Nat.add (scale (mul3 a b c ⟨0,13,17⟩) case4Inverse1428) (
  Nat.add (scale (mul3 a b c ⟨2,13,17⟩) case4Inverse1429) (
  Nat.add (scale (mul3 a b c ⟨4,13,17⟩) case4Inverse1430) (
  Nat.add (scale (mul3 a b c ⟨0,15,17⟩) case4Inverse1431) (
  Nat.add (scale (mul3 a b c ⟨0,1,18⟩) case4Inverse1432) (
  Nat.add (scale (mul3 a b c ⟨2,1,18⟩) case4Inverse1433) (
  Nat.add (scale (mul3 a b c ⟨4,1,18⟩) case4Inverse1434) (
  Nat.add (scale (mul3 a b c ⟨6,1,18⟩) case4Inverse1435) (
  Nat.add (scale (mul3 a b c ⟨8,1,18⟩) case4Inverse1436) (
  Nat.add (scale (mul3 a b c ⟨10,1,18⟩) case4Inverse1437) (
  Nat.add (scale (mul3 a b c ⟨12,1,18⟩) case4Inverse1438) (
  Nat.add (scale (mul3 a b c ⟨14,1,18⟩) case4Inverse1439) (
    case4Dot1440 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot1344 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨0,5,16⟩) case4Inverse1344) (
  Nat.add (scale (mul3 a b c ⟨2,5,16⟩) case4Inverse1345) (
  Nat.add (scale (mul3 a b c ⟨4,5,16⟩) case4Inverse1346) (
  Nat.add (scale (mul3 a b c ⟨6,5,16⟩) case4Inverse1347) (
  Nat.add (scale (mul3 a b c ⟨8,5,16⟩) case4Inverse1348) (
  Nat.add (scale (mul3 a b c ⟨10,5,16⟩) case4Inverse1349) (
  Nat.add (scale (mul3 a b c ⟨12,5,16⟩) case4Inverse1350) (
  Nat.add (scale (mul3 a b c ⟨14,5,16⟩) case4Inverse1351) (
  Nat.add (scale (mul3 a b c ⟨16,5,16⟩) case4Inverse1352) (
  Nat.add (scale (mul3 a b c ⟨18,5,16⟩) case4Inverse1353) (
  Nat.add (scale (mul3 a b c ⟨0,7,16⟩) case4Inverse1354) (
  Nat.add (scale (mul3 a b c ⟨2,7,16⟩) case4Inverse1355) (
  Nat.add (scale (mul3 a b c ⟨4,7,16⟩) case4Inverse1356) (
  Nat.add (scale (mul3 a b c ⟨6,7,16⟩) case4Inverse1357) (
  Nat.add (scale (mul3 a b c ⟨8,7,16⟩) case4Inverse1358) (
  Nat.add (scale (mul3 a b c ⟨10,7,16⟩) case4Inverse1359) (
  Nat.add (scale (mul3 a b c ⟨12,7,16⟩) case4Inverse1360) (
  Nat.add (scale (mul3 a b c ⟨14,7,16⟩) case4Inverse1361) (
  Nat.add (scale (mul3 a b c ⟨0,9,16⟩) case4Inverse1362) (
  Nat.add (scale (mul3 a b c ⟨2,9,16⟩) case4Inverse1363) (
  Nat.add (scale (mul3 a b c ⟨4,9,16⟩) case4Inverse1364) (
  Nat.add (scale (mul3 a b c ⟨6,9,16⟩) case4Inverse1365) (
  Nat.add (scale (mul3 a b c ⟨8,9,16⟩) case4Inverse1366) (
  Nat.add (scale (mul3 a b c ⟨10,9,16⟩) case4Inverse1367) (
  Nat.add (scale (mul3 a b c ⟨0,11,16⟩) case4Inverse1368) (
  Nat.add (scale (mul3 a b c ⟨2,11,16⟩) case4Inverse1369) (
  Nat.add (scale (mul3 a b c ⟨4,11,16⟩) case4Inverse1370) (
  Nat.add (scale (mul3 a b c ⟨6,11,16⟩) case4Inverse1371) (
  Nat.add (scale (mul3 a b c ⟨8,11,16⟩) case4Inverse1372) (
  Nat.add (scale (mul3 a b c ⟨0,13,16⟩) case4Inverse1373) (
  Nat.add (scale (mul3 a b c ⟨2,13,16⟩) case4Inverse1374) (
  Nat.add (scale (mul3 a b c ⟨4,13,16⟩) case4Inverse1375) (
  Nat.add (scale (mul3 a b c ⟨0,15,16⟩) case4Inverse1376) (
  Nat.add (scale (mul3 a b c ⟨0,1,17⟩) case4Inverse1377) (
  Nat.add (scale (mul3 a b c ⟨2,1,17⟩) case4Inverse1378) (
  Nat.add (scale (mul3 a b c ⟨4,1,17⟩) case4Inverse1379) (
  Nat.add (scale (mul3 a b c ⟨6,1,17⟩) case4Inverse1380) (
  Nat.add (scale (mul3 a b c ⟨8,1,17⟩) case4Inverse1381) (
  Nat.add (scale (mul3 a b c ⟨10,1,17⟩) case4Inverse1382) (
  Nat.add (scale (mul3 a b c ⟨12,1,17⟩) case4Inverse1383) (
  Nat.add (scale (mul3 a b c ⟨14,1,17⟩) case4Inverse1384) (
  Nat.add (scale (mul3 a b c ⟨16,1,17⟩) case4Inverse1385) (
  Nat.add (scale (mul3 a b c ⟨18,1,17⟩) case4Inverse1386) (
  Nat.add (scale (mul3 a b c ⟨20,1,17⟩) case4Inverse1387) (
  Nat.add (scale (mul3 a b c ⟨22,1,17⟩) case4Inverse1388) (
  Nat.add (scale (mul3 a b c ⟨24,1,17⟩) case4Inverse1389) (
  Nat.add (scale (mul3 a b c ⟨0,3,17⟩) case4Inverse1390) (
  Nat.add (scale (mul3 a b c ⟨2,3,17⟩) case4Inverse1391) (
    case4Dot1392 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot1296 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨2,7,15⟩) case4Inverse1296) (
  Nat.add (scale (mul3 a b c ⟨4,7,15⟩) case4Inverse1297) (
  Nat.add (scale (mul3 a b c ⟨6,7,15⟩) case4Inverse1298) (
  Nat.add (scale (mul3 a b c ⟨8,7,15⟩) case4Inverse1299) (
  Nat.add (scale (mul3 a b c ⟨10,7,15⟩) case4Inverse1300) (
  Nat.add (scale (mul3 a b c ⟨12,7,15⟩) case4Inverse1301) (
  Nat.add (scale (mul3 a b c ⟨14,7,15⟩) case4Inverse1302) (
  Nat.add (scale (mul3 a b c ⟨0,9,15⟩) case4Inverse1303) (
  Nat.add (scale (mul3 a b c ⟨2,9,15⟩) case4Inverse1304) (
  Nat.add (scale (mul3 a b c ⟨4,9,15⟩) case4Inverse1305) (
  Nat.add (scale (mul3 a b c ⟨6,9,15⟩) case4Inverse1306) (
  Nat.add (scale (mul3 a b c ⟨8,9,15⟩) case4Inverse1307) (
  Nat.add (scale (mul3 a b c ⟨10,9,15⟩) case4Inverse1308) (
  Nat.add (scale (mul3 a b c ⟨12,9,15⟩) case4Inverse1309) (
  Nat.add (scale (mul3 a b c ⟨0,11,15⟩) case4Inverse1310) (
  Nat.add (scale (mul3 a b c ⟨2,11,15⟩) case4Inverse1311) (
  Nat.add (scale (mul3 a b c ⟨4,11,15⟩) case4Inverse1312) (
  Nat.add (scale (mul3 a b c ⟨6,11,15⟩) case4Inverse1313) (
  Nat.add (scale (mul3 a b c ⟨8,11,15⟩) case4Inverse1314) (
  Nat.add (scale (mul3 a b c ⟨0,13,15⟩) case4Inverse1315) (
  Nat.add (scale (mul3 a b c ⟨2,13,15⟩) case4Inverse1316) (
  Nat.add (scale (mul3 a b c ⟨4,13,15⟩) case4Inverse1317) (
  Nat.add (scale (mul3 a b c ⟨0,15,15⟩) case4Inverse1318) (
  Nat.add (scale (mul3 a b c ⟨2,15,15⟩) case4Inverse1319) (
  Nat.add (scale (mul3 a b c ⟨0,1,16⟩) case4Inverse1320) (
  Nat.add (scale (mul3 a b c ⟨2,1,16⟩) case4Inverse1321) (
  Nat.add (scale (mul3 a b c ⟨4,1,16⟩) case4Inverse1322) (
  Nat.add (scale (mul3 a b c ⟨6,1,16⟩) case4Inverse1323) (
  Nat.add (scale (mul3 a b c ⟨8,1,16⟩) case4Inverse1324) (
  Nat.add (scale (mul3 a b c ⟨10,1,16⟩) case4Inverse1325) (
  Nat.add (scale (mul3 a b c ⟨12,1,16⟩) case4Inverse1326) (
  Nat.add (scale (mul3 a b c ⟨14,1,16⟩) case4Inverse1327) (
  Nat.add (scale (mul3 a b c ⟨16,1,16⟩) case4Inverse1328) (
  Nat.add (scale (mul3 a b c ⟨18,1,16⟩) case4Inverse1329) (
  Nat.add (scale (mul3 a b c ⟨20,1,16⟩) case4Inverse1330) (
  Nat.add (scale (mul3 a b c ⟨22,1,16⟩) case4Inverse1331) (
  Nat.add (scale (mul3 a b c ⟨24,1,16⟩) case4Inverse1332) (
  Nat.add (scale (mul3 a b c ⟨0,3,16⟩) case4Inverse1333) (
  Nat.add (scale (mul3 a b c ⟨2,3,16⟩) case4Inverse1334) (
  Nat.add (scale (mul3 a b c ⟨4,3,16⟩) case4Inverse1335) (
  Nat.add (scale (mul3 a b c ⟨6,3,16⟩) case4Inverse1336) (
  Nat.add (scale (mul3 a b c ⟨8,3,16⟩) case4Inverse1337) (
  Nat.add (scale (mul3 a b c ⟨10,3,16⟩) case4Inverse1338) (
  Nat.add (scale (mul3 a b c ⟨12,3,16⟩) case4Inverse1339) (
  Nat.add (scale (mul3 a b c ⟨14,3,16⟩) case4Inverse1340) (
  Nat.add (scale (mul3 a b c ⟨16,3,16⟩) case4Inverse1341) (
  Nat.add (scale (mul3 a b c ⟨18,3,16⟩) case4Inverse1342) (
  Nat.add (scale (mul3 a b c ⟨20,3,16⟩) case4Inverse1343) (
    case4Dot1344 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot1248 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨12,9,14⟩) case4Inverse1248) (
  Nat.add (scale (mul3 a b c ⟨0,11,14⟩) case4Inverse1249) (
  Nat.add (scale (mul3 a b c ⟨2,11,14⟩) case4Inverse1250) (
  Nat.add (scale (mul3 a b c ⟨4,11,14⟩) case4Inverse1251) (
  Nat.add (scale (mul3 a b c ⟨6,11,14⟩) case4Inverse1252) (
  Nat.add (scale (mul3 a b c ⟨8,11,14⟩) case4Inverse1253) (
  Nat.add (scale (mul3 a b c ⟨0,13,14⟩) case4Inverse1254) (
  Nat.add (scale (mul3 a b c ⟨2,13,14⟩) case4Inverse1255) (
  Nat.add (scale (mul3 a b c ⟨4,13,14⟩) case4Inverse1256) (
  Nat.add (scale (mul3 a b c ⟨6,13,14⟩) case4Inverse1257) (
  Nat.add (scale (mul3 a b c ⟨0,15,14⟩) case4Inverse1258) (
  Nat.add (scale (mul3 a b c ⟨2,15,14⟩) case4Inverse1259) (
  Nat.add (scale (mul3 a b c ⟨0,1,15⟩) case4Inverse1260) (
  Nat.add (scale (mul3 a b c ⟨2,1,15⟩) case4Inverse1261) (
  Nat.add (scale (mul3 a b c ⟨4,1,15⟩) case4Inverse1262) (
  Nat.add (scale (mul3 a b c ⟨6,1,15⟩) case4Inverse1263) (
  Nat.add (scale (mul3 a b c ⟨8,1,15⟩) case4Inverse1264) (
  Nat.add (scale (mul3 a b c ⟨10,1,15⟩) case4Inverse1265) (
  Nat.add (scale (mul3 a b c ⟨12,1,15⟩) case4Inverse1266) (
  Nat.add (scale (mul3 a b c ⟨14,1,15⟩) case4Inverse1267) (
  Nat.add (scale (mul3 a b c ⟨16,1,15⟩) case4Inverse1268) (
  Nat.add (scale (mul3 a b c ⟨18,1,15⟩) case4Inverse1269) (
  Nat.add (scale (mul3 a b c ⟨20,1,15⟩) case4Inverse1270) (
  Nat.add (scale (mul3 a b c ⟨22,1,15⟩) case4Inverse1271) (
  Nat.add (scale (mul3 a b c ⟨24,1,15⟩) case4Inverse1272) (
  Nat.add (scale (mul3 a b c ⟨0,3,15⟩) case4Inverse1273) (
  Nat.add (scale (mul3 a b c ⟨2,3,15⟩) case4Inverse1274) (
  Nat.add (scale (mul3 a b c ⟨4,3,15⟩) case4Inverse1275) (
  Nat.add (scale (mul3 a b c ⟨6,3,15⟩) case4Inverse1276) (
  Nat.add (scale (mul3 a b c ⟨8,3,15⟩) case4Inverse1277) (
  Nat.add (scale (mul3 a b c ⟨10,3,15⟩) case4Inverse1278) (
  Nat.add (scale (mul3 a b c ⟨12,3,15⟩) case4Inverse1279) (
  Nat.add (scale (mul3 a b c ⟨14,3,15⟩) case4Inverse1280) (
  Nat.add (scale (mul3 a b c ⟨16,3,15⟩) case4Inverse1281) (
  Nat.add (scale (mul3 a b c ⟨18,3,15⟩) case4Inverse1282) (
  Nat.add (scale (mul3 a b c ⟨20,3,15⟩) case4Inverse1283) (
  Nat.add (scale (mul3 a b c ⟨22,3,15⟩) case4Inverse1284) (
  Nat.add (scale (mul3 a b c ⟨0,5,15⟩) case4Inverse1285) (
  Nat.add (scale (mul3 a b c ⟨2,5,15⟩) case4Inverse1286) (
  Nat.add (scale (mul3 a b c ⟨4,5,15⟩) case4Inverse1287) (
  Nat.add (scale (mul3 a b c ⟨6,5,15⟩) case4Inverse1288) (
  Nat.add (scale (mul3 a b c ⟨8,5,15⟩) case4Inverse1289) (
  Nat.add (scale (mul3 a b c ⟨10,5,15⟩) case4Inverse1290) (
  Nat.add (scale (mul3 a b c ⟨12,5,15⟩) case4Inverse1291) (
  Nat.add (scale (mul3 a b c ⟨14,5,15⟩) case4Inverse1292) (
  Nat.add (scale (mul3 a b c ⟨16,5,15⟩) case4Inverse1293) (
  Nat.add (scale (mul3 a b c ⟨18,5,15⟩) case4Inverse1294) (
  Nat.add (scale (mul3 a b c ⟨0,7,15⟩) case4Inverse1295) (
    case4Dot1296 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot1200 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨6,1,14⟩) case4Inverse1200) (
  Nat.add (scale (mul3 a b c ⟨8,1,14⟩) case4Inverse1201) (
  Nat.add (scale (mul3 a b c ⟨10,1,14⟩) case4Inverse1202) (
  Nat.add (scale (mul3 a b c ⟨12,1,14⟩) case4Inverse1203) (
  Nat.add (scale (mul3 a b c ⟨14,1,14⟩) case4Inverse1204) (
  Nat.add (scale (mul3 a b c ⟨16,1,14⟩) case4Inverse1205) (
  Nat.add (scale (mul3 a b c ⟨18,1,14⟩) case4Inverse1206) (
  Nat.add (scale (mul3 a b c ⟨20,1,14⟩) case4Inverse1207) (
  Nat.add (scale (mul3 a b c ⟨22,1,14⟩) case4Inverse1208) (
  Nat.add (scale (mul3 a b c ⟨24,1,14⟩) case4Inverse1209) (
  Nat.add (scale (mul3 a b c ⟨26,1,14⟩) case4Inverse1210) (
  Nat.add (scale (mul3 a b c ⟨0,3,14⟩) case4Inverse1211) (
  Nat.add (scale (mul3 a b c ⟨2,3,14⟩) case4Inverse1212) (
  Nat.add (scale (mul3 a b c ⟨4,3,14⟩) case4Inverse1213) (
  Nat.add (scale (mul3 a b c ⟨6,3,14⟩) case4Inverse1214) (
  Nat.add (scale (mul3 a b c ⟨8,3,14⟩) case4Inverse1215) (
  Nat.add (scale (mul3 a b c ⟨10,3,14⟩) case4Inverse1216) (
  Nat.add (scale (mul3 a b c ⟨12,3,14⟩) case4Inverse1217) (
  Nat.add (scale (mul3 a b c ⟨14,3,14⟩) case4Inverse1218) (
  Nat.add (scale (mul3 a b c ⟨16,3,14⟩) case4Inverse1219) (
  Nat.add (scale (mul3 a b c ⟨18,3,14⟩) case4Inverse1220) (
  Nat.add (scale (mul3 a b c ⟨20,3,14⟩) case4Inverse1221) (
  Nat.add (scale (mul3 a b c ⟨22,3,14⟩) case4Inverse1222) (
  Nat.add (scale (mul3 a b c ⟨0,5,14⟩) case4Inverse1223) (
  Nat.add (scale (mul3 a b c ⟨2,5,14⟩) case4Inverse1224) (
  Nat.add (scale (mul3 a b c ⟨4,5,14⟩) case4Inverse1225) (
  Nat.add (scale (mul3 a b c ⟨6,5,14⟩) case4Inverse1226) (
  Nat.add (scale (mul3 a b c ⟨8,5,14⟩) case4Inverse1227) (
  Nat.add (scale (mul3 a b c ⟨10,5,14⟩) case4Inverse1228) (
  Nat.add (scale (mul3 a b c ⟨12,5,14⟩) case4Inverse1229) (
  Nat.add (scale (mul3 a b c ⟨14,5,14⟩) case4Inverse1230) (
  Nat.add (scale (mul3 a b c ⟨16,5,14⟩) case4Inverse1231) (
  Nat.add (scale (mul3 a b c ⟨18,5,14⟩) case4Inverse1232) (
  Nat.add (scale (mul3 a b c ⟨0,7,14⟩) case4Inverse1233) (
  Nat.add (scale (mul3 a b c ⟨2,7,14⟩) case4Inverse1234) (
  Nat.add (scale (mul3 a b c ⟨4,7,14⟩) case4Inverse1235) (
  Nat.add (scale (mul3 a b c ⟨6,7,14⟩) case4Inverse1236) (
  Nat.add (scale (mul3 a b c ⟨8,7,14⟩) case4Inverse1237) (
  Nat.add (scale (mul3 a b c ⟨10,7,14⟩) case4Inverse1238) (
  Nat.add (scale (mul3 a b c ⟨12,7,14⟩) case4Inverse1239) (
  Nat.add (scale (mul3 a b c ⟨14,7,14⟩) case4Inverse1240) (
  Nat.add (scale (mul3 a b c ⟨16,7,14⟩) case4Inverse1241) (
  Nat.add (scale (mul3 a b c ⟨0,9,14⟩) case4Inverse1242) (
  Nat.add (scale (mul3 a b c ⟨2,9,14⟩) case4Inverse1243) (
  Nat.add (scale (mul3 a b c ⟨4,9,14⟩) case4Inverse1244) (
  Nat.add (scale (mul3 a b c ⟨6,9,14⟩) case4Inverse1245) (
  Nat.add (scale (mul3 a b c ⟨8,9,14⟩) case4Inverse1246) (
  Nat.add (scale (mul3 a b c ⟨10,9,14⟩) case4Inverse1247) (
    case4Dot1248 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot1152 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨14,3,13⟩) case4Inverse1152) (
  Nat.add (scale (mul3 a b c ⟨16,3,13⟩) case4Inverse1153) (
  Nat.add (scale (mul3 a b c ⟨18,3,13⟩) case4Inverse1154) (
  Nat.add (scale (mul3 a b c ⟨20,3,13⟩) case4Inverse1155) (
  Nat.add (scale (mul3 a b c ⟨22,3,13⟩) case4Inverse1156) (
  Nat.add (scale (mul3 a b c ⟨0,5,13⟩) case4Inverse1157) (
  Nat.add (scale (mul3 a b c ⟨2,5,13⟩) case4Inverse1158) (
  Nat.add (scale (mul3 a b c ⟨4,5,13⟩) case4Inverse1159) (
  Nat.add (scale (mul3 a b c ⟨6,5,13⟩) case4Inverse1160) (
  Nat.add (scale (mul3 a b c ⟨8,5,13⟩) case4Inverse1161) (
  Nat.add (scale (mul3 a b c ⟨10,5,13⟩) case4Inverse1162) (
  Nat.add (scale (mul3 a b c ⟨12,5,13⟩) case4Inverse1163) (
  Nat.add (scale (mul3 a b c ⟨14,5,13⟩) case4Inverse1164) (
  Nat.add (scale (mul3 a b c ⟨16,5,13⟩) case4Inverse1165) (
  Nat.add (scale (mul3 a b c ⟨18,5,13⟩) case4Inverse1166) (
  Nat.add (scale (mul3 a b c ⟨20,5,13⟩) case4Inverse1167) (
  Nat.add (scale (mul3 a b c ⟨0,7,13⟩) case4Inverse1168) (
  Nat.add (scale (mul3 a b c ⟨2,7,13⟩) case4Inverse1169) (
  Nat.add (scale (mul3 a b c ⟨4,7,13⟩) case4Inverse1170) (
  Nat.add (scale (mul3 a b c ⟨6,7,13⟩) case4Inverse1171) (
  Nat.add (scale (mul3 a b c ⟨8,7,13⟩) case4Inverse1172) (
  Nat.add (scale (mul3 a b c ⟨10,7,13⟩) case4Inverse1173) (
  Nat.add (scale (mul3 a b c ⟨12,7,13⟩) case4Inverse1174) (
  Nat.add (scale (mul3 a b c ⟨14,7,13⟩) case4Inverse1175) (
  Nat.add (scale (mul3 a b c ⟨16,7,13⟩) case4Inverse1176) (
  Nat.add (scale (mul3 a b c ⟨0,9,13⟩) case4Inverse1177) (
  Nat.add (scale (mul3 a b c ⟨2,9,13⟩) case4Inverse1178) (
  Nat.add (scale (mul3 a b c ⟨4,9,13⟩) case4Inverse1179) (
  Nat.add (scale (mul3 a b c ⟨6,9,13⟩) case4Inverse1180) (
  Nat.add (scale (mul3 a b c ⟨8,9,13⟩) case4Inverse1181) (
  Nat.add (scale (mul3 a b c ⟨10,9,13⟩) case4Inverse1182) (
  Nat.add (scale (mul3 a b c ⟨12,9,13⟩) case4Inverse1183) (
  Nat.add (scale (mul3 a b c ⟨0,11,13⟩) case4Inverse1184) (
  Nat.add (scale (mul3 a b c ⟨2,11,13⟩) case4Inverse1185) (
  Nat.add (scale (mul3 a b c ⟨4,11,13⟩) case4Inverse1186) (
  Nat.add (scale (mul3 a b c ⟨6,11,13⟩) case4Inverse1187) (
  Nat.add (scale (mul3 a b c ⟨8,11,13⟩) case4Inverse1188) (
  Nat.add (scale (mul3 a b c ⟨10,11,13⟩) case4Inverse1189) (
  Nat.add (scale (mul3 a b c ⟨0,13,13⟩) case4Inverse1190) (
  Nat.add (scale (mul3 a b c ⟨2,13,13⟩) case4Inverse1191) (
  Nat.add (scale (mul3 a b c ⟨4,13,13⟩) case4Inverse1192) (
  Nat.add (scale (mul3 a b c ⟨6,13,13⟩) case4Inverse1193) (
  Nat.add (scale (mul3 a b c ⟨0,15,13⟩) case4Inverse1194) (
  Nat.add (scale (mul3 a b c ⟨2,15,13⟩) case4Inverse1195) (
  Nat.add (scale (mul3 a b c ⟨0,17,13⟩) case4Inverse1196) (
  Nat.add (scale (mul3 a b c ⟨0,1,14⟩) case4Inverse1197) (
  Nat.add (scale (mul3 a b c ⟨2,1,14⟩) case4Inverse1198) (
  Nat.add (scale (mul3 a b c ⟨4,1,14⟩) case4Inverse1199) (
    case4Dot1200 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot1104 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨8,7,12⟩) case4Inverse1104) (
  Nat.add (scale (mul3 a b c ⟨10,7,12⟩) case4Inverse1105) (
  Nat.add (scale (mul3 a b c ⟨12,7,12⟩) case4Inverse1106) (
  Nat.add (scale (mul3 a b c ⟨14,7,12⟩) case4Inverse1107) (
  Nat.add (scale (mul3 a b c ⟨16,7,12⟩) case4Inverse1108) (
  Nat.add (scale (mul3 a b c ⟨0,9,12⟩) case4Inverse1109) (
  Nat.add (scale (mul3 a b c ⟨2,9,12⟩) case4Inverse1110) (
  Nat.add (scale (mul3 a b c ⟨4,9,12⟩) case4Inverse1111) (
  Nat.add (scale (mul3 a b c ⟨6,9,12⟩) case4Inverse1112) (
  Nat.add (scale (mul3 a b c ⟨8,9,12⟩) case4Inverse1113) (
  Nat.add (scale (mul3 a b c ⟨10,9,12⟩) case4Inverse1114) (
  Nat.add (scale (mul3 a b c ⟨12,9,12⟩) case4Inverse1115) (
  Nat.add (scale (mul3 a b c ⟨14,9,12⟩) case4Inverse1116) (
  Nat.add (scale (mul3 a b c ⟨0,11,12⟩) case4Inverse1117) (
  Nat.add (scale (mul3 a b c ⟨2,11,12⟩) case4Inverse1118) (
  Nat.add (scale (mul3 a b c ⟨4,11,12⟩) case4Inverse1119) (
  Nat.add (scale (mul3 a b c ⟨6,11,12⟩) case4Inverse1120) (
  Nat.add (scale (mul3 a b c ⟨8,11,12⟩) case4Inverse1121) (
  Nat.add (scale (mul3 a b c ⟨10,11,12⟩) case4Inverse1122) (
  Nat.add (scale (mul3 a b c ⟨0,13,12⟩) case4Inverse1123) (
  Nat.add (scale (mul3 a b c ⟨2,13,12⟩) case4Inverse1124) (
  Nat.add (scale (mul3 a b c ⟨4,13,12⟩) case4Inverse1125) (
  Nat.add (scale (mul3 a b c ⟨6,13,12⟩) case4Inverse1126) (
  Nat.add (scale (mul3 a b c ⟨0,15,12⟩) case4Inverse1127) (
  Nat.add (scale (mul3 a b c ⟨2,15,12⟩) case4Inverse1128) (
  Nat.add (scale (mul3 a b c ⟨4,15,12⟩) case4Inverse1129) (
  Nat.add (scale (mul3 a b c ⟨0,17,12⟩) case4Inverse1130) (
  Nat.add (scale (mul3 a b c ⟨0,1,13⟩) case4Inverse1131) (
  Nat.add (scale (mul3 a b c ⟨2,1,13⟩) case4Inverse1132) (
  Nat.add (scale (mul3 a b c ⟨4,1,13⟩) case4Inverse1133) (
  Nat.add (scale (mul3 a b c ⟨6,1,13⟩) case4Inverse1134) (
  Nat.add (scale (mul3 a b c ⟨8,1,13⟩) case4Inverse1135) (
  Nat.add (scale (mul3 a b c ⟨10,1,13⟩) case4Inverse1136) (
  Nat.add (scale (mul3 a b c ⟨12,1,13⟩) case4Inverse1137) (
  Nat.add (scale (mul3 a b c ⟨14,1,13⟩) case4Inverse1138) (
  Nat.add (scale (mul3 a b c ⟨16,1,13⟩) case4Inverse1139) (
  Nat.add (scale (mul3 a b c ⟨18,1,13⟩) case4Inverse1140) (
  Nat.add (scale (mul3 a b c ⟨20,1,13⟩) case4Inverse1141) (
  Nat.add (scale (mul3 a b c ⟨22,1,13⟩) case4Inverse1142) (
  Nat.add (scale (mul3 a b c ⟨24,1,13⟩) case4Inverse1143) (
  Nat.add (scale (mul3 a b c ⟨26,1,13⟩) case4Inverse1144) (
  Nat.add (scale (mul3 a b c ⟨0,3,13⟩) case4Inverse1145) (
  Nat.add (scale (mul3 a b c ⟨2,3,13⟩) case4Inverse1146) (
  Nat.add (scale (mul3 a b c ⟨4,3,13⟩) case4Inverse1147) (
  Nat.add (scale (mul3 a b c ⟨6,3,13⟩) case4Inverse1148) (
  Nat.add (scale (mul3 a b c ⟨8,3,13⟩) case4Inverse1149) (
  Nat.add (scale (mul3 a b c ⟨10,3,13⟩) case4Inverse1150) (
  Nat.add (scale (mul3 a b c ⟨12,3,13⟩) case4Inverse1151) (
    case4Dot1152 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot1056 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨6,13,11⟩) case4Inverse1056) (
  Nat.add (scale (mul3 a b c ⟨8,13,11⟩) case4Inverse1057) (
  Nat.add (scale (mul3 a b c ⟨0,15,11⟩) case4Inverse1058) (
  Nat.add (scale (mul3 a b c ⟨2,15,11⟩) case4Inverse1059) (
  Nat.add (scale (mul3 a b c ⟨4,15,11⟩) case4Inverse1060) (
  Nat.add (scale (mul3 a b c ⟨0,17,11⟩) case4Inverse1061) (
  Nat.add (scale (mul3 a b c ⟨0,1,12⟩) case4Inverse1062) (
  Nat.add (scale (mul3 a b c ⟨2,1,12⟩) case4Inverse1063) (
  Nat.add (scale (mul3 a b c ⟨4,1,12⟩) case4Inverse1064) (
  Nat.add (scale (mul3 a b c ⟨6,1,12⟩) case4Inverse1065) (
  Nat.add (scale (mul3 a b c ⟨8,1,12⟩) case4Inverse1066) (
  Nat.add (scale (mul3 a b c ⟨10,1,12⟩) case4Inverse1067) (
  Nat.add (scale (mul3 a b c ⟨12,1,12⟩) case4Inverse1068) (
  Nat.add (scale (mul3 a b c ⟨14,1,12⟩) case4Inverse1069) (
  Nat.add (scale (mul3 a b c ⟨16,1,12⟩) case4Inverse1070) (
  Nat.add (scale (mul3 a b c ⟨18,1,12⟩) case4Inverse1071) (
  Nat.add (scale (mul3 a b c ⟨20,1,12⟩) case4Inverse1072) (
  Nat.add (scale (mul3 a b c ⟨22,1,12⟩) case4Inverse1073) (
  Nat.add (scale (mul3 a b c ⟨24,1,12⟩) case4Inverse1074) (
  Nat.add (scale (mul3 a b c ⟨26,1,12⟩) case4Inverse1075) (
  Nat.add (scale (mul3 a b c ⟨0,3,12⟩) case4Inverse1076) (
  Nat.add (scale (mul3 a b c ⟨2,3,12⟩) case4Inverse1077) (
  Nat.add (scale (mul3 a b c ⟨4,3,12⟩) case4Inverse1078) (
  Nat.add (scale (mul3 a b c ⟨6,3,12⟩) case4Inverse1079) (
  Nat.add (scale (mul3 a b c ⟨8,3,12⟩) case4Inverse1080) (
  Nat.add (scale (mul3 a b c ⟨10,3,12⟩) case4Inverse1081) (
  Nat.add (scale (mul3 a b c ⟨12,3,12⟩) case4Inverse1082) (
  Nat.add (scale (mul3 a b c ⟨14,3,12⟩) case4Inverse1083) (
  Nat.add (scale (mul3 a b c ⟨16,3,12⟩) case4Inverse1084) (
  Nat.add (scale (mul3 a b c ⟨18,3,12⟩) case4Inverse1085) (
  Nat.add (scale (mul3 a b c ⟨20,3,12⟩) case4Inverse1086) (
  Nat.add (scale (mul3 a b c ⟨22,3,12⟩) case4Inverse1087) (
  Nat.add (scale (mul3 a b c ⟨24,3,12⟩) case4Inverse1088) (
  Nat.add (scale (mul3 a b c ⟨0,5,12⟩) case4Inverse1089) (
  Nat.add (scale (mul3 a b c ⟨2,5,12⟩) case4Inverse1090) (
  Nat.add (scale (mul3 a b c ⟨4,5,12⟩) case4Inverse1091) (
  Nat.add (scale (mul3 a b c ⟨6,5,12⟩) case4Inverse1092) (
  Nat.add (scale (mul3 a b c ⟨8,5,12⟩) case4Inverse1093) (
  Nat.add (scale (mul3 a b c ⟨10,5,12⟩) case4Inverse1094) (
  Nat.add (scale (mul3 a b c ⟨12,5,12⟩) case4Inverse1095) (
  Nat.add (scale (mul3 a b c ⟨14,5,12⟩) case4Inverse1096) (
  Nat.add (scale (mul3 a b c ⟨16,5,12⟩) case4Inverse1097) (
  Nat.add (scale (mul3 a b c ⟨18,5,12⟩) case4Inverse1098) (
  Nat.add (scale (mul3 a b c ⟨20,5,12⟩) case4Inverse1099) (
  Nat.add (scale (mul3 a b c ⟨0,7,12⟩) case4Inverse1100) (
  Nat.add (scale (mul3 a b c ⟨2,7,12⟩) case4Inverse1101) (
  Nat.add (scale (mul3 a b c ⟨4,7,12⟩) case4Inverse1102) (
  Nat.add (scale (mul3 a b c ⟨6,7,12⟩) case4Inverse1103) (
    case4Dot1104 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot1008 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨6,3,11⟩) case4Inverse1008) (
  Nat.add (scale (mul3 a b c ⟨8,3,11⟩) case4Inverse1009) (
  Nat.add (scale (mul3 a b c ⟨10,3,11⟩) case4Inverse1010) (
  Nat.add (scale (mul3 a b c ⟨12,3,11⟩) case4Inverse1011) (
  Nat.add (scale (mul3 a b c ⟨14,3,11⟩) case4Inverse1012) (
  Nat.add (scale (mul3 a b c ⟨16,3,11⟩) case4Inverse1013) (
  Nat.add (scale (mul3 a b c ⟨18,3,11⟩) case4Inverse1014) (
  Nat.add (scale (mul3 a b c ⟨20,3,11⟩) case4Inverse1015) (
  Nat.add (scale (mul3 a b c ⟨22,3,11⟩) case4Inverse1016) (
  Nat.add (scale (mul3 a b c ⟨24,3,11⟩) case4Inverse1017) (
  Nat.add (scale (mul3 a b c ⟨0,5,11⟩) case4Inverse1018) (
  Nat.add (scale (mul3 a b c ⟨2,5,11⟩) case4Inverse1019) (
  Nat.add (scale (mul3 a b c ⟨4,5,11⟩) case4Inverse1020) (
  Nat.add (scale (mul3 a b c ⟨6,5,11⟩) case4Inverse1021) (
  Nat.add (scale (mul3 a b c ⟨8,5,11⟩) case4Inverse1022) (
  Nat.add (scale (mul3 a b c ⟨10,5,11⟩) case4Inverse1023) (
  Nat.add (scale (mul3 a b c ⟨12,5,11⟩) case4Inverse1024) (
  Nat.add (scale (mul3 a b c ⟨14,5,11⟩) case4Inverse1025) (
  Nat.add (scale (mul3 a b c ⟨16,5,11⟩) case4Inverse1026) (
  Nat.add (scale (mul3 a b c ⟨18,5,11⟩) case4Inverse1027) (
  Nat.add (scale (mul3 a b c ⟨20,5,11⟩) case4Inverse1028) (
  Nat.add (scale (mul3 a b c ⟨0,7,11⟩) case4Inverse1029) (
  Nat.add (scale (mul3 a b c ⟨2,7,11⟩) case4Inverse1030) (
  Nat.add (scale (mul3 a b c ⟨4,7,11⟩) case4Inverse1031) (
  Nat.add (scale (mul3 a b c ⟨6,7,11⟩) case4Inverse1032) (
  Nat.add (scale (mul3 a b c ⟨8,7,11⟩) case4Inverse1033) (
  Nat.add (scale (mul3 a b c ⟨10,7,11⟩) case4Inverse1034) (
  Nat.add (scale (mul3 a b c ⟨12,7,11⟩) case4Inverse1035) (
  Nat.add (scale (mul3 a b c ⟨14,7,11⟩) case4Inverse1036) (
  Nat.add (scale (mul3 a b c ⟨16,7,11⟩) case4Inverse1037) (
  Nat.add (scale (mul3 a b c ⟨18,7,11⟩) case4Inverse1038) (
  Nat.add (scale (mul3 a b c ⟨0,9,11⟩) case4Inverse1039) (
  Nat.add (scale (mul3 a b c ⟨2,9,11⟩) case4Inverse1040) (
  Nat.add (scale (mul3 a b c ⟨4,9,11⟩) case4Inverse1041) (
  Nat.add (scale (mul3 a b c ⟨6,9,11⟩) case4Inverse1042) (
  Nat.add (scale (mul3 a b c ⟨8,9,11⟩) case4Inverse1043) (
  Nat.add (scale (mul3 a b c ⟨10,9,11⟩) case4Inverse1044) (
  Nat.add (scale (mul3 a b c ⟨12,9,11⟩) case4Inverse1045) (
  Nat.add (scale (mul3 a b c ⟨14,9,11⟩) case4Inverse1046) (
  Nat.add (scale (mul3 a b c ⟨0,11,11⟩) case4Inverse1047) (
  Nat.add (scale (mul3 a b c ⟨2,11,11⟩) case4Inverse1048) (
  Nat.add (scale (mul3 a b c ⟨4,11,11⟩) case4Inverse1049) (
  Nat.add (scale (mul3 a b c ⟨6,11,11⟩) case4Inverse1050) (
  Nat.add (scale (mul3 a b c ⟨8,11,11⟩) case4Inverse1051) (
  Nat.add (scale (mul3 a b c ⟨10,11,11⟩) case4Inverse1052) (
  Nat.add (scale (mul3 a b c ⟨0,13,11⟩) case4Inverse1053) (
  Nat.add (scale (mul3 a b c ⟨2,13,11⟩) case4Inverse1054) (
  Nat.add (scale (mul3 a b c ⟨4,13,11⟩) case4Inverse1055) (
    case4Dot1056 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot960 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨10,7,10⟩) case4Inverse960) (
  Nat.add (scale (mul3 a b c ⟨12,7,10⟩) case4Inverse961) (
  Nat.add (scale (mul3 a b c ⟨14,7,10⟩) case4Inverse962) (
  Nat.add (scale (mul3 a b c ⟨16,7,10⟩) case4Inverse963) (
  Nat.add (scale (mul3 a b c ⟨18,7,10⟩) case4Inverse964) (
  Nat.add (scale (mul3 a b c ⟨0,9,10⟩) case4Inverse965) (
  Nat.add (scale (mul3 a b c ⟨2,9,10⟩) case4Inverse966) (
  Nat.add (scale (mul3 a b c ⟨4,9,10⟩) case4Inverse967) (
  Nat.add (scale (mul3 a b c ⟨6,9,10⟩) case4Inverse968) (
  Nat.add (scale (mul3 a b c ⟨8,9,10⟩) case4Inverse969) (
  Nat.add (scale (mul3 a b c ⟨10,9,10⟩) case4Inverse970) (
  Nat.add (scale (mul3 a b c ⟨12,9,10⟩) case4Inverse971) (
  Nat.add (scale (mul3 a b c ⟨14,9,10⟩) case4Inverse972) (
  Nat.add (scale (mul3 a b c ⟨0,11,10⟩) case4Inverse973) (
  Nat.add (scale (mul3 a b c ⟨2,11,10⟩) case4Inverse974) (
  Nat.add (scale (mul3 a b c ⟨4,11,10⟩) case4Inverse975) (
  Nat.add (scale (mul3 a b c ⟨6,11,10⟩) case4Inverse976) (
  Nat.add (scale (mul3 a b c ⟨8,11,10⟩) case4Inverse977) (
  Nat.add (scale (mul3 a b c ⟨10,11,10⟩) case4Inverse978) (
  Nat.add (scale (mul3 a b c ⟨12,11,10⟩) case4Inverse979) (
  Nat.add (scale (mul3 a b c ⟨0,13,10⟩) case4Inverse980) (
  Nat.add (scale (mul3 a b c ⟨2,13,10⟩) case4Inverse981) (
  Nat.add (scale (mul3 a b c ⟨4,13,10⟩) case4Inverse982) (
  Nat.add (scale (mul3 a b c ⟨6,13,10⟩) case4Inverse983) (
  Nat.add (scale (mul3 a b c ⟨8,13,10⟩) case4Inverse984) (
  Nat.add (scale (mul3 a b c ⟨0,15,10⟩) case4Inverse985) (
  Nat.add (scale (mul3 a b c ⟨2,15,10⟩) case4Inverse986) (
  Nat.add (scale (mul3 a b c ⟨4,15,10⟩) case4Inverse987) (
  Nat.add (scale (mul3 a b c ⟨0,17,10⟩) case4Inverse988) (
  Nat.add (scale (mul3 a b c ⟨2,17,10⟩) case4Inverse989) (
  Nat.add (scale (mul3 a b c ⟨0,1,11⟩) case4Inverse990) (
  Nat.add (scale (mul3 a b c ⟨2,1,11⟩) case4Inverse991) (
  Nat.add (scale (mul3 a b c ⟨4,1,11⟩) case4Inverse992) (
  Nat.add (scale (mul3 a b c ⟨6,1,11⟩) case4Inverse993) (
  Nat.add (scale (mul3 a b c ⟨8,1,11⟩) case4Inverse994) (
  Nat.add (scale (mul3 a b c ⟨10,1,11⟩) case4Inverse995) (
  Nat.add (scale (mul3 a b c ⟨12,1,11⟩) case4Inverse996) (
  Nat.add (scale (mul3 a b c ⟨14,1,11⟩) case4Inverse997) (
  Nat.add (scale (mul3 a b c ⟨16,1,11⟩) case4Inverse998) (
  Nat.add (scale (mul3 a b c ⟨18,1,11⟩) case4Inverse999) (
  Nat.add (scale (mul3 a b c ⟨20,1,11⟩) case4Inverse1000) (
  Nat.add (scale (mul3 a b c ⟨22,1,11⟩) case4Inverse1001) (
  Nat.add (scale (mul3 a b c ⟨24,1,11⟩) case4Inverse1002) (
  Nat.add (scale (mul3 a b c ⟨26,1,11⟩) case4Inverse1003) (
  Nat.add (scale (mul3 a b c ⟨28,1,11⟩) case4Inverse1004) (
  Nat.add (scale (mul3 a b c ⟨0,3,11⟩) case4Inverse1005) (
  Nat.add (scale (mul3 a b c ⟨2,3,11⟩) case4Inverse1006) (
  Nat.add (scale (mul3 a b c ⟨4,3,11⟩) case4Inverse1007) (
    case4Dot1008 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot912 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨6,15,9⟩) case4Inverse912) (
  Nat.add (scale (mul3 a b c ⟨0,17,9⟩) case4Inverse913) (
  Nat.add (scale (mul3 a b c ⟨2,17,9⟩) case4Inverse914) (
  Nat.add (scale (mul3 a b c ⟨0,1,10⟩) case4Inverse915) (
  Nat.add (scale (mul3 a b c ⟨2,1,10⟩) case4Inverse916) (
  Nat.add (scale (mul3 a b c ⟨4,1,10⟩) case4Inverse917) (
  Nat.add (scale (mul3 a b c ⟨6,1,10⟩) case4Inverse918) (
  Nat.add (scale (mul3 a b c ⟨8,1,10⟩) case4Inverse919) (
  Nat.add (scale (mul3 a b c ⟨10,1,10⟩) case4Inverse920) (
  Nat.add (scale (mul3 a b c ⟨12,1,10⟩) case4Inverse921) (
  Nat.add (scale (mul3 a b c ⟨14,1,10⟩) case4Inverse922) (
  Nat.add (scale (mul3 a b c ⟨16,1,10⟩) case4Inverse923) (
  Nat.add (scale (mul3 a b c ⟨18,1,10⟩) case4Inverse924) (
  Nat.add (scale (mul3 a b c ⟨20,1,10⟩) case4Inverse925) (
  Nat.add (scale (mul3 a b c ⟨22,1,10⟩) case4Inverse926) (
  Nat.add (scale (mul3 a b c ⟨24,1,10⟩) case4Inverse927) (
  Nat.add (scale (mul3 a b c ⟨26,1,10⟩) case4Inverse928) (
  Nat.add (scale (mul3 a b c ⟨28,1,10⟩) case4Inverse929) (
  Nat.add (scale (mul3 a b c ⟨0,3,10⟩) case4Inverse930) (
  Nat.add (scale (mul3 a b c ⟨2,3,10⟩) case4Inverse931) (
  Nat.add (scale (mul3 a b c ⟨4,3,10⟩) case4Inverse932) (
  Nat.add (scale (mul3 a b c ⟨6,3,10⟩) case4Inverse933) (
  Nat.add (scale (mul3 a b c ⟨8,3,10⟩) case4Inverse934) (
  Nat.add (scale (mul3 a b c ⟨10,3,10⟩) case4Inverse935) (
  Nat.add (scale (mul3 a b c ⟨12,3,10⟩) case4Inverse936) (
  Nat.add (scale (mul3 a b c ⟨14,3,10⟩) case4Inverse937) (
  Nat.add (scale (mul3 a b c ⟨16,3,10⟩) case4Inverse938) (
  Nat.add (scale (mul3 a b c ⟨18,3,10⟩) case4Inverse939) (
  Nat.add (scale (mul3 a b c ⟨20,3,10⟩) case4Inverse940) (
  Nat.add (scale (mul3 a b c ⟨22,3,10⟩) case4Inverse941) (
  Nat.add (scale (mul3 a b c ⟨24,3,10⟩) case4Inverse942) (
  Nat.add (scale (mul3 a b c ⟨0,5,10⟩) case4Inverse943) (
  Nat.add (scale (mul3 a b c ⟨2,5,10⟩) case4Inverse944) (
  Nat.add (scale (mul3 a b c ⟨4,5,10⟩) case4Inverse945) (
  Nat.add (scale (mul3 a b c ⟨6,5,10⟩) case4Inverse946) (
  Nat.add (scale (mul3 a b c ⟨8,5,10⟩) case4Inverse947) (
  Nat.add (scale (mul3 a b c ⟨10,5,10⟩) case4Inverse948) (
  Nat.add (scale (mul3 a b c ⟨12,5,10⟩) case4Inverse949) (
  Nat.add (scale (mul3 a b c ⟨14,5,10⟩) case4Inverse950) (
  Nat.add (scale (mul3 a b c ⟨16,5,10⟩) case4Inverse951) (
  Nat.add (scale (mul3 a b c ⟨18,5,10⟩) case4Inverse952) (
  Nat.add (scale (mul3 a b c ⟨20,5,10⟩) case4Inverse953) (
  Nat.add (scale (mul3 a b c ⟨22,5,10⟩) case4Inverse954) (
  Nat.add (scale (mul3 a b c ⟨0,7,10⟩) case4Inverse955) (
  Nat.add (scale (mul3 a b c ⟨2,7,10⟩) case4Inverse956) (
  Nat.add (scale (mul3 a b c ⟨4,7,10⟩) case4Inverse957) (
  Nat.add (scale (mul3 a b c ⟨6,7,10⟩) case4Inverse958) (
  Nat.add (scale (mul3 a b c ⟨8,7,10⟩) case4Inverse959) (
    case4Dot960 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot864 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨24,3,9⟩) case4Inverse864) (
  Nat.add (scale (mul3 a b c ⟨26,3,9⟩) case4Inverse865) (
  Nat.add (scale (mul3 a b c ⟨0,5,9⟩) case4Inverse866) (
  Nat.add (scale (mul3 a b c ⟨2,5,9⟩) case4Inverse867) (
  Nat.add (scale (mul3 a b c ⟨4,5,9⟩) case4Inverse868) (
  Nat.add (scale (mul3 a b c ⟨6,5,9⟩) case4Inverse869) (
  Nat.add (scale (mul3 a b c ⟨8,5,9⟩) case4Inverse870) (
  Nat.add (scale (mul3 a b c ⟨10,5,9⟩) case4Inverse871) (
  Nat.add (scale (mul3 a b c ⟨12,5,9⟩) case4Inverse872) (
  Nat.add (scale (mul3 a b c ⟨14,5,9⟩) case4Inverse873) (
  Nat.add (scale (mul3 a b c ⟨16,5,9⟩) case4Inverse874) (
  Nat.add (scale (mul3 a b c ⟨18,5,9⟩) case4Inverse875) (
  Nat.add (scale (mul3 a b c ⟨20,5,9⟩) case4Inverse876) (
  Nat.add (scale (mul3 a b c ⟨22,5,9⟩) case4Inverse877) (
  Nat.add (scale (mul3 a b c ⟨0,7,9⟩) case4Inverse878) (
  Nat.add (scale (mul3 a b c ⟨2,7,9⟩) case4Inverse879) (
  Nat.add (scale (mul3 a b c ⟨4,7,9⟩) case4Inverse880) (
  Nat.add (scale (mul3 a b c ⟨6,7,9⟩) case4Inverse881) (
  Nat.add (scale (mul3 a b c ⟨8,7,9⟩) case4Inverse882) (
  Nat.add (scale (mul3 a b c ⟨10,7,9⟩) case4Inverse883) (
  Nat.add (scale (mul3 a b c ⟨12,7,9⟩) case4Inverse884) (
  Nat.add (scale (mul3 a b c ⟨14,7,9⟩) case4Inverse885) (
  Nat.add (scale (mul3 a b c ⟨16,7,9⟩) case4Inverse886) (
  Nat.add (scale (mul3 a b c ⟨18,7,9⟩) case4Inverse887) (
  Nat.add (scale (mul3 a b c ⟨0,9,9⟩) case4Inverse888) (
  Nat.add (scale (mul3 a b c ⟨2,9,9⟩) case4Inverse889) (
  Nat.add (scale (mul3 a b c ⟨4,9,9⟩) case4Inverse890) (
  Nat.add (scale (mul3 a b c ⟨6,9,9⟩) case4Inverse891) (
  Nat.add (scale (mul3 a b c ⟨8,9,9⟩) case4Inverse892) (
  Nat.add (scale (mul3 a b c ⟨10,9,9⟩) case4Inverse893) (
  Nat.add (scale (mul3 a b c ⟨12,9,9⟩) case4Inverse894) (
  Nat.add (scale (mul3 a b c ⟨14,9,9⟩) case4Inverse895) (
  Nat.add (scale (mul3 a b c ⟨16,9,9⟩) case4Inverse896) (
  Nat.add (scale (mul3 a b c ⟨0,11,9⟩) case4Inverse897) (
  Nat.add (scale (mul3 a b c ⟨2,11,9⟩) case4Inverse898) (
  Nat.add (scale (mul3 a b c ⟨4,11,9⟩) case4Inverse899) (
  Nat.add (scale (mul3 a b c ⟨6,11,9⟩) case4Inverse900) (
  Nat.add (scale (mul3 a b c ⟨8,11,9⟩) case4Inverse901) (
  Nat.add (scale (mul3 a b c ⟨10,11,9⟩) case4Inverse902) (
  Nat.add (scale (mul3 a b c ⟨12,11,9⟩) case4Inverse903) (
  Nat.add (scale (mul3 a b c ⟨0,13,9⟩) case4Inverse904) (
  Nat.add (scale (mul3 a b c ⟨2,13,9⟩) case4Inverse905) (
  Nat.add (scale (mul3 a b c ⟨4,13,9⟩) case4Inverse906) (
  Nat.add (scale (mul3 a b c ⟨6,13,9⟩) case4Inverse907) (
  Nat.add (scale (mul3 a b c ⟨8,13,9⟩) case4Inverse908) (
  Nat.add (scale (mul3 a b c ⟨0,15,9⟩) case4Inverse909) (
  Nat.add (scale (mul3 a b c ⟨2,15,9⟩) case4Inverse910) (
  Nat.add (scale (mul3 a b c ⟨4,15,9⟩) case4Inverse911) (
    case4Dot912 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot816 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨14,9,8⟩) case4Inverse816) (
  Nat.add (scale (mul3 a b c ⟨16,9,8⟩) case4Inverse817) (
  Nat.add (scale (mul3 a b c ⟨0,11,8⟩) case4Inverse818) (
  Nat.add (scale (mul3 a b c ⟨2,11,8⟩) case4Inverse819) (
  Nat.add (scale (mul3 a b c ⟨4,11,8⟩) case4Inverse820) (
  Nat.add (scale (mul3 a b c ⟨6,11,8⟩) case4Inverse821) (
  Nat.add (scale (mul3 a b c ⟨8,11,8⟩) case4Inverse822) (
  Nat.add (scale (mul3 a b c ⟨10,11,8⟩) case4Inverse823) (
  Nat.add (scale (mul3 a b c ⟨12,11,8⟩) case4Inverse824) (
  Nat.add (scale (mul3 a b c ⟨0,13,8⟩) case4Inverse825) (
  Nat.add (scale (mul3 a b c ⟨2,13,8⟩) case4Inverse826) (
  Nat.add (scale (mul3 a b c ⟨4,13,8⟩) case4Inverse827) (
  Nat.add (scale (mul3 a b c ⟨6,13,8⟩) case4Inverse828) (
  Nat.add (scale (mul3 a b c ⟨8,13,8⟩) case4Inverse829) (
  Nat.add (scale (mul3 a b c ⟨10,13,8⟩) case4Inverse830) (
  Nat.add (scale (mul3 a b c ⟨0,15,8⟩) case4Inverse831) (
  Nat.add (scale (mul3 a b c ⟨2,15,8⟩) case4Inverse832) (
  Nat.add (scale (mul3 a b c ⟨4,15,8⟩) case4Inverse833) (
  Nat.add (scale (mul3 a b c ⟨6,15,8⟩) case4Inverse834) (
  Nat.add (scale (mul3 a b c ⟨0,17,8⟩) case4Inverse835) (
  Nat.add (scale (mul3 a b c ⟨2,17,8⟩) case4Inverse836) (
  Nat.add (scale (mul3 a b c ⟨0,1,9⟩) case4Inverse837) (
  Nat.add (scale (mul3 a b c ⟨2,1,9⟩) case4Inverse838) (
  Nat.add (scale (mul3 a b c ⟨4,1,9⟩) case4Inverse839) (
  Nat.add (scale (mul3 a b c ⟨6,1,9⟩) case4Inverse840) (
  Nat.add (scale (mul3 a b c ⟨8,1,9⟩) case4Inverse841) (
  Nat.add (scale (mul3 a b c ⟨10,1,9⟩) case4Inverse842) (
  Nat.add (scale (mul3 a b c ⟨12,1,9⟩) case4Inverse843) (
  Nat.add (scale (mul3 a b c ⟨14,1,9⟩) case4Inverse844) (
  Nat.add (scale (mul3 a b c ⟨16,1,9⟩) case4Inverse845) (
  Nat.add (scale (mul3 a b c ⟨18,1,9⟩) case4Inverse846) (
  Nat.add (scale (mul3 a b c ⟨20,1,9⟩) case4Inverse847) (
  Nat.add (scale (mul3 a b c ⟨22,1,9⟩) case4Inverse848) (
  Nat.add (scale (mul3 a b c ⟨24,1,9⟩) case4Inverse849) (
  Nat.add (scale (mul3 a b c ⟨26,1,9⟩) case4Inverse850) (
  Nat.add (scale (mul3 a b c ⟨28,1,9⟩) case4Inverse851) (
  Nat.add (scale (mul3 a b c ⟨0,3,9⟩) case4Inverse852) (
  Nat.add (scale (mul3 a b c ⟨2,3,9⟩) case4Inverse853) (
  Nat.add (scale (mul3 a b c ⟨4,3,9⟩) case4Inverse854) (
  Nat.add (scale (mul3 a b c ⟨6,3,9⟩) case4Inverse855) (
  Nat.add (scale (mul3 a b c ⟨8,3,9⟩) case4Inverse856) (
  Nat.add (scale (mul3 a b c ⟨10,3,9⟩) case4Inverse857) (
  Nat.add (scale (mul3 a b c ⟨12,3,9⟩) case4Inverse858) (
  Nat.add (scale (mul3 a b c ⟨14,3,9⟩) case4Inverse859) (
  Nat.add (scale (mul3 a b c ⟨16,3,9⟩) case4Inverse860) (
  Nat.add (scale (mul3 a b c ⟨18,3,9⟩) case4Inverse861) (
  Nat.add (scale (mul3 a b c ⟨20,3,9⟩) case4Inverse862) (
  Nat.add (scale (mul3 a b c ⟨22,3,9⟩) case4Inverse863) (
    case4Dot864 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot768 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨24,1,8⟩) case4Inverse768) (
  Nat.add (scale (mul3 a b c ⟨26,1,8⟩) case4Inverse769) (
  Nat.add (scale (mul3 a b c ⟨28,1,8⟩) case4Inverse770) (
  Nat.add (scale (mul3 a b c ⟨30,1,8⟩) case4Inverse771) (
  Nat.add (scale (mul3 a b c ⟨0,3,8⟩) case4Inverse772) (
  Nat.add (scale (mul3 a b c ⟨2,3,8⟩) case4Inverse773) (
  Nat.add (scale (mul3 a b c ⟨4,3,8⟩) case4Inverse774) (
  Nat.add (scale (mul3 a b c ⟨6,3,8⟩) case4Inverse775) (
  Nat.add (scale (mul3 a b c ⟨8,3,8⟩) case4Inverse776) (
  Nat.add (scale (mul3 a b c ⟨10,3,8⟩) case4Inverse777) (
  Nat.add (scale (mul3 a b c ⟨12,3,8⟩) case4Inverse778) (
  Nat.add (scale (mul3 a b c ⟨14,3,8⟩) case4Inverse779) (
  Nat.add (scale (mul3 a b c ⟨16,3,8⟩) case4Inverse780) (
  Nat.add (scale (mul3 a b c ⟨18,3,8⟩) case4Inverse781) (
  Nat.add (scale (mul3 a b c ⟨20,3,8⟩) case4Inverse782) (
  Nat.add (scale (mul3 a b c ⟨22,3,8⟩) case4Inverse783) (
  Nat.add (scale (mul3 a b c ⟨24,3,8⟩) case4Inverse784) (
  Nat.add (scale (mul3 a b c ⟨26,3,8⟩) case4Inverse785) (
  Nat.add (scale (mul3 a b c ⟨0,5,8⟩) case4Inverse786) (
  Nat.add (scale (mul3 a b c ⟨2,5,8⟩) case4Inverse787) (
  Nat.add (scale (mul3 a b c ⟨4,5,8⟩) case4Inverse788) (
  Nat.add (scale (mul3 a b c ⟨6,5,8⟩) case4Inverse789) (
  Nat.add (scale (mul3 a b c ⟨8,5,8⟩) case4Inverse790) (
  Nat.add (scale (mul3 a b c ⟨10,5,8⟩) case4Inverse791) (
  Nat.add (scale (mul3 a b c ⟨12,5,8⟩) case4Inverse792) (
  Nat.add (scale (mul3 a b c ⟨14,5,8⟩) case4Inverse793) (
  Nat.add (scale (mul3 a b c ⟨16,5,8⟩) case4Inverse794) (
  Nat.add (scale (mul3 a b c ⟨18,5,8⟩) case4Inverse795) (
  Nat.add (scale (mul3 a b c ⟨20,5,8⟩) case4Inverse796) (
  Nat.add (scale (mul3 a b c ⟨22,5,8⟩) case4Inverse797) (
  Nat.add (scale (mul3 a b c ⟨0,7,8⟩) case4Inverse798) (
  Nat.add (scale (mul3 a b c ⟨2,7,8⟩) case4Inverse799) (
  Nat.add (scale (mul3 a b c ⟨4,7,8⟩) case4Inverse800) (
  Nat.add (scale (mul3 a b c ⟨6,7,8⟩) case4Inverse801) (
  Nat.add (scale (mul3 a b c ⟨8,7,8⟩) case4Inverse802) (
  Nat.add (scale (mul3 a b c ⟨10,7,8⟩) case4Inverse803) (
  Nat.add (scale (mul3 a b c ⟨12,7,8⟩) case4Inverse804) (
  Nat.add (scale (mul3 a b c ⟨14,7,8⟩) case4Inverse805) (
  Nat.add (scale (mul3 a b c ⟨16,7,8⟩) case4Inverse806) (
  Nat.add (scale (mul3 a b c ⟨18,7,8⟩) case4Inverse807) (
  Nat.add (scale (mul3 a b c ⟨20,7,8⟩) case4Inverse808) (
  Nat.add (scale (mul3 a b c ⟨0,9,8⟩) case4Inverse809) (
  Nat.add (scale (mul3 a b c ⟨2,9,8⟩) case4Inverse810) (
  Nat.add (scale (mul3 a b c ⟨4,9,8⟩) case4Inverse811) (
  Nat.add (scale (mul3 a b c ⟨6,9,8⟩) case4Inverse812) (
  Nat.add (scale (mul3 a b c ⟨8,9,8⟩) case4Inverse813) (
  Nat.add (scale (mul3 a b c ⟨10,9,8⟩) case4Inverse814) (
  Nat.add (scale (mul3 a b c ⟨12,9,8⟩) case4Inverse815) (
    case4Dot816 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot720 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨10,7,7⟩) case4Inverse720) (
  Nat.add (scale (mul3 a b c ⟨12,7,7⟩) case4Inverse721) (
  Nat.add (scale (mul3 a b c ⟨14,7,7⟩) case4Inverse722) (
  Nat.add (scale (mul3 a b c ⟨16,7,7⟩) case4Inverse723) (
  Nat.add (scale (mul3 a b c ⟨18,7,7⟩) case4Inverse724) (
  Nat.add (scale (mul3 a b c ⟨20,7,7⟩) case4Inverse725) (
  Nat.add (scale (mul3 a b c ⟨0,9,7⟩) case4Inverse726) (
  Nat.add (scale (mul3 a b c ⟨2,9,7⟩) case4Inverse727) (
  Nat.add (scale (mul3 a b c ⟨4,9,7⟩) case4Inverse728) (
  Nat.add (scale (mul3 a b c ⟨6,9,7⟩) case4Inverse729) (
  Nat.add (scale (mul3 a b c ⟨8,9,7⟩) case4Inverse730) (
  Nat.add (scale (mul3 a b c ⟨10,9,7⟩) case4Inverse731) (
  Nat.add (scale (mul3 a b c ⟨12,9,7⟩) case4Inverse732) (
  Nat.add (scale (mul3 a b c ⟨14,9,7⟩) case4Inverse733) (
  Nat.add (scale (mul3 a b c ⟨16,9,7⟩) case4Inverse734) (
  Nat.add (scale (mul3 a b c ⟨0,11,7⟩) case4Inverse735) (
  Nat.add (scale (mul3 a b c ⟨2,11,7⟩) case4Inverse736) (
  Nat.add (scale (mul3 a b c ⟨4,11,7⟩) case4Inverse737) (
  Nat.add (scale (mul3 a b c ⟨6,11,7⟩) case4Inverse738) (
  Nat.add (scale (mul3 a b c ⟨8,11,7⟩) case4Inverse739) (
  Nat.add (scale (mul3 a b c ⟨10,11,7⟩) case4Inverse740) (
  Nat.add (scale (mul3 a b c ⟨12,11,7⟩) case4Inverse741) (
  Nat.add (scale (mul3 a b c ⟨14,11,7⟩) case4Inverse742) (
  Nat.add (scale (mul3 a b c ⟨0,13,7⟩) case4Inverse743) (
  Nat.add (scale (mul3 a b c ⟨2,13,7⟩) case4Inverse744) (
  Nat.add (scale (mul3 a b c ⟨4,13,7⟩) case4Inverse745) (
  Nat.add (scale (mul3 a b c ⟨6,13,7⟩) case4Inverse746) (
  Nat.add (scale (mul3 a b c ⟨8,13,7⟩) case4Inverse747) (
  Nat.add (scale (mul3 a b c ⟨10,13,7⟩) case4Inverse748) (
  Nat.add (scale (mul3 a b c ⟨0,15,7⟩) case4Inverse749) (
  Nat.add (scale (mul3 a b c ⟨2,15,7⟩) case4Inverse750) (
  Nat.add (scale (mul3 a b c ⟨4,15,7⟩) case4Inverse751) (
  Nat.add (scale (mul3 a b c ⟨6,15,7⟩) case4Inverse752) (
  Nat.add (scale (mul3 a b c ⟨0,17,7⟩) case4Inverse753) (
  Nat.add (scale (mul3 a b c ⟨2,17,7⟩) case4Inverse754) (
  Nat.add (scale (mul3 a b c ⟨4,17,7⟩) case4Inverse755) (
  Nat.add (scale (mul3 a b c ⟨0,1,8⟩) case4Inverse756) (
  Nat.add (scale (mul3 a b c ⟨2,1,8⟩) case4Inverse757) (
  Nat.add (scale (mul3 a b c ⟨4,1,8⟩) case4Inverse758) (
  Nat.add (scale (mul3 a b c ⟨6,1,8⟩) case4Inverse759) (
  Nat.add (scale (mul3 a b c ⟨8,1,8⟩) case4Inverse760) (
  Nat.add (scale (mul3 a b c ⟨10,1,8⟩) case4Inverse761) (
  Nat.add (scale (mul3 a b c ⟨12,1,8⟩) case4Inverse762) (
  Nat.add (scale (mul3 a b c ⟨14,1,8⟩) case4Inverse763) (
  Nat.add (scale (mul3 a b c ⟨16,1,8⟩) case4Inverse764) (
  Nat.add (scale (mul3 a b c ⟨18,1,8⟩) case4Inverse765) (
  Nat.add (scale (mul3 a b c ⟨20,1,8⟩) case4Inverse766) (
  Nat.add (scale (mul3 a b c ⟨22,1,8⟩) case4Inverse767) (
    case4Dot768 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot672 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨0,1,7⟩) case4Inverse672) (
  Nat.add (scale (mul3 a b c ⟨2,1,7⟩) case4Inverse673) (
  Nat.add (scale (mul3 a b c ⟨4,1,7⟩) case4Inverse674) (
  Nat.add (scale (mul3 a b c ⟨6,1,7⟩) case4Inverse675) (
  Nat.add (scale (mul3 a b c ⟨8,1,7⟩) case4Inverse676) (
  Nat.add (scale (mul3 a b c ⟨10,1,7⟩) case4Inverse677) (
  Nat.add (scale (mul3 a b c ⟨12,1,7⟩) case4Inverse678) (
  Nat.add (scale (mul3 a b c ⟨14,1,7⟩) case4Inverse679) (
  Nat.add (scale (mul3 a b c ⟨16,1,7⟩) case4Inverse680) (
  Nat.add (scale (mul3 a b c ⟨18,1,7⟩) case4Inverse681) (
  Nat.add (scale (mul3 a b c ⟨20,1,7⟩) case4Inverse682) (
  Nat.add (scale (mul3 a b c ⟨22,1,7⟩) case4Inverse683) (
  Nat.add (scale (mul3 a b c ⟨24,1,7⟩) case4Inverse684) (
  Nat.add (scale (mul3 a b c ⟨26,1,7⟩) case4Inverse685) (
  Nat.add (scale (mul3 a b c ⟨28,1,7⟩) case4Inverse686) (
  Nat.add (scale (mul3 a b c ⟨30,1,7⟩) case4Inverse687) (
  Nat.add (scale (mul3 a b c ⟨0,3,7⟩) case4Inverse688) (
  Nat.add (scale (mul3 a b c ⟨2,3,7⟩) case4Inverse689) (
  Nat.add (scale (mul3 a b c ⟨4,3,7⟩) case4Inverse690) (
  Nat.add (scale (mul3 a b c ⟨6,3,7⟩) case4Inverse691) (
  Nat.add (scale (mul3 a b c ⟨8,3,7⟩) case4Inverse692) (
  Nat.add (scale (mul3 a b c ⟨10,3,7⟩) case4Inverse693) (
  Nat.add (scale (mul3 a b c ⟨12,3,7⟩) case4Inverse694) (
  Nat.add (scale (mul3 a b c ⟨14,3,7⟩) case4Inverse695) (
  Nat.add (scale (mul3 a b c ⟨16,3,7⟩) case4Inverse696) (
  Nat.add (scale (mul3 a b c ⟨18,3,7⟩) case4Inverse697) (
  Nat.add (scale (mul3 a b c ⟨20,3,7⟩) case4Inverse698) (
  Nat.add (scale (mul3 a b c ⟨22,3,7⟩) case4Inverse699) (
  Nat.add (scale (mul3 a b c ⟨24,3,7⟩) case4Inverse700) (
  Nat.add (scale (mul3 a b c ⟨26,3,7⟩) case4Inverse701) (
  Nat.add (scale (mul3 a b c ⟨0,5,7⟩) case4Inverse702) (
  Nat.add (scale (mul3 a b c ⟨2,5,7⟩) case4Inverse703) (
  Nat.add (scale (mul3 a b c ⟨4,5,7⟩) case4Inverse704) (
  Nat.add (scale (mul3 a b c ⟨6,5,7⟩) case4Inverse705) (
  Nat.add (scale (mul3 a b c ⟨8,5,7⟩) case4Inverse706) (
  Nat.add (scale (mul3 a b c ⟨10,5,7⟩) case4Inverse707) (
  Nat.add (scale (mul3 a b c ⟨12,5,7⟩) case4Inverse708) (
  Nat.add (scale (mul3 a b c ⟨14,5,7⟩) case4Inverse709) (
  Nat.add (scale (mul3 a b c ⟨16,5,7⟩) case4Inverse710) (
  Nat.add (scale (mul3 a b c ⟨18,5,7⟩) case4Inverse711) (
  Nat.add (scale (mul3 a b c ⟨20,5,7⟩) case4Inverse712) (
  Nat.add (scale (mul3 a b c ⟨22,5,7⟩) case4Inverse713) (
  Nat.add (scale (mul3 a b c ⟨24,5,7⟩) case4Inverse714) (
  Nat.add (scale (mul3 a b c ⟨0,7,7⟩) case4Inverse715) (
  Nat.add (scale (mul3 a b c ⟨2,7,7⟩) case4Inverse716) (
  Nat.add (scale (mul3 a b c ⟨4,7,7⟩) case4Inverse717) (
  Nat.add (scale (mul3 a b c ⟨6,7,7⟩) case4Inverse718) (
  Nat.add (scale (mul3 a b c ⟨8,7,7⟩) case4Inverse719) (
    case4Dot720 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot624 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨16,5,6⟩) case4Inverse624) (
  Nat.add (scale (mul3 a b c ⟨18,5,6⟩) case4Inverse625) (
  Nat.add (scale (mul3 a b c ⟨20,5,6⟩) case4Inverse626) (
  Nat.add (scale (mul3 a b c ⟨22,5,6⟩) case4Inverse627) (
  Nat.add (scale (mul3 a b c ⟨24,5,6⟩) case4Inverse628) (
  Nat.add (scale (mul3 a b c ⟨0,7,6⟩) case4Inverse629) (
  Nat.add (scale (mul3 a b c ⟨2,7,6⟩) case4Inverse630) (
  Nat.add (scale (mul3 a b c ⟨4,7,6⟩) case4Inverse631) (
  Nat.add (scale (mul3 a b c ⟨6,7,6⟩) case4Inverse632) (
  Nat.add (scale (mul3 a b c ⟨8,7,6⟩) case4Inverse633) (
  Nat.add (scale (mul3 a b c ⟨10,7,6⟩) case4Inverse634) (
  Nat.add (scale (mul3 a b c ⟨12,7,6⟩) case4Inverse635) (
  Nat.add (scale (mul3 a b c ⟨14,7,6⟩) case4Inverse636) (
  Nat.add (scale (mul3 a b c ⟨16,7,6⟩) case4Inverse637) (
  Nat.add (scale (mul3 a b c ⟨18,7,6⟩) case4Inverse638) (
  Nat.add (scale (mul3 a b c ⟨20,7,6⟩) case4Inverse639) (
  Nat.add (scale (mul3 a b c ⟨0,9,6⟩) case4Inverse640) (
  Nat.add (scale (mul3 a b c ⟨2,9,6⟩) case4Inverse641) (
  Nat.add (scale (mul3 a b c ⟨4,9,6⟩) case4Inverse642) (
  Nat.add (scale (mul3 a b c ⟨6,9,6⟩) case4Inverse643) (
  Nat.add (scale (mul3 a b c ⟨8,9,6⟩) case4Inverse644) (
  Nat.add (scale (mul3 a b c ⟨10,9,6⟩) case4Inverse645) (
  Nat.add (scale (mul3 a b c ⟨12,9,6⟩) case4Inverse646) (
  Nat.add (scale (mul3 a b c ⟨14,9,6⟩) case4Inverse647) (
  Nat.add (scale (mul3 a b c ⟨16,9,6⟩) case4Inverse648) (
  Nat.add (scale (mul3 a b c ⟨18,9,6⟩) case4Inverse649) (
  Nat.add (scale (mul3 a b c ⟨0,11,6⟩) case4Inverse650) (
  Nat.add (scale (mul3 a b c ⟨2,11,6⟩) case4Inverse651) (
  Nat.add (scale (mul3 a b c ⟨4,11,6⟩) case4Inverse652) (
  Nat.add (scale (mul3 a b c ⟨6,11,6⟩) case4Inverse653) (
  Nat.add (scale (mul3 a b c ⟨8,11,6⟩) case4Inverse654) (
  Nat.add (scale (mul3 a b c ⟨10,11,6⟩) case4Inverse655) (
  Nat.add (scale (mul3 a b c ⟨12,11,6⟩) case4Inverse656) (
  Nat.add (scale (mul3 a b c ⟨14,11,6⟩) case4Inverse657) (
  Nat.add (scale (mul3 a b c ⟨0,13,6⟩) case4Inverse658) (
  Nat.add (scale (mul3 a b c ⟨2,13,6⟩) case4Inverse659) (
  Nat.add (scale (mul3 a b c ⟨4,13,6⟩) case4Inverse660) (
  Nat.add (scale (mul3 a b c ⟨6,13,6⟩) case4Inverse661) (
  Nat.add (scale (mul3 a b c ⟨8,13,6⟩) case4Inverse662) (
  Nat.add (scale (mul3 a b c ⟨10,13,6⟩) case4Inverse663) (
  Nat.add (scale (mul3 a b c ⟨0,15,6⟩) case4Inverse664) (
  Nat.add (scale (mul3 a b c ⟨2,15,6⟩) case4Inverse665) (
  Nat.add (scale (mul3 a b c ⟨4,15,6⟩) case4Inverse666) (
  Nat.add (scale (mul3 a b c ⟨6,15,6⟩) case4Inverse667) (
  Nat.add (scale (mul3 a b c ⟨8,15,6⟩) case4Inverse668) (
  Nat.add (scale (mul3 a b c ⟨0,17,6⟩) case4Inverse669) (
  Nat.add (scale (mul3 a b c ⟨2,17,6⟩) case4Inverse670) (
  Nat.add (scale (mul3 a b c ⟨4,17,6⟩) case4Inverse671) (
    case4Dot672 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot576 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨12,13,5⟩) case4Inverse576) (
  Nat.add (scale (mul3 a b c ⟨0,15,5⟩) case4Inverse577) (
  Nat.add (scale (mul3 a b c ⟨2,15,5⟩) case4Inverse578) (
  Nat.add (scale (mul3 a b c ⟨4,15,5⟩) case4Inverse579) (
  Nat.add (scale (mul3 a b c ⟨6,15,5⟩) case4Inverse580) (
  Nat.add (scale (mul3 a b c ⟨8,15,5⟩) case4Inverse581) (
  Nat.add (scale (mul3 a b c ⟨0,17,5⟩) case4Inverse582) (
  Nat.add (scale (mul3 a b c ⟨2,17,5⟩) case4Inverse583) (
  Nat.add (scale (mul3 a b c ⟨4,17,5⟩) case4Inverse584) (
  Nat.add (scale (mul3 a b c ⟨0,1,6⟩) case4Inverse585) (
  Nat.add (scale (mul3 a b c ⟨2,1,6⟩) case4Inverse586) (
  Nat.add (scale (mul3 a b c ⟨4,1,6⟩) case4Inverse587) (
  Nat.add (scale (mul3 a b c ⟨6,1,6⟩) case4Inverse588) (
  Nat.add (scale (mul3 a b c ⟨8,1,6⟩) case4Inverse589) (
  Nat.add (scale (mul3 a b c ⟨10,1,6⟩) case4Inverse590) (
  Nat.add (scale (mul3 a b c ⟨12,1,6⟩) case4Inverse591) (
  Nat.add (scale (mul3 a b c ⟨14,1,6⟩) case4Inverse592) (
  Nat.add (scale (mul3 a b c ⟨16,1,6⟩) case4Inverse593) (
  Nat.add (scale (mul3 a b c ⟨18,1,6⟩) case4Inverse594) (
  Nat.add (scale (mul3 a b c ⟨20,1,6⟩) case4Inverse595) (
  Nat.add (scale (mul3 a b c ⟨22,1,6⟩) case4Inverse596) (
  Nat.add (scale (mul3 a b c ⟨24,1,6⟩) case4Inverse597) (
  Nat.add (scale (mul3 a b c ⟨26,1,6⟩) case4Inverse598) (
  Nat.add (scale (mul3 a b c ⟨28,1,6⟩) case4Inverse599) (
  Nat.add (scale (mul3 a b c ⟨30,1,6⟩) case4Inverse600) (
  Nat.add (scale (mul3 a b c ⟨0,3,6⟩) case4Inverse601) (
  Nat.add (scale (mul3 a b c ⟨2,3,6⟩) case4Inverse602) (
  Nat.add (scale (mul3 a b c ⟨4,3,6⟩) case4Inverse603) (
  Nat.add (scale (mul3 a b c ⟨6,3,6⟩) case4Inverse604) (
  Nat.add (scale (mul3 a b c ⟨8,3,6⟩) case4Inverse605) (
  Nat.add (scale (mul3 a b c ⟨10,3,6⟩) case4Inverse606) (
  Nat.add (scale (mul3 a b c ⟨12,3,6⟩) case4Inverse607) (
  Nat.add (scale (mul3 a b c ⟨14,3,6⟩) case4Inverse608) (
  Nat.add (scale (mul3 a b c ⟨16,3,6⟩) case4Inverse609) (
  Nat.add (scale (mul3 a b c ⟨18,3,6⟩) case4Inverse610) (
  Nat.add (scale (mul3 a b c ⟨20,3,6⟩) case4Inverse611) (
  Nat.add (scale (mul3 a b c ⟨22,3,6⟩) case4Inverse612) (
  Nat.add (scale (mul3 a b c ⟨24,3,6⟩) case4Inverse613) (
  Nat.add (scale (mul3 a b c ⟨26,3,6⟩) case4Inverse614) (
  Nat.add (scale (mul3 a b c ⟨28,3,6⟩) case4Inverse615) (
  Nat.add (scale (mul3 a b c ⟨0,5,6⟩) case4Inverse616) (
  Nat.add (scale (mul3 a b c ⟨2,5,6⟩) case4Inverse617) (
  Nat.add (scale (mul3 a b c ⟨4,5,6⟩) case4Inverse618) (
  Nat.add (scale (mul3 a b c ⟨6,5,6⟩) case4Inverse619) (
  Nat.add (scale (mul3 a b c ⟨8,5,6⟩) case4Inverse620) (
  Nat.add (scale (mul3 a b c ⟨10,5,6⟩) case4Inverse621) (
  Nat.add (scale (mul3 a b c ⟨12,5,6⟩) case4Inverse622) (
  Nat.add (scale (mul3 a b c ⟨14,5,6⟩) case4Inverse623) (
    case4Dot624 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot528 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨2,5,5⟩) case4Inverse528) (
  Nat.add (scale (mul3 a b c ⟨4,5,5⟩) case4Inverse529) (
  Nat.add (scale (mul3 a b c ⟨6,5,5⟩) case4Inverse530) (
  Nat.add (scale (mul3 a b c ⟨8,5,5⟩) case4Inverse531) (
  Nat.add (scale (mul3 a b c ⟨10,5,5⟩) case4Inverse532) (
  Nat.add (scale (mul3 a b c ⟨12,5,5⟩) case4Inverse533) (
  Nat.add (scale (mul3 a b c ⟨14,5,5⟩) case4Inverse534) (
  Nat.add (scale (mul3 a b c ⟨16,5,5⟩) case4Inverse535) (
  Nat.add (scale (mul3 a b c ⟨18,5,5⟩) case4Inverse536) (
  Nat.add (scale (mul3 a b c ⟨20,5,5⟩) case4Inverse537) (
  Nat.add (scale (mul3 a b c ⟨22,5,5⟩) case4Inverse538) (
  Nat.add (scale (mul3 a b c ⟨24,5,5⟩) case4Inverse539) (
  Nat.add (scale (mul3 a b c ⟨0,7,5⟩) case4Inverse540) (
  Nat.add (scale (mul3 a b c ⟨2,7,5⟩) case4Inverse541) (
  Nat.add (scale (mul3 a b c ⟨4,7,5⟩) case4Inverse542) (
  Nat.add (scale (mul3 a b c ⟨6,7,5⟩) case4Inverse543) (
  Nat.add (scale (mul3 a b c ⟨8,7,5⟩) case4Inverse544) (
  Nat.add (scale (mul3 a b c ⟨10,7,5⟩) case4Inverse545) (
  Nat.add (scale (mul3 a b c ⟨12,7,5⟩) case4Inverse546) (
  Nat.add (scale (mul3 a b c ⟨14,7,5⟩) case4Inverse547) (
  Nat.add (scale (mul3 a b c ⟨16,7,5⟩) case4Inverse548) (
  Nat.add (scale (mul3 a b c ⟨18,7,5⟩) case4Inverse549) (
  Nat.add (scale (mul3 a b c ⟨20,7,5⟩) case4Inverse550) (
  Nat.add (scale (mul3 a b c ⟨22,7,5⟩) case4Inverse551) (
  Nat.add (scale (mul3 a b c ⟨0,9,5⟩) case4Inverse552) (
  Nat.add (scale (mul3 a b c ⟨2,9,5⟩) case4Inverse553) (
  Nat.add (scale (mul3 a b c ⟨4,9,5⟩) case4Inverse554) (
  Nat.add (scale (mul3 a b c ⟨6,9,5⟩) case4Inverse555) (
  Nat.add (scale (mul3 a b c ⟨8,9,5⟩) case4Inverse556) (
  Nat.add (scale (mul3 a b c ⟨10,9,5⟩) case4Inverse557) (
  Nat.add (scale (mul3 a b c ⟨12,9,5⟩) case4Inverse558) (
  Nat.add (scale (mul3 a b c ⟨14,9,5⟩) case4Inverse559) (
  Nat.add (scale (mul3 a b c ⟨16,9,5⟩) case4Inverse560) (
  Nat.add (scale (mul3 a b c ⟨18,9,5⟩) case4Inverse561) (
  Nat.add (scale (mul3 a b c ⟨0,11,5⟩) case4Inverse562) (
  Nat.add (scale (mul3 a b c ⟨2,11,5⟩) case4Inverse563) (
  Nat.add (scale (mul3 a b c ⟨4,11,5⟩) case4Inverse564) (
  Nat.add (scale (mul3 a b c ⟨6,11,5⟩) case4Inverse565) (
  Nat.add (scale (mul3 a b c ⟨8,11,5⟩) case4Inverse566) (
  Nat.add (scale (mul3 a b c ⟨10,11,5⟩) case4Inverse567) (
  Nat.add (scale (mul3 a b c ⟨12,11,5⟩) case4Inverse568) (
  Nat.add (scale (mul3 a b c ⟨14,11,5⟩) case4Inverse569) (
  Nat.add (scale (mul3 a b c ⟨0,13,5⟩) case4Inverse570) (
  Nat.add (scale (mul3 a b c ⟨2,13,5⟩) case4Inverse571) (
  Nat.add (scale (mul3 a b c ⟨4,13,5⟩) case4Inverse572) (
  Nat.add (scale (mul3 a b c ⟨6,13,5⟩) case4Inverse573) (
  Nat.add (scale (mul3 a b c ⟨8,13,5⟩) case4Inverse574) (
  Nat.add (scale (mul3 a b c ⟨10,13,5⟩) case4Inverse575) (
    case4Dot576 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot480 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨2,13,4⟩) case4Inverse480) (
  Nat.add (scale (mul3 a b c ⟨4,13,4⟩) case4Inverse481) (
  Nat.add (scale (mul3 a b c ⟨6,13,4⟩) case4Inverse482) (
  Nat.add (scale (mul3 a b c ⟨8,13,4⟩) case4Inverse483) (
  Nat.add (scale (mul3 a b c ⟨10,13,4⟩) case4Inverse484) (
  Nat.add (scale (mul3 a b c ⟨12,13,4⟩) case4Inverse485) (
  Nat.add (scale (mul3 a b c ⟨0,15,4⟩) case4Inverse486) (
  Nat.add (scale (mul3 a b c ⟨2,15,4⟩) case4Inverse487) (
  Nat.add (scale (mul3 a b c ⟨4,15,4⟩) case4Inverse488) (
  Nat.add (scale (mul3 a b c ⟨6,15,4⟩) case4Inverse489) (
  Nat.add (scale (mul3 a b c ⟨8,15,4⟩) case4Inverse490) (
  Nat.add (scale (mul3 a b c ⟨0,17,4⟩) case4Inverse491) (
  Nat.add (scale (mul3 a b c ⟨2,17,4⟩) case4Inverse492) (
  Nat.add (scale (mul3 a b c ⟨4,17,4⟩) case4Inverse493) (
  Nat.add (scale (mul3 a b c ⟨6,17,4⟩) case4Inverse494) (
  Nat.add (scale (mul3 a b c ⟨0,1,5⟩) case4Inverse495) (
  Nat.add (scale (mul3 a b c ⟨2,1,5⟩) case4Inverse496) (
  Nat.add (scale (mul3 a b c ⟨4,1,5⟩) case4Inverse497) (
  Nat.add (scale (mul3 a b c ⟨6,1,5⟩) case4Inverse498) (
  Nat.add (scale (mul3 a b c ⟨8,1,5⟩) case4Inverse499) (
  Nat.add (scale (mul3 a b c ⟨10,1,5⟩) case4Inverse500) (
  Nat.add (scale (mul3 a b c ⟨12,1,5⟩) case4Inverse501) (
  Nat.add (scale (mul3 a b c ⟨14,1,5⟩) case4Inverse502) (
  Nat.add (scale (mul3 a b c ⟨16,1,5⟩) case4Inverse503) (
  Nat.add (scale (mul3 a b c ⟨18,1,5⟩) case4Inverse504) (
  Nat.add (scale (mul3 a b c ⟨20,1,5⟩) case4Inverse505) (
  Nat.add (scale (mul3 a b c ⟨22,1,5⟩) case4Inverse506) (
  Nat.add (scale (mul3 a b c ⟨24,1,5⟩) case4Inverse507) (
  Nat.add (scale (mul3 a b c ⟨26,1,5⟩) case4Inverse508) (
  Nat.add (scale (mul3 a b c ⟨28,1,5⟩) case4Inverse509) (
  Nat.add (scale (mul3 a b c ⟨30,1,5⟩) case4Inverse510) (
  Nat.add (scale (mul3 a b c ⟨32,1,5⟩) case4Inverse511) (
  Nat.add (scale (mul3 a b c ⟨0,3,5⟩) case4Inverse512) (
  Nat.add (scale (mul3 a b c ⟨2,3,5⟩) case4Inverse513) (
  Nat.add (scale (mul3 a b c ⟨4,3,5⟩) case4Inverse514) (
  Nat.add (scale (mul3 a b c ⟨6,3,5⟩) case4Inverse515) (
  Nat.add (scale (mul3 a b c ⟨8,3,5⟩) case4Inverse516) (
  Nat.add (scale (mul3 a b c ⟨10,3,5⟩) case4Inverse517) (
  Nat.add (scale (mul3 a b c ⟨12,3,5⟩) case4Inverse518) (
  Nat.add (scale (mul3 a b c ⟨14,3,5⟩) case4Inverse519) (
  Nat.add (scale (mul3 a b c ⟨16,3,5⟩) case4Inverse520) (
  Nat.add (scale (mul3 a b c ⟨18,3,5⟩) case4Inverse521) (
  Nat.add (scale (mul3 a b c ⟨20,3,5⟩) case4Inverse522) (
  Nat.add (scale (mul3 a b c ⟨22,3,5⟩) case4Inverse523) (
  Nat.add (scale (mul3 a b c ⟨24,3,5⟩) case4Inverse524) (
  Nat.add (scale (mul3 a b c ⟨26,3,5⟩) case4Inverse525) (
  Nat.add (scale (mul3 a b c ⟨28,3,5⟩) case4Inverse526) (
  Nat.add (scale (mul3 a b c ⟨0,5,5⟩) case4Inverse527) (
    case4Dot528 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot432 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨26,3,4⟩) case4Inverse432) (
  Nat.add (scale (mul3 a b c ⟨28,3,4⟩) case4Inverse433) (
  Nat.add (scale (mul3 a b c ⟨0,5,4⟩) case4Inverse434) (
  Nat.add (scale (mul3 a b c ⟨2,5,4⟩) case4Inverse435) (
  Nat.add (scale (mul3 a b c ⟨4,5,4⟩) case4Inverse436) (
  Nat.add (scale (mul3 a b c ⟨6,5,4⟩) case4Inverse437) (
  Nat.add (scale (mul3 a b c ⟨8,5,4⟩) case4Inverse438) (
  Nat.add (scale (mul3 a b c ⟨10,5,4⟩) case4Inverse439) (
  Nat.add (scale (mul3 a b c ⟨12,5,4⟩) case4Inverse440) (
  Nat.add (scale (mul3 a b c ⟨14,5,4⟩) case4Inverse441) (
  Nat.add (scale (mul3 a b c ⟨16,5,4⟩) case4Inverse442) (
  Nat.add (scale (mul3 a b c ⟨18,5,4⟩) case4Inverse443) (
  Nat.add (scale (mul3 a b c ⟨20,5,4⟩) case4Inverse444) (
  Nat.add (scale (mul3 a b c ⟨22,5,4⟩) case4Inverse445) (
  Nat.add (scale (mul3 a b c ⟨24,5,4⟩) case4Inverse446) (
  Nat.add (scale (mul3 a b c ⟨26,5,4⟩) case4Inverse447) (
  Nat.add (scale (mul3 a b c ⟨0,7,4⟩) case4Inverse448) (
  Nat.add (scale (mul3 a b c ⟨2,7,4⟩) case4Inverse449) (
  Nat.add (scale (mul3 a b c ⟨4,7,4⟩) case4Inverse450) (
  Nat.add (scale (mul3 a b c ⟨6,7,4⟩) case4Inverse451) (
  Nat.add (scale (mul3 a b c ⟨8,7,4⟩) case4Inverse452) (
  Nat.add (scale (mul3 a b c ⟨10,7,4⟩) case4Inverse453) (
  Nat.add (scale (mul3 a b c ⟨12,7,4⟩) case4Inverse454) (
  Nat.add (scale (mul3 a b c ⟨14,7,4⟩) case4Inverse455) (
  Nat.add (scale (mul3 a b c ⟨16,7,4⟩) case4Inverse456) (
  Nat.add (scale (mul3 a b c ⟨18,7,4⟩) case4Inverse457) (
  Nat.add (scale (mul3 a b c ⟨20,7,4⟩) case4Inverse458) (
  Nat.add (scale (mul3 a b c ⟨22,7,4⟩) case4Inverse459) (
  Nat.add (scale (mul3 a b c ⟨0,9,4⟩) case4Inverse460) (
  Nat.add (scale (mul3 a b c ⟨2,9,4⟩) case4Inverse461) (
  Nat.add (scale (mul3 a b c ⟨4,9,4⟩) case4Inverse462) (
  Nat.add (scale (mul3 a b c ⟨6,9,4⟩) case4Inverse463) (
  Nat.add (scale (mul3 a b c ⟨8,9,4⟩) case4Inverse464) (
  Nat.add (scale (mul3 a b c ⟨10,9,4⟩) case4Inverse465) (
  Nat.add (scale (mul3 a b c ⟨12,9,4⟩) case4Inverse466) (
  Nat.add (scale (mul3 a b c ⟨14,9,4⟩) case4Inverse467) (
  Nat.add (scale (mul3 a b c ⟨16,9,4⟩) case4Inverse468) (
  Nat.add (scale (mul3 a b c ⟨18,9,4⟩) case4Inverse469) (
  Nat.add (scale (mul3 a b c ⟨0,11,4⟩) case4Inverse470) (
  Nat.add (scale (mul3 a b c ⟨2,11,4⟩) case4Inverse471) (
  Nat.add (scale (mul3 a b c ⟨4,11,4⟩) case4Inverse472) (
  Nat.add (scale (mul3 a b c ⟨6,11,4⟩) case4Inverse473) (
  Nat.add (scale (mul3 a b c ⟨8,11,4⟩) case4Inverse474) (
  Nat.add (scale (mul3 a b c ⟨10,11,4⟩) case4Inverse475) (
  Nat.add (scale (mul3 a b c ⟨12,11,4⟩) case4Inverse476) (
  Nat.add (scale (mul3 a b c ⟨14,11,4⟩) case4Inverse477) (
  Nat.add (scale (mul3 a b c ⟨16,11,4⟩) case4Inverse478) (
  Nat.add (scale (mul3 a b c ⟨0,13,4⟩) case4Inverse479) (
    case4Dot480 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot384 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨16,11,3⟩) case4Inverse384) (
  Nat.add (scale (mul3 a b c ⟨0,13,3⟩) case4Inverse385) (
  Nat.add (scale (mul3 a b c ⟨2,13,3⟩) case4Inverse386) (
  Nat.add (scale (mul3 a b c ⟨4,13,3⟩) case4Inverse387) (
  Nat.add (scale (mul3 a b c ⟨6,13,3⟩) case4Inverse388) (
  Nat.add (scale (mul3 a b c ⟨8,13,3⟩) case4Inverse389) (
  Nat.add (scale (mul3 a b c ⟨10,13,3⟩) case4Inverse390) (
  Nat.add (scale (mul3 a b c ⟨12,13,3⟩) case4Inverse391) (
  Nat.add (scale (mul3 a b c ⟨0,15,3⟩) case4Inverse392) (
  Nat.add (scale (mul3 a b c ⟨2,15,3⟩) case4Inverse393) (
  Nat.add (scale (mul3 a b c ⟨4,15,3⟩) case4Inverse394) (
  Nat.add (scale (mul3 a b c ⟨6,15,3⟩) case4Inverse395) (
  Nat.add (scale (mul3 a b c ⟨8,15,3⟩) case4Inverse396) (
  Nat.add (scale (mul3 a b c ⟨10,15,3⟩) case4Inverse397) (
  Nat.add (scale (mul3 a b c ⟨0,17,3⟩) case4Inverse398) (
  Nat.add (scale (mul3 a b c ⟨2,17,3⟩) case4Inverse399) (
  Nat.add (scale (mul3 a b c ⟨4,17,3⟩) case4Inverse400) (
  Nat.add (scale (mul3 a b c ⟨6,17,3⟩) case4Inverse401) (
  Nat.add (scale (mul3 a b c ⟨0,1,4⟩) case4Inverse402) (
  Nat.add (scale (mul3 a b c ⟨2,1,4⟩) case4Inverse403) (
  Nat.add (scale (mul3 a b c ⟨4,1,4⟩) case4Inverse404) (
  Nat.add (scale (mul3 a b c ⟨6,1,4⟩) case4Inverse405) (
  Nat.add (scale (mul3 a b c ⟨8,1,4⟩) case4Inverse406) (
  Nat.add (scale (mul3 a b c ⟨10,1,4⟩) case4Inverse407) (
  Nat.add (scale (mul3 a b c ⟨12,1,4⟩) case4Inverse408) (
  Nat.add (scale (mul3 a b c ⟨14,1,4⟩) case4Inverse409) (
  Nat.add (scale (mul3 a b c ⟨16,1,4⟩) case4Inverse410) (
  Nat.add (scale (mul3 a b c ⟨18,1,4⟩) case4Inverse411) (
  Nat.add (scale (mul3 a b c ⟨20,1,4⟩) case4Inverse412) (
  Nat.add (scale (mul3 a b c ⟨22,1,4⟩) case4Inverse413) (
  Nat.add (scale (mul3 a b c ⟨24,1,4⟩) case4Inverse414) (
  Nat.add (scale (mul3 a b c ⟨26,1,4⟩) case4Inverse415) (
  Nat.add (scale (mul3 a b c ⟨28,1,4⟩) case4Inverse416) (
  Nat.add (scale (mul3 a b c ⟨30,1,4⟩) case4Inverse417) (
  Nat.add (scale (mul3 a b c ⟨32,1,4⟩) case4Inverse418) (
  Nat.add (scale (mul3 a b c ⟨0,3,4⟩) case4Inverse419) (
  Nat.add (scale (mul3 a b c ⟨2,3,4⟩) case4Inverse420) (
  Nat.add (scale (mul3 a b c ⟨4,3,4⟩) case4Inverse421) (
  Nat.add (scale (mul3 a b c ⟨6,3,4⟩) case4Inverse422) (
  Nat.add (scale (mul3 a b c ⟨8,3,4⟩) case4Inverse423) (
  Nat.add (scale (mul3 a b c ⟨10,3,4⟩) case4Inverse424) (
  Nat.add (scale (mul3 a b c ⟨12,3,4⟩) case4Inverse425) (
  Nat.add (scale (mul3 a b c ⟨14,3,4⟩) case4Inverse426) (
  Nat.add (scale (mul3 a b c ⟨16,3,4⟩) case4Inverse427) (
  Nat.add (scale (mul3 a b c ⟨18,3,4⟩) case4Inverse428) (
  Nat.add (scale (mul3 a b c ⟨20,3,4⟩) case4Inverse429) (
  Nat.add (scale (mul3 a b c ⟨22,3,4⟩) case4Inverse430) (
  Nat.add (scale (mul3 a b c ⟨24,3,4⟩) case4Inverse431) (
    case4Dot432 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot336 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨26,3,3⟩) case4Inverse336) (
  Nat.add (scale (mul3 a b c ⟨28,3,3⟩) case4Inverse337) (
  Nat.add (scale (mul3 a b c ⟨30,3,3⟩) case4Inverse338) (
  Nat.add (scale (mul3 a b c ⟨0,5,3⟩) case4Inverse339) (
  Nat.add (scale (mul3 a b c ⟨2,5,3⟩) case4Inverse340) (
  Nat.add (scale (mul3 a b c ⟨4,5,3⟩) case4Inverse341) (
  Nat.add (scale (mul3 a b c ⟨6,5,3⟩) case4Inverse342) (
  Nat.add (scale (mul3 a b c ⟨8,5,3⟩) case4Inverse343) (
  Nat.add (scale (mul3 a b c ⟨10,5,3⟩) case4Inverse344) (
  Nat.add (scale (mul3 a b c ⟨12,5,3⟩) case4Inverse345) (
  Nat.add (scale (mul3 a b c ⟨14,5,3⟩) case4Inverse346) (
  Nat.add (scale (mul3 a b c ⟨16,5,3⟩) case4Inverse347) (
  Nat.add (scale (mul3 a b c ⟨18,5,3⟩) case4Inverse348) (
  Nat.add (scale (mul3 a b c ⟨20,5,3⟩) case4Inverse349) (
  Nat.add (scale (mul3 a b c ⟨22,5,3⟩) case4Inverse350) (
  Nat.add (scale (mul3 a b c ⟨24,5,3⟩) case4Inverse351) (
  Nat.add (scale (mul3 a b c ⟨26,5,3⟩) case4Inverse352) (
  Nat.add (scale (mul3 a b c ⟨0,7,3⟩) case4Inverse353) (
  Nat.add (scale (mul3 a b c ⟨2,7,3⟩) case4Inverse354) (
  Nat.add (scale (mul3 a b c ⟨4,7,3⟩) case4Inverse355) (
  Nat.add (scale (mul3 a b c ⟨6,7,3⟩) case4Inverse356) (
  Nat.add (scale (mul3 a b c ⟨8,7,3⟩) case4Inverse357) (
  Nat.add (scale (mul3 a b c ⟨10,7,3⟩) case4Inverse358) (
  Nat.add (scale (mul3 a b c ⟨12,7,3⟩) case4Inverse359) (
  Nat.add (scale (mul3 a b c ⟨14,7,3⟩) case4Inverse360) (
  Nat.add (scale (mul3 a b c ⟨16,7,3⟩) case4Inverse361) (
  Nat.add (scale (mul3 a b c ⟨18,7,3⟩) case4Inverse362) (
  Nat.add (scale (mul3 a b c ⟨20,7,3⟩) case4Inverse363) (
  Nat.add (scale (mul3 a b c ⟨22,7,3⟩) case4Inverse364) (
  Nat.add (scale (mul3 a b c ⟨0,9,3⟩) case4Inverse365) (
  Nat.add (scale (mul3 a b c ⟨2,9,3⟩) case4Inverse366) (
  Nat.add (scale (mul3 a b c ⟨4,9,3⟩) case4Inverse367) (
  Nat.add (scale (mul3 a b c ⟨6,9,3⟩) case4Inverse368) (
  Nat.add (scale (mul3 a b c ⟨8,9,3⟩) case4Inverse369) (
  Nat.add (scale (mul3 a b c ⟨10,9,3⟩) case4Inverse370) (
  Nat.add (scale (mul3 a b c ⟨12,9,3⟩) case4Inverse371) (
  Nat.add (scale (mul3 a b c ⟨14,9,3⟩) case4Inverse372) (
  Nat.add (scale (mul3 a b c ⟨16,9,3⟩) case4Inverse373) (
  Nat.add (scale (mul3 a b c ⟨18,9,3⟩) case4Inverse374) (
  Nat.add (scale (mul3 a b c ⟨20,9,3⟩) case4Inverse375) (
  Nat.add (scale (mul3 a b c ⟨0,11,3⟩) case4Inverse376) (
  Nat.add (scale (mul3 a b c ⟨2,11,3⟩) case4Inverse377) (
  Nat.add (scale (mul3 a b c ⟨4,11,3⟩) case4Inverse378) (
  Nat.add (scale (mul3 a b c ⟨6,11,3⟩) case4Inverse379) (
  Nat.add (scale (mul3 a b c ⟨8,11,3⟩) case4Inverse380) (
  Nat.add (scale (mul3 a b c ⟨10,11,3⟩) case4Inverse381) (
  Nat.add (scale (mul3 a b c ⟨12,11,3⟩) case4Inverse382) (
  Nat.add (scale (mul3 a b c ⟨14,11,3⟩) case4Inverse383) (
    case4Dot384 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot288 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨0,13,2⟩) case4Inverse288) (
  Nat.add (scale (mul3 a b c ⟨2,13,2⟩) case4Inverse289) (
  Nat.add (scale (mul3 a b c ⟨4,13,2⟩) case4Inverse290) (
  Nat.add (scale (mul3 a b c ⟨6,13,2⟩) case4Inverse291) (
  Nat.add (scale (mul3 a b c ⟨8,13,2⟩) case4Inverse292) (
  Nat.add (scale (mul3 a b c ⟨10,13,2⟩) case4Inverse293) (
  Nat.add (scale (mul3 a b c ⟨12,13,2⟩) case4Inverse294) (
  Nat.add (scale (mul3 a b c ⟨14,13,2⟩) case4Inverse295) (
  Nat.add (scale (mul3 a b c ⟨0,15,2⟩) case4Inverse296) (
  Nat.add (scale (mul3 a b c ⟨2,15,2⟩) case4Inverse297) (
  Nat.add (scale (mul3 a b c ⟨4,15,2⟩) case4Inverse298) (
  Nat.add (scale (mul3 a b c ⟨6,15,2⟩) case4Inverse299) (
  Nat.add (scale (mul3 a b c ⟨8,15,2⟩) case4Inverse300) (
  Nat.add (scale (mul3 a b c ⟨10,15,2⟩) case4Inverse301) (
  Nat.add (scale (mul3 a b c ⟨0,17,2⟩) case4Inverse302) (
  Nat.add (scale (mul3 a b c ⟨2,17,2⟩) case4Inverse303) (
  Nat.add (scale (mul3 a b c ⟨4,17,2⟩) case4Inverse304) (
  Nat.add (scale (mul3 a b c ⟨6,17,2⟩) case4Inverse305) (
  Nat.add (scale (mul3 a b c ⟨0,1,3⟩) case4Inverse306) (
  Nat.add (scale (mul3 a b c ⟨2,1,3⟩) case4Inverse307) (
  Nat.add (scale (mul3 a b c ⟨4,1,3⟩) case4Inverse308) (
  Nat.add (scale (mul3 a b c ⟨6,1,3⟩) case4Inverse309) (
  Nat.add (scale (mul3 a b c ⟨8,1,3⟩) case4Inverse310) (
  Nat.add (scale (mul3 a b c ⟨10,1,3⟩) case4Inverse311) (
  Nat.add (scale (mul3 a b c ⟨12,1,3⟩) case4Inverse312) (
  Nat.add (scale (mul3 a b c ⟨14,1,3⟩) case4Inverse313) (
  Nat.add (scale (mul3 a b c ⟨16,1,3⟩) case4Inverse314) (
  Nat.add (scale (mul3 a b c ⟨18,1,3⟩) case4Inverse315) (
  Nat.add (scale (mul3 a b c ⟨20,1,3⟩) case4Inverse316) (
  Nat.add (scale (mul3 a b c ⟨22,1,3⟩) case4Inverse317) (
  Nat.add (scale (mul3 a b c ⟨24,1,3⟩) case4Inverse318) (
  Nat.add (scale (mul3 a b c ⟨26,1,3⟩) case4Inverse319) (
  Nat.add (scale (mul3 a b c ⟨28,1,3⟩) case4Inverse320) (
  Nat.add (scale (mul3 a b c ⟨30,1,3⟩) case4Inverse321) (
  Nat.add (scale (mul3 a b c ⟨32,1,3⟩) case4Inverse322) (
  Nat.add (scale (mul3 a b c ⟨0,3,3⟩) case4Inverse323) (
  Nat.add (scale (mul3 a b c ⟨2,3,3⟩) case4Inverse324) (
  Nat.add (scale (mul3 a b c ⟨4,3,3⟩) case4Inverse325) (
  Nat.add (scale (mul3 a b c ⟨6,3,3⟩) case4Inverse326) (
  Nat.add (scale (mul3 a b c ⟨8,3,3⟩) case4Inverse327) (
  Nat.add (scale (mul3 a b c ⟨10,3,3⟩) case4Inverse328) (
  Nat.add (scale (mul3 a b c ⟨12,3,3⟩) case4Inverse329) (
  Nat.add (scale (mul3 a b c ⟨14,3,3⟩) case4Inverse330) (
  Nat.add (scale (mul3 a b c ⟨16,3,3⟩) case4Inverse331) (
  Nat.add (scale (mul3 a b c ⟨18,3,3⟩) case4Inverse332) (
  Nat.add (scale (mul3 a b c ⟨20,3,3⟩) case4Inverse333) (
  Nat.add (scale (mul3 a b c ⟨22,3,3⟩) case4Inverse334) (
  Nat.add (scale (mul3 a b c ⟨24,3,3⟩) case4Inverse335) (
    case4Dot336 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot240 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨30,3,2⟩) case4Inverse240) (
  Nat.add (scale (mul3 a b c ⟨0,5,2⟩) case4Inverse241) (
  Nat.add (scale (mul3 a b c ⟨2,5,2⟩) case4Inverse242) (
  Nat.add (scale (mul3 a b c ⟨4,5,2⟩) case4Inverse243) (
  Nat.add (scale (mul3 a b c ⟨6,5,2⟩) case4Inverse244) (
  Nat.add (scale (mul3 a b c ⟨8,5,2⟩) case4Inverse245) (
  Nat.add (scale (mul3 a b c ⟨10,5,2⟩) case4Inverse246) (
  Nat.add (scale (mul3 a b c ⟨12,5,2⟩) case4Inverse247) (
  Nat.add (scale (mul3 a b c ⟨14,5,2⟩) case4Inverse248) (
  Nat.add (scale (mul3 a b c ⟨16,5,2⟩) case4Inverse249) (
  Nat.add (scale (mul3 a b c ⟨18,5,2⟩) case4Inverse250) (
  Nat.add (scale (mul3 a b c ⟨20,5,2⟩) case4Inverse251) (
  Nat.add (scale (mul3 a b c ⟨22,5,2⟩) case4Inverse252) (
  Nat.add (scale (mul3 a b c ⟨24,5,2⟩) case4Inverse253) (
  Nat.add (scale (mul3 a b c ⟨26,5,2⟩) case4Inverse254) (
  Nat.add (scale (mul3 a b c ⟨0,7,2⟩) case4Inverse255) (
  Nat.add (scale (mul3 a b c ⟨2,7,2⟩) case4Inverse256) (
  Nat.add (scale (mul3 a b c ⟨4,7,2⟩) case4Inverse257) (
  Nat.add (scale (mul3 a b c ⟨6,7,2⟩) case4Inverse258) (
  Nat.add (scale (mul3 a b c ⟨8,7,2⟩) case4Inverse259) (
  Nat.add (scale (mul3 a b c ⟨10,7,2⟩) case4Inverse260) (
  Nat.add (scale (mul3 a b c ⟨12,7,2⟩) case4Inverse261) (
  Nat.add (scale (mul3 a b c ⟨14,7,2⟩) case4Inverse262) (
  Nat.add (scale (mul3 a b c ⟨16,7,2⟩) case4Inverse263) (
  Nat.add (scale (mul3 a b c ⟨18,7,2⟩) case4Inverse264) (
  Nat.add (scale (mul3 a b c ⟨20,7,2⟩) case4Inverse265) (
  Nat.add (scale (mul3 a b c ⟨22,7,2⟩) case4Inverse266) (
  Nat.add (scale (mul3 a b c ⟨24,7,2⟩) case4Inverse267) (
  Nat.add (scale (mul3 a b c ⟨0,9,2⟩) case4Inverse268) (
  Nat.add (scale (mul3 a b c ⟨2,9,2⟩) case4Inverse269) (
  Nat.add (scale (mul3 a b c ⟨4,9,2⟩) case4Inverse270) (
  Nat.add (scale (mul3 a b c ⟨6,9,2⟩) case4Inverse271) (
  Nat.add (scale (mul3 a b c ⟨8,9,2⟩) case4Inverse272) (
  Nat.add (scale (mul3 a b c ⟨10,9,2⟩) case4Inverse273) (
  Nat.add (scale (mul3 a b c ⟨12,9,2⟩) case4Inverse274) (
  Nat.add (scale (mul3 a b c ⟨14,9,2⟩) case4Inverse275) (
  Nat.add (scale (mul3 a b c ⟨16,9,2⟩) case4Inverse276) (
  Nat.add (scale (mul3 a b c ⟨18,9,2⟩) case4Inverse277) (
  Nat.add (scale (mul3 a b c ⟨20,9,2⟩) case4Inverse278) (
  Nat.add (scale (mul3 a b c ⟨0,11,2⟩) case4Inverse279) (
  Nat.add (scale (mul3 a b c ⟨2,11,2⟩) case4Inverse280) (
  Nat.add (scale (mul3 a b c ⟨4,11,2⟩) case4Inverse281) (
  Nat.add (scale (mul3 a b c ⟨6,11,2⟩) case4Inverse282) (
  Nat.add (scale (mul3 a b c ⟨8,11,2⟩) case4Inverse283) (
  Nat.add (scale (mul3 a b c ⟨10,11,2⟩) case4Inverse284) (
  Nat.add (scale (mul3 a b c ⟨12,11,2⟩) case4Inverse285) (
  Nat.add (scale (mul3 a b c ⟨14,11,2⟩) case4Inverse286) (
  Nat.add (scale (mul3 a b c ⟨16,11,2⟩) case4Inverse287) (
    case4Dot288 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot192 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨8,13,1⟩) case4Inverse192) (
  Nat.add (scale (mul3 a b c ⟨10,13,1⟩) case4Inverse193) (
  Nat.add (scale (mul3 a b c ⟨12,13,1⟩) case4Inverse194) (
  Nat.add (scale (mul3 a b c ⟨14,13,1⟩) case4Inverse195) (
  Nat.add (scale (mul3 a b c ⟨0,15,1⟩) case4Inverse196) (
  Nat.add (scale (mul3 a b c ⟨2,15,1⟩) case4Inverse197) (
  Nat.add (scale (mul3 a b c ⟨4,15,1⟩) case4Inverse198) (
  Nat.add (scale (mul3 a b c ⟨6,15,1⟩) case4Inverse199) (
  Nat.add (scale (mul3 a b c ⟨8,15,1⟩) case4Inverse200) (
  Nat.add (scale (mul3 a b c ⟨10,15,1⟩) case4Inverse201) (
  Nat.add (scale (mul3 a b c ⟨0,17,1⟩) case4Inverse202) (
  Nat.add (scale (mul3 a b c ⟨2,17,1⟩) case4Inverse203) (
  Nat.add (scale (mul3 a b c ⟨4,17,1⟩) case4Inverse204) (
  Nat.add (scale (mul3 a b c ⟨6,17,1⟩) case4Inverse205) (
  Nat.add (scale (mul3 a b c ⟨8,17,1⟩) case4Inverse206) (
  Nat.add (scale (mul3 a b c ⟨0,1,2⟩) case4Inverse207) (
  Nat.add (scale (mul3 a b c ⟨2,1,2⟩) case4Inverse208) (
  Nat.add (scale (mul3 a b c ⟨4,1,2⟩) case4Inverse209) (
  Nat.add (scale (mul3 a b c ⟨6,1,2⟩) case4Inverse210) (
  Nat.add (scale (mul3 a b c ⟨8,1,2⟩) case4Inverse211) (
  Nat.add (scale (mul3 a b c ⟨10,1,2⟩) case4Inverse212) (
  Nat.add (scale (mul3 a b c ⟨12,1,2⟩) case4Inverse213) (
  Nat.add (scale (mul3 a b c ⟨14,1,2⟩) case4Inverse214) (
  Nat.add (scale (mul3 a b c ⟨16,1,2⟩) case4Inverse215) (
  Nat.add (scale (mul3 a b c ⟨18,1,2⟩) case4Inverse216) (
  Nat.add (scale (mul3 a b c ⟨20,1,2⟩) case4Inverse217) (
  Nat.add (scale (mul3 a b c ⟨22,1,2⟩) case4Inverse218) (
  Nat.add (scale (mul3 a b c ⟨24,1,2⟩) case4Inverse219) (
  Nat.add (scale (mul3 a b c ⟨26,1,2⟩) case4Inverse220) (
  Nat.add (scale (mul3 a b c ⟨28,1,2⟩) case4Inverse221) (
  Nat.add (scale (mul3 a b c ⟨30,1,2⟩) case4Inverse222) (
  Nat.add (scale (mul3 a b c ⟨32,1,2⟩) case4Inverse223) (
  Nat.add (scale (mul3 a b c ⟨34,1,2⟩) case4Inverse224) (
  Nat.add (scale (mul3 a b c ⟨0,3,2⟩) case4Inverse225) (
  Nat.add (scale (mul3 a b c ⟨2,3,2⟩) case4Inverse226) (
  Nat.add (scale (mul3 a b c ⟨4,3,2⟩) case4Inverse227) (
  Nat.add (scale (mul3 a b c ⟨6,3,2⟩) case4Inverse228) (
  Nat.add (scale (mul3 a b c ⟨8,3,2⟩) case4Inverse229) (
  Nat.add (scale (mul3 a b c ⟨10,3,2⟩) case4Inverse230) (
  Nat.add (scale (mul3 a b c ⟨12,3,2⟩) case4Inverse231) (
  Nat.add (scale (mul3 a b c ⟨14,3,2⟩) case4Inverse232) (
  Nat.add (scale (mul3 a b c ⟨16,3,2⟩) case4Inverse233) (
  Nat.add (scale (mul3 a b c ⟨18,3,2⟩) case4Inverse234) (
  Nat.add (scale (mul3 a b c ⟨20,3,2⟩) case4Inverse235) (
  Nat.add (scale (mul3 a b c ⟨22,3,2⟩) case4Inverse236) (
  Nat.add (scale (mul3 a b c ⟨24,3,2⟩) case4Inverse237) (
  Nat.add (scale (mul3 a b c ⟨26,3,2⟩) case4Inverse238) (
  Nat.add (scale (mul3 a b c ⟨28,3,2⟩) case4Inverse239) (
    case4Dot240 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot144 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨10,5,1⟩) case4Inverse144) (
  Nat.add (scale (mul3 a b c ⟨12,5,1⟩) case4Inverse145) (
  Nat.add (scale (mul3 a b c ⟨14,5,1⟩) case4Inverse146) (
  Nat.add (scale (mul3 a b c ⟨16,5,1⟩) case4Inverse147) (
  Nat.add (scale (mul3 a b c ⟨18,5,1⟩) case4Inverse148) (
  Nat.add (scale (mul3 a b c ⟨20,5,1⟩) case4Inverse149) (
  Nat.add (scale (mul3 a b c ⟨22,5,1⟩) case4Inverse150) (
  Nat.add (scale (mul3 a b c ⟨24,5,1⟩) case4Inverse151) (
  Nat.add (scale (mul3 a b c ⟨26,5,1⟩) case4Inverse152) (
  Nat.add (scale (mul3 a b c ⟨28,5,1⟩) case4Inverse153) (
  Nat.add (scale (mul3 a b c ⟨0,7,1⟩) case4Inverse154) (
  Nat.add (scale (mul3 a b c ⟨2,7,1⟩) case4Inverse155) (
  Nat.add (scale (mul3 a b c ⟨4,7,1⟩) case4Inverse156) (
  Nat.add (scale (mul3 a b c ⟨6,7,1⟩) case4Inverse157) (
  Nat.add (scale (mul3 a b c ⟨8,7,1⟩) case4Inverse158) (
  Nat.add (scale (mul3 a b c ⟨10,7,1⟩) case4Inverse159) (
  Nat.add (scale (mul3 a b c ⟨12,7,1⟩) case4Inverse160) (
  Nat.add (scale (mul3 a b c ⟨14,7,1⟩) case4Inverse161) (
  Nat.add (scale (mul3 a b c ⟨16,7,1⟩) case4Inverse162) (
  Nat.add (scale (mul3 a b c ⟨18,7,1⟩) case4Inverse163) (
  Nat.add (scale (mul3 a b c ⟨20,7,1⟩) case4Inverse164) (
  Nat.add (scale (mul3 a b c ⟨22,7,1⟩) case4Inverse165) (
  Nat.add (scale (mul3 a b c ⟨24,7,1⟩) case4Inverse166) (
  Nat.add (scale (mul3 a b c ⟨0,9,1⟩) case4Inverse167) (
  Nat.add (scale (mul3 a b c ⟨2,9,1⟩) case4Inverse168) (
  Nat.add (scale (mul3 a b c ⟨4,9,1⟩) case4Inverse169) (
  Nat.add (scale (mul3 a b c ⟨6,9,1⟩) case4Inverse170) (
  Nat.add (scale (mul3 a b c ⟨8,9,1⟩) case4Inverse171) (
  Nat.add (scale (mul3 a b c ⟨10,9,1⟩) case4Inverse172) (
  Nat.add (scale (mul3 a b c ⟨12,9,1⟩) case4Inverse173) (
  Nat.add (scale (mul3 a b c ⟨14,9,1⟩) case4Inverse174) (
  Nat.add (scale (mul3 a b c ⟨16,9,1⟩) case4Inverse175) (
  Nat.add (scale (mul3 a b c ⟨18,9,1⟩) case4Inverse176) (
  Nat.add (scale (mul3 a b c ⟨20,9,1⟩) case4Inverse177) (
  Nat.add (scale (mul3 a b c ⟨0,11,1⟩) case4Inverse178) (
  Nat.add (scale (mul3 a b c ⟨2,11,1⟩) case4Inverse179) (
  Nat.add (scale (mul3 a b c ⟨4,11,1⟩) case4Inverse180) (
  Nat.add (scale (mul3 a b c ⟨6,11,1⟩) case4Inverse181) (
  Nat.add (scale (mul3 a b c ⟨8,11,1⟩) case4Inverse182) (
  Nat.add (scale (mul3 a b c ⟨10,11,1⟩) case4Inverse183) (
  Nat.add (scale (mul3 a b c ⟨12,11,1⟩) case4Inverse184) (
  Nat.add (scale (mul3 a b c ⟨14,11,1⟩) case4Inverse185) (
  Nat.add (scale (mul3 a b c ⟨16,11,1⟩) case4Inverse186) (
  Nat.add (scale (mul3 a b c ⟨18,11,1⟩) case4Inverse187) (
  Nat.add (scale (mul3 a b c ⟨0,13,1⟩) case4Inverse188) (
  Nat.add (scale (mul3 a b c ⟨2,13,1⟩) case4Inverse189) (
  Nat.add (scale (mul3 a b c ⟨4,13,1⟩) case4Inverse190) (
  Nat.add (scale (mul3 a b c ⟨6,13,1⟩) case4Inverse191) (
    case4Dot192 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot96 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨6,15,0⟩) case4Inverse96) (
  Nat.add (scale (mul3 a b c ⟨8,15,0⟩) case4Inverse97) (
  Nat.add (scale (mul3 a b c ⟨10,15,0⟩) case4Inverse98) (
  Nat.add (scale (mul3 a b c ⟨12,15,0⟩) case4Inverse99) (
  Nat.add (scale (mul3 a b c ⟨0,17,0⟩) case4Inverse100) (
  Nat.add (scale (mul3 a b c ⟨2,17,0⟩) case4Inverse101) (
  Nat.add (scale (mul3 a b c ⟨4,17,0⟩) case4Inverse102) (
  Nat.add (scale (mul3 a b c ⟨6,17,0⟩) case4Inverse103) (
  Nat.add (scale (mul3 a b c ⟨8,17,0⟩) case4Inverse104) (
  Nat.add (scale (mul3 a b c ⟨0,1,1⟩) case4Inverse105) (
  Nat.add (scale (mul3 a b c ⟨2,1,1⟩) case4Inverse106) (
  Nat.add (scale (mul3 a b c ⟨4,1,1⟩) case4Inverse107) (
  Nat.add (scale (mul3 a b c ⟨6,1,1⟩) case4Inverse108) (
  Nat.add (scale (mul3 a b c ⟨8,1,1⟩) case4Inverse109) (
  Nat.add (scale (mul3 a b c ⟨10,1,1⟩) case4Inverse110) (
  Nat.add (scale (mul3 a b c ⟨12,1,1⟩) case4Inverse111) (
  Nat.add (scale (mul3 a b c ⟨14,1,1⟩) case4Inverse112) (
  Nat.add (scale (mul3 a b c ⟨16,1,1⟩) case4Inverse113) (
  Nat.add (scale (mul3 a b c ⟨18,1,1⟩) case4Inverse114) (
  Nat.add (scale (mul3 a b c ⟨20,1,1⟩) case4Inverse115) (
  Nat.add (scale (mul3 a b c ⟨22,1,1⟩) case4Inverse116) (
  Nat.add (scale (mul3 a b c ⟨24,1,1⟩) case4Inverse117) (
  Nat.add (scale (mul3 a b c ⟨26,1,1⟩) case4Inverse118) (
  Nat.add (scale (mul3 a b c ⟨28,1,1⟩) case4Inverse119) (
  Nat.add (scale (mul3 a b c ⟨30,1,1⟩) case4Inverse120) (
  Nat.add (scale (mul3 a b c ⟨32,1,1⟩) case4Inverse121) (
  Nat.add (scale (mul3 a b c ⟨34,1,1⟩) case4Inverse122) (
  Nat.add (scale (mul3 a b c ⟨0,3,1⟩) case4Inverse123) (
  Nat.add (scale (mul3 a b c ⟨2,3,1⟩) case4Inverse124) (
  Nat.add (scale (mul3 a b c ⟨4,3,1⟩) case4Inverse125) (
  Nat.add (scale (mul3 a b c ⟨6,3,1⟩) case4Inverse126) (
  Nat.add (scale (mul3 a b c ⟨8,3,1⟩) case4Inverse127) (
  Nat.add (scale (mul3 a b c ⟨10,3,1⟩) case4Inverse128) (
  Nat.add (scale (mul3 a b c ⟨12,3,1⟩) case4Inverse129) (
  Nat.add (scale (mul3 a b c ⟨14,3,1⟩) case4Inverse130) (
  Nat.add (scale (mul3 a b c ⟨16,3,1⟩) case4Inverse131) (
  Nat.add (scale (mul3 a b c ⟨18,3,1⟩) case4Inverse132) (
  Nat.add (scale (mul3 a b c ⟨20,3,1⟩) case4Inverse133) (
  Nat.add (scale (mul3 a b c ⟨22,3,1⟩) case4Inverse134) (
  Nat.add (scale (mul3 a b c ⟨24,3,1⟩) case4Inverse135) (
  Nat.add (scale (mul3 a b c ⟨26,3,1⟩) case4Inverse136) (
  Nat.add (scale (mul3 a b c ⟨28,3,1⟩) case4Inverse137) (
  Nat.add (scale (mul3 a b c ⟨30,3,1⟩) case4Inverse138) (
  Nat.add (scale (mul3 a b c ⟨0,5,1⟩) case4Inverse139) (
  Nat.add (scale (mul3 a b c ⟨2,5,1⟩) case4Inverse140) (
  Nat.add (scale (mul3 a b c ⟨4,5,1⟩) case4Inverse141) (
  Nat.add (scale (mul3 a b c ⟨6,5,1⟩) case4Inverse142) (
  Nat.add (scale (mul3 a b c ⟨8,5,1⟩) case4Inverse143) (
    case4Dot144 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot48 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨26,5,0⟩) case4Inverse48) (
  Nat.add (scale (mul3 a b c ⟨28,5,0⟩) case4Inverse49) (
  Nat.add (scale (mul3 a b c ⟨0,7,0⟩) case4Inverse50) (
  Nat.add (scale (mul3 a b c ⟨2,7,0⟩) case4Inverse51) (
  Nat.add (scale (mul3 a b c ⟨4,7,0⟩) case4Inverse52) (
  Nat.add (scale (mul3 a b c ⟨6,7,0⟩) case4Inverse53) (
  Nat.add (scale (mul3 a b c ⟨8,7,0⟩) case4Inverse54) (
  Nat.add (scale (mul3 a b c ⟨10,7,0⟩) case4Inverse55) (
  Nat.add (scale (mul3 a b c ⟨12,7,0⟩) case4Inverse56) (
  Nat.add (scale (mul3 a b c ⟨14,7,0⟩) case4Inverse57) (
  Nat.add (scale (mul3 a b c ⟨16,7,0⟩) case4Inverse58) (
  Nat.add (scale (mul3 a b c ⟨18,7,0⟩) case4Inverse59) (
  Nat.add (scale (mul3 a b c ⟨20,7,0⟩) case4Inverse60) (
  Nat.add (scale (mul3 a b c ⟨22,7,0⟩) case4Inverse61) (
  Nat.add (scale (mul3 a b c ⟨24,7,0⟩) case4Inverse62) (
  Nat.add (scale (mul3 a b c ⟨0,9,0⟩) case4Inverse63) (
  Nat.add (scale (mul3 a b c ⟨2,9,0⟩) case4Inverse64) (
  Nat.add (scale (mul3 a b c ⟨4,9,0⟩) case4Inverse65) (
  Nat.add (scale (mul3 a b c ⟨6,9,0⟩) case4Inverse66) (
  Nat.add (scale (mul3 a b c ⟨8,9,0⟩) case4Inverse67) (
  Nat.add (scale (mul3 a b c ⟨10,9,0⟩) case4Inverse68) (
  Nat.add (scale (mul3 a b c ⟨12,9,0⟩) case4Inverse69) (
  Nat.add (scale (mul3 a b c ⟨14,9,0⟩) case4Inverse70) (
  Nat.add (scale (mul3 a b c ⟨16,9,0⟩) case4Inverse71) (
  Nat.add (scale (mul3 a b c ⟨18,9,0⟩) case4Inverse72) (
  Nat.add (scale (mul3 a b c ⟨20,9,0⟩) case4Inverse73) (
  Nat.add (scale (mul3 a b c ⟨22,9,0⟩) case4Inverse74) (
  Nat.add (scale (mul3 a b c ⟨0,11,0⟩) case4Inverse75) (
  Nat.add (scale (mul3 a b c ⟨2,11,0⟩) case4Inverse76) (
  Nat.add (scale (mul3 a b c ⟨4,11,0⟩) case4Inverse77) (
  Nat.add (scale (mul3 a b c ⟨6,11,0⟩) case4Inverse78) (
  Nat.add (scale (mul3 a b c ⟨8,11,0⟩) case4Inverse79) (
  Nat.add (scale (mul3 a b c ⟨10,11,0⟩) case4Inverse80) (
  Nat.add (scale (mul3 a b c ⟨12,11,0⟩) case4Inverse81) (
  Nat.add (scale (mul3 a b c ⟨14,11,0⟩) case4Inverse82) (
  Nat.add (scale (mul3 a b c ⟨16,11,0⟩) case4Inverse83) (
  Nat.add (scale (mul3 a b c ⟨18,11,0⟩) case4Inverse84) (
  Nat.add (scale (mul3 a b c ⟨0,13,0⟩) case4Inverse85) (
  Nat.add (scale (mul3 a b c ⟨2,13,0⟩) case4Inverse86) (
  Nat.add (scale (mul3 a b c ⟨4,13,0⟩) case4Inverse87) (
  Nat.add (scale (mul3 a b c ⟨6,13,0⟩) case4Inverse88) (
  Nat.add (scale (mul3 a b c ⟨8,13,0⟩) case4Inverse89) (
  Nat.add (scale (mul3 a b c ⟨10,13,0⟩) case4Inverse90) (
  Nat.add (scale (mul3 a b c ⟨12,13,0⟩) case4Inverse91) (
  Nat.add (scale (mul3 a b c ⟨14,13,0⟩) case4Inverse92) (
  Nat.add (scale (mul3 a b c ⟨0,15,0⟩) case4Inverse93) (
  Nat.add (scale (mul3 a b c ⟨2,15,0⟩) case4Inverse94) (
  Nat.add (scale (mul3 a b c ⟨4,15,0⟩) case4Inverse95) (
    case4Dot96 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case4Dot0 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨0,1,0⟩) case4Inverse0) (
  Nat.add (scale (mul3 a b c ⟨2,1,0⟩) case4Inverse1) (
  Nat.add (scale (mul3 a b c ⟨4,1,0⟩) case4Inverse2) (
  Nat.add (scale (mul3 a b c ⟨6,1,0⟩) case4Inverse3) (
  Nat.add (scale (mul3 a b c ⟨8,1,0⟩) case4Inverse4) (
  Nat.add (scale (mul3 a b c ⟨10,1,0⟩) case4Inverse5) (
  Nat.add (scale (mul3 a b c ⟨12,1,0⟩) case4Inverse6) (
  Nat.add (scale (mul3 a b c ⟨14,1,0⟩) case4Inverse7) (
  Nat.add (scale (mul3 a b c ⟨16,1,0⟩) case4Inverse8) (
  Nat.add (scale (mul3 a b c ⟨18,1,0⟩) case4Inverse9) (
  Nat.add (scale (mul3 a b c ⟨20,1,0⟩) case4Inverse10) (
  Nat.add (scale (mul3 a b c ⟨22,1,0⟩) case4Inverse11) (
  Nat.add (scale (mul3 a b c ⟨24,1,0⟩) case4Inverse12) (
  Nat.add (scale (mul3 a b c ⟨26,1,0⟩) case4Inverse13) (
  Nat.add (scale (mul3 a b c ⟨28,1,0⟩) case4Inverse14) (
  Nat.add (scale (mul3 a b c ⟨30,1,0⟩) case4Inverse15) (
  Nat.add (scale (mul3 a b c ⟨32,1,0⟩) case4Inverse16) (
  Nat.add (scale (mul3 a b c ⟨34,1,0⟩) case4Inverse17) (
  Nat.add (scale (mul3 a b c ⟨0,3,0⟩) case4Inverse18) (
  Nat.add (scale (mul3 a b c ⟨2,3,0⟩) case4Inverse19) (
  Nat.add (scale (mul3 a b c ⟨4,3,0⟩) case4Inverse20) (
  Nat.add (scale (mul3 a b c ⟨6,3,0⟩) case4Inverse21) (
  Nat.add (scale (mul3 a b c ⟨8,3,0⟩) case4Inverse22) (
  Nat.add (scale (mul3 a b c ⟨10,3,0⟩) case4Inverse23) (
  Nat.add (scale (mul3 a b c ⟨12,3,0⟩) case4Inverse24) (
  Nat.add (scale (mul3 a b c ⟨14,3,0⟩) case4Inverse25) (
  Nat.add (scale (mul3 a b c ⟨16,3,0⟩) case4Inverse26) (
  Nat.add (scale (mul3 a b c ⟨18,3,0⟩) case4Inverse27) (
  Nat.add (scale (mul3 a b c ⟨20,3,0⟩) case4Inverse28) (
  Nat.add (scale (mul3 a b c ⟨22,3,0⟩) case4Inverse29) (
  Nat.add (scale (mul3 a b c ⟨24,3,0⟩) case4Inverse30) (
  Nat.add (scale (mul3 a b c ⟨26,3,0⟩) case4Inverse31) (
  Nat.add (scale (mul3 a b c ⟨28,3,0⟩) case4Inverse32) (
  Nat.add (scale (mul3 a b c ⟨30,3,0⟩) case4Inverse33) (
  Nat.add (scale (mul3 a b c ⟨32,3,0⟩) case4Inverse34) (
  Nat.add (scale (mul3 a b c ⟨0,5,0⟩) case4Inverse35) (
  Nat.add (scale (mul3 a b c ⟨2,5,0⟩) case4Inverse36) (
  Nat.add (scale (mul3 a b c ⟨4,5,0⟩) case4Inverse37) (
  Nat.add (scale (mul3 a b c ⟨6,5,0⟩) case4Inverse38) (
  Nat.add (scale (mul3 a b c ⟨8,5,0⟩) case4Inverse39) (
  Nat.add (scale (mul3 a b c ⟨10,5,0⟩) case4Inverse40) (
  Nat.add (scale (mul3 a b c ⟨12,5,0⟩) case4Inverse41) (
  Nat.add (scale (mul3 a b c ⟨14,5,0⟩) case4Inverse42) (
  Nat.add (scale (mul3 a b c ⟨16,5,0⟩) case4Inverse43) (
  Nat.add (scale (mul3 a b c ⟨18,5,0⟩) case4Inverse44) (
  Nat.add (scale (mul3 a b c ⟨20,5,0⟩) case4Inverse45) (
  Nat.add (scale (mul3 a b c ⟨22,5,0⟩) case4Inverse46) (
  Nat.add (scale (mul3 a b c ⟨24,5,0⟩) case4Inverse47) (
    case4Dot48 a b c))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem case4Dot_eq (a b c : ℕ) :
    dot a b c case4PivLow case4NPacked = case4Dot0 a b c := by rfl

theorem case4PivFits : case4PivLow.all fits = true := by decide +kernel

theorem case4InverseBounds : case4NPacked.all (bound 1664) = true := by decide +kernel

theorem case4Product {i : ℕ} {r : RowSpec53}
    (he : product 1664 i (case4Dot0 (table 64 (U r)) (table 32 (V 8 r)) (table 32 (S 22 r))) = true) :
    checkLimbsB 32 4294967296 1009 1664 i 0
      (spComb 0 (case4PivLow.map (entryMod53 1009 22 8 r)) case4NPacked) = true := by
  apply product_dot case4PivFits
  rwa [case4Dot_eq]


open Packed53

theorem case4BatchSplit {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

theorem case4ProductAt {start len : ℕ} {ys : List RowSpec53}
    (h : (case4Rows.drop start).take len = ys)
    (j : ℕ) (hj : j < len) (r : RowSpec53)
    (hr : ys.getD j ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩ = r)
    {a b e : ℕ}
    (hu : table 64 (U r) = a)
    (hv : table 32 (V 8 r) = b)
    (hs : table 32 (S 22 r) = e)
    (he : product 1664 (start + j) (case4Dot0 a b e) = true) :
    checkLimbsB 32 4294967296 1009 1664 (start + j) 0
      (spComb 0 (case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD (start + j) ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))) case4NPacked) = true := by
  apply case4Product
  rw [← h, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj, List.getElem?_drop,
      ← List.getD_eq_getElem?_getD] at hr
  rw [hr, hu, hv, hs]
  exact he

set_option maxRecDepth 5000 in
theorem case4Segment0 : (case4Rows.drop 0).take 160 = case4Rows_p0 := by rfl
set_option maxRecDepth 5000 in
theorem case4Segment1 : (case4Rows.drop 160).take 160 = case4Rows_p1 := by rfl
set_option maxRecDepth 5000 in
theorem case4Segment2 : (case4Rows.drop 320).take 160 = case4Rows_p2 := by rfl
set_option maxRecDepth 5000 in
theorem case4Segment3 : (case4Rows.drop 480).take 160 = case4Rows_p3 := by rfl
set_option maxRecDepth 5000 in
theorem case4Segment4 : (case4Rows.drop 640).take 160 = case4Rows_p4 := by rfl
set_option maxRecDepth 5000 in
theorem case4Segment5 : (case4Rows.drop 800).take 160 = case4Rows_p5 := by rfl
set_option maxRecDepth 5000 in
theorem case4Segment6 : (case4Rows.drop 960).take 160 = case4Rows_p6 := by rfl
set_option maxRecDepth 5000 in
theorem case4Segment7 : (case4Rows.drop 1120).take 160 = case4Rows_p7 := by rfl
set_option maxRecDepth 5000 in
theorem case4Segment8 : (case4Rows.drop 1280).take 160 = case4Rows_p8 := by rfl
set_option maxRecDepth 5000 in
theorem case4Segment9 : (case4Rows.drop 1440).take 160 = case4Rows_p9 := by rfl
set_option maxRecDepth 5000 in
theorem case4Segment10 : (case4Rows.drop 1600).take 64 = case4Rows_p10 := by rfl
theorem case4Factor0_0 : table 64 (U ⟨0, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x1 := by decide +kernel
theorem case4Factor1_0 : table 32 (V 8 ⟨0, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x401 := by decide +kernel
theorem case4Factor2_0 : table 32 (S 22 ⟨0, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x1 := by decide +kernel
theorem case4Factor2_1 : table 32 (S 22 ⟨0, 0, 0, false, 0, 0, 0, 1, 1⟩) = 0x400 := by decide +kernel
theorem case4Factor2_2 : table 32 (S 22 ⟨0, 0, 0, false, 0, 0, 0, 1, 2⟩) = 0x100000 := by decide +kernel
theorem case4Factor2_3 : table 32 (S 22 ⟨0, 0, 0, false, 0, 0, 0, 1, 3⟩) = 0x40000000 := by decide +kernel
theorem case4Factor2_4 : table 32 (S 22 ⟨0, 0, 0, false, 0, 0, 0, 1, 4⟩) = 0x10000000000 := by decide +kernel
theorem case4Factor2_5 : table 32 (S 22 ⟨0, 0, 0, false, 0, 0, 0, 1, 5⟩) = 0x4000000000000 := by decide +kernel
theorem case4Factor2_6 : table 32 (S 22 ⟨0, 0, 0, false, 0, 0, 0, 1, 6⟩) = 0x1000000000000000 := by decide +kernel
theorem case4Factor2_7 : table 32 (S 22 ⟨0, 0, 0, false, 0, 0, 0, 1, 7⟩) = 0x400000000000000000 := by decide +kernel
theorem case4Factor2_8 : table 32 (S 22 ⟨0, 0, 0, false, 0, 0, 0, 1, 8⟩) = 0x100000000000000000000 := by decide +kernel
theorem case4Factor2_9 : table 32 (S 22 ⟨0, 0, 0, false, 0, 0, 0, 1, 9⟩) = 0x40000000000000000000000 := by decide +kernel
theorem case4Factor2_10 : table 32 (S 22 ⟨0, 0, 0, false, 0, 0, 0, 1, 10⟩) = 0x10000000000000000000000000 := by decide +kernel
theorem case4Factor2_11 : table 32 (S 22 ⟨0, 0, 0, false, 0, 0, 0, 1, 11⟩) = 0x4000000000000000000000000000 := by decide +kernel
theorem case4Factor2_12 : table 32 (S 22 ⟨0, 0, 0, false, 0, 0, 0, 1, 12⟩) = 0x1000000000000000000000000000000 := by decide +kernel
theorem case4Factor2_13 : table 32 (S 22 ⟨0, 0, 0, false, 0, 0, 0, 1, 13⟩) = 0x400000000000000000000000000000000 := by decide +kernel
theorem case4Factor2_14 : table 32 (S 22 ⟨0, 0, 0, false, 0, 0, 0, 1, 14⟩) = 0x100000000000000000000000000000000000 := by decide +kernel
theorem case4Factor2_15 : table 32 (S 22 ⟨0, 0, 0, false, 0, 0, 0, 1, 15⟩) = 0x40000000000000000000000000000000000000 := by decide +kernel
theorem case4Factor2_16 : table 32 (S 22 ⟨0, 0, 0, false, 0, 0, 0, 1, 16⟩) = 0x10000000000000000000000000000000000000000 := by decide +kernel
theorem case4Factor2_17 : table 32 (S 22 ⟨0, 0, 0, false, 0, 0, 0, 1, 17⟩) = 0x4000000000000000000000000000000000000000000 := by decide +kernel
theorem case4Factor2_18 : table 32 (S 22 ⟨0, 0, 0, false, 0, 0, 0, 1, 18⟩) = 0x1000000000000000000000000000000000000000000000 := by decide +kernel
theorem case4Factor2_19 : table 32 (S 22 ⟨0, 0, 0, false, 0, 0, 0, 1, 19⟩) = 0x400000000000000000000000000000000000000000000000 := by decide +kernel
theorem case4Factor2_20 : table 32 (S 22 ⟨0, 0, 0, false, 0, 0, 0, 1, 20⟩) = 0x100000000000000000000000000000000000000000000000000 := by decide +kernel
theorem case4Factor2_21 : table 32 (S 22 ⟨0, 0, 0, false, 0, 0, 0, 1, 21⟩) = 0x40000000000000000000000000000000000000000000000000000 := by decide +kernel
theorem case4Factor2_22 : table 32 (S 22 ⟨0, 0, 0, false, 0, 0, 0, 1, 22⟩) = 0x10000000000000000000000000000000000000000000000000000000 := by decide +kernel
theorem case4Factor1_23 : table 32 (V 8 ⟨0, 0, 1, false, 1, 1, -16, 1, 0⟩) = 0x100402008 := by decide +kernel
theorem case4Factor2_23 : table 32 (S 22 ⟨0, 0, 1, false, 1, 1, -16, 1, 0⟩) = 0xdaa40f36f762a5ed36ffe08465d96329dafe5d80f65fa95d9438cafe9d7fe6a3dc43c0ed500f8401 := by decide +kernel
theorem case4Factor2_24 : table 32 (S 22 ⟨0, 0, 1, false, 1, 1, -16, 1, 1⟩) = 0xaffaacdbae36b0d0116b9649c621391d58e76a7183d3a33ec2e510d69139f629cbf301c03d100400 := by decide +kernel
theorem case4Factor2_25 : table 32 (S 22 ⟨0, 0, 1, false, 1, 1, -16, 1, 2⟩) = 0x674de87819ef834fb895c4514bf0a1bc8e6c10b4545b88a5c3f3c52e238d501126660ff040100000 := by decide +kernel
theorem case4Factor2_26 : table 32 (S 22 ⟨0, 0, 1, false, 1, 1, -16, 1, 3⟩) = 0x4517790a15753d78e4e218b7e1d93ec425402dc42db83987699f693b16054bf3287bb10040000000 := by decide +kernel
theorem case4Factor2_27 : table 32 (S 22 ⟨0, 0, 1, false, 1, 1, -16, 1, 4⟩) = 0x9f12b924f9524a7e324c962892737dcb62ae42d81726a8df8689d03e3e5ee7f2de84010000000000 := by decide +kernel
theorem case4Factor2_28 : table 32 (S 22 ⟨0, 0, 1, false, 1, 1, -16, 1, 5⟩) = 0xa0de39f4e4af11ae6b5e5a851500e1485caa4ebad34af846cd5c32dde6a452f91004000000000000 := by decide +kernel
theorem case4Factor2_29 : table 32 (S 22 ⟨0, 0, 1, false, 1, 1, -16, 1, 6⟩) = 0xf589e1764041278e15b7cbf4546e731a7c84a38cebb820a2e0f6b2901469e0401000000000000000 := by decide +kernel
theorem case4Factor2_30 : table 32 (S 22 ⟨0, 0, 1, false, 1, 1, -16, 1, 7⟩) = 0xf733f1401fb12f0afde8931c9da12c2c6690afe89cc507d989f5f6821f7100400000000000000000 := by decide +kernel
theorem case4Factor2_31 : table 32 (S 22 ⟨0, 0, 1, false, 1, 1, -16, 1, 8⟩) = 0x10d2cb9dcc82207812f36bd7c46fb31395d1acf525976023ca2f9a5d840100000000000000000000 := by decide +kernel
theorem case4Factor2_32 : table 32 (S 22 ⟨0, 0, 1, false, 1, 2, -32, 1, 0⟩) = 0xdda9ac7dc0f8e38b8e40f7dbac98a41e518bb163931683c418bd25f718aff315cda0e18440ff4401 := by decide +kernel
theorem case4Factor2_33 : table 32 (S 22 ⟨0, 0, 1, false, 2, 1, -8, 1, 0⟩) = 0xc4d18f3a7b4ad55931afcf60fcc418fba77c919471abc6844a3cd5c7363d8bf2d8443c7c440fa401 := by decide +kernel
theorem case4Factor2_34 : table 32 (S 22 ⟨0, 0, 1, false, 2, 1, -8, 1, 1⟩) = 0x983c83f52c1f899ab6d5037357e3b5de95acb8c966b19f0b82c863e1c1b4a18934b3d3303e100400 := by decide +kernel
theorem case4Factor2_35 : table 32 (S 22 ⟨0, 0, 1, false, 2, 1, -8, 1, 2⟩) = 0xdbb004eaf38a3417989cd85f35ef3c4110730cfd63aa8c630220a30ee63602b84e9980f640100000 := by decide +kernel
theorem case4Factor2_36 : table 32 (S 22 ⟨0, 0, 1, false, 2, 1, -8, 1, 3⟩) = 0xda471e306b6c8b048f621f9a9bbd84f84a1be5b95d69da1a08b11e6ac56b14b5ba03d10040000000 := by decide +kernel
theorem case4Factor2_37 : table 32 (S 22 ⟨0, 0, 1, true, 1, 1, 8, 1, 0⟩) = 0x3791808e7bb1955695af2d20f3001800e77335948aebc9404abf95c8923d70b2d7803c8004002001 := by decide +kernel
theorem case4Factor2_38 : table 32 (S 22 ⟨0, 0, 1, true, 1, 1, 8, 1, 1⟩) = 0x980293f6c51fb58ab51c034bc7e03cdea97cbb28668d8f086fc85b31c23da1b5e4b01e3001000400 := by decide +kernel
theorem case4Factor2_39 : table 32 (S 22 ⟨0, 0, 1, true, 1, 1, 8, 1, 2⟩) = 0x20f00adef37274182c9c241f39db3cbb507cb8fd98ea836702dbe300e236f9f8412d800600100000 := by decide +kernel
theorem case4Factor2_40 : table 32 (S 22 ⟨0, 0, 1, true, 1, 1, 8, 1, 3⟩) = 0xda780e33866cb4148c8f1fa48bbe6df8750be6385d554a19e9b120bac68614896a00200040000000 := by decide +kernel
theorem case4Factor2_41 : table 32 (S 22 ⟨0, 0, 1, true, 1, 1, 8, 1, 4⟩) = 0xdeaf4f780bcf97a226f452e57f7ba1fa786631e3428f35206a2c4d1ed4a4bffc00a0010000000000 := by decide +kernel
theorem case4Factor1_42 : table 32 (V 8 ⟨0, 0, 2, false, 1, 1, -16, 1, 0⟩) = 0x40100701c0701c := by decide +kernel
theorem case4Factor2_56 : table 32 (S 22 ⟨0, 0, 2, true, 1, 1, 8, 1, 5⟩) = 0xd577fd9e643846bbc57a21140a87d1fb80dd0c2cb6539dc4df40b797c5a453c30004000000000000 := by decide +kernel
theorem case4Factor2_57 : table 32 (S 22 ⟨0, 0, 2, true, 2, 1, 4, 1, 0⟩) = 0x18018019fa9dd9a97d941970eaf0af4a04a82d7f5705744a3de10e1cb7c03c03c03d001001001001 := by decide +kernel
theorem case4Factor1_58 : table 32 (V 8 ⟨0, 0, 3, false, 1, 1, -16, 1, 0⟩) = 0x1004018060150540e038 := by decide +kernel
theorem case4Factor2_69 : table 32 (S 22 ⟨0, 0, 3, true, 1, 1, 8, 1, 6⟩) = 0x6913feb029f68ec8da108ab12e07e7dc9e7737a7459764ee04c55ec9db0f0e001000000000000000 := by decide +kernel
theorem case4Factor2_71 : table 32 (S 22 ⟨0, 0, 3, true, 2, 1, 4, 1, 1⟩) = 0xba0b489203f528702996d0509a236b6354d7260b4a32960ac67243a8e38f6905a43d000c00800400 := by decide +kernel
theorem case4Factor1_72 : table 32 (V 8 ⟨0, 0, 4, false, 1, 1, -16, 1, 0⟩) = 0x40100501403c0f02308c11846 := by decide +kernel
theorem case4Factor2_82 : table 32 (S 22 ⟨0, 0, 4, true, 1, 1, 8, 1, 7⟩) = 0xad1a94eb959bb25271caf9691f4df6726f1874cb5c676a7b089d7844784000400000000000000000 := by decide +kernel
theorem case4Factor2_85 : table 32 (S 22 ⟨0, 0, 4, true, 2, 1, 4, 1, 2⟩) = 0xc1094e365b2788207b938344198fafa044de495e81aac90ed44ff368e29f4ef2da00600300100000 := by decide +kernel
theorem case4Factor1_86 : table 32 (V 8 ⟨0, 0, 5, false, 1, 1, -16, 1, 0⟩) = 0x3c0f03c0fa0280501402308c0e038 := by decide +kernel
theorem case4Factor2_95 : table 32 (S 22 ⟨0, 0, 5, true, 1, 1, 8, 1, 8⟩) = 0xbf2a12ac9fce5fb2abcdfb9a68c67e647c50d6e2e869c3f1b7b775e1200100000000000000000000 := by decide +kernel
theorem case4Factor2_96 : table 32 (S 22 ⟨0, 0, 5, true, 1, 2, 16, 1, 0⟩) = 0x21e40092f799e5e292ff1bc469ed63d29af16980061fa66994c38af1297f15e3d387c00f10004001 := by decide +kernel
theorem case4Factor2_100 : table 32 (S 22 ⟨0, 0, 5, true, 2, 1, 4, 1, 3⟩) = 0x2e009c4322285048c8a428b0d88f8ece1b79f848626acc3d0bf9224fb348de10f280100040000000 := by decide +kernel
theorem case4Factor1_101 : table 32 (V 8 ⟨0, 0, 6, true, 1, 1, 8, 1, 0⟩) = 0xf03c0b42d83e0fa02803c0f0150540701c := by decide +kernel
theorem case4Factor2_110 : table 32 (S 22 ⟨0, 0, 6, true, 1, 1, 8, 1, 9⟩) = 0x2f23a2c3758017be37e99d81acc30bc906a60452c258882a817b4500040000000000000000000000 := by decide +kernel
theorem case4Factor2_112 : table 32 (S 22 ⟨0, 0, 6, true, 1, 2, 16, 1, 1⟩) = 0xafc47cd843368e40128696755622b81d6637698083eb733d2fe52e4692b8f6155bf0f0c002000400 := by decide +kernel
theorem case4Factor2_113 : table 32 (S 22 ⟨0, 0, 6, true, 1, 2, 16, 1, 2⟩) = 0x950de74c190cc3400c95381143d4a13fce63b4b4a81b8721c3088521a78dac5129620f0c00100000 := by decide +kernel
theorem case4Factor2_118 : table 32 (S 22 ⟨0, 0, 6, true, 2, 1, 4, 1, 4⟩) = 0x50b4342476baa72043ccb0de63b454ce3554ca3388cda1bfca7c9ecdc6ff378f0050010000000000 := by decide +kernel
theorem case4Factor1_119 : table 32 (V 8 ⟨0, 0, 7, false, 0, 0, 0, 1, 0⟩) = 0x3c0f01e0780b42d03c0f50140180600701c02008 := by decide +kernel
theorem case4Factor1_142 : table 32 (V 8 ⟨0, 0, 8, false, 0, 0, 0, 1, 0⟩) = 0xf03c03c0f00f03c03c0f4010010040040100100400401 := by decide +kernel
theorem case4Factor0_165 : table 64 (U ⟨0, 2, 0, false, 1, 1, -16, 1, 0⟩) = 0x100000 := by decide +kernel
theorem case4Factor2_175 : table 32 (S 22 ⟨0, 2, 0, false, 1, 2, -32, 1, 1⟩) = 0x74afbdd2693242b44a41132436859244d5bf794758d5b4e3e89bdf88dac9688bb1d0620b7b100400 := by decide +kernel
theorem case4Factor2_176 : table 32 (S 22 ⟨0, 2, 0, false, 1, 2, -32, 1, 2⟩) = 0x37c8f5cb1c13217a3b90192272e6dcc1b4640736140a66fac7bcb2caba972595c3d45ae440100000 := by decide +kernel
theorem case4Factor2_259 : table 32 (S 22 ⟨0, 2, 8, true, 1, 2, 16, 1, 3⟩) = 0x4527a909dc7501a8e70f188731dab3c419d02e2d2d86e984889f55eb15ec4bcbf878400040000000 := by decide +kernel
theorem case4Factor2_260 : table 32 (S 22 ⟨0, 2, 8, true, 1, 2, 16, 1, 4⟩) = 0x5d52b6a0f9aa0a71964c66689d577d3122a186d8e566a6eb867290318a5e14b2d140010000000000 := by decide +kernel
theorem case4Factor0_264 : table 64 (U ⟨0, 4, 0, false, 1, 1, -16, 1, 0⟩) = 0x10000000000 := by decide +kernel
theorem case4Factor0_321 : table 64 (U ⟨0, 6, 0, false, 1, 1, -16, 1, 0⟩) = 0x1000000000000000 := by decide +kernel
theorem case4Factor0_352 : table 64 (U ⟨0, 8, 0, false, 1, 1, -16, 1, 0⟩) = 0x100000000000000000000 := by decide +kernel
theorem case4Factor0_366 : table 64 (U ⟨0, 10, 0, false, 1, 1, -16, 1, 0⟩) = 0x10000000000000000000000000 := by decide +kernel
theorem case4Factor0_370 : table 64 (U ⟨1, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 := by decide +kernel
theorem case4Factor2_393 : table 32 (S 22 ⟨1, 0, 1, false, 1, 1, 24, 1, 0⟩) = 0x3cba71467a99d942e52e6c7d9fc02a3f9af0f1fbe21766d35b3daff12ba05dd8a97738b0e4006001 := by decide +kernel
theorem case4Factor2_394 : table 32 (S 22 ⟨1, 0, 1, false, 1, 1, 24, 1, 1⟩) = 0xb759c38043ccb0679d2e727dbdc8231d44788d528d432113a65b6e4463d6b925b1532ab3c3000400 := by decide +kernel
theorem case4Factor2_395 : table 32 (S 22 ⟨1, 0, 1, false, 1, 1, 24, 1, 2⟩) = 0x5314d74d6159d15bb1b7bd26dda0a12ab77d5de45dddc044ac089875ffae954fc01dad1200100000 := by decide +kernel
theorem case4Factor2_396 : table 32 (S 22 ⟨1, 0, 1, false, 1, 1, 24, 1, 3⟩) = 0x67a7a0c69476efd49febb56a51db1de34550d3df5aaf066488be65cca2479300eb2c600040000000 := by decide +kernel
theorem case4Factor2_397 : table 32 (S 22 ⟨1, 0, 1, false, 1, 1, 24, 1, 4⟩) = 0x5d768bb52a5cd9474d3a1b689e25fda40ea6b1b7c8b9f6e909a30028aca7846381e0010000000000 := by decide +kernel
theorem case4Factor2_398 : table 32 (S 22 ⟨1, 0, 1, false, 1, 1, 24, 1, 5⟩) = 0xbf5ca1ca99c072e8c6d55abbbe7e5e1494a143b8bef42ac56266065e28f1f9490004000000000000 := by decide +kernel
theorem case4Factor2_399 : table 32 (S 22 ⟨1, 0, 1, false, 1, 1, 24, 1, 6⟩) = 0x323a04f829f19d289b7c897419fb2090f055d6110fa7bff30045f5d8be12a001000000000000000 := by decide +kernel
theorem case4Factor2_400 : table 32 (S 22 ⟨1, 0, 1, false, 1, 1, 24, 1, 7⟩) = 0x36a926560e9237aafc0be9a64cd0f736f728e40968a0d12b7e7cc548b0c000400000000000000000 := by decide +kernel
theorem case4Factor2_401 : table 32 (S 22 ⟨1, 0, 1, false, 1, 1, 24, 1, 8⟩) = 0xc42fa2341a39607a67103d8ed4382b52413e1b4497a7aae0f49b2b73600100000000000000000000 := by decide +kernel
theorem case4Factor2_402 : table 32 (S 22 ⟨1, 0, 1, false, 1, 2, 48, 1, 0⟩) = 0xea9e2f46a003acb1e1fb712568bd7150d182b97e0cbc8d74514f5968adc5907e82f44398d1e0c001 := by decide +kernel
theorem case4Factor2_403 : table 32 (S 22 ⟨1, 0, 1, false, 2, 1, 12, 1, 0⟩) = 0x3c7b152dc0b1b8412efb792c9a20367f67776674b5689f4df634a0a8917e321619aa2cb3c9003001 := by decide +kernel
theorem case4Factor2_404 : table 32 (S 22 ⟨1, 0, 1, false, 2, 1, 12, 1, 1⟩) = 0x8b51dd2c5153ade46053fc821f45ade9ba929f5a3a4d761f6ae5b366e4f716a9beb5a6c01800400 := by decide +kernel
theorem case4Factor2_405 : table 32 (S 22 ⟨1, 0, 1, false, 2, 1, 12, 1, 2⟩) = 0x88c8fadca716f02e44217996eec73c28ce5b5cbbdd9153b092dbc2522723d990c1ff600900100000 := by decide +kernel
theorem case4Factor2_406 : table 32 (S 22 ⟨1, 0, 1, false, 2, 1, 12, 1, 3⟩) = 0xc978043601db0b144f5dc536cbbd9e1a54660d615e2fdf25e97631961d2e484fe6bc300040000000 := by decide +kernel
theorem case4Factor2_407 : table 32 (S 22 ⟨1, 0, 1, true, 1, 1, -12, 1, 0⟩) = 0xc03b1a99c04af84e9afb836c95a4367d2778627447289079f6c7e0a7357eca56161e2c48890f9401 := by decide +kernel
theorem case4Factor2_408 : table 32 (S 22 ⟨1, 0, 1, true, 1, 1, -12, 1, 1⟩) = 0x88a0dd12c15044e45ec3ff6f1f797dea37929fca39a4761fbae63e66da271548be8976c3d900400 := by decide +kernel
theorem case4Factor2_409 : table 32 (S 22 ⟨1, 0, 1, true, 1, 1, -12, 1, 2⟩) = 0x7388f4e8a7e5b021802182d6e1033cd38e5468bb1ed15c149220825da32322d0cdcb60f340100000 := by decide +kernel
theorem case4Factor2_410 : table 32 (S 22 ⟨1, 0, 1, true, 1, 1, -12, 1, 3⟩) = 0xc9471435f0db34044c94c5085bbe531a6ab60e905e0f4f2608760d861ec3486f36bfc10040000000 := by decide +kernel
theorem case4Factor2_411 : table 32 (S 22 ⟨1, 0, 1, true, 1, 1, -12, 1, 4⟩) = 0x1ddf88e44e8ed12e76b4022575760df38e4c09efe4f65aa597949d9d0a420f08eed4010000000000 := by decide +kernel
theorem case4Factor2_426 : table 32 (S 22 ⟨1, 0, 2, true, 1, 1, -12, 1, 5⟩) = 0xe2583d630810f066c5ba2107b2ef65416f2a8b8e936b83ec0d9f6936cc60fbba9004000000000000 := by decide +kernel
theorem case4Factor2_427 : table 32 (S 22 ⟨1, 0, 2, true, 2, 1, -6, 1, 0⟩) = 0x82c517aef75ebb280ef3b2c31282868d44a513bb025f7bd42afab4a312808d8f24a11fc6424fac01 := by decide +kernel
theorem case4Factor2_439 : table 32 (S 22 ⟨1, 0, 3, true, 1, 1, -12, 1, 6⟩) = 0x798f40ce897221328210f400d81f66b080438382b6f9ad950907ed5243ede7401000000000000000 := by decide +kernel
theorem case4Factor2_441 : table 32 (S 22 ⟨1, 0, 3, true, 2, 1, -6, 1, 1⟩) = 0x7b65ccd9ee4f511b24071d9ed704c96371316c90789fc88b9d2d7b7b2decab6ff6a8911b3e500400 := by decide +kernel
theorem case4Factor2_452 : table 32 (S 22 ⟨1, 0, 4, true, 1, 1, -12, 1, 7⟩) = 0x7e28beff2fdfd322701f52dde9436026e404cf263dad957396d4dee22f9100400000000000000000 := by decide +kernel
theorem case4Factor2_455 : table 32 (S 22 ⟨1, 0, 4, true, 2, 1, -6, 1, 2⟩) = 0x464de19192268bc941971e387957afe5b3335f3dc3f1b73c4daca24312d22890dd8cd8f7c0100000 := by decide +kernel
theorem case4Factor2_465 : table 32 (S 22 ⟨1, 0, 5, true, 1, 1, -12, 1, 8⟩) = 0xdcd3d8ba62451fb37fe11c66b3eb7c59fafef1ec79261b7f046adaae140100000000000000000000 := by decide +kernel
theorem case4Factor2_466 : table 32 (S 22 ⟨1, 0, 5, true, 1, 2, -24, 1, 0⟩) = 0xbffa7e827a62994ce12e903d90042abcdafed5fb1a5768f75bbeeffe9fa09e98a653384ba40f6401 := by decide +kernel
theorem case4Factor2_470 : table 32 (S 22 ⟨1, 0, 5, true, 2, 1, -6, 1, 3⟩) = 0x453e8d6c5caada6af7c0d955688c4223919f988ced1dfa7ae6a613d251b0f12d55a3d90040000000 := by decide +kernel
theorem case4Factor2_480 : table 32 (S 22 ⟨1, 0, 6, true, 1, 1, -12, 1, 9⟩) = 0x30f53630ba801a4653ceab5f3b800d317879459c01b27face9d67790040000000000000000000000 := by decide +kernel
theorem case4Factor2_482 : table 32 (S 22 ⟨1, 0, 6, true, 1, 2, -24, 1, 1⟩) = 0xb7655383aecc8eb79ec372416dcbce1d7aa88e9f8d7bf1104b5b50d4601bb9196150c7b3fc100400 := by decide +kernel
theorem case4Factor2_483 : table 32 (S 22 ⟨1, 0, 6, true, 1, 2, -24, 1, 2⟩) = 0xa954d87961a2915415b73f66d224a1d1f77269e49e9dcf80acf3d879cbae670fcfa9adea40100000 := by decide +kernel
theorem case4Factor2_488 : table 32 (S 22 ⟨1, 0, 6, true, 2, 1, -6, 1, 4⟩) = 0xabf7da6ee951810eeca9715e6d4ec6909c794efd85d47e0bd71cd72f33978021cf4c010000000000 := by decide +kernel
theorem case4Factor0_535 : table 64 (U ⟨1, 1, 0, false, 1, 1, 24, 1, 0⟩) = 0xfafbe71ed0588ae9382a63f7d8763aabc289c667b1d31dd033d1e3e1c1d96f643b414323f3384c4aae8af7e4d153e1731f3682333ac4e84e0fe2c2698f69fc31682944b4780f700c0140200300400400 := by decide +kernel
theorem case4Factor2_544 : table 32 (S 22 ⟨1, 1, 0, false, 1, 1, 24, 1, 9⟩) = 0xebdd64d1088932060290eba94c166bea71b72ae56019ae449a644f00040000000000000000000000 := by decide +kernel
theorem case4Factor2_546 : table 32 (S 22 ⟨1, 1, 0, false, 1, 2, 48, 1, 1⟩) = 0xcc0314f5882185d8def69f4beab99644c696e32062bbb0b3096b9f90a644ec87d53daad686000400 := by decide +kernel
theorem case4Factor2_547 : table 32 (S 22 ⟨1, 1, 0, false, 1, 2, 48, 1, 2⟩) = 0x3fecf9ff63bbd3462a4529de338edc7b7a5ba87d971347fa323fccd942f5ebbed0e2c32400100000 := by decide +kernel
theorem case4Factor2_548 : table 32 (S 22 ⟨1, 1, 0, false, 1, 2, 48, 1, 3⟩) = 0xafd504d66bbcad421547a93e013e54d81b85d36384d6a1440b13e743f5ee51c70d28c00040000000 := by decide +kernel
theorem case4Factor2_638 : table 32 (S 22 ⟨1, 1, 7, true, 1, 2, -24, 1, 3⟩) = 0x679770c55d76cf449c06b554c1d8d4e379c0d0125a90166769be595ca1aa933e3b2f910040000000 := by decide +kernel
theorem case4Factor0_666 : table 64 (U ⟨1, 2, 0, false, 1, 1, 24, 1, 0⟩) = 0xe53dcc0e12163c62f049d39e1f4ec502dea6d79898498a0d283a54e1bf3cae2336aa2cb1fbb350452fa007f28ea62392e4bad2a046885d62e3fb02247b19f50bdee55a58f30fa80f0140180180100000 := by decide +kernel
theorem case4Factor2_761 : table 32 (S 22 ⟨1, 2, 8, true, 1, 2, -24, 1, 4⟩) = 0x9f3684112a9f9948793ae12891a1fd584ea915b733f9f8dd0959402718a778238de4010000000000 := by decide +kernel
theorem case4Factor0_765 : table 64 (U ⟨1, 3, 0, false, 1, 1, 24, 1, 0⟩) = 0x8e31f03aefd13b05ea91669d5bca0f40b7d3929706dba6503667e21364c74015f74dcc5eed1bdd59918234333013102876aae86c7a2d17edcbcbbe5e0e73e3fa81d9ce152f0f8c0a00a0080040000000 := by decide +kernel
theorem case4Factor0_839 : table 64 (U ⟨1, 4, 0, false, 1, 1, 24, 1, 0⟩) = 0x380d9979b0c9db4076b7a1c592b14786f404b944a366219e110e6fd44a1e23f8936d807ef869026c04fe9d9e14393e2b6e11ca431b12cfdf7590d4e493b79cda53d9d43fb46f4603c028010000000000 := by decide +kernel
theorem case4Factor0_896 : table 64 (U ⟨1, 5, 0, false, 1, 1, 24, 1, 0⟩) = 0xe5b579d65be2ee4d724bf4dbda049dccbea5780dac620b546283779cb087fb43269012412b00e2d7588b5a6042e83d09cc319d522c8221d0fe6f476fa2779869dc4cfe9fbdc01500c004000000000000 := by decide +kernel
theorem case4Factor0_938 : table 64 (U ⟨1, 6, 0, false, 1, 1, 24, 1, 0⟩) = 0x6470e917e689b9206ed9dd2d488abb6f4e2ecdd3e08b1b7f372567f68a86516821be27a2bde74f6fbfd254fe77592bb091f26de43629adc9b91f4431b1797ade66a494da807003801000000000000000 := by decide +kernel
theorem case4Factor0_969 : table 64 (U ⟨1, 7, 0, false, 1, 1, 24, 1, 0⟩) = 0xf6065c0586e8600bac0910cb0ce2370f5a63c988bd31a85968989ea092c0ad81a739cce4bcb3f0bfb44d67119f859a630560737b6459ad4f0ce1dc23a817dd50773afc02401000400000000000000000 := by decide +kernel
theorem case4Factor0_990 : table 64 (U ⟨1, 8, 0, false, 1, 1, 24, 1, 0⟩) = 0x6849e31d99bb66fecdd53260557f85693f05fdf4dc62401d48d90bd915bb5eea99984d1583ee4b62906ae1d75c28d7716d7673504fa3163b608b054f541e2ce3594dcb40480100000000000000000000 := by decide +kernel
theorem case4Factor0_1004 : table 64 (U ⟨1, 9, 0, false, 1, 1, 24, 1, 0⟩) = 0x185daa0a6dec4a19a242ad4585d6e9a6d4e783e70ed049de90e1d65e04e3e947ebf5582061acd5e272586a058b1d17723b7d363db7cb5f4e591d650574df1556ef370140040000000000000000000000 := by decide +kernel
theorem case4Factor0_1012 : table 64 (U ⟨1, 10, 0, false, 1, 1, 24, 1, 0⟩) = 0x2855cd7a71d4558da68c790c66874d1657ef01e5355e1e988b9cc879d2c1dff790fb64da8a82cb5932392a047b7f23bb3f9a586b418672a5482237b53c77143908058010000000000000000000000000 := by decide +kernel
theorem case4Factor0_1016 : table 64 (U ⟨1, 11, 8, true, 1, 1, -12, 1, 0⟩) = 0x55bee120e430ba685dbef798c7b9491e36ef22eac0c911b9ea6d28f8199bbffb46ed24b39138a759d05d06828b901fbe1def11cc28a5d46608bfc216a2f7e4e018004000000000000000000000000000 := by decide +kernel
theorem case4Factor0_1017 : table 64 (U ⟨2, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x8708747a4024024026f76ea6765a5ea40a40a6ff6f06f4604682a7b66d635574ab2daf5a05a83d8018018019fa9dd9a97d941970eaf0af4a04a82d7f5705744a3de10e1cb7c03c03c03d001001001001 := by decide +kernel
theorem case4Factor2_1040 : table 32 (S 22 ⟨2, 0, 1, false, 1, 1, -96, 1, 0⟩) = 0xf60f282fb7640a4b27a0a5d93af11f7ae67e31c5360fa97f38910245ebaeca9b10183f27487e4401 := by decide +kernel
theorem case4Factor2_1041 : table 32 (S 22 ⟨2, 0, 1, false, 1, 1, -96, 1, 1⟩) = 0x6de2b5406562178fab092f109f5ae3928c89f9adb4daa9bb8a632f1659aa010244ee746573100400 := by decide +kernel
theorem case4Factor2_1042 : table 32 (S 22 ⟨2, 0, 1, false, 1, 1, -96, 1, 2⟩) = 0x6becf01bb07f961fcee836c83032fdeeb91cee32a13ed31669880ce30101fbb18c72ab440100000 := by decide +kernel
theorem case4Factor2_1043 : table 32 (S 22 ⟨2, 0, 1, false, 1, 1, -96, 1, 3⟩) = 0x9b607e5fc22f9ac9f8a4bb98fa537f0aab27a380914ef339a60b1500c1502ec71556710040000000 := by decide +kernel
theorem case4Factor2_1044 : table 32 (S 22 ⟨2, 0, 1, false, 1, 1, -96, 1, 4⟩) = 0xb9d4e68141d9c6f041d00625be4cd2bccb2c3532a12d1d8c84e7078bd17670807844010000000000 := by decide +kernel
theorem case4Factor2_1045 : table 32 (S 22 ⟨2, 0, 1, false, 1, 1, -96, 1, 5⟩) = 0xd71dea2db6fad1d4b93d8abe7dcbea11d866cf522440688725421f7daed0cc5b1004000000000000 := by decide +kernel
theorem case4Factor2_1046 : table 32 (S 22 ⟨2, 0, 1, false, 1, 1, -96, 1, 6⟩) = 0xc50e418fd5c2a7c780c64a8cf7823d389280dad303e578de10bc87111ef154401000000000000000 := by decide +kernel
theorem case4Factor2_1047 : table 32 (S 22 ⟨2, 0, 1, false, 1, 1, -96, 1, 7⟩) = 0x48488df45548f968cd2d863a4b1ba65cd1bdeef3b0c7d652cc98aa6ce0f100400000000000000000 := by decide +kernel
theorem case4Factor2_1048 : table 32 (S 22 ⟨2, 0, 1, false, 1, 1, -96, 1, 8⟩) = 0x83e3e2da02cf0404da57275b7ab9a7888ef36595d86c3a4f93aa0152440100000000000000000000 := by decide +kernel
theorem case4Factor2_1049 : table 32 (S 22 ⟨2, 0, 1, false, 1, 2, -192, 1, 0⟩) = 0xbe9d5303f03de1ccc401be9d5303f03de1ccc401be9d5303f03de1ccc401be9d5303f03de1ccc401 := by decide +kernel
theorem case4Factor2_1050 : table 32 (S 22 ⟨2, 0, 1, false, 2, 1, -48, 1, 0⟩) = 0x11de2082a0f8ecbde5fb8b65670971ab918d0d7eeffc825051ad196719c56c3e8cd0436391ef0401 := by decide +kernel
theorem case4Factor2_1051 : table 32 (S 22 ⟨2, 0, 1, false, 2, 1, -48, 1, 1⟩) = 0xcc3c04f66921b948dcfb9f733aba5b44f886e0d1628360b0e86b9f80a5adecb7453e47d6b9100400 := by decide +kernel
theorem case4Factor2_1052 : table 32 (S 22 ⟨2, 0, 1, false, 2, 1, -48, 1, 2⟩) = 0xbcacf5cb634093499e45d29e3c3adc813a541c7d655347ce32bc8cd686f510fedee6c3d840100000 := by decide +kernel
theorem case4Factor2_1053 : table 32 (S 22 ⟨2, 0, 1, false, 2, 1, -48, 1, 3⟩) = 0xafea14d586bc91d216aaa901113d9dd82395d08e84e87147e613d7d3f60351f81d2b310040000000 := by decide +kernel
theorem case4Factor2_1058 : table 32 (S 22 ⟨2, 0, 1, true, 1, 1, 48, 1, 4⟩) = 0x92b24b00e9d4d6845814a4fab1991c12299e386ad5714480edb388097e8e310fe3c0010000000000 := by decide +kernel
theorem case4Factor2_1073 : table 32 (S 22 ⟨2, 0, 2, true, 1, 1, 48, 1, 5⟩) = 0xbacbcba946e9c2119152abcf7f7d207f4f9bf134568c9ccb94ddccd5cb97f0520004000000000000 := by decide +kernel
theorem case4Factor2_1086 : table 32 (S 22 ⟨2, 0, 3, true, 1, 1, 48, 1, 6⟩) = 0x9eebfe1fe8a34610feda1abaffc00f47112320fafbce34befd883b9dabb154001000000000000000 := by decide +kernel
theorem case4Factor2_1099 : table 32 (S 22 ⟨2, 0, 4, true, 1, 1, 48, 1, 7⟩) = 0xc9f4b3ee52398ea6f7aca208d0b57b05ce273e3c0da5eaf164e66a03398000400000000000000000 := by decide +kernel
theorem case4Factor2_1112 : table 32 (S 22 ⟨2, 0, 5, true, 1, 1, 48, 1, 8⟩) = 0x9aab1df325084b967fa706d781c232c551db1c6cdd0d812b6de72fa6c00100000000000000000000 := by decide +kernel
theorem case4Factor2_1113 : table 32 (S 22 ⟨2, 0, 5, true, 1, 2, 96, 1, 0⟩) = 0x64f279bb7984a44a3a0569934d51f81a67195c5c64fa64b386b4249dfae31db1fac3fd508718001 := by decide +kernel
theorem case4Factor2_1127 : table 32 (S 22 ⟨2, 0, 6, true, 1, 1, 48, 1, 9⟩) = 0x20e6bac1b78ad2e58c48101f2f3d98ea99d330025a003788df94de00040000000000000000000000 := by decide +kernel
theorem case4Factor2_1129 : table 32 (S 22 ⟨2, 0, 6, true, 1, 2, 96, 1, 1⟩) = 0x6ddc65438c62279fa8e82f2e8f590e92b299fa44b4e479b8676310065a47013cd4ed7d654c000400 := by decide +kernel
theorem case4Factor2_1130 : table 32 (S 22 ⟨2, 0, 6, true, 1, 2, 96, 1, 2⟩) = 0xf5fec0c5bbf4b96dc8ee792c8cc72f1dab9dfae3d253e2956663c0c19410dcfb17032a4800100000 := by decide +kernel
theorem case4Factor0_1182 : table 64 (U ⟨2, 1, 0, false, 1, 1, -96, 1, 0⟩) = 0x6c643cfa381aa0add618842dfd1f2f490203e87b2b3041ef020f86d6b60b89ba8cb3541eefd8d02dba0b489203f528702996d0509a236b6354d7260b4a32960ac67243a8e38f6905a43d000c00800400 := by decide +kernel
theorem case4Factor2_1191 : table 32 (S 22 ⟨2, 1, 0, false, 1, 1, -96, 1, 9⟩) = 0xd63af69e2e3014fbfef33870cf6f6dee5b2bf6f1d2b91a24ea5a8310040000000000000000000000 := by decide +kernel
theorem case4Factor2_1193 : table 32 (S 22 ⟨2, 1, 0, false, 1, 2, -192, 1, 1⟩) = 0x676cbf535e718350647eae4bcf73882aa4404454f569ef93b2dfc620242a4008ffb3dc98e7100400 := by decide +kernel
theorem case4Factor2_1194 : table 32 (S 22 ⟨2, 1, 0, false, 1, 2, -192, 1, 2⟩) = 0x7a23e61d2e34d458d9242430a66eb374499b2b11f779617d4586c2d2f40ffb7e2710d56c40100000 := by decide +kernel
theorem case4Factor2_1195 : table 32 (S 22 ⟨2, 1, 0, false, 1, 2, -192, 1, 3⟩) = 0x89b738d670e2e1513c8f3dfe4c8449f24f8132368a86b0fc8a296760b696f3b8858cf10040000000 := by decide +kernel
theorem case4Factor2_1285 : table 32 (S 22 ⟨2, 1, 7, true, 1, 2, 96, 1, 3⟩) = 0x9b5eae5c2f2fa459fb4dbba62a50720a93f7a0719170233a4b0b2a10c2a12ef80555800040000000 := by decide +kernel
theorem case4Factor0_1313 : table 64 (U ⟨2, 2, 0, false, 1, 1, -96, 1, 0⟩) = 0x915f92ac99421b823692865c7e4611cc0c47ac5cf772b2b163cfba91ff8e169259ccc4c1dfb3bb25c1094e365b2788207b938344198fafa044de495e81aac90ed44ff368e29f4ef2da00600300100000 := by decide +kernel
theorem case4Factor2_1408 : table 32 (S 22 ⟨2, 2, 8, true, 1, 2, 96, 1, 4⟩) = 0x4294e945412286ff85d0f665b178d23f8b2391325b6d123884154783f5768bc07780010000000000 := by decide +kernel
theorem case4Factor0_1412 : table 64 (U ⟨2, 3, 0, false, 1, 1, -96, 1, 0⟩) = 0x80dfb150eb3d6c462baf97922964124c710cfab1e991b462e2f6b01a64bfc3b6f0fcdbd9957c3df32e009c4322285048c8a428b0d88f8ece1b79f848626acc3d0bf9224fb348de10f280100040000000 := by decide +kernel
theorem case4Factor0_1486 : table 64 (U ⟨2, 4, 0, false, 1, 1, -96, 1, 0⟩) = 0xa7925ca6885869c8f59c72222b9faae4d1d1d06d0b8c1b7ef46fda8302f53d85e412ffb6c61535cf50b4342476baa72043ccb0de63b454ce3554ca3388cda1bfca7c9ecdc6ff378f0050010000000000 := by decide +kernel
theorem case4Factor0_1543 : table 64 (U ⟨2, 5, 0, false, 1, 1, -96, 1, 0⟩) = 0x73e236dcc83598772d08f0564a51b3de49741426fbec4bb9f7039928b7bfe9fc76b5a4a9e8ad13522124513eebbd51dce3cccdf4925d0d9aaba18888a386d7e184776f1f462d54018004000000000000 := by decide +kernel
theorem case4Factor0_1585 : table 64 (U ⟨2, 6, 0, false, 1, 1, -96, 1, 0⟩) = 0x308a4ac07af69917aa31e377f4dfd2c2c9df5fe17d6c13c5b7d7f6852f54b82bb8f0261716d9fec023d8b13f4ac2b70039095b77a6d42ad85260c6dfc24a72a3badb11b52dc007001000000000000000 := by decide +kernel
theorem case4Factor0_1616 : table 64 (U ⟨2, 7, 0, false, 1, 1, -96, 1, 0⟩) = 0x74d48e5fbc7c418610d1d08ed79b7645e17e07d91e75fa532cba3d1a69ca6cfaf56549cc16d6d3ae713032b45513c3480b339abad1f815c787ec22ff7d9500ab0db76699002000400000000000000000 := by decide +kernel
theorem case4Factor0_1637 : table 64 (U ⟨2, 8, 0, false, 1, 1, -96, 1, 0⟩) = 0x8d730b6cc42c71b58b193caf61112cbe935d7ad6e330006c38d17ce1349d6cf72dee85b2b4c19b1f54f852db0daa09d28f4d4d753eabda0bee1bafec9da4221a5375ad00900100000000000000000000 := by decide +kernel
theorem case4Factor0_1651 : table 64 (U ⟨2, 9, 0, false, 1, 1, -96, 1, 0⟩) = 0xa6cd7dc0ab7dfa8a2ad15d198156bfb9b613f4864dc8a460380e4177ae4cc6edff2b4607c313bf659f7afece2275e471a7385f5839ae99a4de56dc6f9cf0166fc3dc0280040000000000000000000000 := by decide +kernel
theorem case4Factor0_1659 : table 64 (U ⟨2, 10, 0, false, 1, 1, -96, 1, 0⟩) = 0xd499b21fe8dc6e7c310b389cb958e2dc1003f51a3d5173f031fbcf62fc9956293a9ecda919988da831f37f486ca69110a935f7c97df135687e0dfcc4a27d32382f0b0010000000000000000000000000 := by decide +kernel
theorem case4Factor0_1663 : table 64 (U ⟨2, 11, 8, true, 1, 1, 48, 1, 0⟩) = 0xf498a4f64aaafe28b945455cbb487ccd08df55ab89940047e97df35a5b7421f6e4ba8dbbe4e41cd4be2e53070a070bfc6b6e3830737de38267fec7b0518593bc30004000000000000000000000000000 := by decide +kernel

end
end Conjectures.Erdos.P931
