module
public import Erdos931.FiveThree.Case9.FiveThreeCase9N0
public import Erdos931.FiveThree.Case9.FiveThreeCase9N1
public import Erdos931.FiveThree.Case9.FiveThreeCase9N2
public import Erdos931.FiveThree.Case9.FiveThreeCase9N3
public import Erdos931.FiveThree.Case9.FiveThreeCase9N4
public import Erdos931.FiveThree.Case9.FiveThreeCase9N5

@[expose] public section
namespace Conjectures.Erdos.P931
noncomputable section
def case9NTree_1_3 : List ℕ := case9NShard_1 ++ case9NShard_2
theorem case9NTree_1_3_len : case9NTree_1_3.length = 640 := by simp only [case9NTree_1_3, List.length_append, case9NShard_1_length, case9NShard_2_length]
def case9NTree_0_3 : List ℕ := case9NShard_0 ++ case9NTree_1_3
theorem case9NTree_0_3_len : case9NTree_0_3.length = 960 := by simp only [case9NTree_0_3, List.length_append, case9NShard_0_length, case9NTree_1_3_len]
def case9NTree_4_6 : List ℕ := case9NShard_4 ++ case9NShard_5
theorem case9NTree_4_6_len : case9NTree_4_6.length = 639 := by simp only [case9NTree_4_6, List.length_append, case9NShard_4_length, case9NShard_5_length]
def case9NTree_3_6 : List ℕ := case9NShard_3 ++ case9NTree_4_6
theorem case9NTree_3_6_len : case9NTree_3_6.length = 959 := by simp only [case9NTree_3_6, List.length_append, case9NShard_3_length, case9NTree_4_6_len]
def case9NTree_0_6 : List ℕ := case9NTree_0_3 ++ case9NTree_3_6
theorem case9NTree_0_6_len : case9NTree_0_6.length = 1919 := by simp only [case9NTree_0_6, List.length_append, case9NTree_0_3_len, case9NTree_3_6_len]
abbrev case9NPacked : List ℕ := case9NTree_0_6
theorem case9NPacked_length : case9NPacked.length = 1919 := case9NTree_0_6_len
def case9N : List (List ℕ) := case9NPacked.map (fun x => (List.range 1919).map (getLimb 32 x))
theorem case9N_length : case9N.length = 1919 := by simp [case9N, case9NPacked_length]

open Packed53

/- Specialize dot to this case once. The equality below checks all coordinates,
inverse rows, and their order by definitional equality. -/
noncomputable def case9Dot1872 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨20,2,21⟩) case9Inverse1872) (
  Nat.add (scale (mul3 a b c ⟨22,2,21⟩) case9Inverse1873) (
  Nat.add (scale (mul3 a b c ⟨24,2,21⟩) case9Inverse1874) (
  Nat.add (scale (mul3 a b c ⟨26,2,21⟩) case9Inverse1875) (
  Nat.add (scale (mul3 a b c ⟨0,4,21⟩) case9Inverse1876) (
  Nat.add (scale (mul3 a b c ⟨2,4,21⟩) case9Inverse1877) (
  Nat.add (scale (mul3 a b c ⟨4,4,21⟩) case9Inverse1878) (
  Nat.add (scale (mul3 a b c ⟨6,4,21⟩) case9Inverse1879) (
  Nat.add (scale (mul3 a b c ⟨8,4,21⟩) case9Inverse1880) (
  Nat.add (scale (mul3 a b c ⟨10,4,21⟩) case9Inverse1881) (
  Nat.add (scale (mul3 a b c ⟨12,4,21⟩) case9Inverse1882) (
  Nat.add (scale (mul3 a b c ⟨14,4,21⟩) case9Inverse1883) (
  Nat.add (scale (mul3 a b c ⟨16,4,21⟩) case9Inverse1884) (
  Nat.add (scale (mul3 a b c ⟨18,4,21⟩) case9Inverse1885) (
  Nat.add (scale (mul3 a b c ⟨20,4,21⟩) case9Inverse1886) (
  Nat.add (scale (mul3 a b c ⟨22,4,21⟩) case9Inverse1887) (
  Nat.add (scale (mul3 a b c ⟨0,6,21⟩) case9Inverse1888) (
  Nat.add (scale (mul3 a b c ⟨2,6,21⟩) case9Inverse1889) (
  Nat.add (scale (mul3 a b c ⟨4,6,21⟩) case9Inverse1890) (
  Nat.add (scale (mul3 a b c ⟨6,6,21⟩) case9Inverse1891) (
  Nat.add (scale (mul3 a b c ⟨8,6,21⟩) case9Inverse1892) (
  Nat.add (scale (mul3 a b c ⟨10,6,21⟩) case9Inverse1893) (
  Nat.add (scale (mul3 a b c ⟨12,6,21⟩) case9Inverse1894) (
  Nat.add (scale (mul3 a b c ⟨14,6,21⟩) case9Inverse1895) (
  Nat.add (scale (mul3 a b c ⟨16,6,21⟩) case9Inverse1896) (
  Nat.add (scale (mul3 a b c ⟨18,6,21⟩) case9Inverse1897) (
  Nat.add (scale (mul3 a b c ⟨0,8,21⟩) case9Inverse1898) (
  Nat.add (scale (mul3 a b c ⟨2,8,21⟩) case9Inverse1899) (
  Nat.add (scale (mul3 a b c ⟨4,8,21⟩) case9Inverse1900) (
  Nat.add (scale (mul3 a b c ⟨6,8,21⟩) case9Inverse1901) (
  Nat.add (scale (mul3 a b c ⟨8,8,21⟩) case9Inverse1902) (
  Nat.add (scale (mul3 a b c ⟨10,8,21⟩) case9Inverse1903) (
  Nat.add (scale (mul3 a b c ⟨12,8,21⟩) case9Inverse1904) (
  Nat.add (scale (mul3 a b c ⟨14,8,21⟩) case9Inverse1905) (
  Nat.add (scale (mul3 a b c ⟨0,10,21⟩) case9Inverse1906) (
  Nat.add (scale (mul3 a b c ⟨2,10,21⟩) case9Inverse1907) (
  Nat.add (scale (mul3 a b c ⟨4,10,21⟩) case9Inverse1908) (
  Nat.add (scale (mul3 a b c ⟨6,10,21⟩) case9Inverse1909) (
  Nat.add (scale (mul3 a b c ⟨8,10,21⟩) case9Inverse1910) (
  Nat.add (scale (mul3 a b c ⟨10,10,21⟩) case9Inverse1911) (
  Nat.add (scale (mul3 a b c ⟨12,10,21⟩) case9Inverse1912) (
  Nat.add (scale (mul3 a b c ⟨0,12,21⟩) case9Inverse1913) (
  Nat.add (scale (mul3 a b c ⟨2,12,21⟩) case9Inverse1914) (
  Nat.add (scale (mul3 a b c ⟨4,12,21⟩) case9Inverse1915) (
  Nat.add (scale (mul3 a b c ⟨6,12,21⟩) case9Inverse1916) (
  Nat.add (scale (mul3 a b c ⟨8,12,21⟩) case9Inverse1917) (
  Nat.add (scale (mul3 a b c ⟨0,14,21⟩) case9Inverse1918) (
    0)))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot1824 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨4,8,20⟩) case9Inverse1824) (
  Nat.add (scale (mul3 a b c ⟨6,8,20⟩) case9Inverse1825) (
  Nat.add (scale (mul3 a b c ⟨8,8,20⟩) case9Inverse1826) (
  Nat.add (scale (mul3 a b c ⟨10,8,20⟩) case9Inverse1827) (
  Nat.add (scale (mul3 a b c ⟨12,8,20⟩) case9Inverse1828) (
  Nat.add (scale (mul3 a b c ⟨14,8,20⟩) case9Inverse1829) (
  Nat.add (scale (mul3 a b c ⟨16,8,20⟩) case9Inverse1830) (
  Nat.add (scale (mul3 a b c ⟨0,10,20⟩) case9Inverse1831) (
  Nat.add (scale (mul3 a b c ⟨2,10,20⟩) case9Inverse1832) (
  Nat.add (scale (mul3 a b c ⟨4,10,20⟩) case9Inverse1833) (
  Nat.add (scale (mul3 a b c ⟨6,10,20⟩) case9Inverse1834) (
  Nat.add (scale (mul3 a b c ⟨8,10,20⟩) case9Inverse1835) (
  Nat.add (scale (mul3 a b c ⟨10,10,20⟩) case9Inverse1836) (
  Nat.add (scale (mul3 a b c ⟨12,10,20⟩) case9Inverse1837) (
  Nat.add (scale (mul3 a b c ⟨0,12,20⟩) case9Inverse1838) (
  Nat.add (scale (mul3 a b c ⟨2,12,20⟩) case9Inverse1839) (
  Nat.add (scale (mul3 a b c ⟨4,12,20⟩) case9Inverse1840) (
  Nat.add (scale (mul3 a b c ⟨6,12,20⟩) case9Inverse1841) (
  Nat.add (scale (mul3 a b c ⟨8,12,20⟩) case9Inverse1842) (
  Nat.add (scale (mul3 a b c ⟨0,14,20⟩) case9Inverse1843) (
  Nat.add (scale (mul3 a b c ⟨2,14,20⟩) case9Inverse1844) (
  Nat.add (scale (mul3 a b c ⟨4,14,20⟩) case9Inverse1845) (
  Nat.add (scale (mul3 a b c ⟨0,0,21⟩) case9Inverse1846) (
  Nat.add (scale (mul3 a b c ⟨2,0,21⟩) case9Inverse1847) (
  Nat.add (scale (mul3 a b c ⟨4,0,21⟩) case9Inverse1848) (
  Nat.add (scale (mul3 a b c ⟨6,0,21⟩) case9Inverse1849) (
  Nat.add (scale (mul3 a b c ⟨8,0,21⟩) case9Inverse1850) (
  Nat.add (scale (mul3 a b c ⟨10,0,21⟩) case9Inverse1851) (
  Nat.add (scale (mul3 a b c ⟨12,0,21⟩) case9Inverse1852) (
  Nat.add (scale (mul3 a b c ⟨14,0,21⟩) case9Inverse1853) (
  Nat.add (scale (mul3 a b c ⟨16,0,21⟩) case9Inverse1854) (
  Nat.add (scale (mul3 a b c ⟨18,0,21⟩) case9Inverse1855) (
  Nat.add (scale (mul3 a b c ⟨20,0,21⟩) case9Inverse1856) (
  Nat.add (scale (mul3 a b c ⟨22,0,21⟩) case9Inverse1857) (
  Nat.add (scale (mul3 a b c ⟨24,0,21⟩) case9Inverse1858) (
  Nat.add (scale (mul3 a b c ⟨26,0,21⟩) case9Inverse1859) (
  Nat.add (scale (mul3 a b c ⟨28,0,21⟩) case9Inverse1860) (
  Nat.add (scale (mul3 a b c ⟨30,0,21⟩) case9Inverse1861) (
  Nat.add (scale (mul3 a b c ⟨0,2,21⟩) case9Inverse1862) (
  Nat.add (scale (mul3 a b c ⟨2,2,21⟩) case9Inverse1863) (
  Nat.add (scale (mul3 a b c ⟨4,2,21⟩) case9Inverse1864) (
  Nat.add (scale (mul3 a b c ⟨6,2,21⟩) case9Inverse1865) (
  Nat.add (scale (mul3 a b c ⟨8,2,21⟩) case9Inverse1866) (
  Nat.add (scale (mul3 a b c ⟨10,2,21⟩) case9Inverse1867) (
  Nat.add (scale (mul3 a b c ⟨12,2,21⟩) case9Inverse1868) (
  Nat.add (scale (mul3 a b c ⟨14,2,21⟩) case9Inverse1869) (
  Nat.add (scale (mul3 a b c ⟨16,2,21⟩) case9Inverse1870) (
  Nat.add (scale (mul3 a b c ⟨18,2,21⟩) case9Inverse1871) (
    case9Dot1872 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot1776 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨12,0,20⟩) case9Inverse1776) (
  Nat.add (scale (mul3 a b c ⟨14,0,20⟩) case9Inverse1777) (
  Nat.add (scale (mul3 a b c ⟨16,0,20⟩) case9Inverse1778) (
  Nat.add (scale (mul3 a b c ⟨18,0,20⟩) case9Inverse1779) (
  Nat.add (scale (mul3 a b c ⟨20,0,20⟩) case9Inverse1780) (
  Nat.add (scale (mul3 a b c ⟨22,0,20⟩) case9Inverse1781) (
  Nat.add (scale (mul3 a b c ⟨24,0,20⟩) case9Inverse1782) (
  Nat.add (scale (mul3 a b c ⟨26,0,20⟩) case9Inverse1783) (
  Nat.add (scale (mul3 a b c ⟨28,0,20⟩) case9Inverse1784) (
  Nat.add (scale (mul3 a b c ⟨30,0,20⟩) case9Inverse1785) (
  Nat.add (scale (mul3 a b c ⟨0,2,20⟩) case9Inverse1786) (
  Nat.add (scale (mul3 a b c ⟨2,2,20⟩) case9Inverse1787) (
  Nat.add (scale (mul3 a b c ⟨4,2,20⟩) case9Inverse1788) (
  Nat.add (scale (mul3 a b c ⟨6,2,20⟩) case9Inverse1789) (
  Nat.add (scale (mul3 a b c ⟨8,2,20⟩) case9Inverse1790) (
  Nat.add (scale (mul3 a b c ⟨10,2,20⟩) case9Inverse1791) (
  Nat.add (scale (mul3 a b c ⟨12,2,20⟩) case9Inverse1792) (
  Nat.add (scale (mul3 a b c ⟨14,2,20⟩) case9Inverse1793) (
  Nat.add (scale (mul3 a b c ⟨16,2,20⟩) case9Inverse1794) (
  Nat.add (scale (mul3 a b c ⟨18,2,20⟩) case9Inverse1795) (
  Nat.add (scale (mul3 a b c ⟨20,2,20⟩) case9Inverse1796) (
  Nat.add (scale (mul3 a b c ⟨22,2,20⟩) case9Inverse1797) (
  Nat.add (scale (mul3 a b c ⟨24,2,20⟩) case9Inverse1798) (
  Nat.add (scale (mul3 a b c ⟨26,2,20⟩) case9Inverse1799) (
  Nat.add (scale (mul3 a b c ⟨0,4,20⟩) case9Inverse1800) (
  Nat.add (scale (mul3 a b c ⟨2,4,20⟩) case9Inverse1801) (
  Nat.add (scale (mul3 a b c ⟨4,4,20⟩) case9Inverse1802) (
  Nat.add (scale (mul3 a b c ⟨6,4,20⟩) case9Inverse1803) (
  Nat.add (scale (mul3 a b c ⟨8,4,20⟩) case9Inverse1804) (
  Nat.add (scale (mul3 a b c ⟨10,4,20⟩) case9Inverse1805) (
  Nat.add (scale (mul3 a b c ⟨12,4,20⟩) case9Inverse1806) (
  Nat.add (scale (mul3 a b c ⟨14,4,20⟩) case9Inverse1807) (
  Nat.add (scale (mul3 a b c ⟨16,4,20⟩) case9Inverse1808) (
  Nat.add (scale (mul3 a b c ⟨18,4,20⟩) case9Inverse1809) (
  Nat.add (scale (mul3 a b c ⟨20,4,20⟩) case9Inverse1810) (
  Nat.add (scale (mul3 a b c ⟨22,4,20⟩) case9Inverse1811) (
  Nat.add (scale (mul3 a b c ⟨0,6,20⟩) case9Inverse1812) (
  Nat.add (scale (mul3 a b c ⟨2,6,20⟩) case9Inverse1813) (
  Nat.add (scale (mul3 a b c ⟨4,6,20⟩) case9Inverse1814) (
  Nat.add (scale (mul3 a b c ⟨6,6,20⟩) case9Inverse1815) (
  Nat.add (scale (mul3 a b c ⟨8,6,20⟩) case9Inverse1816) (
  Nat.add (scale (mul3 a b c ⟨10,6,20⟩) case9Inverse1817) (
  Nat.add (scale (mul3 a b c ⟨12,6,20⟩) case9Inverse1818) (
  Nat.add (scale (mul3 a b c ⟨14,6,20⟩) case9Inverse1819) (
  Nat.add (scale (mul3 a b c ⟨16,6,20⟩) case9Inverse1820) (
  Nat.add (scale (mul3 a b c ⟨18,6,20⟩) case9Inverse1821) (
  Nat.add (scale (mul3 a b c ⟨0,8,20⟩) case9Inverse1822) (
  Nat.add (scale (mul3 a b c ⟨2,8,20⟩) case9Inverse1823) (
    case9Dot1824 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot1728 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨10,4,19⟩) case9Inverse1728) (
  Nat.add (scale (mul3 a b c ⟨12,4,19⟩) case9Inverse1729) (
  Nat.add (scale (mul3 a b c ⟨14,4,19⟩) case9Inverse1730) (
  Nat.add (scale (mul3 a b c ⟨16,4,19⟩) case9Inverse1731) (
  Nat.add (scale (mul3 a b c ⟨18,4,19⟩) case9Inverse1732) (
  Nat.add (scale (mul3 a b c ⟨20,4,19⟩) case9Inverse1733) (
  Nat.add (scale (mul3 a b c ⟨22,4,19⟩) case9Inverse1734) (
  Nat.add (scale (mul3 a b c ⟨0,6,19⟩) case9Inverse1735) (
  Nat.add (scale (mul3 a b c ⟨2,6,19⟩) case9Inverse1736) (
  Nat.add (scale (mul3 a b c ⟨4,6,19⟩) case9Inverse1737) (
  Nat.add (scale (mul3 a b c ⟨6,6,19⟩) case9Inverse1738) (
  Nat.add (scale (mul3 a b c ⟨8,6,19⟩) case9Inverse1739) (
  Nat.add (scale (mul3 a b c ⟨10,6,19⟩) case9Inverse1740) (
  Nat.add (scale (mul3 a b c ⟨12,6,19⟩) case9Inverse1741) (
  Nat.add (scale (mul3 a b c ⟨14,6,19⟩) case9Inverse1742) (
  Nat.add (scale (mul3 a b c ⟨16,6,19⟩) case9Inverse1743) (
  Nat.add (scale (mul3 a b c ⟨18,6,19⟩) case9Inverse1744) (
  Nat.add (scale (mul3 a b c ⟨20,6,19⟩) case9Inverse1745) (
  Nat.add (scale (mul3 a b c ⟨0,8,19⟩) case9Inverse1746) (
  Nat.add (scale (mul3 a b c ⟨2,8,19⟩) case9Inverse1747) (
  Nat.add (scale (mul3 a b c ⟨4,8,19⟩) case9Inverse1748) (
  Nat.add (scale (mul3 a b c ⟨6,8,19⟩) case9Inverse1749) (
  Nat.add (scale (mul3 a b c ⟨8,8,19⟩) case9Inverse1750) (
  Nat.add (scale (mul3 a b c ⟨10,8,19⟩) case9Inverse1751) (
  Nat.add (scale (mul3 a b c ⟨12,8,19⟩) case9Inverse1752) (
  Nat.add (scale (mul3 a b c ⟨14,8,19⟩) case9Inverse1753) (
  Nat.add (scale (mul3 a b c ⟨16,8,19⟩) case9Inverse1754) (
  Nat.add (scale (mul3 a b c ⟨0,10,19⟩) case9Inverse1755) (
  Nat.add (scale (mul3 a b c ⟨2,10,19⟩) case9Inverse1756) (
  Nat.add (scale (mul3 a b c ⟨4,10,19⟩) case9Inverse1757) (
  Nat.add (scale (mul3 a b c ⟨6,10,19⟩) case9Inverse1758) (
  Nat.add (scale (mul3 a b c ⟨8,10,19⟩) case9Inverse1759) (
  Nat.add (scale (mul3 a b c ⟨10,10,19⟩) case9Inverse1760) (
  Nat.add (scale (mul3 a b c ⟨12,10,19⟩) case9Inverse1761) (
  Nat.add (scale (mul3 a b c ⟨0,12,19⟩) case9Inverse1762) (
  Nat.add (scale (mul3 a b c ⟨2,12,19⟩) case9Inverse1763) (
  Nat.add (scale (mul3 a b c ⟨4,12,19⟩) case9Inverse1764) (
  Nat.add (scale (mul3 a b c ⟨6,12,19⟩) case9Inverse1765) (
  Nat.add (scale (mul3 a b c ⟨8,12,19⟩) case9Inverse1766) (
  Nat.add (scale (mul3 a b c ⟨0,14,19⟩) case9Inverse1767) (
  Nat.add (scale (mul3 a b c ⟨2,14,19⟩) case9Inverse1768) (
  Nat.add (scale (mul3 a b c ⟨4,14,19⟩) case9Inverse1769) (
  Nat.add (scale (mul3 a b c ⟨0,0,20⟩) case9Inverse1770) (
  Nat.add (scale (mul3 a b c ⟨2,0,20⟩) case9Inverse1771) (
  Nat.add (scale (mul3 a b c ⟨4,0,20⟩) case9Inverse1772) (
  Nat.add (scale (mul3 a b c ⟨6,0,20⟩) case9Inverse1773) (
  Nat.add (scale (mul3 a b c ⟨8,0,20⟩) case9Inverse1774) (
  Nat.add (scale (mul3 a b c ⟨10,0,20⟩) case9Inverse1775) (
    case9Dot1776 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot1680 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨4,10,18⟩) case9Inverse1680) (
  Nat.add (scale (mul3 a b c ⟨6,10,18⟩) case9Inverse1681) (
  Nat.add (scale (mul3 a b c ⟨8,10,18⟩) case9Inverse1682) (
  Nat.add (scale (mul3 a b c ⟨10,10,18⟩) case9Inverse1683) (
  Nat.add (scale (mul3 a b c ⟨12,10,18⟩) case9Inverse1684) (
  Nat.add (scale (mul3 a b c ⟨0,12,18⟩) case9Inverse1685) (
  Nat.add (scale (mul3 a b c ⟨2,12,18⟩) case9Inverse1686) (
  Nat.add (scale (mul3 a b c ⟨4,12,18⟩) case9Inverse1687) (
  Nat.add (scale (mul3 a b c ⟨6,12,18⟩) case9Inverse1688) (
  Nat.add (scale (mul3 a b c ⟨8,12,18⟩) case9Inverse1689) (
  Nat.add (scale (mul3 a b c ⟨0,14,18⟩) case9Inverse1690) (
  Nat.add (scale (mul3 a b c ⟨2,14,18⟩) case9Inverse1691) (
  Nat.add (scale (mul3 a b c ⟨4,14,18⟩) case9Inverse1692) (
  Nat.add (scale (mul3 a b c ⟨0,0,19⟩) case9Inverse1693) (
  Nat.add (scale (mul3 a b c ⟨2,0,19⟩) case9Inverse1694) (
  Nat.add (scale (mul3 a b c ⟨4,0,19⟩) case9Inverse1695) (
  Nat.add (scale (mul3 a b c ⟨6,0,19⟩) case9Inverse1696) (
  Nat.add (scale (mul3 a b c ⟨8,0,19⟩) case9Inverse1697) (
  Nat.add (scale (mul3 a b c ⟨10,0,19⟩) case9Inverse1698) (
  Nat.add (scale (mul3 a b c ⟨12,0,19⟩) case9Inverse1699) (
  Nat.add (scale (mul3 a b c ⟨14,0,19⟩) case9Inverse1700) (
  Nat.add (scale (mul3 a b c ⟨16,0,19⟩) case9Inverse1701) (
  Nat.add (scale (mul3 a b c ⟨18,0,19⟩) case9Inverse1702) (
  Nat.add (scale (mul3 a b c ⟨20,0,19⟩) case9Inverse1703) (
  Nat.add (scale (mul3 a b c ⟨22,0,19⟩) case9Inverse1704) (
  Nat.add (scale (mul3 a b c ⟨24,0,19⟩) case9Inverse1705) (
  Nat.add (scale (mul3 a b c ⟨26,0,19⟩) case9Inverse1706) (
  Nat.add (scale (mul3 a b c ⟨28,0,19⟩) case9Inverse1707) (
  Nat.add (scale (mul3 a b c ⟨30,0,19⟩) case9Inverse1708) (
  Nat.add (scale (mul3 a b c ⟨0,2,19⟩) case9Inverse1709) (
  Nat.add (scale (mul3 a b c ⟨2,2,19⟩) case9Inverse1710) (
  Nat.add (scale (mul3 a b c ⟨4,2,19⟩) case9Inverse1711) (
  Nat.add (scale (mul3 a b c ⟨6,2,19⟩) case9Inverse1712) (
  Nat.add (scale (mul3 a b c ⟨8,2,19⟩) case9Inverse1713) (
  Nat.add (scale (mul3 a b c ⟨10,2,19⟩) case9Inverse1714) (
  Nat.add (scale (mul3 a b c ⟨12,2,19⟩) case9Inverse1715) (
  Nat.add (scale (mul3 a b c ⟨14,2,19⟩) case9Inverse1716) (
  Nat.add (scale (mul3 a b c ⟨16,2,19⟩) case9Inverse1717) (
  Nat.add (scale (mul3 a b c ⟨18,2,19⟩) case9Inverse1718) (
  Nat.add (scale (mul3 a b c ⟨20,2,19⟩) case9Inverse1719) (
  Nat.add (scale (mul3 a b c ⟨22,2,19⟩) case9Inverse1720) (
  Nat.add (scale (mul3 a b c ⟨24,2,19⟩) case9Inverse1721) (
  Nat.add (scale (mul3 a b c ⟨26,2,19⟩) case9Inverse1722) (
  Nat.add (scale (mul3 a b c ⟨0,4,19⟩) case9Inverse1723) (
  Nat.add (scale (mul3 a b c ⟨2,4,19⟩) case9Inverse1724) (
  Nat.add (scale (mul3 a b c ⟨4,4,19⟩) case9Inverse1725) (
  Nat.add (scale (mul3 a b c ⟨6,4,19⟩) case9Inverse1726) (
  Nat.add (scale (mul3 a b c ⟨8,4,19⟩) case9Inverse1727) (
    case9Dot1728 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot1632 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨2,2,18⟩) case9Inverse1632) (
  Nat.add (scale (mul3 a b c ⟨4,2,18⟩) case9Inverse1633) (
  Nat.add (scale (mul3 a b c ⟨6,2,18⟩) case9Inverse1634) (
  Nat.add (scale (mul3 a b c ⟨8,2,18⟩) case9Inverse1635) (
  Nat.add (scale (mul3 a b c ⟨10,2,18⟩) case9Inverse1636) (
  Nat.add (scale (mul3 a b c ⟨12,2,18⟩) case9Inverse1637) (
  Nat.add (scale (mul3 a b c ⟨14,2,18⟩) case9Inverse1638) (
  Nat.add (scale (mul3 a b c ⟨16,2,18⟩) case9Inverse1639) (
  Nat.add (scale (mul3 a b c ⟨18,2,18⟩) case9Inverse1640) (
  Nat.add (scale (mul3 a b c ⟨20,2,18⟩) case9Inverse1641) (
  Nat.add (scale (mul3 a b c ⟨22,2,18⟩) case9Inverse1642) (
  Nat.add (scale (mul3 a b c ⟨24,2,18⟩) case9Inverse1643) (
  Nat.add (scale (mul3 a b c ⟨26,2,18⟩) case9Inverse1644) (
  Nat.add (scale (mul3 a b c ⟨0,4,18⟩) case9Inverse1645) (
  Nat.add (scale (mul3 a b c ⟨2,4,18⟩) case9Inverse1646) (
  Nat.add (scale (mul3 a b c ⟨4,4,18⟩) case9Inverse1647) (
  Nat.add (scale (mul3 a b c ⟨6,4,18⟩) case9Inverse1648) (
  Nat.add (scale (mul3 a b c ⟨8,4,18⟩) case9Inverse1649) (
  Nat.add (scale (mul3 a b c ⟨10,4,18⟩) case9Inverse1650) (
  Nat.add (scale (mul3 a b c ⟨12,4,18⟩) case9Inverse1651) (
  Nat.add (scale (mul3 a b c ⟨14,4,18⟩) case9Inverse1652) (
  Nat.add (scale (mul3 a b c ⟨16,4,18⟩) case9Inverse1653) (
  Nat.add (scale (mul3 a b c ⟨18,4,18⟩) case9Inverse1654) (
  Nat.add (scale (mul3 a b c ⟨20,4,18⟩) case9Inverse1655) (
  Nat.add (scale (mul3 a b c ⟨22,4,18⟩) case9Inverse1656) (
  Nat.add (scale (mul3 a b c ⟨24,4,18⟩) case9Inverse1657) (
  Nat.add (scale (mul3 a b c ⟨0,6,18⟩) case9Inverse1658) (
  Nat.add (scale (mul3 a b c ⟨2,6,18⟩) case9Inverse1659) (
  Nat.add (scale (mul3 a b c ⟨4,6,18⟩) case9Inverse1660) (
  Nat.add (scale (mul3 a b c ⟨6,6,18⟩) case9Inverse1661) (
  Nat.add (scale (mul3 a b c ⟨8,6,18⟩) case9Inverse1662) (
  Nat.add (scale (mul3 a b c ⟨10,6,18⟩) case9Inverse1663) (
  Nat.add (scale (mul3 a b c ⟨12,6,18⟩) case9Inverse1664) (
  Nat.add (scale (mul3 a b c ⟨14,6,18⟩) case9Inverse1665) (
  Nat.add (scale (mul3 a b c ⟨16,6,18⟩) case9Inverse1666) (
  Nat.add (scale (mul3 a b c ⟨18,6,18⟩) case9Inverse1667) (
  Nat.add (scale (mul3 a b c ⟨20,6,18⟩) case9Inverse1668) (
  Nat.add (scale (mul3 a b c ⟨0,8,18⟩) case9Inverse1669) (
  Nat.add (scale (mul3 a b c ⟨2,8,18⟩) case9Inverse1670) (
  Nat.add (scale (mul3 a b c ⟨4,8,18⟩) case9Inverse1671) (
  Nat.add (scale (mul3 a b c ⟨6,8,18⟩) case9Inverse1672) (
  Nat.add (scale (mul3 a b c ⟨8,8,18⟩) case9Inverse1673) (
  Nat.add (scale (mul3 a b c ⟨10,8,18⟩) case9Inverse1674) (
  Nat.add (scale (mul3 a b c ⟨12,8,18⟩) case9Inverse1675) (
  Nat.add (scale (mul3 a b c ⟨14,8,18⟩) case9Inverse1676) (
  Nat.add (scale (mul3 a b c ⟨16,8,18⟩) case9Inverse1677) (
  Nat.add (scale (mul3 a b c ⟨0,10,18⟩) case9Inverse1678) (
  Nat.add (scale (mul3 a b c ⟨2,10,18⟩) case9Inverse1679) (
    case9Dot1680 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot1584 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨10,6,17⟩) case9Inverse1584) (
  Nat.add (scale (mul3 a b c ⟨12,6,17⟩) case9Inverse1585) (
  Nat.add (scale (mul3 a b c ⟨14,6,17⟩) case9Inverse1586) (
  Nat.add (scale (mul3 a b c ⟨16,6,17⟩) case9Inverse1587) (
  Nat.add (scale (mul3 a b c ⟨18,6,17⟩) case9Inverse1588) (
  Nat.add (scale (mul3 a b c ⟨20,6,17⟩) case9Inverse1589) (
  Nat.add (scale (mul3 a b c ⟨0,8,17⟩) case9Inverse1590) (
  Nat.add (scale (mul3 a b c ⟨2,8,17⟩) case9Inverse1591) (
  Nat.add (scale (mul3 a b c ⟨4,8,17⟩) case9Inverse1592) (
  Nat.add (scale (mul3 a b c ⟨6,8,17⟩) case9Inverse1593) (
  Nat.add (scale (mul3 a b c ⟨8,8,17⟩) case9Inverse1594) (
  Nat.add (scale (mul3 a b c ⟨10,8,17⟩) case9Inverse1595) (
  Nat.add (scale (mul3 a b c ⟨12,8,17⟩) case9Inverse1596) (
  Nat.add (scale (mul3 a b c ⟨14,8,17⟩) case9Inverse1597) (
  Nat.add (scale (mul3 a b c ⟨16,8,17⟩) case9Inverse1598) (
  Nat.add (scale (mul3 a b c ⟨0,10,17⟩) case9Inverse1599) (
  Nat.add (scale (mul3 a b c ⟨2,10,17⟩) case9Inverse1600) (
  Nat.add (scale (mul3 a b c ⟨4,10,17⟩) case9Inverse1601) (
  Nat.add (scale (mul3 a b c ⟨6,10,17⟩) case9Inverse1602) (
  Nat.add (scale (mul3 a b c ⟨8,10,17⟩) case9Inverse1603) (
  Nat.add (scale (mul3 a b c ⟨10,10,17⟩) case9Inverse1604) (
  Nat.add (scale (mul3 a b c ⟨12,10,17⟩) case9Inverse1605) (
  Nat.add (scale (mul3 a b c ⟨0,12,17⟩) case9Inverse1606) (
  Nat.add (scale (mul3 a b c ⟨2,12,17⟩) case9Inverse1607) (
  Nat.add (scale (mul3 a b c ⟨4,12,17⟩) case9Inverse1608) (
  Nat.add (scale (mul3 a b c ⟨6,12,17⟩) case9Inverse1609) (
  Nat.add (scale (mul3 a b c ⟨8,12,17⟩) case9Inverse1610) (
  Nat.add (scale (mul3 a b c ⟨0,14,17⟩) case9Inverse1611) (
  Nat.add (scale (mul3 a b c ⟨2,14,17⟩) case9Inverse1612) (
  Nat.add (scale (mul3 a b c ⟨4,14,17⟩) case9Inverse1613) (
  Nat.add (scale (mul3 a b c ⟨6,14,17⟩) case9Inverse1614) (
  Nat.add (scale (mul3 a b c ⟨0,0,18⟩) case9Inverse1615) (
  Nat.add (scale (mul3 a b c ⟨2,0,18⟩) case9Inverse1616) (
  Nat.add (scale (mul3 a b c ⟨4,0,18⟩) case9Inverse1617) (
  Nat.add (scale (mul3 a b c ⟨6,0,18⟩) case9Inverse1618) (
  Nat.add (scale (mul3 a b c ⟨8,0,18⟩) case9Inverse1619) (
  Nat.add (scale (mul3 a b c ⟨10,0,18⟩) case9Inverse1620) (
  Nat.add (scale (mul3 a b c ⟨12,0,18⟩) case9Inverse1621) (
  Nat.add (scale (mul3 a b c ⟨14,0,18⟩) case9Inverse1622) (
  Nat.add (scale (mul3 a b c ⟨16,0,18⟩) case9Inverse1623) (
  Nat.add (scale (mul3 a b c ⟨18,0,18⟩) case9Inverse1624) (
  Nat.add (scale (mul3 a b c ⟨20,0,18⟩) case9Inverse1625) (
  Nat.add (scale (mul3 a b c ⟨22,0,18⟩) case9Inverse1626) (
  Nat.add (scale (mul3 a b c ⟨24,0,18⟩) case9Inverse1627) (
  Nat.add (scale (mul3 a b c ⟨26,0,18⟩) case9Inverse1628) (
  Nat.add (scale (mul3 a b c ⟨28,0,18⟩) case9Inverse1629) (
  Nat.add (scale (mul3 a b c ⟨30,0,18⟩) case9Inverse1630) (
  Nat.add (scale (mul3 a b c ⟨0,2,18⟩) case9Inverse1631) (
    case9Dot1632 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot1536 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨2,0,17⟩) case9Inverse1536) (
  Nat.add (scale (mul3 a b c ⟨4,0,17⟩) case9Inverse1537) (
  Nat.add (scale (mul3 a b c ⟨6,0,17⟩) case9Inverse1538) (
  Nat.add (scale (mul3 a b c ⟨8,0,17⟩) case9Inverse1539) (
  Nat.add (scale (mul3 a b c ⟨10,0,17⟩) case9Inverse1540) (
  Nat.add (scale (mul3 a b c ⟨12,0,17⟩) case9Inverse1541) (
  Nat.add (scale (mul3 a b c ⟨14,0,17⟩) case9Inverse1542) (
  Nat.add (scale (mul3 a b c ⟨16,0,17⟩) case9Inverse1543) (
  Nat.add (scale (mul3 a b c ⟨18,0,17⟩) case9Inverse1544) (
  Nat.add (scale (mul3 a b c ⟨20,0,17⟩) case9Inverse1545) (
  Nat.add (scale (mul3 a b c ⟨22,0,17⟩) case9Inverse1546) (
  Nat.add (scale (mul3 a b c ⟨24,0,17⟩) case9Inverse1547) (
  Nat.add (scale (mul3 a b c ⟨26,0,17⟩) case9Inverse1548) (
  Nat.add (scale (mul3 a b c ⟨28,0,17⟩) case9Inverse1549) (
  Nat.add (scale (mul3 a b c ⟨30,0,17⟩) case9Inverse1550) (
  Nat.add (scale (mul3 a b c ⟨0,2,17⟩) case9Inverse1551) (
  Nat.add (scale (mul3 a b c ⟨2,2,17⟩) case9Inverse1552) (
  Nat.add (scale (mul3 a b c ⟨4,2,17⟩) case9Inverse1553) (
  Nat.add (scale (mul3 a b c ⟨6,2,17⟩) case9Inverse1554) (
  Nat.add (scale (mul3 a b c ⟨8,2,17⟩) case9Inverse1555) (
  Nat.add (scale (mul3 a b c ⟨10,2,17⟩) case9Inverse1556) (
  Nat.add (scale (mul3 a b c ⟨12,2,17⟩) case9Inverse1557) (
  Nat.add (scale (mul3 a b c ⟨14,2,17⟩) case9Inverse1558) (
  Nat.add (scale (mul3 a b c ⟨16,2,17⟩) case9Inverse1559) (
  Nat.add (scale (mul3 a b c ⟨18,2,17⟩) case9Inverse1560) (
  Nat.add (scale (mul3 a b c ⟨20,2,17⟩) case9Inverse1561) (
  Nat.add (scale (mul3 a b c ⟨22,2,17⟩) case9Inverse1562) (
  Nat.add (scale (mul3 a b c ⟨24,2,17⟩) case9Inverse1563) (
  Nat.add (scale (mul3 a b c ⟨26,2,17⟩) case9Inverse1564) (
  Nat.add (scale (mul3 a b c ⟨28,2,17⟩) case9Inverse1565) (
  Nat.add (scale (mul3 a b c ⟨0,4,17⟩) case9Inverse1566) (
  Nat.add (scale (mul3 a b c ⟨2,4,17⟩) case9Inverse1567) (
  Nat.add (scale (mul3 a b c ⟨4,4,17⟩) case9Inverse1568) (
  Nat.add (scale (mul3 a b c ⟨6,4,17⟩) case9Inverse1569) (
  Nat.add (scale (mul3 a b c ⟨8,4,17⟩) case9Inverse1570) (
  Nat.add (scale (mul3 a b c ⟨10,4,17⟩) case9Inverse1571) (
  Nat.add (scale (mul3 a b c ⟨12,4,17⟩) case9Inverse1572) (
  Nat.add (scale (mul3 a b c ⟨14,4,17⟩) case9Inverse1573) (
  Nat.add (scale (mul3 a b c ⟨16,4,17⟩) case9Inverse1574) (
  Nat.add (scale (mul3 a b c ⟨18,4,17⟩) case9Inverse1575) (
  Nat.add (scale (mul3 a b c ⟨20,4,17⟩) case9Inverse1576) (
  Nat.add (scale (mul3 a b c ⟨22,4,17⟩) case9Inverse1577) (
  Nat.add (scale (mul3 a b c ⟨24,4,17⟩) case9Inverse1578) (
  Nat.add (scale (mul3 a b c ⟨0,6,17⟩) case9Inverse1579) (
  Nat.add (scale (mul3 a b c ⟨2,6,17⟩) case9Inverse1580) (
  Nat.add (scale (mul3 a b c ⟨4,6,17⟩) case9Inverse1581) (
  Nat.add (scale (mul3 a b c ⟨6,6,17⟩) case9Inverse1582) (
  Nat.add (scale (mul3 a b c ⟨8,6,17⟩) case9Inverse1583) (
    case9Dot1584 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot1488 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨6,4,16⟩) case9Inverse1488) (
  Nat.add (scale (mul3 a b c ⟨8,4,16⟩) case9Inverse1489) (
  Nat.add (scale (mul3 a b c ⟨10,4,16⟩) case9Inverse1490) (
  Nat.add (scale (mul3 a b c ⟨12,4,16⟩) case9Inverse1491) (
  Nat.add (scale (mul3 a b c ⟨14,4,16⟩) case9Inverse1492) (
  Nat.add (scale (mul3 a b c ⟨16,4,16⟩) case9Inverse1493) (
  Nat.add (scale (mul3 a b c ⟨18,4,16⟩) case9Inverse1494) (
  Nat.add (scale (mul3 a b c ⟨20,4,16⟩) case9Inverse1495) (
  Nat.add (scale (mul3 a b c ⟨22,4,16⟩) case9Inverse1496) (
  Nat.add (scale (mul3 a b c ⟨24,4,16⟩) case9Inverse1497) (
  Nat.add (scale (mul3 a b c ⟨0,6,16⟩) case9Inverse1498) (
  Nat.add (scale (mul3 a b c ⟨2,6,16⟩) case9Inverse1499) (
  Nat.add (scale (mul3 a b c ⟨4,6,16⟩) case9Inverse1500) (
  Nat.add (scale (mul3 a b c ⟨6,6,16⟩) case9Inverse1501) (
  Nat.add (scale (mul3 a b c ⟨8,6,16⟩) case9Inverse1502) (
  Nat.add (scale (mul3 a b c ⟨10,6,16⟩) case9Inverse1503) (
  Nat.add (scale (mul3 a b c ⟨12,6,16⟩) case9Inverse1504) (
  Nat.add (scale (mul3 a b c ⟨14,6,16⟩) case9Inverse1505) (
  Nat.add (scale (mul3 a b c ⟨16,6,16⟩) case9Inverse1506) (
  Nat.add (scale (mul3 a b c ⟨18,6,16⟩) case9Inverse1507) (
  Nat.add (scale (mul3 a b c ⟨20,6,16⟩) case9Inverse1508) (
  Nat.add (scale (mul3 a b c ⟨0,8,16⟩) case9Inverse1509) (
  Nat.add (scale (mul3 a b c ⟨2,8,16⟩) case9Inverse1510) (
  Nat.add (scale (mul3 a b c ⟨4,8,16⟩) case9Inverse1511) (
  Nat.add (scale (mul3 a b c ⟨6,8,16⟩) case9Inverse1512) (
  Nat.add (scale (mul3 a b c ⟨8,8,16⟩) case9Inverse1513) (
  Nat.add (scale (mul3 a b c ⟨10,8,16⟩) case9Inverse1514) (
  Nat.add (scale (mul3 a b c ⟨12,8,16⟩) case9Inverse1515) (
  Nat.add (scale (mul3 a b c ⟨14,8,16⟩) case9Inverse1516) (
  Nat.add (scale (mul3 a b c ⟨16,8,16⟩) case9Inverse1517) (
  Nat.add (scale (mul3 a b c ⟨0,10,16⟩) case9Inverse1518) (
  Nat.add (scale (mul3 a b c ⟨2,10,16⟩) case9Inverse1519) (
  Nat.add (scale (mul3 a b c ⟨4,10,16⟩) case9Inverse1520) (
  Nat.add (scale (mul3 a b c ⟨6,10,16⟩) case9Inverse1521) (
  Nat.add (scale (mul3 a b c ⟨8,10,16⟩) case9Inverse1522) (
  Nat.add (scale (mul3 a b c ⟨10,10,16⟩) case9Inverse1523) (
  Nat.add (scale (mul3 a b c ⟨12,10,16⟩) case9Inverse1524) (
  Nat.add (scale (mul3 a b c ⟨0,12,16⟩) case9Inverse1525) (
  Nat.add (scale (mul3 a b c ⟨2,12,16⟩) case9Inverse1526) (
  Nat.add (scale (mul3 a b c ⟨4,12,16⟩) case9Inverse1527) (
  Nat.add (scale (mul3 a b c ⟨6,12,16⟩) case9Inverse1528) (
  Nat.add (scale (mul3 a b c ⟨8,12,16⟩) case9Inverse1529) (
  Nat.add (scale (mul3 a b c ⟨10,12,16⟩) case9Inverse1530) (
  Nat.add (scale (mul3 a b c ⟨0,14,16⟩) case9Inverse1531) (
  Nat.add (scale (mul3 a b c ⟨2,14,16⟩) case9Inverse1532) (
  Nat.add (scale (mul3 a b c ⟨4,14,16⟩) case9Inverse1533) (
  Nat.add (scale (mul3 a b c ⟨6,14,16⟩) case9Inverse1534) (
  Nat.add (scale (mul3 a b c ⟨0,0,17⟩) case9Inverse1535) (
    case9Dot1536 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot1440 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨10,10,15⟩) case9Inverse1440) (
  Nat.add (scale (mul3 a b c ⟨12,10,15⟩) case9Inverse1441) (
  Nat.add (scale (mul3 a b c ⟨14,10,15⟩) case9Inverse1442) (
  Nat.add (scale (mul3 a b c ⟨0,12,15⟩) case9Inverse1443) (
  Nat.add (scale (mul3 a b c ⟨2,12,15⟩) case9Inverse1444) (
  Nat.add (scale (mul3 a b c ⟨4,12,15⟩) case9Inverse1445) (
  Nat.add (scale (mul3 a b c ⟨6,12,15⟩) case9Inverse1446) (
  Nat.add (scale (mul3 a b c ⟨8,12,15⟩) case9Inverse1447) (
  Nat.add (scale (mul3 a b c ⟨10,12,15⟩) case9Inverse1448) (
  Nat.add (scale (mul3 a b c ⟨0,14,15⟩) case9Inverse1449) (
  Nat.add (scale (mul3 a b c ⟨2,14,15⟩) case9Inverse1450) (
  Nat.add (scale (mul3 a b c ⟨4,14,15⟩) case9Inverse1451) (
  Nat.add (scale (mul3 a b c ⟨6,14,15⟩) case9Inverse1452) (
  Nat.add (scale (mul3 a b c ⟨0,0,16⟩) case9Inverse1453) (
  Nat.add (scale (mul3 a b c ⟨2,0,16⟩) case9Inverse1454) (
  Nat.add (scale (mul3 a b c ⟨4,0,16⟩) case9Inverse1455) (
  Nat.add (scale (mul3 a b c ⟨6,0,16⟩) case9Inverse1456) (
  Nat.add (scale (mul3 a b c ⟨8,0,16⟩) case9Inverse1457) (
  Nat.add (scale (mul3 a b c ⟨10,0,16⟩) case9Inverse1458) (
  Nat.add (scale (mul3 a b c ⟨12,0,16⟩) case9Inverse1459) (
  Nat.add (scale (mul3 a b c ⟨14,0,16⟩) case9Inverse1460) (
  Nat.add (scale (mul3 a b c ⟨16,0,16⟩) case9Inverse1461) (
  Nat.add (scale (mul3 a b c ⟨18,0,16⟩) case9Inverse1462) (
  Nat.add (scale (mul3 a b c ⟨20,0,16⟩) case9Inverse1463) (
  Nat.add (scale (mul3 a b c ⟨22,0,16⟩) case9Inverse1464) (
  Nat.add (scale (mul3 a b c ⟨24,0,16⟩) case9Inverse1465) (
  Nat.add (scale (mul3 a b c ⟨26,0,16⟩) case9Inverse1466) (
  Nat.add (scale (mul3 a b c ⟨28,0,16⟩) case9Inverse1467) (
  Nat.add (scale (mul3 a b c ⟨30,0,16⟩) case9Inverse1468) (
  Nat.add (scale (mul3 a b c ⟨32,0,16⟩) case9Inverse1469) (
  Nat.add (scale (mul3 a b c ⟨0,2,16⟩) case9Inverse1470) (
  Nat.add (scale (mul3 a b c ⟨2,2,16⟩) case9Inverse1471) (
  Nat.add (scale (mul3 a b c ⟨4,2,16⟩) case9Inverse1472) (
  Nat.add (scale (mul3 a b c ⟨6,2,16⟩) case9Inverse1473) (
  Nat.add (scale (mul3 a b c ⟨8,2,16⟩) case9Inverse1474) (
  Nat.add (scale (mul3 a b c ⟨10,2,16⟩) case9Inverse1475) (
  Nat.add (scale (mul3 a b c ⟨12,2,16⟩) case9Inverse1476) (
  Nat.add (scale (mul3 a b c ⟨14,2,16⟩) case9Inverse1477) (
  Nat.add (scale (mul3 a b c ⟨16,2,16⟩) case9Inverse1478) (
  Nat.add (scale (mul3 a b c ⟨18,2,16⟩) case9Inverse1479) (
  Nat.add (scale (mul3 a b c ⟨20,2,16⟩) case9Inverse1480) (
  Nat.add (scale (mul3 a b c ⟨22,2,16⟩) case9Inverse1481) (
  Nat.add (scale (mul3 a b c ⟨24,2,16⟩) case9Inverse1482) (
  Nat.add (scale (mul3 a b c ⟨26,2,16⟩) case9Inverse1483) (
  Nat.add (scale (mul3 a b c ⟨28,2,16⟩) case9Inverse1484) (
  Nat.add (scale (mul3 a b c ⟨0,4,16⟩) case9Inverse1485) (
  Nat.add (scale (mul3 a b c ⟨2,4,16⟩) case9Inverse1486) (
  Nat.add (scale (mul3 a b c ⟨4,4,16⟩) case9Inverse1487) (
    case9Dot1488 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot1392 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨10,2,15⟩) case9Inverse1392) (
  Nat.add (scale (mul3 a b c ⟨12,2,15⟩) case9Inverse1393) (
  Nat.add (scale (mul3 a b c ⟨14,2,15⟩) case9Inverse1394) (
  Nat.add (scale (mul3 a b c ⟨16,2,15⟩) case9Inverse1395) (
  Nat.add (scale (mul3 a b c ⟨18,2,15⟩) case9Inverse1396) (
  Nat.add (scale (mul3 a b c ⟨20,2,15⟩) case9Inverse1397) (
  Nat.add (scale (mul3 a b c ⟨22,2,15⟩) case9Inverse1398) (
  Nat.add (scale (mul3 a b c ⟨24,2,15⟩) case9Inverse1399) (
  Nat.add (scale (mul3 a b c ⟨26,2,15⟩) case9Inverse1400) (
  Nat.add (scale (mul3 a b c ⟨28,2,15⟩) case9Inverse1401) (
  Nat.add (scale (mul3 a b c ⟨0,4,15⟩) case9Inverse1402) (
  Nat.add (scale (mul3 a b c ⟨2,4,15⟩) case9Inverse1403) (
  Nat.add (scale (mul3 a b c ⟨4,4,15⟩) case9Inverse1404) (
  Nat.add (scale (mul3 a b c ⟨6,4,15⟩) case9Inverse1405) (
  Nat.add (scale (mul3 a b c ⟨8,4,15⟩) case9Inverse1406) (
  Nat.add (scale (mul3 a b c ⟨10,4,15⟩) case9Inverse1407) (
  Nat.add (scale (mul3 a b c ⟨12,4,15⟩) case9Inverse1408) (
  Nat.add (scale (mul3 a b c ⟨14,4,15⟩) case9Inverse1409) (
  Nat.add (scale (mul3 a b c ⟨16,4,15⟩) case9Inverse1410) (
  Nat.add (scale (mul3 a b c ⟨18,4,15⟩) case9Inverse1411) (
  Nat.add (scale (mul3 a b c ⟨20,4,15⟩) case9Inverse1412) (
  Nat.add (scale (mul3 a b c ⟨22,4,15⟩) case9Inverse1413) (
  Nat.add (scale (mul3 a b c ⟨24,4,15⟩) case9Inverse1414) (
  Nat.add (scale (mul3 a b c ⟨0,6,15⟩) case9Inverse1415) (
  Nat.add (scale (mul3 a b c ⟨2,6,15⟩) case9Inverse1416) (
  Nat.add (scale (mul3 a b c ⟨4,6,15⟩) case9Inverse1417) (
  Nat.add (scale (mul3 a b c ⟨6,6,15⟩) case9Inverse1418) (
  Nat.add (scale (mul3 a b c ⟨8,6,15⟩) case9Inverse1419) (
  Nat.add (scale (mul3 a b c ⟨10,6,15⟩) case9Inverse1420) (
  Nat.add (scale (mul3 a b c ⟨12,6,15⟩) case9Inverse1421) (
  Nat.add (scale (mul3 a b c ⟨14,6,15⟩) case9Inverse1422) (
  Nat.add (scale (mul3 a b c ⟨16,6,15⟩) case9Inverse1423) (
  Nat.add (scale (mul3 a b c ⟨18,6,15⟩) case9Inverse1424) (
  Nat.add (scale (mul3 a b c ⟨20,6,15⟩) case9Inverse1425) (
  Nat.add (scale (mul3 a b c ⟨0,8,15⟩) case9Inverse1426) (
  Nat.add (scale (mul3 a b c ⟨2,8,15⟩) case9Inverse1427) (
  Nat.add (scale (mul3 a b c ⟨4,8,15⟩) case9Inverse1428) (
  Nat.add (scale (mul3 a b c ⟨6,8,15⟩) case9Inverse1429) (
  Nat.add (scale (mul3 a b c ⟨8,8,15⟩) case9Inverse1430) (
  Nat.add (scale (mul3 a b c ⟨10,8,15⟩) case9Inverse1431) (
  Nat.add (scale (mul3 a b c ⟨12,8,15⟩) case9Inverse1432) (
  Nat.add (scale (mul3 a b c ⟨14,8,15⟩) case9Inverse1433) (
  Nat.add (scale (mul3 a b c ⟨16,8,15⟩) case9Inverse1434) (
  Nat.add (scale (mul3 a b c ⟨0,10,15⟩) case9Inverse1435) (
  Nat.add (scale (mul3 a b c ⟨2,10,15⟩) case9Inverse1436) (
  Nat.add (scale (mul3 a b c ⟨4,10,15⟩) case9Inverse1437) (
  Nat.add (scale (mul3 a b c ⟨6,10,15⟩) case9Inverse1438) (
  Nat.add (scale (mul3 a b c ⟨8,10,15⟩) case9Inverse1439) (
    case9Dot1440 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot1344 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨4,8,14⟩) case9Inverse1344) (
  Nat.add (scale (mul3 a b c ⟨6,8,14⟩) case9Inverse1345) (
  Nat.add (scale (mul3 a b c ⟨8,8,14⟩) case9Inverse1346) (
  Nat.add (scale (mul3 a b c ⟨10,8,14⟩) case9Inverse1347) (
  Nat.add (scale (mul3 a b c ⟨12,8,14⟩) case9Inverse1348) (
  Nat.add (scale (mul3 a b c ⟨14,8,14⟩) case9Inverse1349) (
  Nat.add (scale (mul3 a b c ⟨16,8,14⟩) case9Inverse1350) (
  Nat.add (scale (mul3 a b c ⟨18,8,14⟩) case9Inverse1351) (
  Nat.add (scale (mul3 a b c ⟨0,10,14⟩) case9Inverse1352) (
  Nat.add (scale (mul3 a b c ⟨2,10,14⟩) case9Inverse1353) (
  Nat.add (scale (mul3 a b c ⟨4,10,14⟩) case9Inverse1354) (
  Nat.add (scale (mul3 a b c ⟨6,10,14⟩) case9Inverse1355) (
  Nat.add (scale (mul3 a b c ⟨8,10,14⟩) case9Inverse1356) (
  Nat.add (scale (mul3 a b c ⟨10,10,14⟩) case9Inverse1357) (
  Nat.add (scale (mul3 a b c ⟨12,10,14⟩) case9Inverse1358) (
  Nat.add (scale (mul3 a b c ⟨14,10,14⟩) case9Inverse1359) (
  Nat.add (scale (mul3 a b c ⟨0,12,14⟩) case9Inverse1360) (
  Nat.add (scale (mul3 a b c ⟨2,12,14⟩) case9Inverse1361) (
  Nat.add (scale (mul3 a b c ⟨4,12,14⟩) case9Inverse1362) (
  Nat.add (scale (mul3 a b c ⟨6,12,14⟩) case9Inverse1363) (
  Nat.add (scale (mul3 a b c ⟨8,12,14⟩) case9Inverse1364) (
  Nat.add (scale (mul3 a b c ⟨10,12,14⟩) case9Inverse1365) (
  Nat.add (scale (mul3 a b c ⟨0,14,14⟩) case9Inverse1366) (
  Nat.add (scale (mul3 a b c ⟨2,14,14⟩) case9Inverse1367) (
  Nat.add (scale (mul3 a b c ⟨4,14,14⟩) case9Inverse1368) (
  Nat.add (scale (mul3 a b c ⟨6,14,14⟩) case9Inverse1369) (
  Nat.add (scale (mul3 a b c ⟨0,0,15⟩) case9Inverse1370) (
  Nat.add (scale (mul3 a b c ⟨2,0,15⟩) case9Inverse1371) (
  Nat.add (scale (mul3 a b c ⟨4,0,15⟩) case9Inverse1372) (
  Nat.add (scale (mul3 a b c ⟨6,0,15⟩) case9Inverse1373) (
  Nat.add (scale (mul3 a b c ⟨8,0,15⟩) case9Inverse1374) (
  Nat.add (scale (mul3 a b c ⟨10,0,15⟩) case9Inverse1375) (
  Nat.add (scale (mul3 a b c ⟨12,0,15⟩) case9Inverse1376) (
  Nat.add (scale (mul3 a b c ⟨14,0,15⟩) case9Inverse1377) (
  Nat.add (scale (mul3 a b c ⟨16,0,15⟩) case9Inverse1378) (
  Nat.add (scale (mul3 a b c ⟨18,0,15⟩) case9Inverse1379) (
  Nat.add (scale (mul3 a b c ⟨20,0,15⟩) case9Inverse1380) (
  Nat.add (scale (mul3 a b c ⟨22,0,15⟩) case9Inverse1381) (
  Nat.add (scale (mul3 a b c ⟨24,0,15⟩) case9Inverse1382) (
  Nat.add (scale (mul3 a b c ⟨26,0,15⟩) case9Inverse1383) (
  Nat.add (scale (mul3 a b c ⟨28,0,15⟩) case9Inverse1384) (
  Nat.add (scale (mul3 a b c ⟨30,0,15⟩) case9Inverse1385) (
  Nat.add (scale (mul3 a b c ⟨32,0,15⟩) case9Inverse1386) (
  Nat.add (scale (mul3 a b c ⟨0,2,15⟩) case9Inverse1387) (
  Nat.add (scale (mul3 a b c ⟨2,2,15⟩) case9Inverse1388) (
  Nat.add (scale (mul3 a b c ⟨4,2,15⟩) case9Inverse1389) (
  Nat.add (scale (mul3 a b c ⟨6,2,15⟩) case9Inverse1390) (
  Nat.add (scale (mul3 a b c ⟨8,2,15⟩) case9Inverse1391) (
    case9Dot1392 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot1296 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨20,0,14⟩) case9Inverse1296) (
  Nat.add (scale (mul3 a b c ⟨22,0,14⟩) case9Inverse1297) (
  Nat.add (scale (mul3 a b c ⟨24,0,14⟩) case9Inverse1298) (
  Nat.add (scale (mul3 a b c ⟨26,0,14⟩) case9Inverse1299) (
  Nat.add (scale (mul3 a b c ⟨28,0,14⟩) case9Inverse1300) (
  Nat.add (scale (mul3 a b c ⟨30,0,14⟩) case9Inverse1301) (
  Nat.add (scale (mul3 a b c ⟨32,0,14⟩) case9Inverse1302) (
  Nat.add (scale (mul3 a b c ⟨0,2,14⟩) case9Inverse1303) (
  Nat.add (scale (mul3 a b c ⟨2,2,14⟩) case9Inverse1304) (
  Nat.add (scale (mul3 a b c ⟨4,2,14⟩) case9Inverse1305) (
  Nat.add (scale (mul3 a b c ⟨6,2,14⟩) case9Inverse1306) (
  Nat.add (scale (mul3 a b c ⟨8,2,14⟩) case9Inverse1307) (
  Nat.add (scale (mul3 a b c ⟨10,2,14⟩) case9Inverse1308) (
  Nat.add (scale (mul3 a b c ⟨12,2,14⟩) case9Inverse1309) (
  Nat.add (scale (mul3 a b c ⟨14,2,14⟩) case9Inverse1310) (
  Nat.add (scale (mul3 a b c ⟨16,2,14⟩) case9Inverse1311) (
  Nat.add (scale (mul3 a b c ⟨18,2,14⟩) case9Inverse1312) (
  Nat.add (scale (mul3 a b c ⟨20,2,14⟩) case9Inverse1313) (
  Nat.add (scale (mul3 a b c ⟨22,2,14⟩) case9Inverse1314) (
  Nat.add (scale (mul3 a b c ⟨24,2,14⟩) case9Inverse1315) (
  Nat.add (scale (mul3 a b c ⟨26,2,14⟩) case9Inverse1316) (
  Nat.add (scale (mul3 a b c ⟨28,2,14⟩) case9Inverse1317) (
  Nat.add (scale (mul3 a b c ⟨0,4,14⟩) case9Inverse1318) (
  Nat.add (scale (mul3 a b c ⟨2,4,14⟩) case9Inverse1319) (
  Nat.add (scale (mul3 a b c ⟨4,4,14⟩) case9Inverse1320) (
  Nat.add (scale (mul3 a b c ⟨6,4,14⟩) case9Inverse1321) (
  Nat.add (scale (mul3 a b c ⟨8,4,14⟩) case9Inverse1322) (
  Nat.add (scale (mul3 a b c ⟨10,4,14⟩) case9Inverse1323) (
  Nat.add (scale (mul3 a b c ⟨12,4,14⟩) case9Inverse1324) (
  Nat.add (scale (mul3 a b c ⟨14,4,14⟩) case9Inverse1325) (
  Nat.add (scale (mul3 a b c ⟨16,4,14⟩) case9Inverse1326) (
  Nat.add (scale (mul3 a b c ⟨18,4,14⟩) case9Inverse1327) (
  Nat.add (scale (mul3 a b c ⟨20,4,14⟩) case9Inverse1328) (
  Nat.add (scale (mul3 a b c ⟨22,4,14⟩) case9Inverse1329) (
  Nat.add (scale (mul3 a b c ⟨24,4,14⟩) case9Inverse1330) (
  Nat.add (scale (mul3 a b c ⟨0,6,14⟩) case9Inverse1331) (
  Nat.add (scale (mul3 a b c ⟨2,6,14⟩) case9Inverse1332) (
  Nat.add (scale (mul3 a b c ⟨4,6,14⟩) case9Inverse1333) (
  Nat.add (scale (mul3 a b c ⟨6,6,14⟩) case9Inverse1334) (
  Nat.add (scale (mul3 a b c ⟨8,6,14⟩) case9Inverse1335) (
  Nat.add (scale (mul3 a b c ⟨10,6,14⟩) case9Inverse1336) (
  Nat.add (scale (mul3 a b c ⟨12,6,14⟩) case9Inverse1337) (
  Nat.add (scale (mul3 a b c ⟨14,6,14⟩) case9Inverse1338) (
  Nat.add (scale (mul3 a b c ⟨16,6,14⟩) case9Inverse1339) (
  Nat.add (scale (mul3 a b c ⟨18,6,14⟩) case9Inverse1340) (
  Nat.add (scale (mul3 a b c ⟨20,6,14⟩) case9Inverse1341) (
  Nat.add (scale (mul3 a b c ⟨0,8,14⟩) case9Inverse1342) (
  Nat.add (scale (mul3 a b c ⟨2,8,14⟩) case9Inverse1343) (
    case9Dot1344 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot1248 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨4,6,13⟩) case9Inverse1248) (
  Nat.add (scale (mul3 a b c ⟨6,6,13⟩) case9Inverse1249) (
  Nat.add (scale (mul3 a b c ⟨8,6,13⟩) case9Inverse1250) (
  Nat.add (scale (mul3 a b c ⟨10,6,13⟩) case9Inverse1251) (
  Nat.add (scale (mul3 a b c ⟨12,6,13⟩) case9Inverse1252) (
  Nat.add (scale (mul3 a b c ⟨14,6,13⟩) case9Inverse1253) (
  Nat.add (scale (mul3 a b c ⟨16,6,13⟩) case9Inverse1254) (
  Nat.add (scale (mul3 a b c ⟨18,6,13⟩) case9Inverse1255) (
  Nat.add (scale (mul3 a b c ⟨20,6,13⟩) case9Inverse1256) (
  Nat.add (scale (mul3 a b c ⟨22,6,13⟩) case9Inverse1257) (
  Nat.add (scale (mul3 a b c ⟨0,8,13⟩) case9Inverse1258) (
  Nat.add (scale (mul3 a b c ⟨2,8,13⟩) case9Inverse1259) (
  Nat.add (scale (mul3 a b c ⟨4,8,13⟩) case9Inverse1260) (
  Nat.add (scale (mul3 a b c ⟨6,8,13⟩) case9Inverse1261) (
  Nat.add (scale (mul3 a b c ⟨8,8,13⟩) case9Inverse1262) (
  Nat.add (scale (mul3 a b c ⟨10,8,13⟩) case9Inverse1263) (
  Nat.add (scale (mul3 a b c ⟨12,8,13⟩) case9Inverse1264) (
  Nat.add (scale (mul3 a b c ⟨14,8,13⟩) case9Inverse1265) (
  Nat.add (scale (mul3 a b c ⟨16,8,13⟩) case9Inverse1266) (
  Nat.add (scale (mul3 a b c ⟨18,8,13⟩) case9Inverse1267) (
  Nat.add (scale (mul3 a b c ⟨0,10,13⟩) case9Inverse1268) (
  Nat.add (scale (mul3 a b c ⟨2,10,13⟩) case9Inverse1269) (
  Nat.add (scale (mul3 a b c ⟨4,10,13⟩) case9Inverse1270) (
  Nat.add (scale (mul3 a b c ⟨6,10,13⟩) case9Inverse1271) (
  Nat.add (scale (mul3 a b c ⟨8,10,13⟩) case9Inverse1272) (
  Nat.add (scale (mul3 a b c ⟨10,10,13⟩) case9Inverse1273) (
  Nat.add (scale (mul3 a b c ⟨12,10,13⟩) case9Inverse1274) (
  Nat.add (scale (mul3 a b c ⟨14,10,13⟩) case9Inverse1275) (
  Nat.add (scale (mul3 a b c ⟨0,12,13⟩) case9Inverse1276) (
  Nat.add (scale (mul3 a b c ⟨2,12,13⟩) case9Inverse1277) (
  Nat.add (scale (mul3 a b c ⟨4,12,13⟩) case9Inverse1278) (
  Nat.add (scale (mul3 a b c ⟨6,12,13⟩) case9Inverse1279) (
  Nat.add (scale (mul3 a b c ⟨8,12,13⟩) case9Inverse1280) (
  Nat.add (scale (mul3 a b c ⟨10,12,13⟩) case9Inverse1281) (
  Nat.add (scale (mul3 a b c ⟨0,14,13⟩) case9Inverse1282) (
  Nat.add (scale (mul3 a b c ⟨2,14,13⟩) case9Inverse1283) (
  Nat.add (scale (mul3 a b c ⟨4,14,13⟩) case9Inverse1284) (
  Nat.add (scale (mul3 a b c ⟨6,14,13⟩) case9Inverse1285) (
  Nat.add (scale (mul3 a b c ⟨0,0,14⟩) case9Inverse1286) (
  Nat.add (scale (mul3 a b c ⟨2,0,14⟩) case9Inverse1287) (
  Nat.add (scale (mul3 a b c ⟨4,0,14⟩) case9Inverse1288) (
  Nat.add (scale (mul3 a b c ⟨6,0,14⟩) case9Inverse1289) (
  Nat.add (scale (mul3 a b c ⟨8,0,14⟩) case9Inverse1290) (
  Nat.add (scale (mul3 a b c ⟨10,0,14⟩) case9Inverse1291) (
  Nat.add (scale (mul3 a b c ⟨12,0,14⟩) case9Inverse1292) (
  Nat.add (scale (mul3 a b c ⟨14,0,14⟩) case9Inverse1293) (
  Nat.add (scale (mul3 a b c ⟨16,0,14⟩) case9Inverse1294) (
  Nat.add (scale (mul3 a b c ⟨18,0,14⟩) case9Inverse1295) (
    case9Dot1296 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot1200 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨6,14,12⟩) case9Inverse1200) (
  Nat.add (scale (mul3 a b c ⟨0,0,13⟩) case9Inverse1201) (
  Nat.add (scale (mul3 a b c ⟨2,0,13⟩) case9Inverse1202) (
  Nat.add (scale (mul3 a b c ⟨4,0,13⟩) case9Inverse1203) (
  Nat.add (scale (mul3 a b c ⟨6,0,13⟩) case9Inverse1204) (
  Nat.add (scale (mul3 a b c ⟨8,0,13⟩) case9Inverse1205) (
  Nat.add (scale (mul3 a b c ⟨10,0,13⟩) case9Inverse1206) (
  Nat.add (scale (mul3 a b c ⟨12,0,13⟩) case9Inverse1207) (
  Nat.add (scale (mul3 a b c ⟨14,0,13⟩) case9Inverse1208) (
  Nat.add (scale (mul3 a b c ⟨16,0,13⟩) case9Inverse1209) (
  Nat.add (scale (mul3 a b c ⟨18,0,13⟩) case9Inverse1210) (
  Nat.add (scale (mul3 a b c ⟨20,0,13⟩) case9Inverse1211) (
  Nat.add (scale (mul3 a b c ⟨22,0,13⟩) case9Inverse1212) (
  Nat.add (scale (mul3 a b c ⟨24,0,13⟩) case9Inverse1213) (
  Nat.add (scale (mul3 a b c ⟨26,0,13⟩) case9Inverse1214) (
  Nat.add (scale (mul3 a b c ⟨28,0,13⟩) case9Inverse1215) (
  Nat.add (scale (mul3 a b c ⟨30,0,13⟩) case9Inverse1216) (
  Nat.add (scale (mul3 a b c ⟨32,0,13⟩) case9Inverse1217) (
  Nat.add (scale (mul3 a b c ⟨0,2,13⟩) case9Inverse1218) (
  Nat.add (scale (mul3 a b c ⟨2,2,13⟩) case9Inverse1219) (
  Nat.add (scale (mul3 a b c ⟨4,2,13⟩) case9Inverse1220) (
  Nat.add (scale (mul3 a b c ⟨6,2,13⟩) case9Inverse1221) (
  Nat.add (scale (mul3 a b c ⟨8,2,13⟩) case9Inverse1222) (
  Nat.add (scale (mul3 a b c ⟨10,2,13⟩) case9Inverse1223) (
  Nat.add (scale (mul3 a b c ⟨12,2,13⟩) case9Inverse1224) (
  Nat.add (scale (mul3 a b c ⟨14,2,13⟩) case9Inverse1225) (
  Nat.add (scale (mul3 a b c ⟨16,2,13⟩) case9Inverse1226) (
  Nat.add (scale (mul3 a b c ⟨18,2,13⟩) case9Inverse1227) (
  Nat.add (scale (mul3 a b c ⟨20,2,13⟩) case9Inverse1228) (
  Nat.add (scale (mul3 a b c ⟨22,2,13⟩) case9Inverse1229) (
  Nat.add (scale (mul3 a b c ⟨24,2,13⟩) case9Inverse1230) (
  Nat.add (scale (mul3 a b c ⟨26,2,13⟩) case9Inverse1231) (
  Nat.add (scale (mul3 a b c ⟨28,2,13⟩) case9Inverse1232) (
  Nat.add (scale (mul3 a b c ⟨0,4,13⟩) case9Inverse1233) (
  Nat.add (scale (mul3 a b c ⟨2,4,13⟩) case9Inverse1234) (
  Nat.add (scale (mul3 a b c ⟨4,4,13⟩) case9Inverse1235) (
  Nat.add (scale (mul3 a b c ⟨6,4,13⟩) case9Inverse1236) (
  Nat.add (scale (mul3 a b c ⟨8,4,13⟩) case9Inverse1237) (
  Nat.add (scale (mul3 a b c ⟨10,4,13⟩) case9Inverse1238) (
  Nat.add (scale (mul3 a b c ⟨12,4,13⟩) case9Inverse1239) (
  Nat.add (scale (mul3 a b c ⟨14,4,13⟩) case9Inverse1240) (
  Nat.add (scale (mul3 a b c ⟨16,4,13⟩) case9Inverse1241) (
  Nat.add (scale (mul3 a b c ⟨18,4,13⟩) case9Inverse1242) (
  Nat.add (scale (mul3 a b c ⟨20,4,13⟩) case9Inverse1243) (
  Nat.add (scale (mul3 a b c ⟨22,4,13⟩) case9Inverse1244) (
  Nat.add (scale (mul3 a b c ⟨24,4,13⟩) case9Inverse1245) (
  Nat.add (scale (mul3 a b c ⟨0,6,13⟩) case9Inverse1246) (
  Nat.add (scale (mul3 a b c ⟨2,6,13⟩) case9Inverse1247) (
    case9Dot1248 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot1152 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨10,4,12⟩) case9Inverse1152) (
  Nat.add (scale (mul3 a b c ⟨12,4,12⟩) case9Inverse1153) (
  Nat.add (scale (mul3 a b c ⟨14,4,12⟩) case9Inverse1154) (
  Nat.add (scale (mul3 a b c ⟨16,4,12⟩) case9Inverse1155) (
  Nat.add (scale (mul3 a b c ⟨18,4,12⟩) case9Inverse1156) (
  Nat.add (scale (mul3 a b c ⟨20,4,12⟩) case9Inverse1157) (
  Nat.add (scale (mul3 a b c ⟨22,4,12⟩) case9Inverse1158) (
  Nat.add (scale (mul3 a b c ⟨24,4,12⟩) case9Inverse1159) (
  Nat.add (scale (mul3 a b c ⟨26,4,12⟩) case9Inverse1160) (
  Nat.add (scale (mul3 a b c ⟨0,6,12⟩) case9Inverse1161) (
  Nat.add (scale (mul3 a b c ⟨2,6,12⟩) case9Inverse1162) (
  Nat.add (scale (mul3 a b c ⟨4,6,12⟩) case9Inverse1163) (
  Nat.add (scale (mul3 a b c ⟨6,6,12⟩) case9Inverse1164) (
  Nat.add (scale (mul3 a b c ⟨8,6,12⟩) case9Inverse1165) (
  Nat.add (scale (mul3 a b c ⟨10,6,12⟩) case9Inverse1166) (
  Nat.add (scale (mul3 a b c ⟨12,6,12⟩) case9Inverse1167) (
  Nat.add (scale (mul3 a b c ⟨14,6,12⟩) case9Inverse1168) (
  Nat.add (scale (mul3 a b c ⟨16,6,12⟩) case9Inverse1169) (
  Nat.add (scale (mul3 a b c ⟨18,6,12⟩) case9Inverse1170) (
  Nat.add (scale (mul3 a b c ⟨20,6,12⟩) case9Inverse1171) (
  Nat.add (scale (mul3 a b c ⟨22,6,12⟩) case9Inverse1172) (
  Nat.add (scale (mul3 a b c ⟨0,8,12⟩) case9Inverse1173) (
  Nat.add (scale (mul3 a b c ⟨2,8,12⟩) case9Inverse1174) (
  Nat.add (scale (mul3 a b c ⟨4,8,12⟩) case9Inverse1175) (
  Nat.add (scale (mul3 a b c ⟨6,8,12⟩) case9Inverse1176) (
  Nat.add (scale (mul3 a b c ⟨8,8,12⟩) case9Inverse1177) (
  Nat.add (scale (mul3 a b c ⟨10,8,12⟩) case9Inverse1178) (
  Nat.add (scale (mul3 a b c ⟨12,8,12⟩) case9Inverse1179) (
  Nat.add (scale (mul3 a b c ⟨14,8,12⟩) case9Inverse1180) (
  Nat.add (scale (mul3 a b c ⟨16,8,12⟩) case9Inverse1181) (
  Nat.add (scale (mul3 a b c ⟨18,8,12⟩) case9Inverse1182) (
  Nat.add (scale (mul3 a b c ⟨0,10,12⟩) case9Inverse1183) (
  Nat.add (scale (mul3 a b c ⟨2,10,12⟩) case9Inverse1184) (
  Nat.add (scale (mul3 a b c ⟨4,10,12⟩) case9Inverse1185) (
  Nat.add (scale (mul3 a b c ⟨6,10,12⟩) case9Inverse1186) (
  Nat.add (scale (mul3 a b c ⟨8,10,12⟩) case9Inverse1187) (
  Nat.add (scale (mul3 a b c ⟨10,10,12⟩) case9Inverse1188) (
  Nat.add (scale (mul3 a b c ⟨12,10,12⟩) case9Inverse1189) (
  Nat.add (scale (mul3 a b c ⟨14,10,12⟩) case9Inverse1190) (
  Nat.add (scale (mul3 a b c ⟨0,12,12⟩) case9Inverse1191) (
  Nat.add (scale (mul3 a b c ⟨2,12,12⟩) case9Inverse1192) (
  Nat.add (scale (mul3 a b c ⟨4,12,12⟩) case9Inverse1193) (
  Nat.add (scale (mul3 a b c ⟨6,12,12⟩) case9Inverse1194) (
  Nat.add (scale (mul3 a b c ⟨8,12,12⟩) case9Inverse1195) (
  Nat.add (scale (mul3 a b c ⟨10,12,12⟩) case9Inverse1196) (
  Nat.add (scale (mul3 a b c ⟨0,14,12⟩) case9Inverse1197) (
  Nat.add (scale (mul3 a b c ⟨2,14,12⟩) case9Inverse1198) (
  Nat.add (scale (mul3 a b c ⟨4,14,12⟩) case9Inverse1199) (
    case9Dot1200 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot1104 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨14,10,11⟩) case9Inverse1104) (
  Nat.add (scale (mul3 a b c ⟨0,12,11⟩) case9Inverse1105) (
  Nat.add (scale (mul3 a b c ⟨2,12,11⟩) case9Inverse1106) (
  Nat.add (scale (mul3 a b c ⟨4,12,11⟩) case9Inverse1107) (
  Nat.add (scale (mul3 a b c ⟨6,12,11⟩) case9Inverse1108) (
  Nat.add (scale (mul3 a b c ⟨8,12,11⟩) case9Inverse1109) (
  Nat.add (scale (mul3 a b c ⟨10,12,11⟩) case9Inverse1110) (
  Nat.add (scale (mul3 a b c ⟨0,14,11⟩) case9Inverse1111) (
  Nat.add (scale (mul3 a b c ⟨2,14,11⟩) case9Inverse1112) (
  Nat.add (scale (mul3 a b c ⟨4,14,11⟩) case9Inverse1113) (
  Nat.add (scale (mul3 a b c ⟨6,14,11⟩) case9Inverse1114) (
  Nat.add (scale (mul3 a b c ⟨0,0,12⟩) case9Inverse1115) (
  Nat.add (scale (mul3 a b c ⟨2,0,12⟩) case9Inverse1116) (
  Nat.add (scale (mul3 a b c ⟨4,0,12⟩) case9Inverse1117) (
  Nat.add (scale (mul3 a b c ⟨6,0,12⟩) case9Inverse1118) (
  Nat.add (scale (mul3 a b c ⟨8,0,12⟩) case9Inverse1119) (
  Nat.add (scale (mul3 a b c ⟨10,0,12⟩) case9Inverse1120) (
  Nat.add (scale (mul3 a b c ⟨12,0,12⟩) case9Inverse1121) (
  Nat.add (scale (mul3 a b c ⟨14,0,12⟩) case9Inverse1122) (
  Nat.add (scale (mul3 a b c ⟨16,0,12⟩) case9Inverse1123) (
  Nat.add (scale (mul3 a b c ⟨18,0,12⟩) case9Inverse1124) (
  Nat.add (scale (mul3 a b c ⟨20,0,12⟩) case9Inverse1125) (
  Nat.add (scale (mul3 a b c ⟨22,0,12⟩) case9Inverse1126) (
  Nat.add (scale (mul3 a b c ⟨24,0,12⟩) case9Inverse1127) (
  Nat.add (scale (mul3 a b c ⟨26,0,12⟩) case9Inverse1128) (
  Nat.add (scale (mul3 a b c ⟨28,0,12⟩) case9Inverse1129) (
  Nat.add (scale (mul3 a b c ⟨30,0,12⟩) case9Inverse1130) (
  Nat.add (scale (mul3 a b c ⟨32,0,12⟩) case9Inverse1131) (
  Nat.add (scale (mul3 a b c ⟨0,2,12⟩) case9Inverse1132) (
  Nat.add (scale (mul3 a b c ⟨2,2,12⟩) case9Inverse1133) (
  Nat.add (scale (mul3 a b c ⟨4,2,12⟩) case9Inverse1134) (
  Nat.add (scale (mul3 a b c ⟨6,2,12⟩) case9Inverse1135) (
  Nat.add (scale (mul3 a b c ⟨8,2,12⟩) case9Inverse1136) (
  Nat.add (scale (mul3 a b c ⟨10,2,12⟩) case9Inverse1137) (
  Nat.add (scale (mul3 a b c ⟨12,2,12⟩) case9Inverse1138) (
  Nat.add (scale (mul3 a b c ⟨14,2,12⟩) case9Inverse1139) (
  Nat.add (scale (mul3 a b c ⟨16,2,12⟩) case9Inverse1140) (
  Nat.add (scale (mul3 a b c ⟨18,2,12⟩) case9Inverse1141) (
  Nat.add (scale (mul3 a b c ⟨20,2,12⟩) case9Inverse1142) (
  Nat.add (scale (mul3 a b c ⟨22,2,12⟩) case9Inverse1143) (
  Nat.add (scale (mul3 a b c ⟨24,2,12⟩) case9Inverse1144) (
  Nat.add (scale (mul3 a b c ⟨26,2,12⟩) case9Inverse1145) (
  Nat.add (scale (mul3 a b c ⟨28,2,12⟩) case9Inverse1146) (
  Nat.add (scale (mul3 a b c ⟨0,4,12⟩) case9Inverse1147) (
  Nat.add (scale (mul3 a b c ⟨2,4,12⟩) case9Inverse1148) (
  Nat.add (scale (mul3 a b c ⟨4,4,12⟩) case9Inverse1149) (
  Nat.add (scale (mul3 a b c ⟨6,4,12⟩) case9Inverse1150) (
  Nat.add (scale (mul3 a b c ⟨8,4,12⟩) case9Inverse1151) (
    case9Dot1152 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot1056 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨22,2,11⟩) case9Inverse1056) (
  Nat.add (scale (mul3 a b c ⟨24,2,11⟩) case9Inverse1057) (
  Nat.add (scale (mul3 a b c ⟨26,2,11⟩) case9Inverse1058) (
  Nat.add (scale (mul3 a b c ⟨28,2,11⟩) case9Inverse1059) (
  Nat.add (scale (mul3 a b c ⟨30,2,11⟩) case9Inverse1060) (
  Nat.add (scale (mul3 a b c ⟨0,4,11⟩) case9Inverse1061) (
  Nat.add (scale (mul3 a b c ⟨2,4,11⟩) case9Inverse1062) (
  Nat.add (scale (mul3 a b c ⟨4,4,11⟩) case9Inverse1063) (
  Nat.add (scale (mul3 a b c ⟨6,4,11⟩) case9Inverse1064) (
  Nat.add (scale (mul3 a b c ⟨8,4,11⟩) case9Inverse1065) (
  Nat.add (scale (mul3 a b c ⟨10,4,11⟩) case9Inverse1066) (
  Nat.add (scale (mul3 a b c ⟨12,4,11⟩) case9Inverse1067) (
  Nat.add (scale (mul3 a b c ⟨14,4,11⟩) case9Inverse1068) (
  Nat.add (scale (mul3 a b c ⟨16,4,11⟩) case9Inverse1069) (
  Nat.add (scale (mul3 a b c ⟨18,4,11⟩) case9Inverse1070) (
  Nat.add (scale (mul3 a b c ⟨20,4,11⟩) case9Inverse1071) (
  Nat.add (scale (mul3 a b c ⟨22,4,11⟩) case9Inverse1072) (
  Nat.add (scale (mul3 a b c ⟨24,4,11⟩) case9Inverse1073) (
  Nat.add (scale (mul3 a b c ⟨26,4,11⟩) case9Inverse1074) (
  Nat.add (scale (mul3 a b c ⟨0,6,11⟩) case9Inverse1075) (
  Nat.add (scale (mul3 a b c ⟨2,6,11⟩) case9Inverse1076) (
  Nat.add (scale (mul3 a b c ⟨4,6,11⟩) case9Inverse1077) (
  Nat.add (scale (mul3 a b c ⟨6,6,11⟩) case9Inverse1078) (
  Nat.add (scale (mul3 a b c ⟨8,6,11⟩) case9Inverse1079) (
  Nat.add (scale (mul3 a b c ⟨10,6,11⟩) case9Inverse1080) (
  Nat.add (scale (mul3 a b c ⟨12,6,11⟩) case9Inverse1081) (
  Nat.add (scale (mul3 a b c ⟨14,6,11⟩) case9Inverse1082) (
  Nat.add (scale (mul3 a b c ⟨16,6,11⟩) case9Inverse1083) (
  Nat.add (scale (mul3 a b c ⟨18,6,11⟩) case9Inverse1084) (
  Nat.add (scale (mul3 a b c ⟨20,6,11⟩) case9Inverse1085) (
  Nat.add (scale (mul3 a b c ⟨22,6,11⟩) case9Inverse1086) (
  Nat.add (scale (mul3 a b c ⟨0,8,11⟩) case9Inverse1087) (
  Nat.add (scale (mul3 a b c ⟨2,8,11⟩) case9Inverse1088) (
  Nat.add (scale (mul3 a b c ⟨4,8,11⟩) case9Inverse1089) (
  Nat.add (scale (mul3 a b c ⟨6,8,11⟩) case9Inverse1090) (
  Nat.add (scale (mul3 a b c ⟨8,8,11⟩) case9Inverse1091) (
  Nat.add (scale (mul3 a b c ⟨10,8,11⟩) case9Inverse1092) (
  Nat.add (scale (mul3 a b c ⟨12,8,11⟩) case9Inverse1093) (
  Nat.add (scale (mul3 a b c ⟨14,8,11⟩) case9Inverse1094) (
  Nat.add (scale (mul3 a b c ⟨16,8,11⟩) case9Inverse1095) (
  Nat.add (scale (mul3 a b c ⟨18,8,11⟩) case9Inverse1096) (
  Nat.add (scale (mul3 a b c ⟨0,10,11⟩) case9Inverse1097) (
  Nat.add (scale (mul3 a b c ⟨2,10,11⟩) case9Inverse1098) (
  Nat.add (scale (mul3 a b c ⟨4,10,11⟩) case9Inverse1099) (
  Nat.add (scale (mul3 a b c ⟨6,10,11⟩) case9Inverse1100) (
  Nat.add (scale (mul3 a b c ⟨8,10,11⟩) case9Inverse1101) (
  Nat.add (scale (mul3 a b c ⟨10,10,11⟩) case9Inverse1102) (
  Nat.add (scale (mul3 a b c ⟨12,10,11⟩) case9Inverse1103) (
    case9Dot1104 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot1008 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨18,8,10⟩) case9Inverse1008) (
  Nat.add (scale (mul3 a b c ⟨0,10,10⟩) case9Inverse1009) (
  Nat.add (scale (mul3 a b c ⟨2,10,10⟩) case9Inverse1010) (
  Nat.add (scale (mul3 a b c ⟨4,10,10⟩) case9Inverse1011) (
  Nat.add (scale (mul3 a b c ⟨6,10,10⟩) case9Inverse1012) (
  Nat.add (scale (mul3 a b c ⟨8,10,10⟩) case9Inverse1013) (
  Nat.add (scale (mul3 a b c ⟨10,10,10⟩) case9Inverse1014) (
  Nat.add (scale (mul3 a b c ⟨12,10,10⟩) case9Inverse1015) (
  Nat.add (scale (mul3 a b c ⟨14,10,10⟩) case9Inverse1016) (
  Nat.add (scale (mul3 a b c ⟨0,12,10⟩) case9Inverse1017) (
  Nat.add (scale (mul3 a b c ⟨2,12,10⟩) case9Inverse1018) (
  Nat.add (scale (mul3 a b c ⟨4,12,10⟩) case9Inverse1019) (
  Nat.add (scale (mul3 a b c ⟨6,12,10⟩) case9Inverse1020) (
  Nat.add (scale (mul3 a b c ⟨8,12,10⟩) case9Inverse1021) (
  Nat.add (scale (mul3 a b c ⟨10,12,10⟩) case9Inverse1022) (
  Nat.add (scale (mul3 a b c ⟨0,14,10⟩) case9Inverse1023) (
  Nat.add (scale (mul3 a b c ⟨2,14,10⟩) case9Inverse1024) (
  Nat.add (scale (mul3 a b c ⟨4,14,10⟩) case9Inverse1025) (
  Nat.add (scale (mul3 a b c ⟨6,14,10⟩) case9Inverse1026) (
  Nat.add (scale (mul3 a b c ⟨8,14,10⟩) case9Inverse1027) (
  Nat.add (scale (mul3 a b c ⟨0,0,11⟩) case9Inverse1028) (
  Nat.add (scale (mul3 a b c ⟨2,0,11⟩) case9Inverse1029) (
  Nat.add (scale (mul3 a b c ⟨4,0,11⟩) case9Inverse1030) (
  Nat.add (scale (mul3 a b c ⟨6,0,11⟩) case9Inverse1031) (
  Nat.add (scale (mul3 a b c ⟨8,0,11⟩) case9Inverse1032) (
  Nat.add (scale (mul3 a b c ⟨10,0,11⟩) case9Inverse1033) (
  Nat.add (scale (mul3 a b c ⟨12,0,11⟩) case9Inverse1034) (
  Nat.add (scale (mul3 a b c ⟨14,0,11⟩) case9Inverse1035) (
  Nat.add (scale (mul3 a b c ⟨16,0,11⟩) case9Inverse1036) (
  Nat.add (scale (mul3 a b c ⟨18,0,11⟩) case9Inverse1037) (
  Nat.add (scale (mul3 a b c ⟨20,0,11⟩) case9Inverse1038) (
  Nat.add (scale (mul3 a b c ⟨22,0,11⟩) case9Inverse1039) (
  Nat.add (scale (mul3 a b c ⟨24,0,11⟩) case9Inverse1040) (
  Nat.add (scale (mul3 a b c ⟨26,0,11⟩) case9Inverse1041) (
  Nat.add (scale (mul3 a b c ⟨28,0,11⟩) case9Inverse1042) (
  Nat.add (scale (mul3 a b c ⟨30,0,11⟩) case9Inverse1043) (
  Nat.add (scale (mul3 a b c ⟨32,0,11⟩) case9Inverse1044) (
  Nat.add (scale (mul3 a b c ⟨0,2,11⟩) case9Inverse1045) (
  Nat.add (scale (mul3 a b c ⟨2,2,11⟩) case9Inverse1046) (
  Nat.add (scale (mul3 a b c ⟨4,2,11⟩) case9Inverse1047) (
  Nat.add (scale (mul3 a b c ⟨6,2,11⟩) case9Inverse1048) (
  Nat.add (scale (mul3 a b c ⟨8,2,11⟩) case9Inverse1049) (
  Nat.add (scale (mul3 a b c ⟨10,2,11⟩) case9Inverse1050) (
  Nat.add (scale (mul3 a b c ⟨12,2,11⟩) case9Inverse1051) (
  Nat.add (scale (mul3 a b c ⟨14,2,11⟩) case9Inverse1052) (
  Nat.add (scale (mul3 a b c ⟨16,2,11⟩) case9Inverse1053) (
  Nat.add (scale (mul3 a b c ⟨18,2,11⟩) case9Inverse1054) (
  Nat.add (scale (mul3 a b c ⟨20,2,11⟩) case9Inverse1055) (
    case9Dot1056 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot960 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨6,2,10⟩) case9Inverse960) (
  Nat.add (scale (mul3 a b c ⟨8,2,10⟩) case9Inverse961) (
  Nat.add (scale (mul3 a b c ⟨10,2,10⟩) case9Inverse962) (
  Nat.add (scale (mul3 a b c ⟨12,2,10⟩) case9Inverse963) (
  Nat.add (scale (mul3 a b c ⟨14,2,10⟩) case9Inverse964) (
  Nat.add (scale (mul3 a b c ⟨16,2,10⟩) case9Inverse965) (
  Nat.add (scale (mul3 a b c ⟨18,2,10⟩) case9Inverse966) (
  Nat.add (scale (mul3 a b c ⟨20,2,10⟩) case9Inverse967) (
  Nat.add (scale (mul3 a b c ⟨22,2,10⟩) case9Inverse968) (
  Nat.add (scale (mul3 a b c ⟨24,2,10⟩) case9Inverse969) (
  Nat.add (scale (mul3 a b c ⟨26,2,10⟩) case9Inverse970) (
  Nat.add (scale (mul3 a b c ⟨28,2,10⟩) case9Inverse971) (
  Nat.add (scale (mul3 a b c ⟨30,2,10⟩) case9Inverse972) (
  Nat.add (scale (mul3 a b c ⟨0,4,10⟩) case9Inverse973) (
  Nat.add (scale (mul3 a b c ⟨2,4,10⟩) case9Inverse974) (
  Nat.add (scale (mul3 a b c ⟨4,4,10⟩) case9Inverse975) (
  Nat.add (scale (mul3 a b c ⟨6,4,10⟩) case9Inverse976) (
  Nat.add (scale (mul3 a b c ⟨8,4,10⟩) case9Inverse977) (
  Nat.add (scale (mul3 a b c ⟨10,4,10⟩) case9Inverse978) (
  Nat.add (scale (mul3 a b c ⟨12,4,10⟩) case9Inverse979) (
  Nat.add (scale (mul3 a b c ⟨14,4,10⟩) case9Inverse980) (
  Nat.add (scale (mul3 a b c ⟨16,4,10⟩) case9Inverse981) (
  Nat.add (scale (mul3 a b c ⟨18,4,10⟩) case9Inverse982) (
  Nat.add (scale (mul3 a b c ⟨20,4,10⟩) case9Inverse983) (
  Nat.add (scale (mul3 a b c ⟨22,4,10⟩) case9Inverse984) (
  Nat.add (scale (mul3 a b c ⟨24,4,10⟩) case9Inverse985) (
  Nat.add (scale (mul3 a b c ⟨26,4,10⟩) case9Inverse986) (
  Nat.add (scale (mul3 a b c ⟨0,6,10⟩) case9Inverse987) (
  Nat.add (scale (mul3 a b c ⟨2,6,10⟩) case9Inverse988) (
  Nat.add (scale (mul3 a b c ⟨4,6,10⟩) case9Inverse989) (
  Nat.add (scale (mul3 a b c ⟨6,6,10⟩) case9Inverse990) (
  Nat.add (scale (mul3 a b c ⟨8,6,10⟩) case9Inverse991) (
  Nat.add (scale (mul3 a b c ⟨10,6,10⟩) case9Inverse992) (
  Nat.add (scale (mul3 a b c ⟨12,6,10⟩) case9Inverse993) (
  Nat.add (scale (mul3 a b c ⟨14,6,10⟩) case9Inverse994) (
  Nat.add (scale (mul3 a b c ⟨16,6,10⟩) case9Inverse995) (
  Nat.add (scale (mul3 a b c ⟨18,6,10⟩) case9Inverse996) (
  Nat.add (scale (mul3 a b c ⟨20,6,10⟩) case9Inverse997) (
  Nat.add (scale (mul3 a b c ⟨22,6,10⟩) case9Inverse998) (
  Nat.add (scale (mul3 a b c ⟨0,8,10⟩) case9Inverse999) (
  Nat.add (scale (mul3 a b c ⟨2,8,10⟩) case9Inverse1000) (
  Nat.add (scale (mul3 a b c ⟨4,8,10⟩) case9Inverse1001) (
  Nat.add (scale (mul3 a b c ⟨6,8,10⟩) case9Inverse1002) (
  Nat.add (scale (mul3 a b c ⟨8,8,10⟩) case9Inverse1003) (
  Nat.add (scale (mul3 a b c ⟨10,8,10⟩) case9Inverse1004) (
  Nat.add (scale (mul3 a b c ⟨12,8,10⟩) case9Inverse1005) (
  Nat.add (scale (mul3 a b c ⟨14,8,10⟩) case9Inverse1006) (
  Nat.add (scale (mul3 a b c ⟨16,8,10⟩) case9Inverse1007) (
    case9Dot1008 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot912 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨6,8,9⟩) case9Inverse912) (
  Nat.add (scale (mul3 a b c ⟨8,8,9⟩) case9Inverse913) (
  Nat.add (scale (mul3 a b c ⟨10,8,9⟩) case9Inverse914) (
  Nat.add (scale (mul3 a b c ⟨12,8,9⟩) case9Inverse915) (
  Nat.add (scale (mul3 a b c ⟨14,8,9⟩) case9Inverse916) (
  Nat.add (scale (mul3 a b c ⟨16,8,9⟩) case9Inverse917) (
  Nat.add (scale (mul3 a b c ⟨18,8,9⟩) case9Inverse918) (
  Nat.add (scale (mul3 a b c ⟨0,10,9⟩) case9Inverse919) (
  Nat.add (scale (mul3 a b c ⟨2,10,9⟩) case9Inverse920) (
  Nat.add (scale (mul3 a b c ⟨4,10,9⟩) case9Inverse921) (
  Nat.add (scale (mul3 a b c ⟨6,10,9⟩) case9Inverse922) (
  Nat.add (scale (mul3 a b c ⟨8,10,9⟩) case9Inverse923) (
  Nat.add (scale (mul3 a b c ⟨10,10,9⟩) case9Inverse924) (
  Nat.add (scale (mul3 a b c ⟨12,10,9⟩) case9Inverse925) (
  Nat.add (scale (mul3 a b c ⟨14,10,9⟩) case9Inverse926) (
  Nat.add (scale (mul3 a b c ⟨0,12,9⟩) case9Inverse927) (
  Nat.add (scale (mul3 a b c ⟨2,12,9⟩) case9Inverse928) (
  Nat.add (scale (mul3 a b c ⟨4,12,9⟩) case9Inverse929) (
  Nat.add (scale (mul3 a b c ⟨6,12,9⟩) case9Inverse930) (
  Nat.add (scale (mul3 a b c ⟨8,12,9⟩) case9Inverse931) (
  Nat.add (scale (mul3 a b c ⟨10,12,9⟩) case9Inverse932) (
  Nat.add (scale (mul3 a b c ⟨12,12,9⟩) case9Inverse933) (
  Nat.add (scale (mul3 a b c ⟨0,14,9⟩) case9Inverse934) (
  Nat.add (scale (mul3 a b c ⟨2,14,9⟩) case9Inverse935) (
  Nat.add (scale (mul3 a b c ⟨4,14,9⟩) case9Inverse936) (
  Nat.add (scale (mul3 a b c ⟨6,14,9⟩) case9Inverse937) (
  Nat.add (scale (mul3 a b c ⟨8,14,9⟩) case9Inverse938) (
  Nat.add (scale (mul3 a b c ⟨0,0,10⟩) case9Inverse939) (
  Nat.add (scale (mul3 a b c ⟨2,0,10⟩) case9Inverse940) (
  Nat.add (scale (mul3 a b c ⟨4,0,10⟩) case9Inverse941) (
  Nat.add (scale (mul3 a b c ⟨6,0,10⟩) case9Inverse942) (
  Nat.add (scale (mul3 a b c ⟨8,0,10⟩) case9Inverse943) (
  Nat.add (scale (mul3 a b c ⟨10,0,10⟩) case9Inverse944) (
  Nat.add (scale (mul3 a b c ⟨12,0,10⟩) case9Inverse945) (
  Nat.add (scale (mul3 a b c ⟨14,0,10⟩) case9Inverse946) (
  Nat.add (scale (mul3 a b c ⟨16,0,10⟩) case9Inverse947) (
  Nat.add (scale (mul3 a b c ⟨18,0,10⟩) case9Inverse948) (
  Nat.add (scale (mul3 a b c ⟨20,0,10⟩) case9Inverse949) (
  Nat.add (scale (mul3 a b c ⟨22,0,10⟩) case9Inverse950) (
  Nat.add (scale (mul3 a b c ⟨24,0,10⟩) case9Inverse951) (
  Nat.add (scale (mul3 a b c ⟨26,0,10⟩) case9Inverse952) (
  Nat.add (scale (mul3 a b c ⟨28,0,10⟩) case9Inverse953) (
  Nat.add (scale (mul3 a b c ⟨30,0,10⟩) case9Inverse954) (
  Nat.add (scale (mul3 a b c ⟨32,0,10⟩) case9Inverse955) (
  Nat.add (scale (mul3 a b c ⟨34,0,10⟩) case9Inverse956) (
  Nat.add (scale (mul3 a b c ⟨0,2,10⟩) case9Inverse957) (
  Nat.add (scale (mul3 a b c ⟨2,2,10⟩) case9Inverse958) (
  Nat.add (scale (mul3 a b c ⟨4,2,10⟩) case9Inverse959) (
    case9Dot960 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot864 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨30,0,9⟩) case9Inverse864) (
  Nat.add (scale (mul3 a b c ⟨32,0,9⟩) case9Inverse865) (
  Nat.add (scale (mul3 a b c ⟨34,0,9⟩) case9Inverse866) (
  Nat.add (scale (mul3 a b c ⟨0,2,9⟩) case9Inverse867) (
  Nat.add (scale (mul3 a b c ⟨2,2,9⟩) case9Inverse868) (
  Nat.add (scale (mul3 a b c ⟨4,2,9⟩) case9Inverse869) (
  Nat.add (scale (mul3 a b c ⟨6,2,9⟩) case9Inverse870) (
  Nat.add (scale (mul3 a b c ⟨8,2,9⟩) case9Inverse871) (
  Nat.add (scale (mul3 a b c ⟨10,2,9⟩) case9Inverse872) (
  Nat.add (scale (mul3 a b c ⟨12,2,9⟩) case9Inverse873) (
  Nat.add (scale (mul3 a b c ⟨14,2,9⟩) case9Inverse874) (
  Nat.add (scale (mul3 a b c ⟨16,2,9⟩) case9Inverse875) (
  Nat.add (scale (mul3 a b c ⟨18,2,9⟩) case9Inverse876) (
  Nat.add (scale (mul3 a b c ⟨20,2,9⟩) case9Inverse877) (
  Nat.add (scale (mul3 a b c ⟨22,2,9⟩) case9Inverse878) (
  Nat.add (scale (mul3 a b c ⟨24,2,9⟩) case9Inverse879) (
  Nat.add (scale (mul3 a b c ⟨26,2,9⟩) case9Inverse880) (
  Nat.add (scale (mul3 a b c ⟨28,2,9⟩) case9Inverse881) (
  Nat.add (scale (mul3 a b c ⟨30,2,9⟩) case9Inverse882) (
  Nat.add (scale (mul3 a b c ⟨0,4,9⟩) case9Inverse883) (
  Nat.add (scale (mul3 a b c ⟨2,4,9⟩) case9Inverse884) (
  Nat.add (scale (mul3 a b c ⟨4,4,9⟩) case9Inverse885) (
  Nat.add (scale (mul3 a b c ⟨6,4,9⟩) case9Inverse886) (
  Nat.add (scale (mul3 a b c ⟨8,4,9⟩) case9Inverse887) (
  Nat.add (scale (mul3 a b c ⟨10,4,9⟩) case9Inverse888) (
  Nat.add (scale (mul3 a b c ⟨12,4,9⟩) case9Inverse889) (
  Nat.add (scale (mul3 a b c ⟨14,4,9⟩) case9Inverse890) (
  Nat.add (scale (mul3 a b c ⟨16,4,9⟩) case9Inverse891) (
  Nat.add (scale (mul3 a b c ⟨18,4,9⟩) case9Inverse892) (
  Nat.add (scale (mul3 a b c ⟨20,4,9⟩) case9Inverse893) (
  Nat.add (scale (mul3 a b c ⟨22,4,9⟩) case9Inverse894) (
  Nat.add (scale (mul3 a b c ⟨24,4,9⟩) case9Inverse895) (
  Nat.add (scale (mul3 a b c ⟨26,4,9⟩) case9Inverse896) (
  Nat.add (scale (mul3 a b c ⟨0,6,9⟩) case9Inverse897) (
  Nat.add (scale (mul3 a b c ⟨2,6,9⟩) case9Inverse898) (
  Nat.add (scale (mul3 a b c ⟨4,6,9⟩) case9Inverse899) (
  Nat.add (scale (mul3 a b c ⟨6,6,9⟩) case9Inverse900) (
  Nat.add (scale (mul3 a b c ⟨8,6,9⟩) case9Inverse901) (
  Nat.add (scale (mul3 a b c ⟨10,6,9⟩) case9Inverse902) (
  Nat.add (scale (mul3 a b c ⟨12,6,9⟩) case9Inverse903) (
  Nat.add (scale (mul3 a b c ⟨14,6,9⟩) case9Inverse904) (
  Nat.add (scale (mul3 a b c ⟨16,6,9⟩) case9Inverse905) (
  Nat.add (scale (mul3 a b c ⟨18,6,9⟩) case9Inverse906) (
  Nat.add (scale (mul3 a b c ⟨20,6,9⟩) case9Inverse907) (
  Nat.add (scale (mul3 a b c ⟨22,6,9⟩) case9Inverse908) (
  Nat.add (scale (mul3 a b c ⟨0,8,9⟩) case9Inverse909) (
  Nat.add (scale (mul3 a b c ⟨2,8,9⟩) case9Inverse910) (
  Nat.add (scale (mul3 a b c ⟨4,8,9⟩) case9Inverse911) (
    case9Dot912 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot816 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨20,6,8⟩) case9Inverse816) (
  Nat.add (scale (mul3 a b c ⟨22,6,8⟩) case9Inverse817) (
  Nat.add (scale (mul3 a b c ⟨0,8,8⟩) case9Inverse818) (
  Nat.add (scale (mul3 a b c ⟨2,8,8⟩) case9Inverse819) (
  Nat.add (scale (mul3 a b c ⟨4,8,8⟩) case9Inverse820) (
  Nat.add (scale (mul3 a b c ⟨6,8,8⟩) case9Inverse821) (
  Nat.add (scale (mul3 a b c ⟨8,8,8⟩) case9Inverse822) (
  Nat.add (scale (mul3 a b c ⟨10,8,8⟩) case9Inverse823) (
  Nat.add (scale (mul3 a b c ⟨12,8,8⟩) case9Inverse824) (
  Nat.add (scale (mul3 a b c ⟨14,8,8⟩) case9Inverse825) (
  Nat.add (scale (mul3 a b c ⟨16,8,8⟩) case9Inverse826) (
  Nat.add (scale (mul3 a b c ⟨18,8,8⟩) case9Inverse827) (
  Nat.add (scale (mul3 a b c ⟨0,10,8⟩) case9Inverse828) (
  Nat.add (scale (mul3 a b c ⟨2,10,8⟩) case9Inverse829) (
  Nat.add (scale (mul3 a b c ⟨4,10,8⟩) case9Inverse830) (
  Nat.add (scale (mul3 a b c ⟨6,10,8⟩) case9Inverse831) (
  Nat.add (scale (mul3 a b c ⟨8,10,8⟩) case9Inverse832) (
  Nat.add (scale (mul3 a b c ⟨10,10,8⟩) case9Inverse833) (
  Nat.add (scale (mul3 a b c ⟨12,10,8⟩) case9Inverse834) (
  Nat.add (scale (mul3 a b c ⟨14,10,8⟩) case9Inverse835) (
  Nat.add (scale (mul3 a b c ⟨16,10,8⟩) case9Inverse836) (
  Nat.add (scale (mul3 a b c ⟨0,12,8⟩) case9Inverse837) (
  Nat.add (scale (mul3 a b c ⟨2,12,8⟩) case9Inverse838) (
  Nat.add (scale (mul3 a b c ⟨4,12,8⟩) case9Inverse839) (
  Nat.add (scale (mul3 a b c ⟨6,12,8⟩) case9Inverse840) (
  Nat.add (scale (mul3 a b c ⟨8,12,8⟩) case9Inverse841) (
  Nat.add (scale (mul3 a b c ⟨10,12,8⟩) case9Inverse842) (
  Nat.add (scale (mul3 a b c ⟨12,12,8⟩) case9Inverse843) (
  Nat.add (scale (mul3 a b c ⟨0,14,8⟩) case9Inverse844) (
  Nat.add (scale (mul3 a b c ⟨2,14,8⟩) case9Inverse845) (
  Nat.add (scale (mul3 a b c ⟨4,14,8⟩) case9Inverse846) (
  Nat.add (scale (mul3 a b c ⟨6,14,8⟩) case9Inverse847) (
  Nat.add (scale (mul3 a b c ⟨8,14,8⟩) case9Inverse848) (
  Nat.add (scale (mul3 a b c ⟨0,0,9⟩) case9Inverse849) (
  Nat.add (scale (mul3 a b c ⟨2,0,9⟩) case9Inverse850) (
  Nat.add (scale (mul3 a b c ⟨4,0,9⟩) case9Inverse851) (
  Nat.add (scale (mul3 a b c ⟨6,0,9⟩) case9Inverse852) (
  Nat.add (scale (mul3 a b c ⟨8,0,9⟩) case9Inverse853) (
  Nat.add (scale (mul3 a b c ⟨10,0,9⟩) case9Inverse854) (
  Nat.add (scale (mul3 a b c ⟨12,0,9⟩) case9Inverse855) (
  Nat.add (scale (mul3 a b c ⟨14,0,9⟩) case9Inverse856) (
  Nat.add (scale (mul3 a b c ⟨16,0,9⟩) case9Inverse857) (
  Nat.add (scale (mul3 a b c ⟨18,0,9⟩) case9Inverse858) (
  Nat.add (scale (mul3 a b c ⟨20,0,9⟩) case9Inverse859) (
  Nat.add (scale (mul3 a b c ⟨22,0,9⟩) case9Inverse860) (
  Nat.add (scale (mul3 a b c ⟨24,0,9⟩) case9Inverse861) (
  Nat.add (scale (mul3 a b c ⟨26,0,9⟩) case9Inverse862) (
  Nat.add (scale (mul3 a b c ⟨28,0,9⟩) case9Inverse863) (
    case9Dot864 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot768 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨20,0,8⟩) case9Inverse768) (
  Nat.add (scale (mul3 a b c ⟨22,0,8⟩) case9Inverse769) (
  Nat.add (scale (mul3 a b c ⟨24,0,8⟩) case9Inverse770) (
  Nat.add (scale (mul3 a b c ⟨26,0,8⟩) case9Inverse771) (
  Nat.add (scale (mul3 a b c ⟨28,0,8⟩) case9Inverse772) (
  Nat.add (scale (mul3 a b c ⟨30,0,8⟩) case9Inverse773) (
  Nat.add (scale (mul3 a b c ⟨32,0,8⟩) case9Inverse774) (
  Nat.add (scale (mul3 a b c ⟨34,0,8⟩) case9Inverse775) (
  Nat.add (scale (mul3 a b c ⟨0,2,8⟩) case9Inverse776) (
  Nat.add (scale (mul3 a b c ⟨2,2,8⟩) case9Inverse777) (
  Nat.add (scale (mul3 a b c ⟨4,2,8⟩) case9Inverse778) (
  Nat.add (scale (mul3 a b c ⟨6,2,8⟩) case9Inverse779) (
  Nat.add (scale (mul3 a b c ⟨8,2,8⟩) case9Inverse780) (
  Nat.add (scale (mul3 a b c ⟨10,2,8⟩) case9Inverse781) (
  Nat.add (scale (mul3 a b c ⟨12,2,8⟩) case9Inverse782) (
  Nat.add (scale (mul3 a b c ⟨14,2,8⟩) case9Inverse783) (
  Nat.add (scale (mul3 a b c ⟨16,2,8⟩) case9Inverse784) (
  Nat.add (scale (mul3 a b c ⟨18,2,8⟩) case9Inverse785) (
  Nat.add (scale (mul3 a b c ⟨20,2,8⟩) case9Inverse786) (
  Nat.add (scale (mul3 a b c ⟨22,2,8⟩) case9Inverse787) (
  Nat.add (scale (mul3 a b c ⟨24,2,8⟩) case9Inverse788) (
  Nat.add (scale (mul3 a b c ⟨26,2,8⟩) case9Inverse789) (
  Nat.add (scale (mul3 a b c ⟨28,2,8⟩) case9Inverse790) (
  Nat.add (scale (mul3 a b c ⟨30,2,8⟩) case9Inverse791) (
  Nat.add (scale (mul3 a b c ⟨0,4,8⟩) case9Inverse792) (
  Nat.add (scale (mul3 a b c ⟨2,4,8⟩) case9Inverse793) (
  Nat.add (scale (mul3 a b c ⟨4,4,8⟩) case9Inverse794) (
  Nat.add (scale (mul3 a b c ⟨6,4,8⟩) case9Inverse795) (
  Nat.add (scale (mul3 a b c ⟨8,4,8⟩) case9Inverse796) (
  Nat.add (scale (mul3 a b c ⟨10,4,8⟩) case9Inverse797) (
  Nat.add (scale (mul3 a b c ⟨12,4,8⟩) case9Inverse798) (
  Nat.add (scale (mul3 a b c ⟨14,4,8⟩) case9Inverse799) (
  Nat.add (scale (mul3 a b c ⟨16,4,8⟩) case9Inverse800) (
  Nat.add (scale (mul3 a b c ⟨18,4,8⟩) case9Inverse801) (
  Nat.add (scale (mul3 a b c ⟨20,4,8⟩) case9Inverse802) (
  Nat.add (scale (mul3 a b c ⟨22,4,8⟩) case9Inverse803) (
  Nat.add (scale (mul3 a b c ⟨24,4,8⟩) case9Inverse804) (
  Nat.add (scale (mul3 a b c ⟨26,4,8⟩) case9Inverse805) (
  Nat.add (scale (mul3 a b c ⟨0,6,8⟩) case9Inverse806) (
  Nat.add (scale (mul3 a b c ⟨2,6,8⟩) case9Inverse807) (
  Nat.add (scale (mul3 a b c ⟨4,6,8⟩) case9Inverse808) (
  Nat.add (scale (mul3 a b c ⟨6,6,8⟩) case9Inverse809) (
  Nat.add (scale (mul3 a b c ⟨8,6,8⟩) case9Inverse810) (
  Nat.add (scale (mul3 a b c ⟨10,6,8⟩) case9Inverse811) (
  Nat.add (scale (mul3 a b c ⟨12,6,8⟩) case9Inverse812) (
  Nat.add (scale (mul3 a b c ⟨14,6,8⟩) case9Inverse813) (
  Nat.add (scale (mul3 a b c ⟨16,6,8⟩) case9Inverse814) (
  Nat.add (scale (mul3 a b c ⟨18,6,8⟩) case9Inverse815) (
    case9Dot816 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot720 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨12,6,7⟩) case9Inverse720) (
  Nat.add (scale (mul3 a b c ⟨14,6,7⟩) case9Inverse721) (
  Nat.add (scale (mul3 a b c ⟨16,6,7⟩) case9Inverse722) (
  Nat.add (scale (mul3 a b c ⟨18,6,7⟩) case9Inverse723) (
  Nat.add (scale (mul3 a b c ⟨20,6,7⟩) case9Inverse724) (
  Nat.add (scale (mul3 a b c ⟨22,6,7⟩) case9Inverse725) (
  Nat.add (scale (mul3 a b c ⟨0,8,7⟩) case9Inverse726) (
  Nat.add (scale (mul3 a b c ⟨2,8,7⟩) case9Inverse727) (
  Nat.add (scale (mul3 a b c ⟨4,8,7⟩) case9Inverse728) (
  Nat.add (scale (mul3 a b c ⟨6,8,7⟩) case9Inverse729) (
  Nat.add (scale (mul3 a b c ⟨8,8,7⟩) case9Inverse730) (
  Nat.add (scale (mul3 a b c ⟨10,8,7⟩) case9Inverse731) (
  Nat.add (scale (mul3 a b c ⟨12,8,7⟩) case9Inverse732) (
  Nat.add (scale (mul3 a b c ⟨14,8,7⟩) case9Inverse733) (
  Nat.add (scale (mul3 a b c ⟨16,8,7⟩) case9Inverse734) (
  Nat.add (scale (mul3 a b c ⟨18,8,7⟩) case9Inverse735) (
  Nat.add (scale (mul3 a b c ⟨20,8,7⟩) case9Inverse736) (
  Nat.add (scale (mul3 a b c ⟨0,10,7⟩) case9Inverse737) (
  Nat.add (scale (mul3 a b c ⟨2,10,7⟩) case9Inverse738) (
  Nat.add (scale (mul3 a b c ⟨4,10,7⟩) case9Inverse739) (
  Nat.add (scale (mul3 a b c ⟨6,10,7⟩) case9Inverse740) (
  Nat.add (scale (mul3 a b c ⟨8,10,7⟩) case9Inverse741) (
  Nat.add (scale (mul3 a b c ⟨10,10,7⟩) case9Inverse742) (
  Nat.add (scale (mul3 a b c ⟨12,10,7⟩) case9Inverse743) (
  Nat.add (scale (mul3 a b c ⟨14,10,7⟩) case9Inverse744) (
  Nat.add (scale (mul3 a b c ⟨16,10,7⟩) case9Inverse745) (
  Nat.add (scale (mul3 a b c ⟨0,12,7⟩) case9Inverse746) (
  Nat.add (scale (mul3 a b c ⟨2,12,7⟩) case9Inverse747) (
  Nat.add (scale (mul3 a b c ⟨4,12,7⟩) case9Inverse748) (
  Nat.add (scale (mul3 a b c ⟨6,12,7⟩) case9Inverse749) (
  Nat.add (scale (mul3 a b c ⟨8,12,7⟩) case9Inverse750) (
  Nat.add (scale (mul3 a b c ⟨10,12,7⟩) case9Inverse751) (
  Nat.add (scale (mul3 a b c ⟨12,12,7⟩) case9Inverse752) (
  Nat.add (scale (mul3 a b c ⟨0,14,7⟩) case9Inverse753) (
  Nat.add (scale (mul3 a b c ⟨2,14,7⟩) case9Inverse754) (
  Nat.add (scale (mul3 a b c ⟨4,14,7⟩) case9Inverse755) (
  Nat.add (scale (mul3 a b c ⟨6,14,7⟩) case9Inverse756) (
  Nat.add (scale (mul3 a b c ⟨8,14,7⟩) case9Inverse757) (
  Nat.add (scale (mul3 a b c ⟨0,0,8⟩) case9Inverse758) (
  Nat.add (scale (mul3 a b c ⟨2,0,8⟩) case9Inverse759) (
  Nat.add (scale (mul3 a b c ⟨4,0,8⟩) case9Inverse760) (
  Nat.add (scale (mul3 a b c ⟨6,0,8⟩) case9Inverse761) (
  Nat.add (scale (mul3 a b c ⟨8,0,8⟩) case9Inverse762) (
  Nat.add (scale (mul3 a b c ⟨10,0,8⟩) case9Inverse763) (
  Nat.add (scale (mul3 a b c ⟨12,0,8⟩) case9Inverse764) (
  Nat.add (scale (mul3 a b c ⟨14,0,8⟩) case9Inverse765) (
  Nat.add (scale (mul3 a b c ⟨16,0,8⟩) case9Inverse766) (
  Nat.add (scale (mul3 a b c ⟨18,0,8⟩) case9Inverse767) (
    case9Dot768 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot672 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨12,0,7⟩) case9Inverse672) (
  Nat.add (scale (mul3 a b c ⟨14,0,7⟩) case9Inverse673) (
  Nat.add (scale (mul3 a b c ⟨16,0,7⟩) case9Inverse674) (
  Nat.add (scale (mul3 a b c ⟨18,0,7⟩) case9Inverse675) (
  Nat.add (scale (mul3 a b c ⟨20,0,7⟩) case9Inverse676) (
  Nat.add (scale (mul3 a b c ⟨22,0,7⟩) case9Inverse677) (
  Nat.add (scale (mul3 a b c ⟨24,0,7⟩) case9Inverse678) (
  Nat.add (scale (mul3 a b c ⟨26,0,7⟩) case9Inverse679) (
  Nat.add (scale (mul3 a b c ⟨28,0,7⟩) case9Inverse680) (
  Nat.add (scale (mul3 a b c ⟨30,0,7⟩) case9Inverse681) (
  Nat.add (scale (mul3 a b c ⟨32,0,7⟩) case9Inverse682) (
  Nat.add (scale (mul3 a b c ⟨34,0,7⟩) case9Inverse683) (
  Nat.add (scale (mul3 a b c ⟨0,2,7⟩) case9Inverse684) (
  Nat.add (scale (mul3 a b c ⟨2,2,7⟩) case9Inverse685) (
  Nat.add (scale (mul3 a b c ⟨4,2,7⟩) case9Inverse686) (
  Nat.add (scale (mul3 a b c ⟨6,2,7⟩) case9Inverse687) (
  Nat.add (scale (mul3 a b c ⟨8,2,7⟩) case9Inverse688) (
  Nat.add (scale (mul3 a b c ⟨10,2,7⟩) case9Inverse689) (
  Nat.add (scale (mul3 a b c ⟨12,2,7⟩) case9Inverse690) (
  Nat.add (scale (mul3 a b c ⟨14,2,7⟩) case9Inverse691) (
  Nat.add (scale (mul3 a b c ⟨16,2,7⟩) case9Inverse692) (
  Nat.add (scale (mul3 a b c ⟨18,2,7⟩) case9Inverse693) (
  Nat.add (scale (mul3 a b c ⟨20,2,7⟩) case9Inverse694) (
  Nat.add (scale (mul3 a b c ⟨22,2,7⟩) case9Inverse695) (
  Nat.add (scale (mul3 a b c ⟨24,2,7⟩) case9Inverse696) (
  Nat.add (scale (mul3 a b c ⟨26,2,7⟩) case9Inverse697) (
  Nat.add (scale (mul3 a b c ⟨28,2,7⟩) case9Inverse698) (
  Nat.add (scale (mul3 a b c ⟨30,2,7⟩) case9Inverse699) (
  Nat.add (scale (mul3 a b c ⟨0,4,7⟩) case9Inverse700) (
  Nat.add (scale (mul3 a b c ⟨2,4,7⟩) case9Inverse701) (
  Nat.add (scale (mul3 a b c ⟨4,4,7⟩) case9Inverse702) (
  Nat.add (scale (mul3 a b c ⟨6,4,7⟩) case9Inverse703) (
  Nat.add (scale (mul3 a b c ⟨8,4,7⟩) case9Inverse704) (
  Nat.add (scale (mul3 a b c ⟨10,4,7⟩) case9Inverse705) (
  Nat.add (scale (mul3 a b c ⟨12,4,7⟩) case9Inverse706) (
  Nat.add (scale (mul3 a b c ⟨14,4,7⟩) case9Inverse707) (
  Nat.add (scale (mul3 a b c ⟨16,4,7⟩) case9Inverse708) (
  Nat.add (scale (mul3 a b c ⟨18,4,7⟩) case9Inverse709) (
  Nat.add (scale (mul3 a b c ⟨20,4,7⟩) case9Inverse710) (
  Nat.add (scale (mul3 a b c ⟨22,4,7⟩) case9Inverse711) (
  Nat.add (scale (mul3 a b c ⟨24,4,7⟩) case9Inverse712) (
  Nat.add (scale (mul3 a b c ⟨26,4,7⟩) case9Inverse713) (
  Nat.add (scale (mul3 a b c ⟨0,6,7⟩) case9Inverse714) (
  Nat.add (scale (mul3 a b c ⟨2,6,7⟩) case9Inverse715) (
  Nat.add (scale (mul3 a b c ⟨4,6,7⟩) case9Inverse716) (
  Nat.add (scale (mul3 a b c ⟨6,6,7⟩) case9Inverse717) (
  Nat.add (scale (mul3 a b c ⟨8,6,7⟩) case9Inverse718) (
  Nat.add (scale (mul3 a b c ⟨10,6,7⟩) case9Inverse719) (
    case9Dot720 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot624 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨6,6,6⟩) case9Inverse624) (
  Nat.add (scale (mul3 a b c ⟨8,6,6⟩) case9Inverse625) (
  Nat.add (scale (mul3 a b c ⟨10,6,6⟩) case9Inverse626) (
  Nat.add (scale (mul3 a b c ⟨12,6,6⟩) case9Inverse627) (
  Nat.add (scale (mul3 a b c ⟨14,6,6⟩) case9Inverse628) (
  Nat.add (scale (mul3 a b c ⟨16,6,6⟩) case9Inverse629) (
  Nat.add (scale (mul3 a b c ⟨18,6,6⟩) case9Inverse630) (
  Nat.add (scale (mul3 a b c ⟨20,6,6⟩) case9Inverse631) (
  Nat.add (scale (mul3 a b c ⟨22,6,6⟩) case9Inverse632) (
  Nat.add (scale (mul3 a b c ⟨24,6,6⟩) case9Inverse633) (
  Nat.add (scale (mul3 a b c ⟨0,8,6⟩) case9Inverse634) (
  Nat.add (scale (mul3 a b c ⟨2,8,6⟩) case9Inverse635) (
  Nat.add (scale (mul3 a b c ⟨4,8,6⟩) case9Inverse636) (
  Nat.add (scale (mul3 a b c ⟨6,8,6⟩) case9Inverse637) (
  Nat.add (scale (mul3 a b c ⟨8,8,6⟩) case9Inverse638) (
  Nat.add (scale (mul3 a b c ⟨10,8,6⟩) case9Inverse639) (
  Nat.add (scale (mul3 a b c ⟨12,8,6⟩) case9Inverse640) (
  Nat.add (scale (mul3 a b c ⟨14,8,6⟩) case9Inverse641) (
  Nat.add (scale (mul3 a b c ⟨16,8,6⟩) case9Inverse642) (
  Nat.add (scale (mul3 a b c ⟨18,8,6⟩) case9Inverse643) (
  Nat.add (scale (mul3 a b c ⟨20,8,6⟩) case9Inverse644) (
  Nat.add (scale (mul3 a b c ⟨0,10,6⟩) case9Inverse645) (
  Nat.add (scale (mul3 a b c ⟨2,10,6⟩) case9Inverse646) (
  Nat.add (scale (mul3 a b c ⟨4,10,6⟩) case9Inverse647) (
  Nat.add (scale (mul3 a b c ⟨6,10,6⟩) case9Inverse648) (
  Nat.add (scale (mul3 a b c ⟨8,10,6⟩) case9Inverse649) (
  Nat.add (scale (mul3 a b c ⟨10,10,6⟩) case9Inverse650) (
  Nat.add (scale (mul3 a b c ⟨12,10,6⟩) case9Inverse651) (
  Nat.add (scale (mul3 a b c ⟨14,10,6⟩) case9Inverse652) (
  Nat.add (scale (mul3 a b c ⟨16,10,6⟩) case9Inverse653) (
  Nat.add (scale (mul3 a b c ⟨0,12,6⟩) case9Inverse654) (
  Nat.add (scale (mul3 a b c ⟨2,12,6⟩) case9Inverse655) (
  Nat.add (scale (mul3 a b c ⟨4,12,6⟩) case9Inverse656) (
  Nat.add (scale (mul3 a b c ⟨6,12,6⟩) case9Inverse657) (
  Nat.add (scale (mul3 a b c ⟨8,12,6⟩) case9Inverse658) (
  Nat.add (scale (mul3 a b c ⟨10,12,6⟩) case9Inverse659) (
  Nat.add (scale (mul3 a b c ⟨12,12,6⟩) case9Inverse660) (
  Nat.add (scale (mul3 a b c ⟨0,14,6⟩) case9Inverse661) (
  Nat.add (scale (mul3 a b c ⟨2,14,6⟩) case9Inverse662) (
  Nat.add (scale (mul3 a b c ⟨4,14,6⟩) case9Inverse663) (
  Nat.add (scale (mul3 a b c ⟨6,14,6⟩) case9Inverse664) (
  Nat.add (scale (mul3 a b c ⟨8,14,6⟩) case9Inverse665) (
  Nat.add (scale (mul3 a b c ⟨0,0,7⟩) case9Inverse666) (
  Nat.add (scale (mul3 a b c ⟨2,0,7⟩) case9Inverse667) (
  Nat.add (scale (mul3 a b c ⟨4,0,7⟩) case9Inverse668) (
  Nat.add (scale (mul3 a b c ⟨6,0,7⟩) case9Inverse669) (
  Nat.add (scale (mul3 a b c ⟨8,0,7⟩) case9Inverse670) (
  Nat.add (scale (mul3 a b c ⟨10,0,7⟩) case9Inverse671) (
    case9Dot672 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot576 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨6,0,6⟩) case9Inverse576) (
  Nat.add (scale (mul3 a b c ⟨8,0,6⟩) case9Inverse577) (
  Nat.add (scale (mul3 a b c ⟨10,0,6⟩) case9Inverse578) (
  Nat.add (scale (mul3 a b c ⟨12,0,6⟩) case9Inverse579) (
  Nat.add (scale (mul3 a b c ⟨14,0,6⟩) case9Inverse580) (
  Nat.add (scale (mul3 a b c ⟨16,0,6⟩) case9Inverse581) (
  Nat.add (scale (mul3 a b c ⟨18,0,6⟩) case9Inverse582) (
  Nat.add (scale (mul3 a b c ⟨20,0,6⟩) case9Inverse583) (
  Nat.add (scale (mul3 a b c ⟨22,0,6⟩) case9Inverse584) (
  Nat.add (scale (mul3 a b c ⟨24,0,6⟩) case9Inverse585) (
  Nat.add (scale (mul3 a b c ⟨26,0,6⟩) case9Inverse586) (
  Nat.add (scale (mul3 a b c ⟨28,0,6⟩) case9Inverse587) (
  Nat.add (scale (mul3 a b c ⟨30,0,6⟩) case9Inverse588) (
  Nat.add (scale (mul3 a b c ⟨32,0,6⟩) case9Inverse589) (
  Nat.add (scale (mul3 a b c ⟨34,0,6⟩) case9Inverse590) (
  Nat.add (scale (mul3 a b c ⟨0,2,6⟩) case9Inverse591) (
  Nat.add (scale (mul3 a b c ⟨2,2,6⟩) case9Inverse592) (
  Nat.add (scale (mul3 a b c ⟨4,2,6⟩) case9Inverse593) (
  Nat.add (scale (mul3 a b c ⟨6,2,6⟩) case9Inverse594) (
  Nat.add (scale (mul3 a b c ⟨8,2,6⟩) case9Inverse595) (
  Nat.add (scale (mul3 a b c ⟨10,2,6⟩) case9Inverse596) (
  Nat.add (scale (mul3 a b c ⟨12,2,6⟩) case9Inverse597) (
  Nat.add (scale (mul3 a b c ⟨14,2,6⟩) case9Inverse598) (
  Nat.add (scale (mul3 a b c ⟨16,2,6⟩) case9Inverse599) (
  Nat.add (scale (mul3 a b c ⟨18,2,6⟩) case9Inverse600) (
  Nat.add (scale (mul3 a b c ⟨20,2,6⟩) case9Inverse601) (
  Nat.add (scale (mul3 a b c ⟨22,2,6⟩) case9Inverse602) (
  Nat.add (scale (mul3 a b c ⟨24,2,6⟩) case9Inverse603) (
  Nat.add (scale (mul3 a b c ⟨26,2,6⟩) case9Inverse604) (
  Nat.add (scale (mul3 a b c ⟨28,2,6⟩) case9Inverse605) (
  Nat.add (scale (mul3 a b c ⟨30,2,6⟩) case9Inverse606) (
  Nat.add (scale (mul3 a b c ⟨0,4,6⟩) case9Inverse607) (
  Nat.add (scale (mul3 a b c ⟨2,4,6⟩) case9Inverse608) (
  Nat.add (scale (mul3 a b c ⟨4,4,6⟩) case9Inverse609) (
  Nat.add (scale (mul3 a b c ⟨6,4,6⟩) case9Inverse610) (
  Nat.add (scale (mul3 a b c ⟨8,4,6⟩) case9Inverse611) (
  Nat.add (scale (mul3 a b c ⟨10,4,6⟩) case9Inverse612) (
  Nat.add (scale (mul3 a b c ⟨12,4,6⟩) case9Inverse613) (
  Nat.add (scale (mul3 a b c ⟨14,4,6⟩) case9Inverse614) (
  Nat.add (scale (mul3 a b c ⟨16,4,6⟩) case9Inverse615) (
  Nat.add (scale (mul3 a b c ⟨18,4,6⟩) case9Inverse616) (
  Nat.add (scale (mul3 a b c ⟨20,4,6⟩) case9Inverse617) (
  Nat.add (scale (mul3 a b c ⟨22,4,6⟩) case9Inverse618) (
  Nat.add (scale (mul3 a b c ⟨24,4,6⟩) case9Inverse619) (
  Nat.add (scale (mul3 a b c ⟨26,4,6⟩) case9Inverse620) (
  Nat.add (scale (mul3 a b c ⟨0,6,6⟩) case9Inverse621) (
  Nat.add (scale (mul3 a b c ⟨2,6,6⟩) case9Inverse622) (
  Nat.add (scale (mul3 a b c ⟨4,6,6⟩) case9Inverse623) (
    case9Dot624 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot528 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨0,6,5⟩) case9Inverse528) (
  Nat.add (scale (mul3 a b c ⟨2,6,5⟩) case9Inverse529) (
  Nat.add (scale (mul3 a b c ⟨4,6,5⟩) case9Inverse530) (
  Nat.add (scale (mul3 a b c ⟨6,6,5⟩) case9Inverse531) (
  Nat.add (scale (mul3 a b c ⟨8,6,5⟩) case9Inverse532) (
  Nat.add (scale (mul3 a b c ⟨10,6,5⟩) case9Inverse533) (
  Nat.add (scale (mul3 a b c ⟨12,6,5⟩) case9Inverse534) (
  Nat.add (scale (mul3 a b c ⟨14,6,5⟩) case9Inverse535) (
  Nat.add (scale (mul3 a b c ⟨16,6,5⟩) case9Inverse536) (
  Nat.add (scale (mul3 a b c ⟨18,6,5⟩) case9Inverse537) (
  Nat.add (scale (mul3 a b c ⟨20,6,5⟩) case9Inverse538) (
  Nat.add (scale (mul3 a b c ⟨22,6,5⟩) case9Inverse539) (
  Nat.add (scale (mul3 a b c ⟨24,6,5⟩) case9Inverse540) (
  Nat.add (scale (mul3 a b c ⟨0,8,5⟩) case9Inverse541) (
  Nat.add (scale (mul3 a b c ⟨2,8,5⟩) case9Inverse542) (
  Nat.add (scale (mul3 a b c ⟨4,8,5⟩) case9Inverse543) (
  Nat.add (scale (mul3 a b c ⟨6,8,5⟩) case9Inverse544) (
  Nat.add (scale (mul3 a b c ⟨8,8,5⟩) case9Inverse545) (
  Nat.add (scale (mul3 a b c ⟨10,8,5⟩) case9Inverse546) (
  Nat.add (scale (mul3 a b c ⟨12,8,5⟩) case9Inverse547) (
  Nat.add (scale (mul3 a b c ⟨14,8,5⟩) case9Inverse548) (
  Nat.add (scale (mul3 a b c ⟨16,8,5⟩) case9Inverse549) (
  Nat.add (scale (mul3 a b c ⟨18,8,5⟩) case9Inverse550) (
  Nat.add (scale (mul3 a b c ⟨20,8,5⟩) case9Inverse551) (
  Nat.add (scale (mul3 a b c ⟨0,10,5⟩) case9Inverse552) (
  Nat.add (scale (mul3 a b c ⟨2,10,5⟩) case9Inverse553) (
  Nat.add (scale (mul3 a b c ⟨4,10,5⟩) case9Inverse554) (
  Nat.add (scale (mul3 a b c ⟨6,10,5⟩) case9Inverse555) (
  Nat.add (scale (mul3 a b c ⟨8,10,5⟩) case9Inverse556) (
  Nat.add (scale (mul3 a b c ⟨10,10,5⟩) case9Inverse557) (
  Nat.add (scale (mul3 a b c ⟨12,10,5⟩) case9Inverse558) (
  Nat.add (scale (mul3 a b c ⟨14,10,5⟩) case9Inverse559) (
  Nat.add (scale (mul3 a b c ⟨16,10,5⟩) case9Inverse560) (
  Nat.add (scale (mul3 a b c ⟨0,12,5⟩) case9Inverse561) (
  Nat.add (scale (mul3 a b c ⟨2,12,5⟩) case9Inverse562) (
  Nat.add (scale (mul3 a b c ⟨4,12,5⟩) case9Inverse563) (
  Nat.add (scale (mul3 a b c ⟨6,12,5⟩) case9Inverse564) (
  Nat.add (scale (mul3 a b c ⟨8,12,5⟩) case9Inverse565) (
  Nat.add (scale (mul3 a b c ⟨10,12,5⟩) case9Inverse566) (
  Nat.add (scale (mul3 a b c ⟨12,12,5⟩) case9Inverse567) (
  Nat.add (scale (mul3 a b c ⟨0,14,5⟩) case9Inverse568) (
  Nat.add (scale (mul3 a b c ⟨2,14,5⟩) case9Inverse569) (
  Nat.add (scale (mul3 a b c ⟨4,14,5⟩) case9Inverse570) (
  Nat.add (scale (mul3 a b c ⟨6,14,5⟩) case9Inverse571) (
  Nat.add (scale (mul3 a b c ⟨8,14,5⟩) case9Inverse572) (
  Nat.add (scale (mul3 a b c ⟨0,0,6⟩) case9Inverse573) (
  Nat.add (scale (mul3 a b c ⟨2,0,6⟩) case9Inverse574) (
  Nat.add (scale (mul3 a b c ⟨4,0,6⟩) case9Inverse575) (
    case9Dot576 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot480 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨2,0,5⟩) case9Inverse480) (
  Nat.add (scale (mul3 a b c ⟨4,0,5⟩) case9Inverse481) (
  Nat.add (scale (mul3 a b c ⟨6,0,5⟩) case9Inverse482) (
  Nat.add (scale (mul3 a b c ⟨8,0,5⟩) case9Inverse483) (
  Nat.add (scale (mul3 a b c ⟨10,0,5⟩) case9Inverse484) (
  Nat.add (scale (mul3 a b c ⟨12,0,5⟩) case9Inverse485) (
  Nat.add (scale (mul3 a b c ⟨14,0,5⟩) case9Inverse486) (
  Nat.add (scale (mul3 a b c ⟨16,0,5⟩) case9Inverse487) (
  Nat.add (scale (mul3 a b c ⟨18,0,5⟩) case9Inverse488) (
  Nat.add (scale (mul3 a b c ⟨20,0,5⟩) case9Inverse489) (
  Nat.add (scale (mul3 a b c ⟨22,0,5⟩) case9Inverse490) (
  Nat.add (scale (mul3 a b c ⟨24,0,5⟩) case9Inverse491) (
  Nat.add (scale (mul3 a b c ⟨26,0,5⟩) case9Inverse492) (
  Nat.add (scale (mul3 a b c ⟨28,0,5⟩) case9Inverse493) (
  Nat.add (scale (mul3 a b c ⟨30,0,5⟩) case9Inverse494) (
  Nat.add (scale (mul3 a b c ⟨32,0,5⟩) case9Inverse495) (
  Nat.add (scale (mul3 a b c ⟨34,0,5⟩) case9Inverse496) (
  Nat.add (scale (mul3 a b c ⟨0,2,5⟩) case9Inverse497) (
  Nat.add (scale (mul3 a b c ⟨2,2,5⟩) case9Inverse498) (
  Nat.add (scale (mul3 a b c ⟨4,2,5⟩) case9Inverse499) (
  Nat.add (scale (mul3 a b c ⟨6,2,5⟩) case9Inverse500) (
  Nat.add (scale (mul3 a b c ⟨8,2,5⟩) case9Inverse501) (
  Nat.add (scale (mul3 a b c ⟨10,2,5⟩) case9Inverse502) (
  Nat.add (scale (mul3 a b c ⟨12,2,5⟩) case9Inverse503) (
  Nat.add (scale (mul3 a b c ⟨14,2,5⟩) case9Inverse504) (
  Nat.add (scale (mul3 a b c ⟨16,2,5⟩) case9Inverse505) (
  Nat.add (scale (mul3 a b c ⟨18,2,5⟩) case9Inverse506) (
  Nat.add (scale (mul3 a b c ⟨20,2,5⟩) case9Inverse507) (
  Nat.add (scale (mul3 a b c ⟨22,2,5⟩) case9Inverse508) (
  Nat.add (scale (mul3 a b c ⟨24,2,5⟩) case9Inverse509) (
  Nat.add (scale (mul3 a b c ⟨26,2,5⟩) case9Inverse510) (
  Nat.add (scale (mul3 a b c ⟨28,2,5⟩) case9Inverse511) (
  Nat.add (scale (mul3 a b c ⟨30,2,5⟩) case9Inverse512) (
  Nat.add (scale (mul3 a b c ⟨0,4,5⟩) case9Inverse513) (
  Nat.add (scale (mul3 a b c ⟨2,4,5⟩) case9Inverse514) (
  Nat.add (scale (mul3 a b c ⟨4,4,5⟩) case9Inverse515) (
  Nat.add (scale (mul3 a b c ⟨6,4,5⟩) case9Inverse516) (
  Nat.add (scale (mul3 a b c ⟨8,4,5⟩) case9Inverse517) (
  Nat.add (scale (mul3 a b c ⟨10,4,5⟩) case9Inverse518) (
  Nat.add (scale (mul3 a b c ⟨12,4,5⟩) case9Inverse519) (
  Nat.add (scale (mul3 a b c ⟨14,4,5⟩) case9Inverse520) (
  Nat.add (scale (mul3 a b c ⟨16,4,5⟩) case9Inverse521) (
  Nat.add (scale (mul3 a b c ⟨18,4,5⟩) case9Inverse522) (
  Nat.add (scale (mul3 a b c ⟨20,4,5⟩) case9Inverse523) (
  Nat.add (scale (mul3 a b c ⟨22,4,5⟩) case9Inverse524) (
  Nat.add (scale (mul3 a b c ⟨24,4,5⟩) case9Inverse525) (
  Nat.add (scale (mul3 a b c ⟨26,4,5⟩) case9Inverse526) (
  Nat.add (scale (mul3 a b c ⟨28,4,5⟩) case9Inverse527) (
    case9Dot528 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot432 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨26,4,4⟩) case9Inverse432) (
  Nat.add (scale (mul3 a b c ⟨28,4,4⟩) case9Inverse433) (
  Nat.add (scale (mul3 a b c ⟨0,6,4⟩) case9Inverse434) (
  Nat.add (scale (mul3 a b c ⟨2,6,4⟩) case9Inverse435) (
  Nat.add (scale (mul3 a b c ⟨4,6,4⟩) case9Inverse436) (
  Nat.add (scale (mul3 a b c ⟨6,6,4⟩) case9Inverse437) (
  Nat.add (scale (mul3 a b c ⟨8,6,4⟩) case9Inverse438) (
  Nat.add (scale (mul3 a b c ⟨10,6,4⟩) case9Inverse439) (
  Nat.add (scale (mul3 a b c ⟨12,6,4⟩) case9Inverse440) (
  Nat.add (scale (mul3 a b c ⟨14,6,4⟩) case9Inverse441) (
  Nat.add (scale (mul3 a b c ⟨16,6,4⟩) case9Inverse442) (
  Nat.add (scale (mul3 a b c ⟨18,6,4⟩) case9Inverse443) (
  Nat.add (scale (mul3 a b c ⟨20,6,4⟩) case9Inverse444) (
  Nat.add (scale (mul3 a b c ⟨22,6,4⟩) case9Inverse445) (
  Nat.add (scale (mul3 a b c ⟨24,6,4⟩) case9Inverse446) (
  Nat.add (scale (mul3 a b c ⟨0,8,4⟩) case9Inverse447) (
  Nat.add (scale (mul3 a b c ⟨2,8,4⟩) case9Inverse448) (
  Nat.add (scale (mul3 a b c ⟨4,8,4⟩) case9Inverse449) (
  Nat.add (scale (mul3 a b c ⟨6,8,4⟩) case9Inverse450) (
  Nat.add (scale (mul3 a b c ⟨8,8,4⟩) case9Inverse451) (
  Nat.add (scale (mul3 a b c ⟨10,8,4⟩) case9Inverse452) (
  Nat.add (scale (mul3 a b c ⟨12,8,4⟩) case9Inverse453) (
  Nat.add (scale (mul3 a b c ⟨14,8,4⟩) case9Inverse454) (
  Nat.add (scale (mul3 a b c ⟨16,8,4⟩) case9Inverse455) (
  Nat.add (scale (mul3 a b c ⟨18,8,4⟩) case9Inverse456) (
  Nat.add (scale (mul3 a b c ⟨20,8,4⟩) case9Inverse457) (
  Nat.add (scale (mul3 a b c ⟨0,10,4⟩) case9Inverse458) (
  Nat.add (scale (mul3 a b c ⟨2,10,4⟩) case9Inverse459) (
  Nat.add (scale (mul3 a b c ⟨4,10,4⟩) case9Inverse460) (
  Nat.add (scale (mul3 a b c ⟨6,10,4⟩) case9Inverse461) (
  Nat.add (scale (mul3 a b c ⟨8,10,4⟩) case9Inverse462) (
  Nat.add (scale (mul3 a b c ⟨10,10,4⟩) case9Inverse463) (
  Nat.add (scale (mul3 a b c ⟨12,10,4⟩) case9Inverse464) (
  Nat.add (scale (mul3 a b c ⟨14,10,4⟩) case9Inverse465) (
  Nat.add (scale (mul3 a b c ⟨16,10,4⟩) case9Inverse466) (
  Nat.add (scale (mul3 a b c ⟨0,12,4⟩) case9Inverse467) (
  Nat.add (scale (mul3 a b c ⟨2,12,4⟩) case9Inverse468) (
  Nat.add (scale (mul3 a b c ⟨4,12,4⟩) case9Inverse469) (
  Nat.add (scale (mul3 a b c ⟨6,12,4⟩) case9Inverse470) (
  Nat.add (scale (mul3 a b c ⟨8,12,4⟩) case9Inverse471) (
  Nat.add (scale (mul3 a b c ⟨10,12,4⟩) case9Inverse472) (
  Nat.add (scale (mul3 a b c ⟨12,12,4⟩) case9Inverse473) (
  Nat.add (scale (mul3 a b c ⟨0,14,4⟩) case9Inverse474) (
  Nat.add (scale (mul3 a b c ⟨2,14,4⟩) case9Inverse475) (
  Nat.add (scale (mul3 a b c ⟨4,14,4⟩) case9Inverse476) (
  Nat.add (scale (mul3 a b c ⟨6,14,4⟩) case9Inverse477) (
  Nat.add (scale (mul3 a b c ⟨8,14,4⟩) case9Inverse478) (
  Nat.add (scale (mul3 a b c ⟨0,0,5⟩) case9Inverse479) (
    case9Dot480 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot384 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨0,0,4⟩) case9Inverse384) (
  Nat.add (scale (mul3 a b c ⟨2,0,4⟩) case9Inverse385) (
  Nat.add (scale (mul3 a b c ⟨4,0,4⟩) case9Inverse386) (
  Nat.add (scale (mul3 a b c ⟨6,0,4⟩) case9Inverse387) (
  Nat.add (scale (mul3 a b c ⟨8,0,4⟩) case9Inverse388) (
  Nat.add (scale (mul3 a b c ⟨10,0,4⟩) case9Inverse389) (
  Nat.add (scale (mul3 a b c ⟨12,0,4⟩) case9Inverse390) (
  Nat.add (scale (mul3 a b c ⟨14,0,4⟩) case9Inverse391) (
  Nat.add (scale (mul3 a b c ⟨16,0,4⟩) case9Inverse392) (
  Nat.add (scale (mul3 a b c ⟨18,0,4⟩) case9Inverse393) (
  Nat.add (scale (mul3 a b c ⟨20,0,4⟩) case9Inverse394) (
  Nat.add (scale (mul3 a b c ⟨22,0,4⟩) case9Inverse395) (
  Nat.add (scale (mul3 a b c ⟨24,0,4⟩) case9Inverse396) (
  Nat.add (scale (mul3 a b c ⟨26,0,4⟩) case9Inverse397) (
  Nat.add (scale (mul3 a b c ⟨28,0,4⟩) case9Inverse398) (
  Nat.add (scale (mul3 a b c ⟨30,0,4⟩) case9Inverse399) (
  Nat.add (scale (mul3 a b c ⟨32,0,4⟩) case9Inverse400) (
  Nat.add (scale (mul3 a b c ⟨34,0,4⟩) case9Inverse401) (
  Nat.add (scale (mul3 a b c ⟨0,2,4⟩) case9Inverse402) (
  Nat.add (scale (mul3 a b c ⟨2,2,4⟩) case9Inverse403) (
  Nat.add (scale (mul3 a b c ⟨4,2,4⟩) case9Inverse404) (
  Nat.add (scale (mul3 a b c ⟨6,2,4⟩) case9Inverse405) (
  Nat.add (scale (mul3 a b c ⟨8,2,4⟩) case9Inverse406) (
  Nat.add (scale (mul3 a b c ⟨10,2,4⟩) case9Inverse407) (
  Nat.add (scale (mul3 a b c ⟨12,2,4⟩) case9Inverse408) (
  Nat.add (scale (mul3 a b c ⟨14,2,4⟩) case9Inverse409) (
  Nat.add (scale (mul3 a b c ⟨16,2,4⟩) case9Inverse410) (
  Nat.add (scale (mul3 a b c ⟨18,2,4⟩) case9Inverse411) (
  Nat.add (scale (mul3 a b c ⟨20,2,4⟩) case9Inverse412) (
  Nat.add (scale (mul3 a b c ⟨22,2,4⟩) case9Inverse413) (
  Nat.add (scale (mul3 a b c ⟨24,2,4⟩) case9Inverse414) (
  Nat.add (scale (mul3 a b c ⟨26,2,4⟩) case9Inverse415) (
  Nat.add (scale (mul3 a b c ⟨28,2,4⟩) case9Inverse416) (
  Nat.add (scale (mul3 a b c ⟨30,2,4⟩) case9Inverse417) (
  Nat.add (scale (mul3 a b c ⟨32,2,4⟩) case9Inverse418) (
  Nat.add (scale (mul3 a b c ⟨0,4,4⟩) case9Inverse419) (
  Nat.add (scale (mul3 a b c ⟨2,4,4⟩) case9Inverse420) (
  Nat.add (scale (mul3 a b c ⟨4,4,4⟩) case9Inverse421) (
  Nat.add (scale (mul3 a b c ⟨6,4,4⟩) case9Inverse422) (
  Nat.add (scale (mul3 a b c ⟨8,4,4⟩) case9Inverse423) (
  Nat.add (scale (mul3 a b c ⟨10,4,4⟩) case9Inverse424) (
  Nat.add (scale (mul3 a b c ⟨12,4,4⟩) case9Inverse425) (
  Nat.add (scale (mul3 a b c ⟨14,4,4⟩) case9Inverse426) (
  Nat.add (scale (mul3 a b c ⟨16,4,4⟩) case9Inverse427) (
  Nat.add (scale (mul3 a b c ⟨18,4,4⟩) case9Inverse428) (
  Nat.add (scale (mul3 a b c ⟨20,4,4⟩) case9Inverse429) (
  Nat.add (scale (mul3 a b c ⟨22,4,4⟩) case9Inverse430) (
  Nat.add (scale (mul3 a b c ⟨24,4,4⟩) case9Inverse431) (
    case9Dot432 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot336 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨24,4,3⟩) case9Inverse336) (
  Nat.add (scale (mul3 a b c ⟨26,4,3⟩) case9Inverse337) (
  Nat.add (scale (mul3 a b c ⟨28,4,3⟩) case9Inverse338) (
  Nat.add (scale (mul3 a b c ⟨0,6,3⟩) case9Inverse339) (
  Nat.add (scale (mul3 a b c ⟨2,6,3⟩) case9Inverse340) (
  Nat.add (scale (mul3 a b c ⟨4,6,3⟩) case9Inverse341) (
  Nat.add (scale (mul3 a b c ⟨6,6,3⟩) case9Inverse342) (
  Nat.add (scale (mul3 a b c ⟨8,6,3⟩) case9Inverse343) (
  Nat.add (scale (mul3 a b c ⟨10,6,3⟩) case9Inverse344) (
  Nat.add (scale (mul3 a b c ⟨12,6,3⟩) case9Inverse345) (
  Nat.add (scale (mul3 a b c ⟨14,6,3⟩) case9Inverse346) (
  Nat.add (scale (mul3 a b c ⟨16,6,3⟩) case9Inverse347) (
  Nat.add (scale (mul3 a b c ⟨18,6,3⟩) case9Inverse348) (
  Nat.add (scale (mul3 a b c ⟨20,6,3⟩) case9Inverse349) (
  Nat.add (scale (mul3 a b c ⟨22,6,3⟩) case9Inverse350) (
  Nat.add (scale (mul3 a b c ⟨24,6,3⟩) case9Inverse351) (
  Nat.add (scale (mul3 a b c ⟨0,8,3⟩) case9Inverse352) (
  Nat.add (scale (mul3 a b c ⟨2,8,3⟩) case9Inverse353) (
  Nat.add (scale (mul3 a b c ⟨4,8,3⟩) case9Inverse354) (
  Nat.add (scale (mul3 a b c ⟨6,8,3⟩) case9Inverse355) (
  Nat.add (scale (mul3 a b c ⟨8,8,3⟩) case9Inverse356) (
  Nat.add (scale (mul3 a b c ⟨10,8,3⟩) case9Inverse357) (
  Nat.add (scale (mul3 a b c ⟨12,8,3⟩) case9Inverse358) (
  Nat.add (scale (mul3 a b c ⟨14,8,3⟩) case9Inverse359) (
  Nat.add (scale (mul3 a b c ⟨16,8,3⟩) case9Inverse360) (
  Nat.add (scale (mul3 a b c ⟨18,8,3⟩) case9Inverse361) (
  Nat.add (scale (mul3 a b c ⟨20,8,3⟩) case9Inverse362) (
  Nat.add (scale (mul3 a b c ⟨0,10,3⟩) case9Inverse363) (
  Nat.add (scale (mul3 a b c ⟨2,10,3⟩) case9Inverse364) (
  Nat.add (scale (mul3 a b c ⟨4,10,3⟩) case9Inverse365) (
  Nat.add (scale (mul3 a b c ⟨6,10,3⟩) case9Inverse366) (
  Nat.add (scale (mul3 a b c ⟨8,10,3⟩) case9Inverse367) (
  Nat.add (scale (mul3 a b c ⟨10,10,3⟩) case9Inverse368) (
  Nat.add (scale (mul3 a b c ⟨12,10,3⟩) case9Inverse369) (
  Nat.add (scale (mul3 a b c ⟨14,10,3⟩) case9Inverse370) (
  Nat.add (scale (mul3 a b c ⟨16,10,3⟩) case9Inverse371) (
  Nat.add (scale (mul3 a b c ⟨0,12,3⟩) case9Inverse372) (
  Nat.add (scale (mul3 a b c ⟨2,12,3⟩) case9Inverse373) (
  Nat.add (scale (mul3 a b c ⟨4,12,3⟩) case9Inverse374) (
  Nat.add (scale (mul3 a b c ⟨6,12,3⟩) case9Inverse375) (
  Nat.add (scale (mul3 a b c ⟨8,12,3⟩) case9Inverse376) (
  Nat.add (scale (mul3 a b c ⟨10,12,3⟩) case9Inverse377) (
  Nat.add (scale (mul3 a b c ⟨12,12,3⟩) case9Inverse378) (
  Nat.add (scale (mul3 a b c ⟨0,14,3⟩) case9Inverse379) (
  Nat.add (scale (mul3 a b c ⟨2,14,3⟩) case9Inverse380) (
  Nat.add (scale (mul3 a b c ⟨4,14,3⟩) case9Inverse381) (
  Nat.add (scale (mul3 a b c ⟨6,14,3⟩) case9Inverse382) (
  Nat.add (scale (mul3 a b c ⟨8,14,3⟩) case9Inverse383) (
    case9Dot384 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot288 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨0,0,3⟩) case9Inverse288) (
  Nat.add (scale (mul3 a b c ⟨2,0,3⟩) case9Inverse289) (
  Nat.add (scale (mul3 a b c ⟨4,0,3⟩) case9Inverse290) (
  Nat.add (scale (mul3 a b c ⟨6,0,3⟩) case9Inverse291) (
  Nat.add (scale (mul3 a b c ⟨8,0,3⟩) case9Inverse292) (
  Nat.add (scale (mul3 a b c ⟨10,0,3⟩) case9Inverse293) (
  Nat.add (scale (mul3 a b c ⟨12,0,3⟩) case9Inverse294) (
  Nat.add (scale (mul3 a b c ⟨14,0,3⟩) case9Inverse295) (
  Nat.add (scale (mul3 a b c ⟨16,0,3⟩) case9Inverse296) (
  Nat.add (scale (mul3 a b c ⟨18,0,3⟩) case9Inverse297) (
  Nat.add (scale (mul3 a b c ⟨20,0,3⟩) case9Inverse298) (
  Nat.add (scale (mul3 a b c ⟨22,0,3⟩) case9Inverse299) (
  Nat.add (scale (mul3 a b c ⟨24,0,3⟩) case9Inverse300) (
  Nat.add (scale (mul3 a b c ⟨26,0,3⟩) case9Inverse301) (
  Nat.add (scale (mul3 a b c ⟨28,0,3⟩) case9Inverse302) (
  Nat.add (scale (mul3 a b c ⟨30,0,3⟩) case9Inverse303) (
  Nat.add (scale (mul3 a b c ⟨32,0,3⟩) case9Inverse304) (
  Nat.add (scale (mul3 a b c ⟨34,0,3⟩) case9Inverse305) (
  Nat.add (scale (mul3 a b c ⟨36,0,3⟩) case9Inverse306) (
  Nat.add (scale (mul3 a b c ⟨0,2,3⟩) case9Inverse307) (
  Nat.add (scale (mul3 a b c ⟨2,2,3⟩) case9Inverse308) (
  Nat.add (scale (mul3 a b c ⟨4,2,3⟩) case9Inverse309) (
  Nat.add (scale (mul3 a b c ⟨6,2,3⟩) case9Inverse310) (
  Nat.add (scale (mul3 a b c ⟨8,2,3⟩) case9Inverse311) (
  Nat.add (scale (mul3 a b c ⟨10,2,3⟩) case9Inverse312) (
  Nat.add (scale (mul3 a b c ⟨12,2,3⟩) case9Inverse313) (
  Nat.add (scale (mul3 a b c ⟨14,2,3⟩) case9Inverse314) (
  Nat.add (scale (mul3 a b c ⟨16,2,3⟩) case9Inverse315) (
  Nat.add (scale (mul3 a b c ⟨18,2,3⟩) case9Inverse316) (
  Nat.add (scale (mul3 a b c ⟨20,2,3⟩) case9Inverse317) (
  Nat.add (scale (mul3 a b c ⟨22,2,3⟩) case9Inverse318) (
  Nat.add (scale (mul3 a b c ⟨24,2,3⟩) case9Inverse319) (
  Nat.add (scale (mul3 a b c ⟨26,2,3⟩) case9Inverse320) (
  Nat.add (scale (mul3 a b c ⟨28,2,3⟩) case9Inverse321) (
  Nat.add (scale (mul3 a b c ⟨30,2,3⟩) case9Inverse322) (
  Nat.add (scale (mul3 a b c ⟨32,2,3⟩) case9Inverse323) (
  Nat.add (scale (mul3 a b c ⟨0,4,3⟩) case9Inverse324) (
  Nat.add (scale (mul3 a b c ⟨2,4,3⟩) case9Inverse325) (
  Nat.add (scale (mul3 a b c ⟨4,4,3⟩) case9Inverse326) (
  Nat.add (scale (mul3 a b c ⟨6,4,3⟩) case9Inverse327) (
  Nat.add (scale (mul3 a b c ⟨8,4,3⟩) case9Inverse328) (
  Nat.add (scale (mul3 a b c ⟨10,4,3⟩) case9Inverse329) (
  Nat.add (scale (mul3 a b c ⟨12,4,3⟩) case9Inverse330) (
  Nat.add (scale (mul3 a b c ⟨14,4,3⟩) case9Inverse331) (
  Nat.add (scale (mul3 a b c ⟨16,4,3⟩) case9Inverse332) (
  Nat.add (scale (mul3 a b c ⟨18,4,3⟩) case9Inverse333) (
  Nat.add (scale (mul3 a b c ⟨20,4,3⟩) case9Inverse334) (
  Nat.add (scale (mul3 a b c ⟨22,4,3⟩) case9Inverse335) (
    case9Dot336 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot240 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨24,4,2⟩) case9Inverse240) (
  Nat.add (scale (mul3 a b c ⟨26,4,2⟩) case9Inverse241) (
  Nat.add (scale (mul3 a b c ⟨28,4,2⟩) case9Inverse242) (
  Nat.add (scale (mul3 a b c ⟨0,6,2⟩) case9Inverse243) (
  Nat.add (scale (mul3 a b c ⟨2,6,2⟩) case9Inverse244) (
  Nat.add (scale (mul3 a b c ⟨4,6,2⟩) case9Inverse245) (
  Nat.add (scale (mul3 a b c ⟨6,6,2⟩) case9Inverse246) (
  Nat.add (scale (mul3 a b c ⟨8,6,2⟩) case9Inverse247) (
  Nat.add (scale (mul3 a b c ⟨10,6,2⟩) case9Inverse248) (
  Nat.add (scale (mul3 a b c ⟨12,6,2⟩) case9Inverse249) (
  Nat.add (scale (mul3 a b c ⟨14,6,2⟩) case9Inverse250) (
  Nat.add (scale (mul3 a b c ⟨16,6,2⟩) case9Inverse251) (
  Nat.add (scale (mul3 a b c ⟨18,6,2⟩) case9Inverse252) (
  Nat.add (scale (mul3 a b c ⟨20,6,2⟩) case9Inverse253) (
  Nat.add (scale (mul3 a b c ⟨22,6,2⟩) case9Inverse254) (
  Nat.add (scale (mul3 a b c ⟨24,6,2⟩) case9Inverse255) (
  Nat.add (scale (mul3 a b c ⟨0,8,2⟩) case9Inverse256) (
  Nat.add (scale (mul3 a b c ⟨2,8,2⟩) case9Inverse257) (
  Nat.add (scale (mul3 a b c ⟨4,8,2⟩) case9Inverse258) (
  Nat.add (scale (mul3 a b c ⟨6,8,2⟩) case9Inverse259) (
  Nat.add (scale (mul3 a b c ⟨8,8,2⟩) case9Inverse260) (
  Nat.add (scale (mul3 a b c ⟨10,8,2⟩) case9Inverse261) (
  Nat.add (scale (mul3 a b c ⟨12,8,2⟩) case9Inverse262) (
  Nat.add (scale (mul3 a b c ⟨14,8,2⟩) case9Inverse263) (
  Nat.add (scale (mul3 a b c ⟨16,8,2⟩) case9Inverse264) (
  Nat.add (scale (mul3 a b c ⟨18,8,2⟩) case9Inverse265) (
  Nat.add (scale (mul3 a b c ⟨20,8,2⟩) case9Inverse266) (
  Nat.add (scale (mul3 a b c ⟨0,10,2⟩) case9Inverse267) (
  Nat.add (scale (mul3 a b c ⟨2,10,2⟩) case9Inverse268) (
  Nat.add (scale (mul3 a b c ⟨4,10,2⟩) case9Inverse269) (
  Nat.add (scale (mul3 a b c ⟨6,10,2⟩) case9Inverse270) (
  Nat.add (scale (mul3 a b c ⟨8,10,2⟩) case9Inverse271) (
  Nat.add (scale (mul3 a b c ⟨10,10,2⟩) case9Inverse272) (
  Nat.add (scale (mul3 a b c ⟨12,10,2⟩) case9Inverse273) (
  Nat.add (scale (mul3 a b c ⟨14,10,2⟩) case9Inverse274) (
  Nat.add (scale (mul3 a b c ⟨16,10,2⟩) case9Inverse275) (
  Nat.add (scale (mul3 a b c ⟨0,12,2⟩) case9Inverse276) (
  Nat.add (scale (mul3 a b c ⟨2,12,2⟩) case9Inverse277) (
  Nat.add (scale (mul3 a b c ⟨4,12,2⟩) case9Inverse278) (
  Nat.add (scale (mul3 a b c ⟨6,12,2⟩) case9Inverse279) (
  Nat.add (scale (mul3 a b c ⟨8,12,2⟩) case9Inverse280) (
  Nat.add (scale (mul3 a b c ⟨10,12,2⟩) case9Inverse281) (
  Nat.add (scale (mul3 a b c ⟨12,12,2⟩) case9Inverse282) (
  Nat.add (scale (mul3 a b c ⟨0,14,2⟩) case9Inverse283) (
  Nat.add (scale (mul3 a b c ⟨2,14,2⟩) case9Inverse284) (
  Nat.add (scale (mul3 a b c ⟨4,14,2⟩) case9Inverse285) (
  Nat.add (scale (mul3 a b c ⟨6,14,2⟩) case9Inverse286) (
  Nat.add (scale (mul3 a b c ⟨8,14,2⟩) case9Inverse287) (
    case9Dot288 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot192 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨0,0,2⟩) case9Inverse192) (
  Nat.add (scale (mul3 a b c ⟨2,0,2⟩) case9Inverse193) (
  Nat.add (scale (mul3 a b c ⟨4,0,2⟩) case9Inverse194) (
  Nat.add (scale (mul3 a b c ⟨6,0,2⟩) case9Inverse195) (
  Nat.add (scale (mul3 a b c ⟨8,0,2⟩) case9Inverse196) (
  Nat.add (scale (mul3 a b c ⟨10,0,2⟩) case9Inverse197) (
  Nat.add (scale (mul3 a b c ⟨12,0,2⟩) case9Inverse198) (
  Nat.add (scale (mul3 a b c ⟨14,0,2⟩) case9Inverse199) (
  Nat.add (scale (mul3 a b c ⟨16,0,2⟩) case9Inverse200) (
  Nat.add (scale (mul3 a b c ⟨18,0,2⟩) case9Inverse201) (
  Nat.add (scale (mul3 a b c ⟨20,0,2⟩) case9Inverse202) (
  Nat.add (scale (mul3 a b c ⟨22,0,2⟩) case9Inverse203) (
  Nat.add (scale (mul3 a b c ⟨24,0,2⟩) case9Inverse204) (
  Nat.add (scale (mul3 a b c ⟨26,0,2⟩) case9Inverse205) (
  Nat.add (scale (mul3 a b c ⟨28,0,2⟩) case9Inverse206) (
  Nat.add (scale (mul3 a b c ⟨30,0,2⟩) case9Inverse207) (
  Nat.add (scale (mul3 a b c ⟨32,0,2⟩) case9Inverse208) (
  Nat.add (scale (mul3 a b c ⟨34,0,2⟩) case9Inverse209) (
  Nat.add (scale (mul3 a b c ⟨36,0,2⟩) case9Inverse210) (
  Nat.add (scale (mul3 a b c ⟨0,2,2⟩) case9Inverse211) (
  Nat.add (scale (mul3 a b c ⟨2,2,2⟩) case9Inverse212) (
  Nat.add (scale (mul3 a b c ⟨4,2,2⟩) case9Inverse213) (
  Nat.add (scale (mul3 a b c ⟨6,2,2⟩) case9Inverse214) (
  Nat.add (scale (mul3 a b c ⟨8,2,2⟩) case9Inverse215) (
  Nat.add (scale (mul3 a b c ⟨10,2,2⟩) case9Inverse216) (
  Nat.add (scale (mul3 a b c ⟨12,2,2⟩) case9Inverse217) (
  Nat.add (scale (mul3 a b c ⟨14,2,2⟩) case9Inverse218) (
  Nat.add (scale (mul3 a b c ⟨16,2,2⟩) case9Inverse219) (
  Nat.add (scale (mul3 a b c ⟨18,2,2⟩) case9Inverse220) (
  Nat.add (scale (mul3 a b c ⟨20,2,2⟩) case9Inverse221) (
  Nat.add (scale (mul3 a b c ⟨22,2,2⟩) case9Inverse222) (
  Nat.add (scale (mul3 a b c ⟨24,2,2⟩) case9Inverse223) (
  Nat.add (scale (mul3 a b c ⟨26,2,2⟩) case9Inverse224) (
  Nat.add (scale (mul3 a b c ⟨28,2,2⟩) case9Inverse225) (
  Nat.add (scale (mul3 a b c ⟨30,2,2⟩) case9Inverse226) (
  Nat.add (scale (mul3 a b c ⟨32,2,2⟩) case9Inverse227) (
  Nat.add (scale (mul3 a b c ⟨0,4,2⟩) case9Inverse228) (
  Nat.add (scale (mul3 a b c ⟨2,4,2⟩) case9Inverse229) (
  Nat.add (scale (mul3 a b c ⟨4,4,2⟩) case9Inverse230) (
  Nat.add (scale (mul3 a b c ⟨6,4,2⟩) case9Inverse231) (
  Nat.add (scale (mul3 a b c ⟨8,4,2⟩) case9Inverse232) (
  Nat.add (scale (mul3 a b c ⟨10,4,2⟩) case9Inverse233) (
  Nat.add (scale (mul3 a b c ⟨12,4,2⟩) case9Inverse234) (
  Nat.add (scale (mul3 a b c ⟨14,4,2⟩) case9Inverse235) (
  Nat.add (scale (mul3 a b c ⟨16,4,2⟩) case9Inverse236) (
  Nat.add (scale (mul3 a b c ⟨18,4,2⟩) case9Inverse237) (
  Nat.add (scale (mul3 a b c ⟨20,4,2⟩) case9Inverse238) (
  Nat.add (scale (mul3 a b c ⟨22,4,2⟩) case9Inverse239) (
    case9Dot240 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot144 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨24,4,1⟩) case9Inverse144) (
  Nat.add (scale (mul3 a b c ⟨26,4,1⟩) case9Inverse145) (
  Nat.add (scale (mul3 a b c ⟨28,4,1⟩) case9Inverse146) (
  Nat.add (scale (mul3 a b c ⟨0,6,1⟩) case9Inverse147) (
  Nat.add (scale (mul3 a b c ⟨2,6,1⟩) case9Inverse148) (
  Nat.add (scale (mul3 a b c ⟨4,6,1⟩) case9Inverse149) (
  Nat.add (scale (mul3 a b c ⟨6,6,1⟩) case9Inverse150) (
  Nat.add (scale (mul3 a b c ⟨8,6,1⟩) case9Inverse151) (
  Nat.add (scale (mul3 a b c ⟨10,6,1⟩) case9Inverse152) (
  Nat.add (scale (mul3 a b c ⟨12,6,1⟩) case9Inverse153) (
  Nat.add (scale (mul3 a b c ⟨14,6,1⟩) case9Inverse154) (
  Nat.add (scale (mul3 a b c ⟨16,6,1⟩) case9Inverse155) (
  Nat.add (scale (mul3 a b c ⟨18,6,1⟩) case9Inverse156) (
  Nat.add (scale (mul3 a b c ⟨20,6,1⟩) case9Inverse157) (
  Nat.add (scale (mul3 a b c ⟨22,6,1⟩) case9Inverse158) (
  Nat.add (scale (mul3 a b c ⟨24,6,1⟩) case9Inverse159) (
  Nat.add (scale (mul3 a b c ⟨0,8,1⟩) case9Inverse160) (
  Nat.add (scale (mul3 a b c ⟨2,8,1⟩) case9Inverse161) (
  Nat.add (scale (mul3 a b c ⟨4,8,1⟩) case9Inverse162) (
  Nat.add (scale (mul3 a b c ⟨6,8,1⟩) case9Inverse163) (
  Nat.add (scale (mul3 a b c ⟨8,8,1⟩) case9Inverse164) (
  Nat.add (scale (mul3 a b c ⟨10,8,1⟩) case9Inverse165) (
  Nat.add (scale (mul3 a b c ⟨12,8,1⟩) case9Inverse166) (
  Nat.add (scale (mul3 a b c ⟨14,8,1⟩) case9Inverse167) (
  Nat.add (scale (mul3 a b c ⟨16,8,1⟩) case9Inverse168) (
  Nat.add (scale (mul3 a b c ⟨18,8,1⟩) case9Inverse169) (
  Nat.add (scale (mul3 a b c ⟨20,8,1⟩) case9Inverse170) (
  Nat.add (scale (mul3 a b c ⟨0,10,1⟩) case9Inverse171) (
  Nat.add (scale (mul3 a b c ⟨2,10,1⟩) case9Inverse172) (
  Nat.add (scale (mul3 a b c ⟨4,10,1⟩) case9Inverse173) (
  Nat.add (scale (mul3 a b c ⟨6,10,1⟩) case9Inverse174) (
  Nat.add (scale (mul3 a b c ⟨8,10,1⟩) case9Inverse175) (
  Nat.add (scale (mul3 a b c ⟨10,10,1⟩) case9Inverse176) (
  Nat.add (scale (mul3 a b c ⟨12,10,1⟩) case9Inverse177) (
  Nat.add (scale (mul3 a b c ⟨14,10,1⟩) case9Inverse178) (
  Nat.add (scale (mul3 a b c ⟨16,10,1⟩) case9Inverse179) (
  Nat.add (scale (mul3 a b c ⟨0,12,1⟩) case9Inverse180) (
  Nat.add (scale (mul3 a b c ⟨2,12,1⟩) case9Inverse181) (
  Nat.add (scale (mul3 a b c ⟨4,12,1⟩) case9Inverse182) (
  Nat.add (scale (mul3 a b c ⟨6,12,1⟩) case9Inverse183) (
  Nat.add (scale (mul3 a b c ⟨8,12,1⟩) case9Inverse184) (
  Nat.add (scale (mul3 a b c ⟨10,12,1⟩) case9Inverse185) (
  Nat.add (scale (mul3 a b c ⟨12,12,1⟩) case9Inverse186) (
  Nat.add (scale (mul3 a b c ⟨0,14,1⟩) case9Inverse187) (
  Nat.add (scale (mul3 a b c ⟨2,14,1⟩) case9Inverse188) (
  Nat.add (scale (mul3 a b c ⟨4,14,1⟩) case9Inverse189) (
  Nat.add (scale (mul3 a b c ⟨6,14,1⟩) case9Inverse190) (
  Nat.add (scale (mul3 a b c ⟨8,14,1⟩) case9Inverse191) (
    case9Dot192 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot96 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨0,0,1⟩) case9Inverse96) (
  Nat.add (scale (mul3 a b c ⟨2,0,1⟩) case9Inverse97) (
  Nat.add (scale (mul3 a b c ⟨4,0,1⟩) case9Inverse98) (
  Nat.add (scale (mul3 a b c ⟨6,0,1⟩) case9Inverse99) (
  Nat.add (scale (mul3 a b c ⟨8,0,1⟩) case9Inverse100) (
  Nat.add (scale (mul3 a b c ⟨10,0,1⟩) case9Inverse101) (
  Nat.add (scale (mul3 a b c ⟨12,0,1⟩) case9Inverse102) (
  Nat.add (scale (mul3 a b c ⟨14,0,1⟩) case9Inverse103) (
  Nat.add (scale (mul3 a b c ⟨16,0,1⟩) case9Inverse104) (
  Nat.add (scale (mul3 a b c ⟨18,0,1⟩) case9Inverse105) (
  Nat.add (scale (mul3 a b c ⟨20,0,1⟩) case9Inverse106) (
  Nat.add (scale (mul3 a b c ⟨22,0,1⟩) case9Inverse107) (
  Nat.add (scale (mul3 a b c ⟨24,0,1⟩) case9Inverse108) (
  Nat.add (scale (mul3 a b c ⟨26,0,1⟩) case9Inverse109) (
  Nat.add (scale (mul3 a b c ⟨28,0,1⟩) case9Inverse110) (
  Nat.add (scale (mul3 a b c ⟨30,0,1⟩) case9Inverse111) (
  Nat.add (scale (mul3 a b c ⟨32,0,1⟩) case9Inverse112) (
  Nat.add (scale (mul3 a b c ⟨34,0,1⟩) case9Inverse113) (
  Nat.add (scale (mul3 a b c ⟨36,0,1⟩) case9Inverse114) (
  Nat.add (scale (mul3 a b c ⟨0,2,1⟩) case9Inverse115) (
  Nat.add (scale (mul3 a b c ⟨2,2,1⟩) case9Inverse116) (
  Nat.add (scale (mul3 a b c ⟨4,2,1⟩) case9Inverse117) (
  Nat.add (scale (mul3 a b c ⟨6,2,1⟩) case9Inverse118) (
  Nat.add (scale (mul3 a b c ⟨8,2,1⟩) case9Inverse119) (
  Nat.add (scale (mul3 a b c ⟨10,2,1⟩) case9Inverse120) (
  Nat.add (scale (mul3 a b c ⟨12,2,1⟩) case9Inverse121) (
  Nat.add (scale (mul3 a b c ⟨14,2,1⟩) case9Inverse122) (
  Nat.add (scale (mul3 a b c ⟨16,2,1⟩) case9Inverse123) (
  Nat.add (scale (mul3 a b c ⟨18,2,1⟩) case9Inverse124) (
  Nat.add (scale (mul3 a b c ⟨20,2,1⟩) case9Inverse125) (
  Nat.add (scale (mul3 a b c ⟨22,2,1⟩) case9Inverse126) (
  Nat.add (scale (mul3 a b c ⟨24,2,1⟩) case9Inverse127) (
  Nat.add (scale (mul3 a b c ⟨26,2,1⟩) case9Inverse128) (
  Nat.add (scale (mul3 a b c ⟨28,2,1⟩) case9Inverse129) (
  Nat.add (scale (mul3 a b c ⟨30,2,1⟩) case9Inverse130) (
  Nat.add (scale (mul3 a b c ⟨32,2,1⟩) case9Inverse131) (
  Nat.add (scale (mul3 a b c ⟨0,4,1⟩) case9Inverse132) (
  Nat.add (scale (mul3 a b c ⟨2,4,1⟩) case9Inverse133) (
  Nat.add (scale (mul3 a b c ⟨4,4,1⟩) case9Inverse134) (
  Nat.add (scale (mul3 a b c ⟨6,4,1⟩) case9Inverse135) (
  Nat.add (scale (mul3 a b c ⟨8,4,1⟩) case9Inverse136) (
  Nat.add (scale (mul3 a b c ⟨10,4,1⟩) case9Inverse137) (
  Nat.add (scale (mul3 a b c ⟨12,4,1⟩) case9Inverse138) (
  Nat.add (scale (mul3 a b c ⟨14,4,1⟩) case9Inverse139) (
  Nat.add (scale (mul3 a b c ⟨16,4,1⟩) case9Inverse140) (
  Nat.add (scale (mul3 a b c ⟨18,4,1⟩) case9Inverse141) (
  Nat.add (scale (mul3 a b c ⟨20,4,1⟩) case9Inverse142) (
  Nat.add (scale (mul3 a b c ⟨22,4,1⟩) case9Inverse143) (
    case9Dot144 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot48 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨24,4,0⟩) case9Inverse48) (
  Nat.add (scale (mul3 a b c ⟨26,4,0⟩) case9Inverse49) (
  Nat.add (scale (mul3 a b c ⟨28,4,0⟩) case9Inverse50) (
  Nat.add (scale (mul3 a b c ⟨0,6,0⟩) case9Inverse51) (
  Nat.add (scale (mul3 a b c ⟨2,6,0⟩) case9Inverse52) (
  Nat.add (scale (mul3 a b c ⟨4,6,0⟩) case9Inverse53) (
  Nat.add (scale (mul3 a b c ⟨6,6,0⟩) case9Inverse54) (
  Nat.add (scale (mul3 a b c ⟨8,6,0⟩) case9Inverse55) (
  Nat.add (scale (mul3 a b c ⟨10,6,0⟩) case9Inverse56) (
  Nat.add (scale (mul3 a b c ⟨12,6,0⟩) case9Inverse57) (
  Nat.add (scale (mul3 a b c ⟨14,6,0⟩) case9Inverse58) (
  Nat.add (scale (mul3 a b c ⟨16,6,0⟩) case9Inverse59) (
  Nat.add (scale (mul3 a b c ⟨18,6,0⟩) case9Inverse60) (
  Nat.add (scale (mul3 a b c ⟨20,6,0⟩) case9Inverse61) (
  Nat.add (scale (mul3 a b c ⟨22,6,0⟩) case9Inverse62) (
  Nat.add (scale (mul3 a b c ⟨24,6,0⟩) case9Inverse63) (
  Nat.add (scale (mul3 a b c ⟨0,8,0⟩) case9Inverse64) (
  Nat.add (scale (mul3 a b c ⟨2,8,0⟩) case9Inverse65) (
  Nat.add (scale (mul3 a b c ⟨4,8,0⟩) case9Inverse66) (
  Nat.add (scale (mul3 a b c ⟨6,8,0⟩) case9Inverse67) (
  Nat.add (scale (mul3 a b c ⟨8,8,0⟩) case9Inverse68) (
  Nat.add (scale (mul3 a b c ⟨10,8,0⟩) case9Inverse69) (
  Nat.add (scale (mul3 a b c ⟨12,8,0⟩) case9Inverse70) (
  Nat.add (scale (mul3 a b c ⟨14,8,0⟩) case9Inverse71) (
  Nat.add (scale (mul3 a b c ⟨16,8,0⟩) case9Inverse72) (
  Nat.add (scale (mul3 a b c ⟨18,8,0⟩) case9Inverse73) (
  Nat.add (scale (mul3 a b c ⟨20,8,0⟩) case9Inverse74) (
  Nat.add (scale (mul3 a b c ⟨0,10,0⟩) case9Inverse75) (
  Nat.add (scale (mul3 a b c ⟨2,10,0⟩) case9Inverse76) (
  Nat.add (scale (mul3 a b c ⟨4,10,0⟩) case9Inverse77) (
  Nat.add (scale (mul3 a b c ⟨6,10,0⟩) case9Inverse78) (
  Nat.add (scale (mul3 a b c ⟨8,10,0⟩) case9Inverse79) (
  Nat.add (scale (mul3 a b c ⟨10,10,0⟩) case9Inverse80) (
  Nat.add (scale (mul3 a b c ⟨12,10,0⟩) case9Inverse81) (
  Nat.add (scale (mul3 a b c ⟨14,10,0⟩) case9Inverse82) (
  Nat.add (scale (mul3 a b c ⟨16,10,0⟩) case9Inverse83) (
  Nat.add (scale (mul3 a b c ⟨0,12,0⟩) case9Inverse84) (
  Nat.add (scale (mul3 a b c ⟨2,12,0⟩) case9Inverse85) (
  Nat.add (scale (mul3 a b c ⟨4,12,0⟩) case9Inverse86) (
  Nat.add (scale (mul3 a b c ⟨6,12,0⟩) case9Inverse87) (
  Nat.add (scale (mul3 a b c ⟨8,12,0⟩) case9Inverse88) (
  Nat.add (scale (mul3 a b c ⟨10,12,0⟩) case9Inverse89) (
  Nat.add (scale (mul3 a b c ⟨12,12,0⟩) case9Inverse90) (
  Nat.add (scale (mul3 a b c ⟨0,14,0⟩) case9Inverse91) (
  Nat.add (scale (mul3 a b c ⟨2,14,0⟩) case9Inverse92) (
  Nat.add (scale (mul3 a b c ⟨4,14,0⟩) case9Inverse93) (
  Nat.add (scale (mul3 a b c ⟨6,14,0⟩) case9Inverse94) (
  Nat.add (scale (mul3 a b c ⟨8,14,0⟩) case9Inverse95) (
    case9Dot96 a b c))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def case9Dot0 (a b c : ℕ) : ℕ :=
  Nat.add (scale (mul3 a b c ⟨0,0,0⟩) case9Inverse0) (
  Nat.add (scale (mul3 a b c ⟨2,0,0⟩) case9Inverse1) (
  Nat.add (scale (mul3 a b c ⟨4,0,0⟩) case9Inverse2) (
  Nat.add (scale (mul3 a b c ⟨6,0,0⟩) case9Inverse3) (
  Nat.add (scale (mul3 a b c ⟨8,0,0⟩) case9Inverse4) (
  Nat.add (scale (mul3 a b c ⟨10,0,0⟩) case9Inverse5) (
  Nat.add (scale (mul3 a b c ⟨12,0,0⟩) case9Inverse6) (
  Nat.add (scale (mul3 a b c ⟨14,0,0⟩) case9Inverse7) (
  Nat.add (scale (mul3 a b c ⟨16,0,0⟩) case9Inverse8) (
  Nat.add (scale (mul3 a b c ⟨18,0,0⟩) case9Inverse9) (
  Nat.add (scale (mul3 a b c ⟨20,0,0⟩) case9Inverse10) (
  Nat.add (scale (mul3 a b c ⟨22,0,0⟩) case9Inverse11) (
  Nat.add (scale (mul3 a b c ⟨24,0,0⟩) case9Inverse12) (
  Nat.add (scale (mul3 a b c ⟨26,0,0⟩) case9Inverse13) (
  Nat.add (scale (mul3 a b c ⟨28,0,0⟩) case9Inverse14) (
  Nat.add (scale (mul3 a b c ⟨30,0,0⟩) case9Inverse15) (
  Nat.add (scale (mul3 a b c ⟨32,0,0⟩) case9Inverse16) (
  Nat.add (scale (mul3 a b c ⟨34,0,0⟩) case9Inverse17) (
  Nat.add (scale (mul3 a b c ⟨36,0,0⟩) case9Inverse18) (
  Nat.add (scale (mul3 a b c ⟨0,2,0⟩) case9Inverse19) (
  Nat.add (scale (mul3 a b c ⟨2,2,0⟩) case9Inverse20) (
  Nat.add (scale (mul3 a b c ⟨4,2,0⟩) case9Inverse21) (
  Nat.add (scale (mul3 a b c ⟨6,2,0⟩) case9Inverse22) (
  Nat.add (scale (mul3 a b c ⟨8,2,0⟩) case9Inverse23) (
  Nat.add (scale (mul3 a b c ⟨10,2,0⟩) case9Inverse24) (
  Nat.add (scale (mul3 a b c ⟨12,2,0⟩) case9Inverse25) (
  Nat.add (scale (mul3 a b c ⟨14,2,0⟩) case9Inverse26) (
  Nat.add (scale (mul3 a b c ⟨16,2,0⟩) case9Inverse27) (
  Nat.add (scale (mul3 a b c ⟨18,2,0⟩) case9Inverse28) (
  Nat.add (scale (mul3 a b c ⟨20,2,0⟩) case9Inverse29) (
  Nat.add (scale (mul3 a b c ⟨22,2,0⟩) case9Inverse30) (
  Nat.add (scale (mul3 a b c ⟨24,2,0⟩) case9Inverse31) (
  Nat.add (scale (mul3 a b c ⟨26,2,0⟩) case9Inverse32) (
  Nat.add (scale (mul3 a b c ⟨28,2,0⟩) case9Inverse33) (
  Nat.add (scale (mul3 a b c ⟨30,2,0⟩) case9Inverse34) (
  Nat.add (scale (mul3 a b c ⟨32,2,0⟩) case9Inverse35) (
  Nat.add (scale (mul3 a b c ⟨0,4,0⟩) case9Inverse36) (
  Nat.add (scale (mul3 a b c ⟨2,4,0⟩) case9Inverse37) (
  Nat.add (scale (mul3 a b c ⟨4,4,0⟩) case9Inverse38) (
  Nat.add (scale (mul3 a b c ⟨6,4,0⟩) case9Inverse39) (
  Nat.add (scale (mul3 a b c ⟨8,4,0⟩) case9Inverse40) (
  Nat.add (scale (mul3 a b c ⟨10,4,0⟩) case9Inverse41) (
  Nat.add (scale (mul3 a b c ⟨12,4,0⟩) case9Inverse42) (
  Nat.add (scale (mul3 a b c ⟨14,4,0⟩) case9Inverse43) (
  Nat.add (scale (mul3 a b c ⟨16,4,0⟩) case9Inverse44) (
  Nat.add (scale (mul3 a b c ⟨18,4,0⟩) case9Inverse45) (
  Nat.add (scale (mul3 a b c ⟨20,4,0⟩) case9Inverse46) (
  Nat.add (scale (mul3 a b c ⟨22,4,0⟩) case9Inverse47) (
    case9Dot48 a b c))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem case9Dot_eq (a b c : ℕ) :
    dot a b c case9PivLow case9NPacked = case9Dot0 a b c := by rfl

theorem case9PivFits : case9PivLow.all fits = true := by decide +kernel

theorem case9InverseBounds : case9NPacked.all (bound 1919) = true := by decide +kernel

theorem case9Product {i : ℕ} {r : RowSpec53}
    (he : product 1919 i (case9Dot0 (table 64 (U r)) (table 32 (V 7 r)) (table 32 (S 21 r))) = true) :
    checkLimbsB 32 4294967296 1009 1919 i 0
      (spComb 0 (case9PivLow.map (entryMod53 1009 21 7 r)) case9NPacked) = true := by
  apply product_dot case9PivFits
  rwa [case9Dot_eq]


open Packed53

theorem case9BatchSplit {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

theorem case9ProductAt {start len : ℕ} {ys : List RowSpec53}
    (h : (case9Rows.drop start).take len = ys)
    (j : ℕ) (hj : j < len) (r : RowSpec53)
    (hr : ys.getD j ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩ = r)
    {a b e : ℕ}
    (hu : table 64 (U r) = a)
    (hv : table 32 (V 7 r) = b)
    (hs : table 32 (S 21 r) = e)
    (he : product 1919 (start + j) (case9Dot0 a b e) = true) :
    checkLimbsB 32 4294967296 1009 1919 (start + j) 0
      (spComb 0 (case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD (start + j) ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))) case9NPacked) = true := by
  apply case9Product
  rw [← h, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj, List.getElem?_drop,
      ← List.getD_eq_getElem?_getD] at hr
  rw [hr, hu, hv, hs]
  exact he

set_option maxRecDepth 5000 in
theorem case9Segment0 : (case9Rows.drop 0).take 160 = case9Rows_p0 := by rfl
set_option maxRecDepth 5000 in
theorem case9Segment1 : (case9Rows.drop 160).take 160 = case9Rows_p1 := by rfl
set_option maxRecDepth 5000 in
theorem case9Segment2 : (case9Rows.drop 320).take 160 = case9Rows_p2 := by rfl
set_option maxRecDepth 5000 in
theorem case9Segment3 : (case9Rows.drop 480).take 160 = case9Rows_p3 := by rfl
set_option maxRecDepth 5000 in
theorem case9Segment4 : (case9Rows.drop 640).take 160 = case9Rows_p4 := by rfl
set_option maxRecDepth 5000 in
theorem case9Segment5 : (case9Rows.drop 800).take 160 = case9Rows_p5 := by rfl
set_option maxRecDepth 5000 in
theorem case9Segment6 : (case9Rows.drop 960).take 160 = case9Rows_p6 := by rfl
set_option maxRecDepth 5000 in
theorem case9Segment7 : (case9Rows.drop 1120).take 160 = case9Rows_p7 := by rfl
set_option maxRecDepth 5000 in
theorem case9Segment8 : (case9Rows.drop 1280).take 160 = case9Rows_p8 := by rfl
set_option maxRecDepth 5000 in
theorem case9Segment9 : (case9Rows.drop 1440).take 160 = case9Rows_p9 := by rfl
set_option maxRecDepth 5000 in
theorem case9Segment10 : (case9Rows.drop 1600).take 160 = case9Rows_p10 := by rfl
set_option maxRecDepth 5000 in
theorem case9Segment11 : (case9Rows.drop 1760).take 159 = case9Rows_p11 := by rfl
theorem case9Factor0_0 : table 64 (U ⟨0, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x1 := by decide +kernel
theorem case9Factor1_0 : table 32 (V 7 ⟨0, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x401 := by decide +kernel
theorem case9Factor2_0 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x1 := by decide +kernel
theorem case9Factor2_1 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 1⟩) = 0x400 := by decide +kernel
theorem case9Factor2_2 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 2⟩) = 0x100000 := by decide +kernel
theorem case9Factor2_3 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 3⟩) = 0x40000000 := by decide +kernel
theorem case9Factor2_4 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 4⟩) = 0x10000000000 := by decide +kernel
theorem case9Factor2_5 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 5⟩) = 0x4000000000000 := by decide +kernel
theorem case9Factor2_6 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 6⟩) = 0x1000000000000000 := by decide +kernel
theorem case9Factor2_7 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 7⟩) = 0x400000000000000000 := by decide +kernel
theorem case9Factor2_8 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 8⟩) = 0x100000000000000000000 := by decide +kernel
theorem case9Factor2_9 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 9⟩) = 0x40000000000000000000000 := by decide +kernel
theorem case9Factor2_10 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 10⟩) = 0x10000000000000000000000000 := by decide +kernel
theorem case9Factor2_11 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 11⟩) = 0x4000000000000000000000000000 := by decide +kernel
theorem case9Factor2_12 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 12⟩) = 0x1000000000000000000000000000000 := by decide +kernel
theorem case9Factor2_13 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 13⟩) = 0x400000000000000000000000000000000 := by decide +kernel
theorem case9Factor2_14 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 14⟩) = 0x100000000000000000000000000000000000 := by decide +kernel
theorem case9Factor2_15 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 15⟩) = 0x40000000000000000000000000000000000000 := by decide +kernel
theorem case9Factor2_16 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 16⟩) = 0x10000000000000000000000000000000000000000 := by decide +kernel
theorem case9Factor2_17 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 17⟩) = 0x4000000000000000000000000000000000000000000 := by decide +kernel
theorem case9Factor2_18 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 18⟩) = 0x1000000000000000000000000000000000000000000000 := by decide +kernel
theorem case9Factor2_19 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 19⟩) = 0x400000000000000000000000000000000000000000000000 := by decide +kernel
theorem case9Factor2_20 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 20⟩) = 0x100000000000000000000000000000000000000000000000000 := by decide +kernel
theorem case9Factor2_21 : table 32 (S 21 ⟨0, 0, 0, false, 0, 0, 0, 1, 21⟩) = 0x40000000000000000000000000000000000000000000000000000 := by decide +kernel
theorem case9Factor1_22 : table 32 (V 7 ⟨0, 0, 1, false, 0, 0, 0, 1, 0⟩) = 0x100401c07 := by decide +kernel
theorem case9Factor1_44 : table 32 (V 7 ⟨0, 0, 2, false, 1, 1, -16, 1, 0⟩) = 0x40100601805415 := by decide +kernel
theorem case9Factor2_44 : table 32 (S 21 ⟨0, 0, 2, false, 1, 1, -16, 1, 0⟩) = 0xdaa40f36f762a5ed36ffe08465d96329dafe5d80f65fa95d9438cafe9d7fe6a3dc43c0ed500f8401 := by decide +kernel
theorem case9Factor2_45 : table 32 (S 21 ⟨0, 0, 2, false, 1, 1, -16, 1, 1⟩) = 0xaffaacdbae36b0d0116b9649c621391d58e76a7183d3a33ec2e510d69139f629cbf301c03d100400 := by decide +kernel
theorem case9Factor2_46 : table 32 (S 21 ⟨0, 0, 2, false, 1, 1, -16, 1, 2⟩) = 0x674de87819ef834fb895c4514bf0a1bc8e6c10b4545b88a5c3f3c52e238d501126660ff040100000 := by decide +kernel
theorem case9Factor2_47 : table 32 (S 21 ⟨0, 0, 2, false, 1, 1, -16, 1, 3⟩) = 0x4517790a15753d78e4e218b7e1d93ec425402dc42db83987699f693b16054bf3287bb10040000000 := by decide +kernel
theorem case9Factor2_48 : table 32 (S 21 ⟨0, 0, 2, false, 1, 1, -16, 1, 4⟩) = 0x9f12b924f9524a7e324c962892737dcb62ae42d81726a8df8689d03e3e5ee7f2de84010000000000 := by decide +kernel
theorem case9Factor2_49 : table 32 (S 21 ⟨0, 0, 2, false, 1, 1, -16, 1, 5⟩) = 0xa0de39f4e4af11ae6b5e5a851500e1485caa4ebad34af846cd5c32dde6a452f91004000000000000 := by decide +kernel
theorem case9Factor2_50 : table 32 (S 21 ⟨0, 0, 2, false, 1, 1, -16, 1, 6⟩) = 0xf589e1764041278e15b7cbf4546e731a7c84a38cebb820a2e0f6b2901469e0401000000000000000 := by decide +kernel
theorem case9Factor2_51 : table 32 (S 21 ⟨0, 0, 2, false, 1, 1, -16, 1, 7⟩) = 0xf733f1401fb12f0afde8931c9da12c2c6690afe89cc507d989f5f6821f7100400000000000000000 := by decide +kernel
theorem case9Factor2_52 : table 32 (S 21 ⟨0, 0, 2, false, 1, 2, -32, 1, 0⟩) = 0xdda9ac7dc0f8e38b8e40f7dbac98a41e518bb163931683c418bd25f718aff315cda0e18440ff4401 := by decide +kernel
theorem case9Factor2_53 : table 32 (S 21 ⟨0, 0, 2, false, 2, 1, -8, 1, 0⟩) = 0xc4d18f3a7b4ad55931afcf60fcc418fba77c919471abc6844a3cd5c7363d8bf2d8443c7c440fa401 := by decide +kernel
theorem case9Factor2_54 : table 32 (S 21 ⟨0, 0, 2, false, 2, 1, -8, 1, 1⟩) = 0x983c83f52c1f899ab6d5037357e3b5de95acb8c966b19f0b82c863e1c1b4a18934b3d3303e100400 := by decide +kernel
theorem case9Factor2_55 : table 32 (S 21 ⟨0, 0, 2, true, 1, 1, 8, 1, 0⟩) = 0x3791808e7bb1955695af2d20f3001800e77335948aebc9404abf95c8923d70b2d7803c8004002001 := by decide +kernel
theorem case9Factor2_56 : table 32 (S 21 ⟨0, 0, 2, true, 1, 1, 8, 1, 1⟩) = 0x980293f6c51fb58ab51c034bc7e03cdea97cbb28668d8f086fc85b31c23da1b5e4b01e3001000400 := by decide +kernel
theorem case9Factor2_57 : table 32 (S 21 ⟨0, 0, 2, true, 1, 1, 8, 1, 2⟩) = 0x20f00adef37274182c9c241f39db3cbb507cb8fd98ea836702dbe300e236f9f8412d800600100000 := by decide +kernel
theorem case9Factor2_58 : table 32 (S 21 ⟨0, 0, 2, true, 1, 1, 8, 1, 3⟩) = 0xda780e33866cb4148c8f1fa48bbe6df8750be6385d554a19e9b120bac68614896a00200040000000 := by decide +kernel
theorem case9Factor2_59 : table 32 (S 21 ⟨0, 0, 2, true, 1, 1, 8, 1, 4⟩) = 0xdeaf4f780bcf97a226f452e57f7ba1fa786631e3428f35206a2c4d1ed4a4bffc00a0010000000000 := by decide +kernel
theorem case9Factor2_60 : table 32 (S 21 ⟨0, 0, 2, true, 1, 1, 8, 1, 5⟩) = 0xd577fd9e643846bbc57a21140a87d1fb80dd0c2cb6539dc4df40b797c5a453c30004000000000000 := by decide +kernel
theorem case9Factor2_61 : table 32 (S 21 ⟨0, 0, 2, true, 1, 1, 8, 1, 6⟩) = 0x6913feb029f68ec8da108ab12e07e7dc9e7737a7459764ee04c55ec9db0f0e001000000000000000 := by decide +kernel
theorem case9Factor2_62 : table 32 (S 21 ⟨0, 0, 2, true, 2, 1, 4, 1, 0⟩) = 0x18018019fa9dd9a97d941970eaf0af4a04a82d7f5705744a3de10e1cb7c03c03c03d001001001001 := by decide +kernel
theorem case9Factor1_63 : table 32 (V 7 ⟨0, 0, 3, false, 1, 1, -16, 1, 0⟩) = 0x10040140500f03c08c23 := by decide +kernel
theorem case9Factor2_76 : table 32 (S 21 ⟨0, 0, 3, true, 1, 1, 8, 1, 7⟩) = 0xad1a94eb959bb25271caf9691f4df6726f1874cb5c676a7b089d7844784000400000000000000000 := by decide +kernel
theorem case9Factor2_77 : table 32 (S 21 ⟨0, 0, 3, true, 1, 2, 16, 1, 0⟩) = 0x21e40092f799e5e292ff1bc469ed63d29af16980061fa66994c38af1297f15e3d387c00f10004001 := by decide +kernel
theorem case9Factor2_79 : table 32 (S 21 ⟨0, 0, 3, true, 2, 1, 4, 1, 1⟩) = 0xba0b489203f528702996d0509a236b6354d7260b4a32960ac67243a8e38f6905a43d000c00800400 := by decide +kernel
theorem case9Factor1_80 : table 32 (V 7 ⟨0, 0, 4, false, 1, 1, -16, 1, 0⟩) = 0x4010040100280a01405008c23 := by decide +kernel
theorem case9Factor2_92 : table 32 (S 21 ⟨0, 0, 4, true, 1, 1, 8, 1, 8⟩) = 0xbf2a12ac9fce5fb2abcdfb9a68c67e647c50d6e2e869c3f1b7b775e1200100000000000000000000 := by decide +kernel
theorem case9Factor2_94 : table 32 (S 21 ⟨0, 0, 4, true, 1, 2, 16, 1, 1⟩) = 0xafc47cd843368e40128696755622b81d6637698083eb733d2fe52e4692b8f6155bf0f0c002000400 := by decide +kernel
theorem case9Factor2_95 : table 32 (S 21 ⟨0, 0, 4, true, 1, 2, 16, 1, 2⟩) = 0x950de74c190cc3400c95381143d4a13fce63b4b4a81b8721c3088521a78dac5129620f0c00100000 := by decide +kernel
theorem case9Factor2_98 : table 32 (S 21 ⟨0, 0, 4, true, 2, 1, 4, 1, 2⟩) = 0xc1094e365b2788207b938344198fafa044de495e81aac90ed44ff368e29f4ef2da00600300100000 := by decide +kernel
theorem case9Factor1_99 : table 32 (V 7 ⟨0, 0, 5, false, 1, 1, -16, 1, 0⟩) = 0x3c0fc030060180280a00f03c05415 := by decide +kernel
theorem case9Factor2_110 : table 32 (S 21 ⟨0, 0, 5, true, 1, 1, 8, 1, 9⟩) = 0x2f23a2c3758017be37e99d81acc30bc906a60452c258882a817b4500040000000000000000000000 := by decide +kernel
theorem case9Factor2_114 : table 32 (S 21 ⟨0, 0, 5, true, 1, 2, 16, 1, 3⟩) = 0x4527a909dc7501a8e70f188731dab3c419d02e2d2d86e984889f55eb15ec4bcbf878400040000000 := by decide +kernel
theorem case9Factor2_115 : table 32 (S 21 ⟨0, 0, 5, true, 1, 2, 16, 1, 4⟩) = 0x5d52b6a0f9aa0a71964c66689d577d3122a186d8e566a6eb867290318a5e14b2d140010000000000 := by decide +kernel
theorem case9Factor2_119 : table 32 (S 21 ⟨0, 0, 5, true, 2, 1, 4, 1, 3⟩) = 0x2e009c4322285048c8a428b0d88f8ece1b79f848626acc3d0bf9224fb348de10f280100040000000 := by decide +kernel
theorem case9Factor1_120 : table 32 (V 7 ⟨0, 0, 6, false, 0, 0, 0, 1, 0⟩) = 0xf03c0781ec030040100140500601801c07 := by decide +kernel
theorem case9Factor1_142 : table 32 (V 7 ⟨0, 0, 7, false, 0, 0, 0, 1, 0⟩) = 0x3c0f00f03c03c0f4010010040040100100400401 := by decide +kernel
theorem case9Factor0_164 : table 64 (U ⟨0, 2, 0, false, 0, 0, 0, 1, 0⟩) = 0x100000 := by decide +kernel
theorem case9Factor2_195 : table 32 (S 21 ⟨0, 2, 1, false, 1, 2, -32, 1, 1⟩) = 0x74afbdd2693242b44a41132436859244d5bf794758d5b4e3e89bdf88dac9688bb1d0620b7b100400 := by decide +kernel
theorem case9Factor2_196 : table 32 (S 21 ⟨0, 2, 1, false, 1, 2, -32, 1, 2⟩) = 0x37c8f5cb1c13217a3b90192272e6dcc1b4640736140a66fac7bcb2caba972595c3d45ae440100000 := by decide +kernel
theorem case9Factor2_257 : table 32 (S 21 ⟨0, 2, 6, true, 1, 3, 24, 1, 0⟩) = 0x3cba71467a99d942e52e6c7d9fc02a3f9af0f1fbe21766d35b3daff12ba05dd8a97738b0e4006001 := by decide +kernel
theorem case9Factor0_281 : table 64 (U ⟨0, 4, 0, false, 1, 1, -16, 1, 0⟩) = 0x10000000000 := by decide +kernel
theorem case9Factor2_292 : table 32 (S 21 ⟨0, 4, 0, false, 1, 2, -32, 1, 3⟩) = 0xc96a1f2175c2e6f86720d76ac13c73e9e159bafbcfae00dbe69be5df5190cb1ea25b710040000000 := by decide +kernel
theorem case9Factor2_293 : table 32 (S 21 ⟨0, 4, 0, false, 1, 2, -32, 1, 4⟩) = 0x69cc56c998e7bc8f1079e2babd627fbfb0d75125b98bdb475ce2db0e1267584e1d44010000000000 := by decide +kernel
theorem case9Factor2_294 : table 32 (S 21 ⟨0, 4, 0, false, 1, 3, -48, 1, 0⟩) = 0x11de2082a0f8ecbde5fb8b65670971ab918d0d7eeffc825051ad196719c56c3e8cd0436391ef0401 := by decide +kernel
theorem case9Factor2_295 : table 32 (S 21 ⟨0, 4, 0, false, 1, 3, -48, 1, 1⟩) = 0xcc3c04f66921b948dcfb9f733aba5b44f886e0d1628360b0e86b9f80a5adecb7453e47d6b9100400 := by decide +kernel
theorem case9Factor2_355 : table 32 (S 21 ⟨0, 4, 7, true, 1, 3, 24, 1, 1⟩) = 0xb759c38043ccb0679d2e727dbdc8231d44788d528d432113a65b6e4463d6b925b1532ab3c3000400 := by decide +kernel
theorem case9Factor0_356 : table 64 (U ⟨0, 6, 0, false, 1, 1, -16, 1, 0⟩) = 0x1000000000000000 := by decide +kernel
theorem case9Factor0_396 : table 64 (U ⟨0, 8, 0, false, 1, 1, -16, 1, 0⟩) = 0x100000000000000000000 := by decide +kernel
theorem case9Factor0_414 : table 64 (U ⟨0, 10, 0, false, 1, 1, -16, 1, 0⟩) = 0x10000000000000000000000000 := by decide +kernel
theorem case9Factor0_419 : table 64 (U ⟨1, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 := by decide +kernel
theorem case9Factor2_465 : table 32 (S 21 ⟨1, 0, 2, false, 1, 1, 24, 1, 2⟩) = 0x5314d74d6159d15bb1b7bd26dda0a12ab77d5de45dddc044ac089875ffae954fc01dad1200100000 := by decide +kernel
theorem case9Factor2_466 : table 32 (S 21 ⟨1, 0, 2, false, 1, 1, 24, 1, 3⟩) = 0x67a7a0c69476efd49febb56a51db1de34550d3df5aaf066488be65cca2479300eb2c600040000000 := by decide +kernel
theorem case9Factor2_467 : table 32 (S 21 ⟨1, 0, 2, false, 1, 1, 24, 1, 4⟩) = 0x5d768bb52a5cd9474d3a1b689e25fda40ea6b1b7c8b9f6e909a30028aca7846381e0010000000000 := by decide +kernel
theorem case9Factor2_468 : table 32 (S 21 ⟨1, 0, 2, false, 1, 1, 24, 1, 5⟩) = 0xbf5ca1ca99c072e8c6d55abbbe7e5e1494a143b8bef42ac56266065e28f1f9490004000000000000 := by decide +kernel
theorem case9Factor2_469 : table 32 (S 21 ⟨1, 0, 2, false, 1, 1, 24, 1, 6⟩) = 0x323a04f829f19d289b7c897419fb2090f055d6110fa7bff30045f5d8be12a001000000000000000 := by decide +kernel
theorem case9Factor2_470 : table 32 (S 21 ⟨1, 0, 2, false, 1, 1, 24, 1, 7⟩) = 0x36a926560e9237aafc0be9a64cd0f736f728e40968a0d12b7e7cc548b0c000400000000000000000 := by decide +kernel
theorem case9Factor2_471 : table 32 (S 21 ⟨1, 0, 2, false, 1, 2, 48, 1, 0⟩) = 0xea9e2f46a003acb1e1fb712568bd7150d182b97e0cbc8d74514f5968adc5907e82f44398d1e0c001 := by decide +kernel
theorem case9Factor2_472 : table 32 (S 21 ⟨1, 0, 2, false, 2, 1, 12, 1, 0⟩) = 0x3c7b152dc0b1b8412efb792c9a20367f67776674b5689f4df634a0a8917e321619aa2cb3c9003001 := by decide +kernel
theorem case9Factor2_473 : table 32 (S 21 ⟨1, 0, 2, false, 2, 1, 12, 1, 1⟩) = 0x8b51dd2c5153ade46053fc821f45ade9ba929f5a3a4d761f6ae5b366e4f716a9beb5a6c01800400 := by decide +kernel
theorem case9Factor2_474 : table 32 (S 21 ⟨1, 0, 2, true, 1, 1, -12, 1, 0⟩) = 0xc03b1a99c04af84e9afb836c95a4367d2778627447289079f6c7e0a7357eca56161e2c48890f9401 := by decide +kernel
theorem case9Factor2_475 : table 32 (S 21 ⟨1, 0, 2, true, 1, 1, -12, 1, 1⟩) = 0x88a0dd12c15044e45ec3ff6f1f797dea37929fca39a4761fbae63e66da271548be8976c3d900400 := by decide +kernel
theorem case9Factor2_476 : table 32 (S 21 ⟨1, 0, 2, true, 1, 1, -12, 1, 2⟩) = 0x7388f4e8a7e5b021802182d6e1033cd38e5468bb1ed15c149220825da32322d0cdcb60f340100000 := by decide +kernel
theorem case9Factor2_477 : table 32 (S 21 ⟨1, 0, 2, true, 1, 1, -12, 1, 3⟩) = 0xc9471435f0db34044c94c5085bbe531a6ab60e905e0f4f2608760d861ec3486f36bfc10040000000 := by decide +kernel
theorem case9Factor2_478 : table 32 (S 21 ⟨1, 0, 2, true, 1, 1, -12, 1, 4⟩) = 0x1ddf88e44e8ed12e76b4022575760df38e4c09efe4f65aa597949d9d0a420f08eed4010000000000 := by decide +kernel
theorem case9Factor2_479 : table 32 (S 21 ⟨1, 0, 2, true, 1, 1, -12, 1, 5⟩) = 0xe2583d630810f066c5ba2107b2ef65416f2a8b8e936b83ec0d9f6936cc60fbba9004000000000000 := by decide +kernel
theorem case9Factor2_480 : table 32 (S 21 ⟨1, 0, 2, true, 1, 1, -12, 1, 6⟩) = 0x798f40ce897221328210f400d81f66b080438382b6f9ad950907ed5243ede7401000000000000000 := by decide +kernel
theorem case9Factor2_481 : table 32 (S 21 ⟨1, 0, 2, true, 2, 1, -6, 1, 0⟩) = 0x82c517aef75ebb280ef3b2c31282868d44a513bb025f7bd42afab4a312808d8f24a11fc6424fac01 := by decide +kernel
theorem case9Factor2_495 : table 32 (S 21 ⟨1, 0, 3, true, 1, 1, -12, 1, 7⟩) = 0x7e28beff2fdfd322701f52dde9436026e404cf263dad957396d4dee22f9100400000000000000000 := by decide +kernel
theorem case9Factor2_496 : table 32 (S 21 ⟨1, 0, 3, true, 1, 2, -24, 1, 0⟩) = 0xbffa7e827a62994ce12e903d90042abcdafed5fb1a5768f75bbeeffe9fa09e98a653384ba40f6401 := by decide +kernel
theorem case9Factor2_498 : table 32 (S 21 ⟨1, 0, 3, true, 2, 1, -6, 1, 1⟩) = 0x7b65ccd9ee4f511b24071d9ed704c96371316c90789fc88b9d2d7b7b2decab6ff6a8911b3e500400 := by decide +kernel
theorem case9Factor2_511 : table 32 (S 21 ⟨1, 0, 4, true, 1, 1, -12, 1, 8⟩) = 0xdcd3d8ba62451fb37fe11c66b3eb7c59fafef1ec79261b7f046adaae140100000000000000000000 := by decide +kernel
theorem case9Factor2_513 : table 32 (S 21 ⟨1, 0, 4, true, 1, 2, -24, 1, 1⟩) = 0xb7655383aecc8eb79ec372416dcbce1d7aa88e9f8d7bf1104b5b50d4601bb9196150c7b3fc100400 := by decide +kernel
theorem case9Factor2_514 : table 32 (S 21 ⟨1, 0, 4, true, 1, 2, -24, 1, 2⟩) = 0xa954d87961a2915415b73f66d224a1d1f77269e49e9dcf80acf3d879cbae670fcfa9adea40100000 := by decide +kernel
theorem case9Factor2_517 : table 32 (S 21 ⟨1, 0, 4, true, 2, 1, -6, 1, 2⟩) = 0x464de19192268bc941971e387957afe5b3335f3dc3f1b73c4daca24312d22890dd8cd8f7c0100000 := by decide +kernel
theorem case9Factor2_529 : table 32 (S 21 ⟨1, 0, 5, true, 1, 1, -12, 1, 9⟩) = 0x30f53630ba801a4653ceab5f3b800d317879459c01b27face9d67790040000000000000000000000 := by decide +kernel
theorem case9Factor2_533 : table 32 (S 21 ⟨1, 0, 5, true, 1, 2, -24, 1, 3⟩) = 0x679770c55d76cf449c06b554c1d8d4e379c0d0125a90166769be595ca1aa933e3b2f910040000000 := by decide +kernel
theorem case9Factor2_534 : table 32 (S 21 ⟨1, 0, 5, true, 1, 2, -24, 1, 4⟩) = 0x9f3684112a9f9948793ae12891a1fd584ea915b733f9f8dd0959402718a778238de4010000000000 := by decide +kernel
theorem case9Factor2_538 : table 32 (S 21 ⟨1, 0, 5, true, 2, 1, -6, 1, 3⟩) = 0x453e8d6c5caada6af7c0d955688c4223919f988ced1dfa7ae6a613d251b0f12d55a3d90040000000 := by decide +kernel
theorem case9Factor0_583 : table 64 (U ⟨1, 1, 0, false, 0, 0, 0, 1, 0⟩) = 0xfafbe71ed0588ae9382a63f7d8763aabc289c667b1d31dd033d1e3e1c1d96f643b414323f3384c4aae8af7e4d153e1731f3682333ac4e84e0fe2c2698f69fc31682944b4780f700c0140200300400400 := by decide +kernel
theorem case9Factor2_613 : table 32 (S 21 ⟨1, 1, 1, false, 1, 1, 24, 1, 8⟩) = 0xc42fa2341a39607a67103d8ed4382b52413e1b4497a7aae0f49b2b73600100000000000000000000 := by decide +kernel
theorem case9Factor2_615 : table 32 (S 21 ⟨1, 1, 1, false, 1, 2, 48, 1, 1⟩) = 0xcc0314f5882185d8def69f4beab99644c696e32062bbb0b3096b9f90a644ec87d53daad686000400 := by decide +kernel
theorem case9Factor2_616 : table 32 (S 21 ⟨1, 1, 1, false, 1, 2, 48, 1, 2⟩) = 0x3fecf9ff63bbd3462a4529de338edc7b7a5ba87d971347fa323fccd942f5ebbed0e2c32400100000 := by decide +kernel
theorem case9Factor2_617 : table 32 (S 21 ⟨1, 1, 1, false, 1, 2, 48, 1, 3⟩) = 0xafd504d66bbcad421547a93e013e54d81b85d36384d6a1440b13e743f5ee51c70d28c00040000000 := by decide +kernel
theorem case9Factor2_695 : table 32 (S 21 ⟨1, 1, 6, true, 1, 2, -24, 1, 5⟩) = 0xbf6271c958c04c38c51c5a836e7d9314aa714039becafac68f6638ce2b00f9761004000000000000 := by decide +kernel
theorem case9Factor2_696 : table 32 (S 21 ⟨1, 1, 6, true, 1, 3, -36, 1, 0⟩) = 0xe5dfb11bb762bae23bb55497f9ea579d1aff2782e82f70fef3f0286e9fbb7e82a29e80bfd1ff3401 := by decide +kernel
theorem case9Factor2_697 : table 32 (S 21 ⟨1, 1, 6, true, 1, 3, -36, 1, 1⟩) = 0x91852543ae3469981828b873f75dc41d52120ed247b72b79a50ad0d82c0c49bea2b429d77a900400 := by decide +kernel
theorem case9Factor0_723 : table 64 (U ⟨1, 2, 0, false, 0, 0, 0, 1, 0⟩) = 0xe53dcc0e12163c62f049d39e1f4ec502dea6d79898498a0d283a54e1bf3cae2336aa2cb1fbb350452fa007f28ea62392e4bad2a046885d62e3fb02247b19f50bdee55a58f30fa80f0140180180100000 := by decide +kernel
theorem case9Factor0_840 : table 64 (U ⟨1, 3, 0, false, 1, 1, 24, 1, 0⟩) = 0x8e31f03aefd13b05ea91669d5bca0f40b7d3929706dba6503667e21364c74015f74dcc5eed1bdd59918234333013102876aae86c7a2d17edcbcbbe5e0e73e3fa81d9ce152f0f8c0a00a0080040000000 := by decide +kernel
theorem case9Factor2_853 : table 32 (S 21 ⟨1, 3, 0, false, 1, 2, 48, 1, 4⟩) = 0x92b24b00e9d4d6845814a4fab1991c12299e386ad5714480edb388097e8e310fe3c0010000000000 := by decide +kernel
theorem case9Factor2_854 : table 32 (S 21 ⟨1, 3, 0, false, 1, 2, 48, 1, 5⟩) = 0xbacbcba946e9c2119152abcf7f7d207f4f9bf134568c9ccb94ddccd5cb97f0520004000000000000 := by decide +kernel
theorem case9Factor2_855 : table 32 (S 21 ⟨1, 3, 0, false, 1, 3, 72, 1, 0⟩) = 0x14b66ea7f003b2db5ba706e773de42f75181d18a86a1c80388736618ad2ecc69eb1896e7c8b12001 := by decide +kernel
theorem case9Factor2_856 : table 32 (S 21 ⟨1, 3, 0, false, 1, 3, 72, 1, 1⟩) = 0xb8363f5188beaca2a28860d8507a6144c46a121807069a35e7a15f9af1e2a38e0bbaa96849000400 := by decide +kernel
theorem case9Factor2_857 : table 32 (S 21 ⟨1, 3, 0, false, 1, 3, 72, 1, 2⟩) = 0xcea3e9fe428b8a607260eb94ad36dca66ef820e046e17a0f4b3fdd925e56c40e82f7423600100000 := by decide +kernel
theorem case9Factor2_934 : table 32 (S 21 ⟨1, 3, 7, true, 1, 3, -36, 1, 2⟩) = 0x41bec87b8c646a87d304f5088b18a137caa14d0e8c45d35902f3e550d8a77820797ec9e140100000 := by decide +kernel
theorem case9Factor0_935 : table 64 (U ⟨1, 4, 0, false, 1, 1, 24, 1, 0⟩) = 0x380d9979b0c9db4076b7a1c592b14786f404b944a366219e110e6fd44a1e23f8936d807ef869026c04fe9d9e14393e2b6e11ca431b12cfdf7590d4e493b79cda53d9d43fb46f4603c028010000000000 := by decide +kernel
theorem case9Factor0_1010 : table 64 (U ⟨1, 5, 0, false, 1, 1, 24, 1, 0⟩) = 0xe5b579d65be2ee4d724bf4dbda049dccbea5780dac620b546283779cb087fb43269012412b00e2d7588b5a6042e83d09cc319d522c8221d0fe6f476fa2779869dc4cfe9fbdc01500c004000000000000 := by decide +kernel
theorem case9Factor0_1066 : table 64 (U ⟨1, 6, 0, false, 1, 1, 24, 1, 0⟩) = 0x6470e917e689b9206ed9dd2d488abb6f4e2ecdd3e08b1b7f372567f68a86516821be27a2bde74f6fbfd254fe77592bb091f26de43629adc9b91f4431b1797ade66a494da807003801000000000000000 := by decide +kernel
theorem case9Factor0_1106 : table 64 (U ⟨1, 7, 0, false, 1, 1, 24, 1, 0⟩) = 0xf6065c0586e8600bac0910cb0ce2370f5a63c988bd31a85968989ea092c0ad81a739cce4bcb3f0bfb44d67119f859a630560737b6459ad4f0ce1dc23a817dd50773afc02401000400000000000000000 := by decide +kernel
theorem case9Factor0_1134 : table 64 (U ⟨1, 8, 0, false, 1, 1, 24, 1, 0⟩) = 0x6849e31d99bb66fecdd53260557f85693f05fdf4dc62401d48d90bd915bb5eea99984d1583ee4b62906ae1d75c28d7716d7673504fa3163b608b054f541e2ce3594dcb40480100000000000000000000 := by decide +kernel
theorem case9Factor0_1152 : table 64 (U ⟨1, 9, 0, false, 1, 1, 24, 1, 0⟩) = 0x185daa0a6dec4a19a242ad4585d6e9a6d4e783e70ed049de90e1d65e04e3e947ebf5582061acd5e272586a058b1d17723b7d363db7cb5f4e591d650574df1556ef370140040000000000000000000000 := by decide +kernel
theorem case9Factor0_1162 : table 64 (U ⟨1, 10, 0, false, 1, 1, 24, 1, 0⟩) = 0x2855cd7a71d4558da68c790c66874d1657ef01e5355e1e988b9cc879d2c1dff790fb64da8a82cb5932392a047b7f23bb3f9a586b418672a5482237b53c77143908058010000000000000000000000000 := by decide +kernel
theorem case9Factor0_1167 : table 64 (U ⟨1, 11, 0, false, 1, 1, 24, 1, 0⟩) = 0x55bee120e430ba685dbef798c7b9491e36ef22eac0c911b9ea6d28f8199bbffb46ed24b39138a759d05d06828b901fbe1def11cc28a5d46608bfc216a2f7e4e018004000000000000000000000000000 := by decide +kernel
theorem case9Factor0_1169 : table 64 (U ⟨2, 0, 0, false, 0, 0, 0, 1, 0⟩) = 0x8708747a4024024026f76ea6765a5ea40a40a6ff6f06f4604682a7b66d635574ab2daf5a05a83d8018018019fa9dd9a97d941970eaf0af4a04a82d7f5705744a3de10e1cb7c03c03c03d001001001001 := by decide +kernel
theorem case9Factor2_1213 : table 32 (S 21 ⟨2, 0, 2, false, 1, 1, -96, 1, 0⟩) = 0xf60f282fb7640a4b27a0a5d93af11f7ae67e31c5360fa97f38910245ebaeca9b10183f27487e4401 := by decide +kernel
theorem case9Factor2_1214 : table 32 (S 21 ⟨2, 0, 2, false, 1, 1, -96, 1, 1⟩) = 0x6de2b5406562178fab092f109f5ae3928c89f9adb4daa9bb8a632f1659aa010244ee746573100400 := by decide +kernel
theorem case9Factor2_1215 : table 32 (S 21 ⟨2, 0, 2, false, 1, 1, -96, 1, 2⟩) = 0x6becf01bb07f961fcee836c83032fdeeb91cee32a13ed31669880ce30101fbb18c72ab440100000 := by decide +kernel
theorem case9Factor2_1216 : table 32 (S 21 ⟨2, 0, 2, false, 1, 1, -96, 1, 3⟩) = 0x9b607e5fc22f9ac9f8a4bb98fa537f0aab27a380914ef339a60b1500c1502ec71556710040000000 := by decide +kernel
theorem case9Factor2_1217 : table 32 (S 21 ⟨2, 0, 2, false, 1, 1, -96, 1, 4⟩) = 0xb9d4e68141d9c6f041d00625be4cd2bccb2c3532a12d1d8c84e7078bd17670807844010000000000 := by decide +kernel
theorem case9Factor2_1218 : table 32 (S 21 ⟨2, 0, 2, false, 1, 1, -96, 1, 5⟩) = 0xd71dea2db6fad1d4b93d8abe7dcbea11d866cf522440688725421f7daed0cc5b1004000000000000 := by decide +kernel
theorem case9Factor2_1219 : table 32 (S 21 ⟨2, 0, 2, false, 1, 1, -96, 1, 6⟩) = 0xc50e418fd5c2a7c780c64a8cf7823d389280dad303e578de10bc87111ef154401000000000000000 := by decide +kernel
theorem case9Factor2_1220 : table 32 (S 21 ⟨2, 0, 2, false, 1, 1, -96, 1, 7⟩) = 0x48488df45548f968cd2d863a4b1ba65cd1bdeef3b0c7d652cc98aa6ce0f100400000000000000000 := by decide +kernel
theorem case9Factor2_1221 : table 32 (S 21 ⟨2, 0, 2, false, 1, 2, -192, 1, 0⟩) = 0xbe9d5303f03de1ccc401be9d5303f03de1ccc401be9d5303f03de1ccc401be9d5303f03de1ccc401 := by decide +kernel
theorem case9Factor2_1230 : table 32 (S 21 ⟨2, 0, 2, true, 1, 1, 48, 1, 6⟩) = 0x9eebfe1fe8a34610feda1abaffc00f47112320fafbce34befd883b9dabb154001000000000000000 := by decide +kernel
theorem case9Factor2_1245 : table 32 (S 21 ⟨2, 0, 3, true, 1, 1, 48, 1, 7⟩) = 0xc9f4b3ee52398ea6f7aca208d0b57b05ce273e3c0da5eaf164e66a03398000400000000000000000 := by decide +kernel
theorem case9Factor2_1246 : table 32 (S 21 ⟨2, 0, 3, true, 1, 2, 96, 1, 0⟩) = 0x64f279bb7984a44a3a0569934d51f81a67195c5c64fa64b386b4249dfae31db1fac3fd508718001 := by decide +kernel
theorem case9Factor2_1261 : table 32 (S 21 ⟨2, 0, 4, true, 1, 1, 48, 1, 8⟩) = 0x9aab1df325084b967fa706d781c232c551db1c6cdd0d812b6de72fa6c00100000000000000000000 := by decide +kernel
theorem case9Factor2_1263 : table 32 (S 21 ⟨2, 0, 4, true, 1, 2, 96, 1, 1⟩) = 0x6ddc65438c62279fa8e82f2e8f590e92b299fa44b4e479b8676310065a47013cd4ed7d654c000400 := by decide +kernel
theorem case9Factor2_1264 : table 32 (S 21 ⟨2, 0, 4, true, 1, 2, 96, 1, 2⟩) = 0xf5fec0c5bbf4b96dc8ee792c8cc72f1dab9dfae3d253e2956663c0c19410dcfb17032a4800100000 := by decide +kernel
theorem case9Factor2_1279 : table 32 (S 21 ⟨2, 0, 5, true, 1, 1, 48, 1, 9⟩) = 0x20e6bac1b78ad2e58c48101f2f3d98ea99d330025a003788df94de00040000000000000000000000 := by decide +kernel
theorem case9Factor2_1283 : table 32 (S 21 ⟨2, 0, 5, true, 1, 2, 96, 1, 3⟩) = 0x9b5eae5c2f2fa459fb4dbba62a50720a93f7a0719170233a4b0b2a10c2a12ef80555800040000000 := by decide +kernel
theorem case9Factor2_1284 : table 32 (S 21 ⟨2, 0, 5, true, 1, 2, 96, 1, 4⟩) = 0x4294e945412286ff85d0f665b178d23f8b2391325b6d123884154783f5768bc07780010000000000 := by decide +kernel
theorem case9Factor0_1333 : table 64 (U ⟨2, 1, 0, false, 0, 0, 0, 1, 0⟩) = 0x6c643cfa381aa0add618842dfd1f2f490203e87b2b3041ef020f86d6b60b89ba8cb3541eefd8d02dba0b489203f528702996d0509a236b6354d7260b4a32960ac67243a8e38f6905a43d000c00800400 := by decide +kernel
theorem case9Factor2_1363 : table 32 (S 21 ⟨2, 1, 1, false, 1, 1, -96, 1, 8⟩) = 0x83e3e2da02cf0404da57275b7ab9a7888ef36595d86c3a4f93aa0152440100000000000000000000 := by decide +kernel
theorem case9Factor2_1365 : table 32 (S 21 ⟨2, 1, 1, false, 1, 2, -192, 1, 1⟩) = 0x676cbf535e718350647eae4bcf73882aa4404454f569ef93b2dfc620242a4008ffb3dc98e7100400 := by decide +kernel
theorem case9Factor2_1366 : table 32 (S 21 ⟨2, 1, 1, false, 1, 2, -192, 1, 2⟩) = 0x7a23e61d2e34d458d9242430a66eb374499b2b11f779617d4586c2d2f40ffb7e2710d56c40100000 := by decide +kernel
theorem case9Factor2_1367 : table 32 (S 21 ⟨2, 1, 1, false, 1, 2, -192, 1, 3⟩) = 0x89b738d670e2e1513c8f3dfe4c8449f24f8132368a86b0fc8a296760b696f3b8858cf10040000000 := by decide +kernel
theorem case9Factor2_1445 : table 32 (S 21 ⟨2, 1, 6, true, 1, 2, 96, 1, 5⟩) = 0xd7213a2e3bfaed44bab48a80adc80711e6b6cc9f247eb884cc421fadad21cc640004000000000000 := by decide +kernel
theorem case9Factor2_1446 : table 32 (S 21 ⟨2, 1, 6, true, 1, 3, 144, 1, 0⟩) = 0x8e03c9379a9870e913d92a34a28382c2667b936aec5c0e12fbb24369de74a25f68297e5862c24001 := by decide +kernel
theorem case9Factor2_1447 : table 32 (S 21 ⟨2, 1, 6, true, 1, 3, 144, 1, 1⟩) = 0xd4e057e38ce9bba667ed30dedae195928cbb73e2a69ecd19e49490097c9379c69e1593a4d2000400 := by decide +kernel
theorem case9Factor0_1473 : table 64 (U ⟨2, 2, 0, false, 0, 0, 0, 1, 0⟩) = 0x915f92ac99421b823692865c7e4611cc0c47ac5cf772b2b163cfba91ff8e169259ccc4c1dfb3bb25c1094e365b2788207b938344198fafa044de495e81aac90ed44ff368e29f4ef2da00600300100000 := by decide +kernel
theorem case9Factor0_1590 : table 64 (U ⟨2, 3, 0, false, 1, 1, -96, 1, 0⟩) = 0x80dfb150eb3d6c462baf97922964124c710cfab1e991b462e2f6b01a64bfc3b6f0fcdbd9957c3df32e009c4322285048c8a428b0d88f8ece1b79f848626acc3d0bf9224fb348de10f280100040000000 := by decide +kernel
theorem case9Factor2_1603 : table 32 (S 21 ⟨2, 3, 0, false, 1, 2, -192, 1, 4⟩) = 0x866c27a127cdc09225d9aab6a20f292a556df0c6256d5ee5ef36e69f67ab8f41c0c4010000000000 := by decide +kernel
theorem case9Factor2_1604 : table 32 (S 21 ⟨2, 3, 0, false, 1, 2, -192, 1, 5⟩) = 0x87f8eaf973a386b56f54613d42a6a4e0182dad132742d4587abc3c1dcecb3c762004000000000000 := by decide +kernel
theorem case9Factor2_1605 : table 32 (S 21 ⟨2, 3, 0, false, 1, 3, -288, 1, 0⟩) = 0x322bc6c1f73dd683ed764b029a20fadae1cdc63170a36f3177ca32acc551a8f517043a32cceb4401 := by decide +kernel
theorem case9Factor2_1606 : table 32 (S 21 ⟨2, 3, 0, false, 1, 3, -288, 1, 1⟩) = 0x7ff547375e9fdd843489ebc823355b2aad372089689ebd1e67d186201963e0aa448b2c9a9b100400 := by decide +kernel
theorem case9Factor2_1607 : table 32 (S 21 ⟨2, 3, 0, false, 1, 3, -288, 1, 2⟩) = 0x1675d61f6a4f9d631cd9798ed1c2b34d844a513d25f3c74be086c1e1523557366030e32440100000 := by decide +kernel
theorem case9Factor2_1684 : table 32 (S 21 ⟨2, 3, 7, true, 1, 3, 144, 1, 2⟩) = 0x6f9f10c7c8c0d10efd421e251b472f67e165e51ba5f351de1963c08277abda2ad7dd356c00100000 := by decide +kernel
theorem case9Factor0_1685 : table 64 (U ⟨2, 4, 0, false, 1, 1, -96, 1, 0⟩) = 0xa7925ca6885869c8f59c72222b9faae4d1d1d06d0b8c1b7ef46fda8302f53d85e412ffb6c61535cf50b4342476baa72043ccb0de63b454ce3554ca3388cda1bfca7c9ecdc6ff378f0050010000000000 := by decide +kernel
theorem case9Factor0_1760 : table 64 (U ⟨2, 5, 0, false, 1, 1, -96, 1, 0⟩) = 0x73e236dcc83598772d08f0564a51b3de49741426fbec4bb9f7039928b7bfe9fc76b5a4a9e8ad13522124513eebbd51dce3cccdf4925d0d9aaba18888a386d7e184776f1f462d54018004000000000000 := by decide +kernel
theorem case9Factor0_1816 : table 64 (U ⟨2, 6, 0, false, 1, 1, -96, 1, 0⟩) = 0x308a4ac07af69917aa31e377f4dfd2c2c9df5fe17d6c13c5b7d7f6852f54b82bb8f0261716d9fec023d8b13f4ac2b70039095b77a6d42ad85260c6dfc24a72a3badb11b52dc007001000000000000000 := by decide +kernel
theorem case9Factor0_1856 : table 64 (U ⟨2, 7, 0, false, 1, 1, -96, 1, 0⟩) = 0x74d48e5fbc7c418610d1d08ed79b7645e17e07d91e75fa532cba3d1a69ca6cfaf56549cc16d6d3ae713032b45513c3480b339abad1f815c787ec22ff7d9500ab0db76699002000400000000000000000 := by decide +kernel
theorem case9Factor0_1884 : table 64 (U ⟨2, 8, 0, false, 1, 1, -96, 1, 0⟩) = 0x8d730b6cc42c71b58b193caf61112cbe935d7ad6e330006c38d17ce1349d6cf72dee85b2b4c19b1f54f852db0daa09d28f4d4d753eabda0bee1bafec9da4221a5375ad00900100000000000000000000 := by decide +kernel
theorem case9Factor0_1902 : table 64 (U ⟨2, 9, 0, false, 1, 1, -96, 1, 0⟩) = 0xa6cd7dc0ab7dfa8a2ad15d198156bfb9b613f4864dc8a460380e4177ae4cc6edff2b4607c313bf659f7afece2275e471a7385f5839ae99a4de56dc6f9cf0166fc3dc0280040000000000000000000000 := by decide +kernel
theorem case9Factor0_1912 : table 64 (U ⟨2, 10, 0, false, 1, 1, -96, 1, 0⟩) = 0xd499b21fe8dc6e7c310b389cb958e2dc1003f51a3d5173f031fbcf62fc9956293a9ecda919988da831f37f486ca69110a935f7c97df135687e0dfcc4a27d32382f0b0010000000000000000000000000 := by decide +kernel
theorem case9Factor0_1917 : table 64 (U ⟨2, 11, 0, false, 1, 1, -96, 1, 0⟩) = 0xf498a4f64aaafe28b945455cbb487ccd08df55ab89940047e97df35a5b7421f6e4ba8dbbe4e41cd4be2e53070a070bfc6b6e3830737de38267fec7b0518593bc30004000000000000000000000000000 := by decide +kernel

end
end Conjectures.Erdos.P931
