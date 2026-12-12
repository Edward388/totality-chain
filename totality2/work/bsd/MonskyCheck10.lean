/-
  bsd/MonskyCheck10.lean — T39 cycle 328 (goal G63): Monsky's 2-Selmer matrix for squarefree 1801 ≤ n ≤ 2000, by rfl.
  s₂(n) = 0 for 37 of them (rank 0, Ш[2] = 0 with Monsky's theorem, cited); the other 82 values as listed
  (monsky.py). 
-/
import bsd.MonskyCheck

namespace MonskyCheck10
open MonskyCheck

def zeroList : List Nat := [1810, 1811, 1819, 1826, 1833, 1834, 1835, 1842, 1843, 1851, 1857, 1867, 1882, 1883, 1891, 1898, 1905, 1907, 1914, 1915, 1923, 1929, 1930, 1931, 1938, 1946, 1947, 1955, 1963, 1969, 1970, 1977, 1978, 1979, 1986, 1987, 1994]
def posList : List (Nat × Nat) := [(1801, 2), (1802, 2), (1803, 2), (1806, 1), (1807, 1), (1814, 1), (1817, 2), (1821, 1), (1822, 1), (1823, 1), (1829, 1), (1830, 1), (1831, 1), (1837, 1), (1838, 1), (1839, 1), (1841, 2), (1846, 1), (1847, 1), (1853, 1), (1855, 1), (1858, 2), (1861, 1), (1865, 2), (1866, 2), (1869, 1), (1870, 1), (1871, 1), (1873, 2), (1874, 2), (1877, 1), (1878, 3), (1879, 1), (1885, 3), (1886, 3), (1887, 1), (1889, 2), (1893, 1), (1894, 1), (1895, 1), (1897, 2), (1901, 1), (1902, 1), (1903, 1), (1906, 2), (1909, 1), (1910, 1), (1913, 2), (1918, 3), (1919, 1), (1921, 2), (1927, 1), (1933, 1), (1934, 1), (1937, 2), (1939, 2), (1941, 1), (1942, 1), (1943, 1), (1945, 2), (1949, 1), (1951, 1), (1954, 2), (1957, 1), (1958, 3), (1959, 1), (1961, 2), (1965, 1), (1966, 1), (1967, 3), (1973, 1), (1974, 1), (1981, 1), (1982, 1), (1983, 1), (1985, 2), (1990, 1), (1991, 1), (1993, 2), (1995, 2), (1997, 1), (1999, 1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_zero10 : zeroList.all (fun n => Nat.beq (s2 n) 0) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_pos10 : posList.all (fun (n, s) => Nat.beq (s2 n) s) = true := rfl

end MonskyCheck10

#print axioms MonskyCheck10.sel_zero10
#print axioms MonskyCheck10.sel_pos10
