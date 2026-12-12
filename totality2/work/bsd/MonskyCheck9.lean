/-
  bsd/MonskyCheck9.lean — T39 cycle 327 (goal G62): Monsky's 2-Selmer matrix for squarefree 1601 ≤ n ≤ 1800, by rfl.
  s₂(n) = 0 for 28 of them (rank 0, Ш[2] = 0 with Monsky's theorem, cited); the other 91 values as listed
  (monsky.py). 
-/
import bsd.MonskyCheck

namespace MonskyCheck9
open MonskyCheck

def zeroList : List Nat := [1603, 1619, 1626, 1627, 1634, 1641, 1642, 1643, 1658, 1667, 1689, 1691, 1698, 1699, 1706, 1707, 1713, 1722, 1723, 1729, 1730, 1747, 1754, 1761, 1779, 1786, 1787, 1793]
def posList : List (Nat × Nat) := [(1601, 2), (1605, 1), (1606, 1), (1607, 1), (1609, 2), (1610, 2), (1613, 1), (1614, 1), (1615, 1), (1618, 2), (1621, 1), (1622, 1), (1623, 1), (1630, 1), (1631, 3), (1633, 2), (1635, 2), (1637, 1), (1639, 1), (1645, 1), (1646, 1), (1649, 2), (1651, 2), (1653, 1), (1654, 1), (1655, 1), (1657, 2), (1659, 2), (1661, 1), (1662, 1), (1663, 1), (1669, 1), (1670, 1), (1671, 1), (1673, 2), (1677, 1), (1678, 1), (1679, 3), (1685, 1), (1686, 1), (1687, 1), (1693, 1), (1695, 1), (1697, 2), (1702, 1), (1703, 1), (1705, 2), (1709, 1), (1711, 1), (1714, 2), (1717, 3), (1718, 1), (1721, 2), (1726, 1), (1727, 1), (1731, 2), (1733, 1), (1735, 1), (1738, 2), (1739, 2), (1741, 1), (1742, 1), (1743, 1), (1745, 2), (1749, 1), (1751, 3), (1753, 2), (1757, 1), (1758, 1), (1759, 1), (1762, 2), (1763, 2), (1765, 1), (1766, 1), (1767, 1), (1769, 2), (1770, 2), (1771, 2), (1774, 1), (1777, 2), (1778, 2), (1781, 1), (1783, 1), (1785, 2), (1789, 1), (1790, 1), (1794, 2), (1795, 2), (1797, 1), (1798, 1), (1799, 1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_zero9 : zeroList.all (fun n => Nat.beq (s2 n) 0) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_pos9 : posList.all (fun (n, s) => Nat.beq (s2 n) s) = true := rfl

end MonskyCheck9

#print axioms MonskyCheck9.sel_zero9
#print axioms MonskyCheck9.sel_pos9
