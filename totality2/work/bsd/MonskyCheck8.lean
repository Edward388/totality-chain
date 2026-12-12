/-
  bsd/MonskyCheck8.lean — T39 cycle 326 (goal G61): Monsky's 2-Selmer matrix for squarefree 1401 ≤ n ≤ 1600, by rfl.
  s₂(n) = 0 for 38 of them (rank 0, Ш[2] = 0 with Monsky's theorem, cited); the other 85 values as listed
  (monsky.py). 
-/
import bsd.MonskyCheck

namespace MonskyCheck8
open MonskyCheck

def zeroList : List Nat := [1401, 1402, 1403, 1410, 1418, 1427, 1435, 1441, 1451, 1459, 1466, 1473, 1474, 1483, 1490, 1491, 1497, 1499, 1505, 1506, 1514, 1515, 1523, 1529, 1531, 1545, 1546, 1547, 1554, 1562, 1563, 1569, 1570, 1571, 1577, 1579, 1586, 1594]
def posList : List (Nat × Nat) := [(1405, 3), (1406, 1), (1407, 1), (1409, 2), (1411, 2), (1414, 1), (1415, 1), (1417, 2), (1419, 2), (1423, 1), (1426, 2), (1429, 1), (1430, 1), (1433, 2), (1434, 2), (1437, 1), (1438, 1), (1439, 1), (1442, 2), (1443, 2), (1446, 3), (1447, 1), (1453, 1), (1454, 1), (1455, 1), (1457, 2), (1461, 1), (1462, 3), (1463, 1), (1465, 2), (1469, 3), (1471, 1), (1477, 1), (1478, 1), (1479, 1), (1481, 2), (1482, 2), (1486, 1), (1487, 1), (1489, 2), (1493, 1), (1495, 1), (1498, 2), (1501, 1), (1502, 1), (1507, 2), (1509, 1), (1510, 1), (1511, 1), (1513, 4), (1517, 3), (1518, 1), (1522, 2), (1526, 1), (1527, 1), (1533, 1), (1534, 1), (1535, 1), (1537, 2), (1538, 2), (1541, 1), (1542, 1), (1543, 1), (1549, 1), (1551, 1), (1553, 2), (1555, 2), (1558, 1), (1559, 1), (1561, 2), (1565, 1), (1567, 1), (1574, 1), (1578, 2), (1581, 1), (1582, 3), (1583, 1), (1585, 2), (1589, 1), (1590, 1), (1591, 1), (1595, 2), (1597, 1), (1598, 3), (1599, 1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_zero8 : zeroList.all (fun n => Nat.beq (s2 n) 0) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_pos8 : posList.all (fun (n, s) => Nat.beq (s2 n) s) = true := rfl

end MonskyCheck8

#print axioms MonskyCheck8.sel_zero8
#print axioms MonskyCheck8.sel_pos8
