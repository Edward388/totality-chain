/-
  ym/StrictCells — T45, MK-dec step M8 (c): strict interval certificates for the band heads on 0 ≤ Q ≤ 19/20
  (generator work/cert/A/head/gen_strict.py; D = 10^5, cells on [0, 95000]):
    999·pos − 1000·neg ≥ 0 for the five-term bands BandE p 5 and BandO p 5, p = 0..11 (n = 0..23).
    okE*, okO*    the chains, checked by the kernel
    allE, allO    the hypotheses of ym/HeatStrict for p ≤ 11
  Lean 4 core only, no axioms.
-/
import ym.HeadPolyO

namespace StrictCells

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def ZE (Q : R) (p : Nat) : R := CellPoly.Z K Q (fun c t => 999 * HeadPolyE.pcE p c t) (HeadPolyE.peE p)
  (fun c t => 1000 * HeadPolyE.ncE p c t) (HeadPolyE.neE p) (p + 1) (p + 1) 5

def ZO (Q : R) (p : Nat) : R := CellPoly.Z K Q (fun c t => 999 * HeadPolyO.pcO p c t) (HeadPolyO.poE p)
  (fun c t => 1000 * HeadPolyO.ncO p c t) (HeadPolyO.neO p) (p + 1) (p + 1 + 1) 5

def fE0 : Nat := 40000
def lE0 : List Nat := [66000, 73250, 77963, 81026, 83017, 84311, 85152, 85699, 86411, 86874, 87175, 87567, 87822, 88154, 88370, 88651, 88834, 89072, 89227, 89429, 89560, 89731, 89954, 90099, 90288, 90411, 90571, 90675, 90811, 90899, 91014, 91089, 91187, 91315, 91398, 91506, 91576, 91668, 91728, 91807, 91858, 91925, 92013, 92070, 92145, 92194, 92258, 92300, 92355, 92427, 92474, 92536, 92576, 92629, 92663, 92708, 92767, 92805, 92855, 92888, 92931, 92987, 93023, 93070, 93101, 93142, 93169, 93205, 93252, 93283, 93324, 93351, 93387, 93410, 93440, 93480, 93506, 93540, 93562, 93591, 93629, 93654, 93687, 93708, 93736, 93754, 93778, 93810, 93831, 93859, 93877, 93901, 93917, 93938, 93966, 93984, 94008, 94024, 94045, 94059, 94078, 94103, 94119, 94140, 94154, 94173, 94185, 94201, 94222, 94236, 94255, 94267, 94283, 94304, 94318, 94337, 94349, 94365, 94375, 94389, 94408, 94420, 94436, 94446, 94460, 94469, 94481, 94497, 94507, 94521, 94530, 94542, 94550, 94561, 94576, 94586, 94600, 94609, 94621, 94629, 94640, 94647, 94657, 94664, 94674, 94681, 94691, 94698, 94708, 94715, 94725, 94732, 94742, 94749, 94759, 94766, 94776, 94783, 94793, 94800, 94805, 94812, 94817, 94824, 94829, 94836, 94841, 94848, 94853, 94860, 94865, 94872, 94877, 94884, 94889, 94896, 94901, 94908, 94913, 94920, 94925, 94928, 94932, 94938, 94942, 94948, 94952, 94958, 94962, 94965, 94969, 94972, 94976, 94979, 94983, 94986, 94990, 94993, 94997, 95000]

set_option maxHeartbeats 0 in
theorem okE0 : CellPoly.chainOK 100000 115 (fun c t => 999 * HeadPolyE.pcE 0 c t) (HeadPolyE.peE 0) (fun c t => 1000 * HeadPolyE.ncE 0 c t) (HeadPolyE.neE 0) (0 + 1) (0 + 1) 5 0 (fE0 :: lE0) = true := by decide +kernel

theorem lastE0 : PairCells.lastP fE0 lE0 = 95000 := by decide +kernel

theorem nnE0 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 0) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) : O.le K.zero (ZE K Q 0) :=
  CellPoly.chain_nn K O h1 h10 Q hQ0 100000 115 _ _ _ _ _ _ 5 (by decide) lE0 0 fE0 okE0 hl (by rw [lastE0]; exact hu)

def fE1 : Nat := 40000
def lE1 : List Nat := [66000, 73250, 77963, 81026, 85008, 86302, 87143, 88237, 88948, 89410, 90011, 90402, 90656, 90987, 91202, 91482, 91664, 91901, 92055, 92256, 92387, 92558, 92669, 92814, 92908, 93031, 93191, 93295, 93431, 93519, 93634, 93709, 93807, 93871, 93955, 94010, 94082, 94129, 94191, 94272, 94325, 94394, 94439, 94498, 94536, 94586, 94652, 94695, 94751, 94787, 94834, 94865, 94906, 94933, 94969, 95000]

set_option maxHeartbeats 0 in
theorem okE1 : CellPoly.chainOK 100000 155 (fun c t => 999 * HeadPolyE.pcE 1 c t) (HeadPolyE.peE 1) (fun c t => 1000 * HeadPolyE.ncE 1 c t) (HeadPolyE.neE 1) (1 + 1) (1 + 1) 5 0 (fE1 :: lE1) = true := by decide +kernel

theorem lastE1 : PairCells.lastP fE1 lE1 = 95000 := by decide +kernel

theorem nnE1 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 0) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) : O.le K.zero (ZE K Q 1) :=
  CellPoly.chain_nn K O h1 h10 Q hQ0 100000 155 _ _ _ _ _ _ 5 (by decide) lE1 0 fE1 okE1 hl (by rw [lastE1]; exact hu)

def fE2 : Nat := 40000
def lE2 : List Nat := [66000, 80500, 84125, 86481, 88012, 89007, 89654, 90496, 91043, 91399, 91862, 92163, 92555, 92810, 92976, 93192, 93332, 93515, 93634, 93789, 93890, 94022, 94108, 94220, 94366, 94461, 94585, 94666, 94772, 94841, 94931, 95000]

set_option maxHeartbeats 0 in
theorem okE2 : CellPoly.chainOK 100000 203 (fun c t => 999 * HeadPolyE.pcE 2 c t) (HeadPolyE.peE 2) (fun c t => 1000 * HeadPolyE.ncE 2 c t) (HeadPolyE.neE 2) (2 + 1) (2 + 1) 5 0 (fE2 :: lE2) = true := by decide +kernel

theorem lastE2 : PairCells.lastP fE2 lE2 = 95000 := by decide +kernel

theorem nnE2 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 0) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) : O.le K.zero (ZE K Q 2) :=
  CellPoly.chain_nn K O h1 h10 Q hQ0 100000 203 _ _ _ _ _ _ 5 (by decide) lE2 0 fE2 okE2 hl (by rw [lastE2]; exact hu)

def fE3 : Nat := 40000
def lE3 : List Nat := [66000, 80500, 84125, 86481, 88012, 90003, 90650, 91492, 92039, 92395, 92858, 93159, 93355, 93610, 93776, 93992, 94132, 94315, 94434, 94589, 94690, 94822, 94908, 95000]

set_option maxHeartbeats 0 in
theorem okE3 : CellPoly.chainOK 100000 259 (fun c t => 999 * HeadPolyE.pcE 3 c t) (HeadPolyE.peE 3) (fun c t => 1000 * HeadPolyE.ncE 3 c t) (HeadPolyE.neE 3) (3 + 1) (3 + 1) 5 0 (fE3 :: lE3) = true := by decide +kernel

theorem lastE3 : PairCells.lastP fE3 lE3 = 95000 := by decide +kernel

theorem nnE3 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 0) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) : O.le K.zero (ZE K Q 3) :=
  CellPoly.chain_nn K O h1 h10 Q hQ0 100000 259 _ _ _ _ _ _ 5 (by decide) lE3 0 fE3 okE3 hl (by rw [lastE3]; exact hu)

def fE4 : Nat := 40000
def lE4 : List Nat := [66000, 80500, 84125, 86481, 88012, 90003, 91297, 92138, 92685, 93041, 93504, 93805, 94001, 94256, 94422, 94638, 94778, 94961, 95000]

set_option maxHeartbeats 0 in
theorem okE4 : CellPoly.chainOK 100000 323 (fun c t => 999 * HeadPolyE.pcE 4 c t) (HeadPolyE.peE 4) (fun c t => 1000 * HeadPolyE.ncE 4 c t) (HeadPolyE.neE 4) (4 + 1) (4 + 1) 5 0 (fE4 :: lE4) = true := by decide +kernel

theorem lastE4 : PairCells.lastP fE4 lE4 = 95000 := by decide +kernel

theorem nnE4 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 0) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) : O.le K.zero (ZE K Q 4) :=
  CellPoly.chain_nn K O h1 h10 Q hQ0 100000 323 _ _ _ _ _ _ 5 (by decide) lE4 0 fE4 okE4 hl (by rw [lastE4]; exact hu)

def fE5 : Nat := 40000
def lE5 : List Nat := [66000, 80500, 84125, 86481, 89544, 90539, 91833, 92674, 93221, 93577, 94040, 94341, 94537, 94792, 95000]

set_option maxHeartbeats 0 in
theorem okE5 : CellPoly.chainOK 100000 395 (fun c t => 999 * HeadPolyE.pcE 5 c t) (HeadPolyE.peE 5) (fun c t => 1000 * HeadPolyE.ncE 5 c t) (HeadPolyE.neE 5) (5 + 1) (5 + 1) 5 0 (fE5 :: lE5) = true := by decide +kernel

theorem lastE5 : PairCells.lastP fE5 lE5 = 95000 := by decide +kernel

theorem nnE5 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 0) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) : O.le K.zero (ZE K Q 5) :=
  CellPoly.chain_nn K O h1 h10 Q hQ0 100000 395 _ _ _ _ _ _ 5 (by decide) lE5 0 fE5 okE5 hl (by rw [lastE5]; exact hu)

def fE6 : Nat := 40000
def lE6 : List Nat := [66000, 80500, 84125, 86481, 89544, 91535, 92182, 93024, 93571, 93927, 94390, 94691, 95000]

set_option maxHeartbeats 0 in
theorem okE6 : CellPoly.chainOK 100000 475 (fun c t => 999 * HeadPolyE.pcE 6 c t) (HeadPolyE.peE 6) (fun c t => 1000 * HeadPolyE.ncE 6 c t) (HeadPolyE.neE 6) (6 + 1) (6 + 1) 5 0 (fE6 :: lE6) = true := by decide +kernel

theorem lastE6 : PairCells.lastP fE6 lE6 = 95000 := by decide +kernel

theorem nnE6 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 0) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) : O.le K.zero (ZE K Q 6) :=
  CellPoly.chain_nn K O h1 h10 Q hQ0 100000 475 _ _ _ _ _ _ 5 (by decide) lE6 0 fE6 okE6 hl (by rw [lastE6]; exact hu)

def fE7 : Nat := 40000
def lE7 : List Nat := [66000, 80500, 84125, 86481, 89544, 91535, 92829, 93670, 94217, 94573, 94786, 95000]

set_option maxHeartbeats 0 in
theorem okE7 : CellPoly.chainOK 100000 563 (fun c t => 999 * HeadPolyE.pcE 7 c t) (HeadPolyE.peE 7) (fun c t => 1000 * HeadPolyE.ncE 7 c t) (HeadPolyE.neE 7) (7 + 1) (7 + 1) 5 0 (fE7 :: lE7) = true := by decide +kernel

theorem lastE7 : PairCells.lastP fE7 lE7 = 95000 := by decide +kernel

theorem nnE7 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 0) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) : O.le K.zero (ZE K Q 7) :=
  CellPoly.chain_nn K O h1 h10 Q hQ0 100000 563 _ _ _ _ _ _ 5 (by decide) lE7 0 fE7 okE7 hl (by rw [lastE7]; exact hu)

def fE8 : Nat := 40000
def lE8 : List Nat := [66000, 80500, 84125, 86481, 89544, 91535, 92829, 93670, 94217, 94573, 95000]

set_option maxHeartbeats 0 in
theorem okE8 : CellPoly.chainOK 100000 659 (fun c t => 999 * HeadPolyE.pcE 8 c t) (HeadPolyE.peE 8) (fun c t => 1000 * HeadPolyE.ncE 8 c t) (HeadPolyE.neE 8) (8 + 1) (8 + 1) 5 0 (fE8 :: lE8) = true := by decide +kernel

theorem lastE8 : PairCells.lastP fE8 lE8 = 95000 := by decide +kernel

theorem nnE8 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 0) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) : O.le K.zero (ZE K Q 8) :=
  CellPoly.chain_nn K O h1 h10 Q hQ0 100000 659 _ _ _ _ _ _ 5 (by decide) lE8 0 fE8 okE8 hl (by rw [lastE8]; exact hu)

def fE9 : Nat := 40000
def lE9 : List Nat := [66000, 80500, 84125, 88838, 90369, 91364, 92658, 93499, 94046, 94402, 94865, 95000]

set_option maxHeartbeats 0 in
theorem okE9 : CellPoly.chainOK 100000 763 (fun c t => 999 * HeadPolyE.pcE 9 c t) (HeadPolyE.peE 9) (fun c t => 1000 * HeadPolyE.ncE 9 c t) (HeadPolyE.neE 9) (9 + 1) (9 + 1) 5 0 (fE9 :: lE9) = true := by decide +kernel

theorem lastE9 : PairCells.lastP fE9 lE9 = 95000 := by decide +kernel

theorem nnE9 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 0) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) : O.le K.zero (ZE K Q 9) :=
  CellPoly.chain_nn K O h1 h10 Q hQ0 100000 763 _ _ _ _ _ _ 5 (by decide) lE9 0 fE9 okE9 hl (by rw [lastE9]; exact hu)

def fE10 : Nat := 40000
def lE10 : List Nat := [66000, 80500, 84125, 88838, 90369, 91364, 92658, 93499, 94046, 94402, 94865, 95000]

set_option maxHeartbeats 0 in
theorem okE10 : CellPoly.chainOK 100000 875 (fun c t => 999 * HeadPolyE.pcE 10 c t) (HeadPolyE.peE 10) (fun c t => 1000 * HeadPolyE.ncE 10 c t) (HeadPolyE.neE 10) (10 + 1) (10 + 1) 5 0 (fE10 :: lE10) = true := by decide +kernel

theorem lastE10 : PairCells.lastP fE10 lE10 = 95000 := by decide +kernel

theorem nnE10 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 0) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) : O.le K.zero (ZE K Q 10) :=
  CellPoly.chain_nn K O h1 h10 Q hQ0 100000 875 _ _ _ _ _ _ 5 (by decide) lE10 0 fE10 okE10 hl (by rw [lastE10]; exact hu)

def fE11 : Nat := 40000
def lE11 : List Nat := [66000, 80500, 84125, 88838, 90369, 91364, 92658, 93499, 94046, 94758, 95000]

set_option maxHeartbeats 0 in
theorem okE11 : CellPoly.chainOK 100000 995 (fun c t => 999 * HeadPolyE.pcE 11 c t) (HeadPolyE.peE 11) (fun c t => 1000 * HeadPolyE.ncE 11 c t) (HeadPolyE.neE 11) (11 + 1) (11 + 1) 5 0 (fE11 :: lE11) = true := by decide +kernel

theorem lastE11 : PairCells.lastP fE11 lE11 = 95000 := by decide +kernel

theorem nnE11 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 0) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) : O.le K.zero (ZE K Q 11) :=
  CellPoly.chain_nn K O h1 h10 Q hQ0 100000 995 _ _ _ _ _ _ 5 (by decide) lE11 0 fE11 okE11 hl (by rw [lastE11]; exact hu)

def fO0 : Nat := 40000
def lO0 : List Nat := [66000, 80500, 84125, 85303, 86835, 87831, 88478, 88899, 89447, 89803, 90034, 90335, 90531, 90786, 90952, 91168, 91308, 91491, 91610, 91765, 91967, 92098, 92269, 92380, 92525, 92619, 92742, 92822, 92927, 92995, 93084, 93142, 93218, 93317, 93381, 93465, 93520, 93592, 93639, 93701, 93741, 93794, 93863, 93908, 93967, 94005, 94055, 94088, 94131, 94187, 94223, 94270, 94301, 94342, 94369, 94405, 94452, 94483, 94524, 94551, 94587, 94610, 94640, 94680, 94706, 94740, 94762, 94791, 94810, 94835, 94868, 94889, 94917, 94935, 94959, 94975, 94996, 95000]

set_option maxHeartbeats 0 in
theorem okO0 : CellPoly.chainOK 100000 133 (fun c t => 999 * HeadPolyO.pcO 0 c t) (HeadPolyO.poE 0) (fun c t => 1000 * HeadPolyO.ncO 0 c t) (HeadPolyO.neO 0) (0 + 1) (0 + 1 + 1) 5 0 (fO0 :: lO0) = true := by decide +kernel

theorem lastO0 : PairCells.lastP fO0 lO0 = 95000 := by decide +kernel

theorem nnO0 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 0) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) : O.le K.zero (ZO K Q 0) :=
  CellPoly.chain_nn K O h1 h10 Q hQ0 100000 133 _ _ _ _ _ _ 5 (by decide) lO0 0 fO0 okO0 hl (by rw [lastO0]; exact hu)

def fO1 : Nat := 40000
def lO1 : List Nat := [66000, 80500, 84125, 86481, 88012, 89007, 89654, 90496, 91043, 91399, 91862, 92163, 92359, 92614, 92780, 92996, 93136, 93319, 93438, 93593, 93694, 93826, 93912, 94024, 94097, 94192, 94316, 94397, 94503, 94572, 94662, 94721, 94798, 94848, 94914, 94957, 95000]

set_option maxHeartbeats 0 in
theorem okO1 : CellPoly.chainOK 100000 177 (fun c t => 999 * HeadPolyO.pcO 1 c t) (HeadPolyO.poE 1) (fun c t => 1000 * HeadPolyO.ncO 1 c t) (HeadPolyO.neO 1) (1 + 1) (1 + 1 + 1) 5 0 (fO1 :: lO1) = true := by decide +kernel

theorem lastO1 : PairCells.lastP fO1 lO1 = 95000 := by decide +kernel

theorem nnO1 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 0) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) : O.le K.zero (ZO K Q 1) :=
  CellPoly.chain_nn K O h1 h10 Q hQ0 100000 177 _ _ _ _ _ _ 5 (by decide) lO1 0 fO1 okO1 hl (by rw [lastO1]; exact hu)

def fO2 : Nat := 40000
def lO2 : List Nat := [66000, 80500, 84125, 86481, 88012, 90003, 90650, 91492, 92039, 92395, 92858, 93159, 93355, 93610, 93776, 93992, 94132, 94315, 94434, 94589, 94690, 94822, 94908, 95000]

set_option maxHeartbeats 0 in
theorem okO2 : CellPoly.chainOK 100000 229 (fun c t => 999 * HeadPolyO.pcO 2 c t) (HeadPolyO.poE 2) (fun c t => 1000 * HeadPolyO.ncO 2 c t) (HeadPolyO.neO 2) (2 + 1) (2 + 1 + 1) 5 0 (fO2 :: lO2) = true := by decide +kernel

theorem lastO2 : PairCells.lastP fO2 lO2 = 95000 := by decide +kernel

theorem nnO2 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 0) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) : O.le K.zero (ZO K Q 2) :=
  CellPoly.chain_nn K O h1 h10 Q hQ0 100000 229 _ _ _ _ _ _ 5 (by decide) lO2 0 fO2 okO2 hl (by rw [lastO2]; exact hu)

def fO3 : Nat := 40000
def lO3 : List Nat := [66000, 80500, 87750, 89562, 90740, 91506, 92004, 92652, 93073, 93347, 93704, 93936, 94238, 94434, 94561, 94727, 94835, 94976, 95000]

set_option maxHeartbeats 0 in
theorem okO3 : CellPoly.chainOK 100000 289 (fun c t => 999 * HeadPolyO.pcO 3 c t) (HeadPolyO.poE 3) (fun c t => 1000 * HeadPolyO.ncO 3 c t) (HeadPolyO.neO 3) (3 + 1) (3 + 1 + 1) 5 0 (fO3 :: lO3) = true := by decide +kernel

theorem lastO3 : PairCells.lastP fO3 lO3 = 95000 := by decide +kernel

theorem nnO3 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 0) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) : O.le K.zero (ZO K Q 3) :=
  CellPoly.chain_nn K O h1 h10 Q hQ0 100000 289 _ _ _ _ _ _ 5 (by decide) lO3 0 fO3 okO3 hl (by rw [lastO3]; exact hu)

def fO4 : Nat := 40000
def lO4 : List Nat := [66000, 80500, 87750, 89562, 90740, 91506, 92502, 93149, 93570, 93844, 94201, 94433, 94735, 95000]

set_option maxHeartbeats 0 in
theorem okO4 : CellPoly.chainOK 100000 357 (fun c t => 999 * HeadPolyO.pcO 4 c t) (HeadPolyO.poE 4) (fun c t => 1000 * HeadPolyO.ncO 4 c t) (HeadPolyO.neO 4) (4 + 1) (4 + 1 + 1) 5 0 (fO4 :: lO4) = true := by decide +kernel

theorem lastO4 : PairCells.lastP fO4 lO4 = 95000 := by decide +kernel

theorem nnO4 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 0) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) : O.le K.zero (ZO K Q 4) :=
  CellPoly.chain_nn K O h1 h10 Q hQ0 100000 357 _ _ _ _ _ _ 5 (by decide) lO4 0 fO4 okO4 hl (by rw [lastO4]; exact hu)

def fO5 : Nat := 40000
def lO5 : List Nat := [66000, 80500, 87750, 89562, 90740, 92272, 93268, 93915, 94336, 94610, 94788, 95000]

set_option maxHeartbeats 0 in
theorem okO5 : CellPoly.chainOK 100000 433 (fun c t => 999 * HeadPolyO.pcO 5 c t) (HeadPolyO.poE 5) (fun c t => 1000 * HeadPolyO.ncO 5 c t) (HeadPolyO.neO 5) (5 + 1) (5 + 1 + 1) 5 0 (fO5 :: lO5) = true := by decide +kernel

theorem lastO5 : PairCells.lastP fO5 lO5 = 95000 := by decide +kernel

theorem nnO5 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 0) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) : O.le K.zero (ZO K Q 5) :=
  CellPoly.chain_nn K O h1 h10 Q hQ0 100000 433 _ _ _ _ _ _ 5 (by decide) lO5 0 fO5 okO5 hl (by rw [lastO5]; exact hu)

def fO6 : Nat := 40000
def lO6 : List Nat := [66000, 80500, 87750, 89562, 90740, 92272, 93268, 93915, 94336, 94610, 94967, 95000]

set_option maxHeartbeats 0 in
theorem okO6 : CellPoly.chainOK 100000 517 (fun c t => 999 * HeadPolyO.pcO 6 c t) (HeadPolyO.poE 6) (fun c t => 1000 * HeadPolyO.ncO 6 c t) (HeadPolyO.neO 6) (6 + 1) (6 + 1 + 1) 5 0 (fO6 :: lO6) = true := by decide +kernel

theorem lastO6 : PairCells.lastP fO6 lO6 = 95000 := by decide +kernel

theorem nnO6 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 0) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) : O.le K.zero (ZO K Q 6) :=
  CellPoly.chain_nn K O h1 h10 Q hQ0 100000 517 _ _ _ _ _ _ 5 (by decide) lO6 0 fO6 okO6 hl (by rw [lastO6]; exact hu)

def fO7 : Nat := 40000
def lO7 : List Nat := [66000, 80500, 87750, 89562, 91918, 92683, 93678, 94325, 94662, 95000]

set_option maxHeartbeats 0 in
theorem okO7 : CellPoly.chainOK 100000 609 (fun c t => 999 * HeadPolyO.pcO 7 c t) (HeadPolyO.poE 7) (fun c t => 1000 * HeadPolyO.ncO 7 c t) (HeadPolyO.neO 7) (7 + 1) (7 + 1 + 1) 5 0 (fO7 :: lO7) = true := by decide +kernel

theorem lastO7 : PairCells.lastP fO7 lO7 = 95000 := by decide +kernel

theorem nnO7 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 0) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) : O.le K.zero (ZO K Q 7) :=
  CellPoly.chain_nn K O h1 h10 Q hQ0 100000 609 _ _ _ _ _ _ 5 (by decide) lO7 0 fO7 okO7 hl (by rw [lastO7]; exact hu)

def fO8 : Nat := 40000
def lO8 : List Nat := [66000, 80500, 87750, 89562, 91918, 92683, 93678, 94325, 94662, 95000]

set_option maxHeartbeats 0 in
theorem okO8 : CellPoly.chainOK 100000 709 (fun c t => 999 * HeadPolyO.pcO 8 c t) (HeadPolyO.poE 8) (fun c t => 1000 * HeadPolyO.ncO 8 c t) (HeadPolyO.neO 8) (8 + 1) (8 + 1 + 1) 5 0 (fO8 :: lO8) = true := by decide +kernel

theorem lastO8 : PairCells.lastP fO8 lO8 = 95000 := by decide +kernel

theorem nnO8 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 0) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) : O.le K.zero (ZO K Q 8) :=
  CellPoly.chain_nn K O h1 h10 Q hQ0 100000 709 _ _ _ _ _ _ 5 (by decide) lO8 0 fO8 okO8 hl (by rw [lastO8]; exact hu)

def fO9 : Nat := 40000
def lO9 : List Nat := [66000, 80500, 87750, 89562, 91918, 92683, 93678, 94325, 94662, 95000]

set_option maxHeartbeats 0 in
theorem okO9 : CellPoly.chainOK 100000 817 (fun c t => 999 * HeadPolyO.pcO 9 c t) (HeadPolyO.poE 9) (fun c t => 1000 * HeadPolyO.ncO 9 c t) (HeadPolyO.neO 9) (9 + 1) (9 + 1 + 1) 5 0 (fO9 :: lO9) = true := by decide +kernel

theorem lastO9 : PairCells.lastP fO9 lO9 = 95000 := by decide +kernel

theorem nnO9 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 0) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) : O.le K.zero (ZO K Q 9) :=
  CellPoly.chain_nn K O h1 h10 Q hQ0 100000 817 _ _ _ _ _ _ 5 (by decide) lO9 0 fO9 okO9 hl (by rw [lastO9]; exact hu)

def fO10 : Nat := 40000
def lO10 : List Nat := [66000, 80500, 87750, 89562, 91918, 93449, 94224, 94612, 95000]

set_option maxHeartbeats 0 in
theorem okO10 : CellPoly.chainOK 100000 933 (fun c t => 999 * HeadPolyO.pcO 10 c t) (HeadPolyO.poE 10) (fun c t => 1000 * HeadPolyO.ncO 10 c t) (HeadPolyO.neO 10) (10 + 1) (10 + 1 + 1) 5 0 (fO10 :: lO10) = true := by decide +kernel

theorem lastO10 : PairCells.lastP fO10 lO10 = 95000 := by decide +kernel

theorem nnO10 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 0) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) : O.le K.zero (ZO K Q 10) :=
  CellPoly.chain_nn K O h1 h10 Q hQ0 100000 933 _ _ _ _ _ _ 5 (by decide) lO10 0 fO10 okO10 hl (by rw [lastO10]; exact hu)

def fO11 : Nat := 40000
def lO11 : List Nat := [66000, 80500, 87750, 89562, 91918, 93449, 94224, 94612, 95000]

set_option maxHeartbeats 0 in
theorem okO11 : CellPoly.chainOK 100000 1057 (fun c t => 999 * HeadPolyO.pcO 11 c t) (HeadPolyO.poE 11) (fun c t => 1000 * HeadPolyO.ncO 11 c t) (HeadPolyO.neO 11) (11 + 1) (11 + 1 + 1) 5 0 (fO11 :: lO11) = true := by decide +kernel

theorem lastO11 : PairCells.lastP fO11 lO11 = 95000 := by decide +kernel

theorem nnO11 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 0) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) : O.le K.zero (ZO K Q 11) :=
  CellPoly.chain_nn K O h1 h10 Q hQ0 100000 1057 _ _ _ _ _ _ 5 (by decide) lO11 0 fO11 okO11 hl (by rw [lastO11]; exact hu)

theorem allE (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 0) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) :
    ∀ p, p ≤ 11 → O.le K.zero (ZE K Q p) := by
  intro p h
  cases p with
  | zero => exact nnE0 K O h1 h10 Q hQ0 hl hu
  | succ p =>
    cases p with
    | zero => exact nnE1 K O h1 h10 Q hQ0 hl hu
    | succ p =>
      cases p with
      | zero => exact nnE2 K O h1 h10 Q hQ0 hl hu
      | succ p =>
        cases p with
        | zero => exact nnE3 K O h1 h10 Q hQ0 hl hu
        | succ p =>
          cases p with
          | zero => exact nnE4 K O h1 h10 Q hQ0 hl hu
          | succ p =>
            cases p with
            | zero => exact nnE5 K O h1 h10 Q hQ0 hl hu
            | succ p =>
              cases p with
              | zero => exact nnE6 K O h1 h10 Q hQ0 hl hu
              | succ p =>
                cases p with
                | zero => exact nnE7 K O h1 h10 Q hQ0 hl hu
                | succ p =>
                  cases p with
                  | zero => exact nnE8 K O h1 h10 Q hQ0 hl hu
                  | succ p =>
                    cases p with
                    | zero => exact nnE9 K O h1 h10 Q hQ0 hl hu
                    | succ p =>
                      cases p with
                      | zero => exact nnE10 K O h1 h10 Q hQ0 hl hu
                      | succ p =>
                        cases p with
                        | zero => exact nnE11 K O h1 h10 Q hQ0 hl hu
                        | succ p =>
                          exact absurd (Nat.le_trans (show 12 ≤ p + 12 by lib_nat_le) h) (by decide)

theorem allO (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 0) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) :
    ∀ p, p ≤ 11 → O.le K.zero (ZO K Q p) := by
  intro p h
  cases p with
  | zero => exact nnO0 K O h1 h10 Q hQ0 hl hu
  | succ p =>
    cases p with
    | zero => exact nnO1 K O h1 h10 Q hQ0 hl hu
    | succ p =>
      cases p with
      | zero => exact nnO2 K O h1 h10 Q hQ0 hl hu
      | succ p =>
        cases p with
        | zero => exact nnO3 K O h1 h10 Q hQ0 hl hu
        | succ p =>
          cases p with
          | zero => exact nnO4 K O h1 h10 Q hQ0 hl hu
          | succ p =>
            cases p with
            | zero => exact nnO5 K O h1 h10 Q hQ0 hl hu
            | succ p =>
              cases p with
              | zero => exact nnO6 K O h1 h10 Q hQ0 hl hu
              | succ p =>
                cases p with
                | zero => exact nnO7 K O h1 h10 Q hQ0 hl hu
                | succ p =>
                  cases p with
                  | zero => exact nnO8 K O h1 h10 Q hQ0 hl hu
                  | succ p =>
                    cases p with
                    | zero => exact nnO9 K O h1 h10 Q hQ0 hl hu
                    | succ p =>
                      cases p with
                      | zero => exact nnO10 K O h1 h10 Q hQ0 hl hu
                      | succ p =>
                        cases p with
                        | zero => exact nnO11 K O h1 h10 Q hQ0 hl hu
                        | succ p =>
                          exact absurd (Nat.le_trans (show 12 ≤ p + 12 by lib_nat_le) h) (by decide)

end StrictCells

#print axioms StrictCells.nnE0
#print axioms StrictCells.nnE1
#print axioms StrictCells.nnE2
#print axioms StrictCells.nnE3
#print axioms StrictCells.nnE4
#print axioms StrictCells.nnE5
#print axioms StrictCells.nnE6
#print axioms StrictCells.nnE7
#print axioms StrictCells.nnE8
#print axioms StrictCells.nnE9
#print axioms StrictCells.nnE10
#print axioms StrictCells.nnE11
#print axioms StrictCells.nnO0
#print axioms StrictCells.nnO1
#print axioms StrictCells.nnO2
#print axioms StrictCells.nnO3
#print axioms StrictCells.nnO4
#print axioms StrictCells.nnO5
#print axioms StrictCells.nnO6
#print axioms StrictCells.nnO7
#print axioms StrictCells.nnO8
#print axioms StrictCells.nnO9
#print axioms StrictCells.nnO10
#print axioms StrictCells.nnO11
#print axioms StrictCells.allE
#print axioms StrictCells.allO
