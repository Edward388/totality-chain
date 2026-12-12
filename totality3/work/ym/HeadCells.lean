/-
  ym/HeadCells — T45, G78m 6f-A′-2g: interval certificates for the band heads on 4/5 ≤ Q ≤ 19/20
  (generator work/cert/A/head/gen_head.py, emit_cells.py; D = 10^5, cells on [80000, 95000]):
    BandE p 5 ≥ 0 for p = 1..9 (n = 2p),   BandO p 5 ≥ 0 for p = 0..8 (n = 2p + 1).
    fromChainE, fromChainO   a certified chain ⇒ the head is ≥ 0 (HeadPolyE/O.band*_poly, CellPoly.chain_nn)
    okE*, okO*               the chains, checked by the kernel
    headE_all, headO_all
  Lean 4 core only, no axioms.
-/
import ym.HeadPolyO

namespace HeadCells

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem fromChainE (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (p E f : Nat)
    (ls : List Nat)
    (hok : CellPoly.chainOK 100000 E (HeadPolyE.pcE p) (HeadPolyE.peE p) (HeadPolyE.ncE p) (HeadPolyE.neE p)
      (p + 1) (p + 1) 5 80000 (f :: ls) = true)
    (hlast : PairCells.lastP f ls = 95000)
    (hl : O.le (cN K 80000) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) :
    O.le K.zero (DiagBandE.BandE K Q p 5) := by
  rw [HeadPolyE.bandE_poly K Q p 5]
  rw [← hlast] at hu
  exact O.mul_nonneg _ _ (AreaLower.pw_nn K O Q hQ0 h1 _)
    (CellPoly.chain_nn K O h1 h10 Q hQ0 100000 E _ _ _ _ (p + 1) (p + 1) 5 (by decide) ls 80000 f hok hl hu)

theorem fromChainO (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (p E f : Nat)
    (ls : List Nat)
    (hok : CellPoly.chainOK 100000 E (HeadPolyO.pcO p) (HeadPolyO.poE p) (HeadPolyO.ncO p) (HeadPolyO.neO p)
      (p + 1) (p + 1 + 1) 5 80000 (f :: ls) = true)
    (hlast : PairCells.lastP f ls = 95000)
    (hl : O.le (cN K 80000) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) :
    O.le K.zero (DiagBandO.BandO K Q p 5) := by
  rw [HeadPolyO.bandO_poly K Q p 5]
  rw [← hlast] at hu
  exact O.mul_nonneg _ _ (AreaLower.pw_nn K O Q hQ0 h1 _)
    (CellPoly.chain_nn K O h1 h10 Q hQ0 100000 E _ _ _ _ (p + 1) (p + 1 + 1) 5 (by decide) ls 80000 f hok hl hu)

def fE1 : Nat := 82000
def lE1 : List Nat := [85201, 86481, 87505, 88324, 88979, 89503, 89922, 90257, 90525, 90954, 91297, 91571, 91790, 91965, 92105, 92330, 92510, 92654, 92769, 92954, 93102, 93220, 93314, 93389, 93510, 93607, 93685, 93747, 93847, 93927, 93991, 94042, 94124, 94190, 94243, 94328, 94396, 94450, 94493, 94562, 94617, 94661, 94696, 94753, 94799, 94836, 94896, 94944, 94972, 95000]

set_option maxHeartbeats 0 in
theorem okE1 : CellPoly.chainOK 100000 155 (HeadPolyE.pcE 1) (HeadPolyE.peE 1) (HeadPolyE.ncE 1) (HeadPolyE.neE 1) (1 + 1) (1 + 1) 5 80000 (fE1 :: lE1) = true := by decide +kernel

theorem lastE1 : PairCells.lastP fE1 lE1 = 95000 := by decide

theorem headE1 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 80000) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) :
    O.le K.zero (DiagBandE.BandE K Q 1 5) :=
  fromChainE K O h1 h10 Q hQ0 1 155 fE1 lE1 okE1 lastE1 hl hu

def fE2 : Nat := 82000
def lE2 : List Nat := [85201, 87762, 88786, 89605, 90260, 90784, 91203, 91538, 92075, 92505, 92849, 93124, 93344, 93520, 93661, 93774, 93955, 94100, 94216, 94309, 94383, 94502, 94597, 94673, 94734, 94832, 94910, 95000]

set_option maxHeartbeats 0 in
theorem okE2 : CellPoly.chainOK 100000 203 (HeadPolyE.pcE 2) (HeadPolyE.peE 2) (HeadPolyE.ncE 2) (HeadPolyE.neE 2) (2 + 1) (2 + 1) 5 80000 (fE2 :: lE2) = true := by decide +kernel

theorem lastE2 : PairCells.lastP fE2 lE2 = 95000 := by decide

theorem headE2 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 80000) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) :
    O.le K.zero (DiagBandE.BandE K Q 2 5) :=
  fromChainE K O h1 h10 Q hQ0 2 203 fE2 lE2 okE2 lastE2 hl hu

def fE3 : Nat := 82000
def lE3 : List Nat := [85201, 87762, 89811, 90630, 91285, 91809, 92228, 92563, 92831, 93260, 93603, 93877, 94096, 94271, 94411, 94523, 94703, 94847, 95000]

set_option maxHeartbeats 0 in
theorem okE3 : CellPoly.chainOK 100000 259 (HeadPolyE.pcE 3) (HeadPolyE.peE 3) (HeadPolyE.ncE 3) (HeadPolyE.neE 3) (3 + 1) (3 + 1) 5 80000 (fE3 :: lE3) = true := by decide +kernel

theorem lastE3 : PairCells.lastP fE3 lE3 = 95000 := by decide

theorem headE3 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 80000) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) :
    O.le K.zero (DiagBandE.BandE K Q 3 5) :=
  fromChainE K O h1 h10 Q hQ0 3 259 fE3 lE3 okE3 lastE3 hl hu

def fE4 : Nat := 82000
def lE4 : List Nat := [85201, 87762, 89811, 90630, 91285, 91809, 92648, 92983, 93520, 93950, 94294, 94569, 94784, 95000]

set_option maxHeartbeats 0 in
theorem okE4 : CellPoly.chainOK 100000 323 (HeadPolyE.pcE 4) (HeadPolyE.peE 4) (HeadPolyE.ncE 4) (HeadPolyE.neE 4) (4 + 1) (4 + 1) 5 80000 (fE4 :: lE4) = true := by decide +kernel

theorem lastE4 : PairCells.lastP fE4 lE4 = 95000 := by decide

theorem headE4 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 80000) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) :
    O.le K.zero (DiagBandE.BandE K Q 4 5) :=
  fromChainE K O h1 h10 Q hQ0 4 323 fE4 lE4 okE4 lastE4 hl hu

def fE5 : Nat := 82000
def lE5 : List Nat := [85201, 87762, 89811, 91450, 92105, 92629, 93048, 93383, 93920, 94350, 94675, 94837, 95000]

set_option maxHeartbeats 0 in
theorem okE5 : CellPoly.chainOK 100000 395 (HeadPolyE.pcE 5) (HeadPolyE.peE 5) (HeadPolyE.ncE 5) (HeadPolyE.neE 5) (5 + 1) (5 + 1) 5 80000 (fE5 :: lE5) = true := by decide +kernel

theorem lastE5 : PairCells.lastP fE5 lE5 = 95000 := by decide

theorem headE5 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 80000) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) :
    O.le K.zero (DiagBandE.BandE K Q 5 5) :=
  fromChainE K O h1 h10 Q hQ0 5 395 fE5 lE5 okE5 lastE5 hl hu

def fE6 : Nat := 82000
def lE6 : List Nat := [85201, 87762, 89811, 91450, 92105, 92629, 93468, 93803, 94340, 94670, 95000]

set_option maxHeartbeats 0 in
theorem okE6 : CellPoly.chainOK 100000 475 (HeadPolyE.pcE 6) (HeadPolyE.peE 6) (HeadPolyE.ncE 6) (HeadPolyE.neE 6) (6 + 1) (6 + 1) 5 80000 (fE6 :: lE6) = true := by decide +kernel

theorem lastE6 : PairCells.lastP fE6 lE6 = 95000 := by decide

theorem headE6 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 80000) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) :
    O.le K.zero (DiagBandE.BandE K Q 6 5) :=
  fromChainE K O h1 h10 Q hQ0 6 475 fE6 lE6 okE6 lastE6 hl hu

def fE7 : Nat := 82000
def lE7 : List Nat := [85201, 87762, 89811, 91450, 92761, 93285, 93704, 94039, 94576, 95000]

set_option maxHeartbeats 0 in
theorem okE7 : CellPoly.chainOK 100000 563 (HeadPolyE.pcE 7) (HeadPolyE.peE 7) (HeadPolyE.ncE 7) (HeadPolyE.neE 7) (7 + 1) (7 + 1) 5 80000 (fE7 :: lE7) = true := by decide +kernel

theorem lastE7 : PairCells.lastP fE7 lE7 = 95000 := by decide

theorem headE7 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 80000) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) :
    O.le K.zero (DiagBandE.BandE K Q 7 5) :=
  fromChainE K O h1 h10 Q hQ0 7 563 fE7 lE7 okE7 lastE7 hl hu

def fE8 : Nat := 82000
def lE8 : List Nat := [85201, 87762, 89811, 91450, 92761, 93285, 93704, 94375, 94687, 95000]

set_option maxHeartbeats 0 in
theorem okE8 : CellPoly.chainOK 100000 659 (HeadPolyE.pcE 8) (HeadPolyE.peE 8) (HeadPolyE.ncE 8) (HeadPolyE.neE 8) (8 + 1) (8 + 1) 5 80000 (fE8 :: lE8) = true := by decide +kernel

theorem lastE8 : PairCells.lastP fE8 lE8 = 95000 := by decide

theorem headE8 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 80000) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) :
    O.le K.zero (DiagBandE.BandE K Q 8 5) :=
  fromChainE K O h1 h10 Q hQ0 8 659 fE8 lE8 okE8 lastE8 hl hu

def fE9 : Nat := 82000
def lE9 : List Nat := [85201, 87762, 89811, 91450, 92761, 93285, 94124, 94562, 95000]

set_option maxHeartbeats 0 in
theorem okE9 : CellPoly.chainOK 100000 763 (HeadPolyE.pcE 9) (HeadPolyE.peE 9) (HeadPolyE.ncE 9) (HeadPolyE.neE 9) (9 + 1) (9 + 1) 5 80000 (fE9 :: lE9) = true := by decide +kernel

theorem lastE9 : PairCells.lastP fE9 lE9 = 95000 := by decide

theorem headE9 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 80000) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) :
    O.le K.zero (DiagBandE.BandE K Q 9 5) :=
  fromChainE K O h1 h10 Q hQ0 9 763 fE9 lE9 okE9 lastE9 hl hu

def fO0 : Nat := 82000
def lO0 : List Nat := [85201, 86481, 87505, 88324, 88979, 89503, 89922, 90257, 90525, 90739, 90910, 91184, 91403, 91578, 91718, 91830, 92010, 92154, 92269, 92361, 92509, 92627, 92721, 92796, 92917, 93014, 93092, 93154, 93254, 93334, 93398, 93449, 93531, 93597, 93650, 93735, 93803, 93857, 93900, 93969, 94024, 94068, 94103, 94160, 94206, 94243, 94303, 94351, 94389, 94419, 94468, 94507, 94538, 94563, 94604, 94637, 94663, 94705, 94739, 94766, 94788, 94824, 94853, 94876, 94913, 94943, 94967, 95000]

set_option maxHeartbeats 0 in
theorem okO0 : CellPoly.chainOK 100000 133 (HeadPolyO.pcO 0) (HeadPolyO.poE 0) (HeadPolyO.ncO 0) (HeadPolyO.neO 0) (0 + 1) (0 + 1 + 1) 5 80000 (fO0 :: lO0) = true := by decide +kernel

theorem lastO0 : PairCells.lastP fO0 lO0 = 95000 := by decide

theorem headO0 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 80000) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) :
    O.le K.zero (DiagBandO.BandO K Q 0 5) :=
  fromChainO K O h1 h10 Q hQ0 0 133 fO0 lO0 okO0 lastO0 hl hu

def fO1 : Nat := 82000
def lO1 : List Nat := [85201, 87762, 88786, 89605, 90260, 90784, 91203, 91538, 91806, 92235, 92578, 92852, 93071, 93246, 93386, 93498, 93678, 93822, 93937, 94029, 94103, 94222, 94317, 94393, 94454, 94552, 94630, 94692, 94742, 94823, 94888, 94940, 95000]

set_option maxHeartbeats 0 in
theorem okO1 : CellPoly.chainOK 100000 177 (HeadPolyO.pcO 1) (HeadPolyO.poE 1) (HeadPolyO.ncO 1) (HeadPolyO.neO 1) (1 + 1) (1 + 1 + 1) 5 80000 (fO1 :: lO1) = true := by decide +kernel

theorem lastO1 : PairCells.lastP fO1 lO1 = 95000 := by decide

theorem headO1 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 80000) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) :
    O.le K.zero (DiagBandO.BandO K Q 1 5) :=
  fromChainO K O h1 h10 Q hQ0 1 177 fO1 lO1 okO1 lastO1 hl hu

def fO2 : Nat := 82000
def lO2 : List Nat := [85201, 87762, 89811, 90630, 91285, 91809, 92228, 92563, 92831, 93045, 93388, 93662, 93881, 94056, 94196, 94308, 94488, 94632, 94747, 94839, 94913, 95000]

set_option maxHeartbeats 0 in
theorem okO2 : CellPoly.chainOK 100000 229 (HeadPolyO.pcO 2) (HeadPolyO.poE 2) (HeadPolyO.ncO 2) (HeadPolyO.neO 2) (2 + 1) (2 + 1 + 1) 5 80000 (fO2 :: lO2) = true := by decide +kernel

theorem lastO2 : PairCells.lastP fO2 lO2 = 95000 := by decide

theorem headO2 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 80000) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) :
    O.le K.zero (DiagBandO.BandO K Q 2 5) :=
  fromChainO K O h1 h10 Q hQ0 2 229 fO2 lO2 okO2 lastO2 hl hu

def fO3 : Nat := 82000
def lO3 : List Nat := [85201, 87762, 89811, 91450, 92105, 92629, 93048, 93383, 93651, 93865, 94208, 94482, 94701, 94850, 95000]

set_option maxHeartbeats 0 in
theorem okO3 : CellPoly.chainOK 100000 289 (HeadPolyO.pcO 3) (HeadPolyO.poE 3) (HeadPolyO.ncO 3) (HeadPolyO.neO 3) (3 + 1) (3 + 1 + 1) 5 80000 (fO3 :: lO3) = true := by decide +kernel

theorem lastO3 : PairCells.lastP fO3 lO3 = 95000 := by decide

theorem headO3 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 80000) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) :
    O.le K.zero (DiagBandO.BandO K Q 3 5) :=
  fromChainO K O h1 h10 Q hQ0 3 289 fO3 lO3 okO3 lastO3 hl hu

def fO4 : Nat := 82000
def lO4 : List Nat := [85201, 87762, 89811, 91450, 92105, 92629, 93048, 93383, 93920, 94350, 94675, 94837, 95000]

set_option maxHeartbeats 0 in
theorem okO4 : CellPoly.chainOK 100000 357 (HeadPolyO.pcO 4) (HeadPolyO.poE 4) (HeadPolyO.ncO 4) (HeadPolyO.neO 4) (4 + 1) (4 + 1 + 1) 5 80000 (fO4 :: lO4) = true := by decide +kernel

theorem lastO4 : PairCells.lastP fO4 lO4 = 95000 := by decide

theorem headO4 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 80000) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) :
    O.le K.zero (DiagBandO.BandO K Q 4 5) :=
  fromChainO K O h1 h10 Q hQ0 4 357 fO4 lO4 okO4 lastO4 hl hu

def fO5 : Nat := 82000
def lO5 : List Nat := [85201, 87762, 89811, 91450, 92761, 93285, 93704, 94039, 94307, 94521, 94864, 95000]

set_option maxHeartbeats 0 in
theorem okO5 : CellPoly.chainOK 100000 433 (HeadPolyO.pcO 5) (HeadPolyO.poE 5) (HeadPolyO.ncO 5) (HeadPolyO.neO 5) (5 + 1) (5 + 1 + 1) 5 80000 (fO5 :: lO5) = true := by decide +kernel

theorem lastO5 : PairCells.lastP fO5 lO5 = 95000 := by decide

theorem headO5 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 80000) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) :
    O.le K.zero (DiagBandO.BandO K Q 5 5) :=
  fromChainO K O h1 h10 Q hQ0 5 433 fO5 lO5 okO5 lastO5 hl hu

def fO6 : Nat := 82000
def lO6 : List Nat := [85201, 87762, 89811, 91450, 92761, 93285, 93704, 94039, 94576, 95000]

set_option maxHeartbeats 0 in
theorem okO6 : CellPoly.chainOK 100000 517 (HeadPolyO.pcO 6) (HeadPolyO.poE 6) (HeadPolyO.ncO 6) (HeadPolyO.neO 6) (6 + 1) (6 + 1 + 1) 5 80000 (fO6 :: lO6) = true := by decide +kernel

theorem lastO6 : PairCells.lastP fO6 lO6 = 95000 := by decide

theorem headO6 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 80000) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) :
    O.le K.zero (DiagBandO.BandO K Q 6 5) :=
  fromChainO K O h1 h10 Q hQ0 6 517 fO6 lO6 okO6 lastO6 hl hu

def fO7 : Nat := 82000
def lO7 : List Nat := [85201, 87762, 89811, 91450, 92761, 93810, 94405, 94702, 95000]

set_option maxHeartbeats 0 in
theorem okO7 : CellPoly.chainOK 100000 609 (HeadPolyO.pcO 7) (HeadPolyO.poE 7) (HeadPolyO.ncO 7) (HeadPolyO.neO 7) (7 + 1) (7 + 1 + 1) 5 80000 (fO7 :: lO7) = true := by decide +kernel

theorem lastO7 : PairCells.lastP fO7 lO7 = 95000 := by decide

theorem headO7 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 80000) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) :
    O.le K.zero (DiagBandO.BandO K Q 7 5) :=
  fromChainO K O h1 h10 Q hQ0 7 609 fO7 lO7 okO7 lastO7 hl hu

def fO8 : Nat := 82000
def lO8 : List Nat := [85201, 87762, 89811, 91450, 92761, 93810, 94405, 94702, 95000]

set_option maxHeartbeats 0 in
theorem okO8 : CellPoly.chainOK 100000 709 (HeadPolyO.pcO 8) (HeadPolyO.poE 8) (HeadPolyO.ncO 8) (HeadPolyO.neO 8) (8 + 1) (8 + 1 + 1) 5 80000 (fO8 :: lO8) = true := by decide +kernel

theorem lastO8 : PairCells.lastP fO8 lO8 = 95000 := by decide

theorem headO8 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 80000) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) :
    O.le K.zero (DiagBandO.BandO K Q 8 5) :=
  fromChainO K O h1 h10 Q hQ0 8 709 fO8 lO8 okO8 lastO8 hl hu

theorem headE_all (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 80000) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) :
    ∀ q, q ≤ 8 → O.le K.zero (DiagBandE.BandE K Q (q + 1) 5) := by
  intro q h
  cases q with
  | zero => exact headE1 K O h1 h10 Q hQ0 hl hu
  | succ q =>
    cases q with
    | zero => exact headE2 K O h1 h10 Q hQ0 hl hu
    | succ q =>
      cases q with
      | zero => exact headE3 K O h1 h10 Q hQ0 hl hu
      | succ q =>
        cases q with
        | zero => exact headE4 K O h1 h10 Q hQ0 hl hu
        | succ q =>
          cases q with
          | zero => exact headE5 K O h1 h10 Q hQ0 hl hu
          | succ q =>
            cases q with
            | zero => exact headE6 K O h1 h10 Q hQ0 hl hu
            | succ q =>
              cases q with
              | zero => exact headE7 K O h1 h10 Q hQ0 hl hu
              | succ q =>
                cases q with
                | zero => exact headE8 K O h1 h10 Q hQ0 hl hu
                | succ q =>
                  cases q with
                  | zero => exact headE9 K O h1 h10 Q hQ0 hl hu
                  | succ q =>
                    exact absurd (Nat.le_trans (show 9 ≤ q + 9 by lib_nat_le) h) (by decide)

theorem headO_all (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hl : O.le (cN K 80000) (K.mul (cN K 100000) Q)) (hu : O.le (K.mul (cN K 100000) Q) (cN K 95000)) :
    ∀ p, p ≤ 8 → O.le K.zero (DiagBandO.BandO K Q p 5) := by
  intro p h
  cases p with
  | zero => exact headO0 K O h1 h10 Q hQ0 hl hu
  | succ p =>
    cases p with
    | zero => exact headO1 K O h1 h10 Q hQ0 hl hu
    | succ p =>
      cases p with
      | zero => exact headO2 K O h1 h10 Q hQ0 hl hu
      | succ p =>
        cases p with
        | zero => exact headO3 K O h1 h10 Q hQ0 hl hu
        | succ p =>
          cases p with
          | zero => exact headO4 K O h1 h10 Q hQ0 hl hu
          | succ p =>
            cases p with
            | zero => exact headO5 K O h1 h10 Q hQ0 hl hu
            | succ p =>
              cases p with
              | zero => exact headO6 K O h1 h10 Q hQ0 hl hu
              | succ p =>
                cases p with
                | zero => exact headO7 K O h1 h10 Q hQ0 hl hu
                | succ p =>
                  cases p with
                  | zero => exact headO8 K O h1 h10 Q hQ0 hl hu
                  | succ p =>
                    exact absurd (Nat.le_trans (show 9 ≤ p + 9 by lib_nat_le) h) (by decide)

end HeadCells

#print axioms HeadCells.fromChainE
#print axioms HeadCells.fromChainO
#print axioms HeadCells.okE1
#print axioms HeadCells.okE2
#print axioms HeadCells.okE3
#print axioms HeadCells.okE4
#print axioms HeadCells.okE5
#print axioms HeadCells.okE6
#print axioms HeadCells.okE7
#print axioms HeadCells.okE8
#print axioms HeadCells.okE9
#print axioms HeadCells.okO0
#print axioms HeadCells.okO1
#print axioms HeadCells.okO2
#print axioms HeadCells.okO3
#print axioms HeadCells.okO4
#print axioms HeadCells.okO5
#print axioms HeadCells.okO6
#print axioms HeadCells.okO7
#print axioms HeadCells.okO8
#print axioms HeadCells.headE1
#print axioms HeadCells.headE2
#print axioms HeadCells.headE3
#print axioms HeadCells.headE4
#print axioms HeadCells.headE5
#print axioms HeadCells.headE6
#print axioms HeadCells.headE7
#print axioms HeadCells.headE8
#print axioms HeadCells.headE9
#print axioms HeadCells.headO0
#print axioms HeadCells.headO1
#print axioms HeadCells.headO2
#print axioms HeadCells.headO3
#print axioms HeadCells.headO4
#print axioms HeadCells.headO5
#print axioms HeadCells.headO6
#print axioms HeadCells.headO7
#print axioms HeadCells.headO8
#print axioms HeadCells.headE_all
#print axioms HeadCells.headO_all
