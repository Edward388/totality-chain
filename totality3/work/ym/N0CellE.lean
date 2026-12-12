/-
  ym/N0CellE — T45, G78m 6f-A′-1d (core2 range): the n = 0 pair sum on x ∈ [0.9502, 0.9997].
    v_ne        Qx ≤ pp < Q  ⇒  1 − x² ≠ 0
    sc_ne       S(x)·ϑ₃(x) ≠ 0   (every theta sum is ≥ 1)
    tail_of     the Nat tail test (J+2)pp^{4J+3} ≤ (J+1)Q^{4J+3} and Qx ≤ pp ⇒ (J+2)x^{4J+3} ≤ J+1
    cell_all    cellE (core2 cell + tail test) ⇒ ∀ d, 0 ≤ sumT x (J + d)
    chain_cover a chain of cellE cells with every J ≤ Jm covers [p/Q, last/Q] at all truncations ≥ Jm
    core2_cover 51 cells, Q = 100000:  95020 ≤ 100000·x ≤ 99970, x ≤ 1  ⇒  ∀ d, 0 ≤ sumT x (461 + d)
  Generator: work/cert/A/n0/core2cells.py 0.9502 0.9997 100000.
  Lean 4 core only, no axioms.
-/
import ym.N0CellD

namespace N0CellE

open YMChain LinkIntegral SU2Char ThetaBound3 N0Small

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem v_ne (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one)
    (Q pp : Nat) (hpp1 : pp + 1 ≤ Q) (hu : O.le (K.mul (cN K Q) x) (cN K pp)) :
    K.add K.one (K.neg (K.mul x x)) ≠ K.zero := by
  intro e
  have s := N0CellC.sq_le K O x hx0 hx1
  have xx : K.mul x x = K.one := by
    have t : K.mul x x = K.add K.one (K.neg (K.add K.one (K.neg (K.mul x x)))) := by lib_ring
    rw [e] at t; rw [t]; lib_ring
  rw [xx] at s
  have a := N0CellC.mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 Q) s
  have b := SU2CharExp.cN_mono K O h1 _ _ hpp1
  rw [SU2Char.cN_add K, SU2CharExp.cN_one K] at b
  have c : O.le (K.add (cN K pp) K.one) (cN K pp) :=
    O.le_trans _ _ _ b (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by generalize cN K Q = q; lib_ring)) (O.le_trans _ _ _ a hu))
  have d := O.add_le_add _ _ _ _ c (O.le_refl (K.neg (cN K pp)))
  have f : O.le K.one K.zero :=
    O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by generalize cN K pp = q; lib_ring)) (O.le_trans _ _ _ d
      (N0Close.le_eq K O _ _ (by generalize cN K pp = q; lib_ring)))
  exact h10 (O.le_antisymm _ _ f h1)

theorem sc_ne (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (N : Nat) :
    K.mul (N0Inst.Sc K x N) (th3 K x N) ≠ K.zero := by
  have q2 := sq_unit K O x hx0 hx1
  have q4 := sq_unit K O _ q2.1 q2.2
  have q8 := sq_unit K O _ q4.1 q4.2
  have tA := N0CellC.th3_ge_one K O h1 x hx0 N
  have tB := N0CellC.th3_ge_one K O h1 _ q2.1 N
  have tC := N0CellC.th3_ge_one K O h1 _ q4.1 N
  have tD := N0CellC.th3_ge_one K O h1 _ q8.1 N
  have om := fun (a b : R) (ha : O.le K.one a) (hb : O.le K.one b) => N0CellC.one_le_mul K O a b h1 ha hb
  have hS : O.le K.one (K.mul (N0Inst.Sc K x N) (th3 K x N)) := by
    unfold N0Inst.Sc
    exact om _ _ (om _ _ (om _ _ tA (om _ _ (om _ _ tB tB) (om _ _ (om _ _ tC tC) (om _ _ tC tC))))
      (om _ _ (om _ _ tD tD) (om _ _ tD tD))) tA
  exact N0CellD.ne_of_one_le K O h1 h10 _ hS

theorem tail_of (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (Q pp J : Nat) (hQ : 1 ≤ Q)
    (hu : O.le (K.mul (cN K Q) x) (cN K pp))
    (ht : Nat.ble ((J + 2) * pp ^ (4 * J + 3)) ((J + 1) * Q ^ (4 * J + 3)) = true) :
    O.le (K.mul (cN K (J + 2)) (pwR K x (4 * J + 3))) (cN K (J + 1)) := by
  have hw := PairCert.pw_hi K O h1 x pp Q hx0 hu (4 * J + 3)
  have hw2 := O.mul_le_mul_right _ _ _ hw (SU2CharExp.cN_nn K O h1 (J + 2))
  have hn := PairCert.cN_le_of_ble K O h1 _ _ ht
  rw [SU2CharExp.cN_mul K, SU2CharExp.cN_mul K, PairCert.cN_pow K pp, PairCert.cN_pow K Q] at hn
  rw [PairCert.cN_pow K pp, PairCert.cN_pow K Q] at hw2
  have g1 := N0CellD.one_le_cN K O h1 Q hQ
  have gp := PairCert.pw_ge_one K O h1 _ g1 (4 * J + 3)
  apply O.pos_cancel _ _ _ (O.le_trans _ _ _ h1 gp) (by intro e; rw [e] at gp; exact h10 (O.le_antisymm _ _ gp h1))
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ hw2 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_)
    (O.le_trans _ _ _ hn (N0Close.le_eq K O _ _ ?_))))
  · generalize pwR K (cN K Q) (4 * J + 3) = G; generalize pwR K x (4 * J + 3) = X; generalize cN K (J + 2) = A; lib_ring
  · generalize pwR K (cN K pp) (4 * J + 3) = G; generalize cN K (J + 2) = A; lib_ring
  · generalize pwR K (cN K Q) (4 * J + 3) = G; generalize cN K (J + 1) = A; lib_ring

/-- one core2 cell [p/Q, pp/Q] at J pairs, with the tail test -/
def cellE (Q p pp J : Nat) : Bool :=
  Nat.ble (pp + 1) Q && N0CellD.cellC Q p pp J && Nat.ble ((J + 2) * pp ^ (4 * J + 3)) ((J + 1) * Q ^ (4 * J + 3))

theorem cell_all (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one)
    (Q p pp J : Nat) (hl : O.le (cN K p) (K.mul (cN K Q) x)) (hu : O.le (K.mul (cN K Q) x) (cN K pp))
    (hc : cellE Q p pp J = true) : ∀ d, O.le K.zero (N0Split.sumT K x (J + d)) := by
  have ht := PairCells.band_r _ _ hc
  have c1 := PairCells.band_l _ _ hc
  have hC := PairCells.band_r _ _ c1
  have hpp1 := N0CellD.ble_le (PairCells.band_l _ _ c1)
  have hQ : 1 ≤ Q := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le pp)) hpp1
  have h2 : N0Core.core2P K O x (2 * J + 1) :=
    N0CellD.cell_core2 K O h1 h10 x hx0 hx1 Q p pp (2 * J + 1) (N0CellD.kof Q (Q - p) (2 * J + 1))
      (N0CellD.kof Q (4 * (Q - p)) (2 * J + 1)) (N0CellD.kof Q (8 * (Q - p)) (2 * J + 1)) hl hu hC
  have c0 := N0Core.n0_pos2 K O h1 x hx0 hx1 J h2 (v_ne K O h1 h10 x hx0 hx1 Q pp hpp1 hu) (sc_ne K O h1 h10 x hx0 hx1 _)
  have hJ := tail_of K O h1 h10 x hx0 Q pp J hQ hu ht
  have hp : ∀ d, O.le K.zero (pairT K x (J + d)) := fun d =>
    PairCover.pair_nn_of K O h1 x hx0 (J + d) (PairCover.tail_step K O h1 h10 x hx0 hx1 J d hJ)
  intro d
  exact O.le_trans _ _ _ c0 (PairCover.sumT_mono K O x J hp d)

/-- all consecutive cells (end point, pairs) of the chain, every J ≤ Jm -/
def chainE (Q Jm : Nat) : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | p, c :: cs => cellE Q p c.1 c.2 && Nat.ble c.2 Jm && chainE Q Jm c.1 cs

/-- last point of the chain -/
def lastE : Nat → List (Nat × Nat) → Nat
  | p, [] => p
  | _, c :: cs => lastE c.1 cs

theorem lift (x : R) (J Jm : Nat) (hJ : J ≤ Jm) (h : ∀ d, O.le K.zero (N0Split.sumT K x (J + d))) :
    ∀ d, O.le K.zero (N0Split.sumT K x (Jm + d)) := by
  intro d
  have e := LibNatSub.add_sub_of_le hJ
  have := h (Jm - J + d)
  rw [show J + (Jm - J + d) = J + (Jm - J) + d by generalize Jm - J = t; lib_nat, e] at this
  exact this

theorem cell_lift (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one)
    (Q Jm p : Nat) (c : Nat × Nat) (hc : (cellE Q p c.1 c.2 && Nat.ble c.2 Jm) = true)
    (hl : O.le (cN K p) (K.mul (cN K Q) x)) (hu : O.le (K.mul (cN K Q) x) (cN K c.1)) :
    ∀ d, O.le K.zero (N0Split.sumT K x (Jm + d)) :=
  lift K O x c.2 Jm (N0CellD.ble_le (PairCells.band_r _ _ hc))
    (cell_all K O h1 h10 x hx0 hx1 Q p c.1 c.2 hl hu (PairCells.band_l _ _ hc))

/-- **chain cover** -/
theorem chain_cover (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (Q Jm : Nat) (hx0 : O.le K.zero x)
    (hx1 : O.le x K.one) : ∀ (cs : List (Nat × Nat)) (p : Nat) (c : Nat × Nat), chainE Q Jm p (c :: cs) = true →
    O.le (cN K p) (K.mul (cN K Q) x) → O.le (K.mul (cN K Q) x) (cN K (lastE c.1 cs)) →
    ∀ d, O.le K.zero (N0Split.sumT K x (Jm + d))
  | [], p, c, hc, hl, hu => cell_lift K O h1 h10 x hx0 hx1 Q Jm p c (PairCells.band_l _ _ hc) hl hu
  | c' :: cs, p, c, hc, hl, hu => by
    cases O.le_total (K.mul (cN K Q) x) (cN K c.1) with
    | inl h => exact cell_lift K O h1 h10 x hx0 hx1 Q Jm p c (PairCells.band_l _ _ hc) hl h
    | inr h => exact chain_cover h1 h10 x Q Jm hx0 hx1 cs c.1 c' (PairCells.band_r _ _ hc) h hu

/-- the 51-cell chain on [0.9502, 0.9997] (Q = 100000) -/
def corePts : List (Nat × Nat) :=
  [(95518, 37), (95966, 39), (96369, 41), (96732, 44), (97058, 46), (97352, 49), (97616, 51), (97854, 54),
   (98068, 57), (98261, 60), (98434, 63), (98590, 67), (98731, 71), (98857, 74), (98971, 78), (99073, 83),
   (99165, 87), (99248, 92), (99323, 97), (99390, 102), (99451, 107), (99505, 113), (99554, 119), (99598, 126),
   (99638, 132), (99674, 140), (99706, 147), (99735, 155), (99761, 163), (99784, 172), (99805, 181),
   (99824, 190), (99841, 200), (99856, 210), (99870, 221), (99883, 233), (99894, 245), (99904, 258), (99913, 271),
   (99921, 284), (99928, 298), (99935, 313), (99941, 329), (99946, 344), (99951, 361), (99955, 377),
   (99959, 395), (99963, 415), (99966, 433), (99969, 454), (99970, 461)]

set_option maxHeartbeats 0 in
theorem core_ok : chainE 100000 461 95020 corePts = true := by decide +kernel

theorem core_last : lastE (95518, 37).1 (corePts.drop 1) = 99970 := rfl

/-- **core2 range**: 0.9502 ≤ x ≤ 0.9997 ⇒ every truncation from 461 pairs on is ≥ 0 -/
theorem core2_cover (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x)
    (hx1 : O.le x K.one) (hl : O.le (cN K 95020) (K.mul (cN K 100000) x))
    (hu : O.le (K.mul (cN K 100000) x) (cN K 99970)) : ∀ d, O.le K.zero (N0Split.sumT K x (461 + d)) := by
  have e : corePts = (95518, 37) :: (corePts.drop 1) := rfl
  have hc := core_ok
  rw [e] at hc
  exact chain_cover K O h1 h10 x 100000 461 hx0 hx1 (corePts.drop 1) 95020 (95518, 37) hc hl hu

end N0CellE

#print axioms N0CellE.v_ne
#print axioms N0CellE.sc_ne
#print axioms N0CellE.tail_of
#print axioms N0CellE.cell_all
#print axioms N0CellE.lift
#print axioms N0CellE.cell_lift
#print axioms N0CellE.chain_cover
#print axioms N0CellE.core_ok
#print axioms N0CellE.core_last
#print axioms N0CellE.core2_cover
