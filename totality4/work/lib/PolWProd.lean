/-
  lib/PolWProd.lean — T46 shared library: window 1's Witt product polynomials compute the Witt product of
  lib/WittAny (eighth step of the open step L-WITTPOLY; lib/PolWRec, lib/PolWSupp). For any commutative ring L, if the
  division steps up to n are exact and the polynomial S_n uses only the variables below 2(n + 1) (two Bool tests,
  checked by computation for given p, n), then
      evalW L (inter a b) (P_n) = (a · b)_n   (the product of WittAny).
    numMul, wittMulW, wMulW           the numerators, P_n and its value (lang/WittPoly wittMul, wMul, verbatim)
    eval_numMul                       evalW (numMul m) = w_m(a) · w_m(b)
    wMul_eq                           wMulW = wmul
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolWAdd

namespace LibPolWProd
open DetChain LibRing LibZp LibRingHm LibFrobRing LibGhostInt LibFrobTower LibWittFun LibWittAny LibWittExist
  LibPolWEval LibPolWMul LibPolWGhost LibPolWDiv LibPolWRec LibPolWSupp LibPolWAdd

/-- the numerators w_m(X) · w_m(Y). -/
def numMul (p : Nat) (m : Nat) : PolW := mulW (ghostW p m xW) (ghostW p m yW)

/-- the Witt product polynomial P_n (as wittMul in lang/WittPoly). -/
def wittMulW (p n : Nat) : PolW := nthW (wittList p (numMul p) n) n

/-- the product of Witt vectors by the polynomials (as wMul in lang/WittPoly). -/
def wMulW {R : Type} (K : CRing R) (p : Nat) (a b : Nat → R) : Nat → R := fun n => evalW K (inter a b) (wittMulW p n)

theorem eval_numMul {R : Type} (K : CRing R) (k : Nat) (a b : Nat → R) (m : Nat) :
    evalW K (inter a b) (numMul (k + 2) m) = K.mul (ghost K k a m) (ghost K k b m) := by
  show evalW K (inter a b) (mulW _ _) = _
  rw [eval_mulW, eval_ghostW, eval_ghostW]
  rw [ghost_ext K k _ a m (fun i _ => eval_xW K a b i), ghost_ext K k _ b m (fun i _ => eval_yW K a b i)]

variable {k : Nat} (hp : Prime1 (k + 1))

/-- **The polynomial Witt product is the Witt product of WittAny.** -/
theorem wMul_eq {S : Type} (L : CRing S) (a b : Nat → S) (n : Nat)
    (hok : ∀ j, j < n → divOK (Int.ofNat ((k + 2) ^ (j + 1))) (numRest (k + 2) (numMul (k + 2)) j) = true)
    (hs : suppOK (2 * (n + 1)) (wittMulW (k + 2) n) = true) :
    wMulW L (k + 2) a b n = wmul hp L a b n := by
  let B := tw hp (3 * (n + 1))
  let V := VV hp n
  let E : Ex := .mul (.v .x) (.v .y)
  let φ := evT hp L (asg (pr a b)) (3 * (n + 1))
  let q : Nat → B.T := fun i => evalW B.K (inter (V .x) (V .y)) (nthW (wittList (k + 2) (numMul (k + 2)) n) i)
  have hg : ∀ m, m < n + 1 → ghost B.K k q m = Ph B.K k E V m := fun m hm =>
    ((rec_ghost B.K k (numMul (k + 2)) (inter (V .x) (V .y)) n hok m (Nat.le_of_lt_succ hm)).symm).trans
      (eval_numMul B.K k (V .x) (V .y) m)
  have hq : q n = wc B.F (Ph B.K k E V) n := wc_uniq B.F hp _ (adm_vv hp n E) q n hg n (Nat.lt_succ_self n)
  show evalW L (inter a b) (wittMulW (k + 2) n) = φ.f (wc B.F (Ph B.K k E V) n)
  rw [← hq]
  show _ = φ.f (evalW B.K (inter (V .x) (V .y)) (wittMulW (k + 2) n))
  rw [hm_evalW B.K φ]
  exact (eval_supp L _ _ (2 * (n + 1))
    (inter_agree φ.f (V .x) (V .y) a b n (fun i hi => ev_vv hp L (pr a b) n .x i hi) (fun i hi => ev_vv hp L (pr a b) n .y i hi))
    _ hs).symm

/-! ## The tests hold for p = 2, n ≤ 2 (checked by evaluation) -/

theorem okm2_0 : divOK (Int.ofNat (2 ^ 1)) (numRest 2 (numMul 2) 0) = true := rfl
theorem okm2_1 : divOK (Int.ofNat (2 ^ 2)) (numRest 2 (numMul 2) 1) = true := rfl
theorem suppm2_2 : suppOK (2 * (2 + 1)) (wittMulW 2 2) = true := rfl

/-- **For p = 2: the second polynomial coordinate is the Witt product coordinate.** -/
theorem wMul_eq_two (hp2 : Prime1 (0 + 1)) {S : Type} (L : CRing S) (a b : Nat → S) :
    wMulW L 2 a b 2 = wmul hp2 L a b 2 :=
  wMul_eq hp2 L a b 2 (fun j hj => match j, hj with
    | 0, _ => okm2_0
    | 1, _ => okm2_1
    | j + 2, h => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)) (Nat.not_lt_zero j)) suppm2_2

end LibPolWProd

#print axioms LibPolWProd.numMul
#print axioms LibPolWProd.wittMulW
#print axioms LibPolWProd.wMulW
#print axioms LibPolWProd.eval_numMul
#print axioms LibPolWProd.wMul_eq
#print axioms LibPolWProd.okm2_0
#print axioms LibPolWProd.okm2_1
#print axioms LibPolWProd.suppm2_2
#print axioms LibPolWProd.wMul_eq_two
