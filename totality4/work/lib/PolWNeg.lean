/-
  lib/PolWNeg.lean — T46 shared library: window 1's Witt negation polynomials compute the Witt negative of
  lib/WittAny (tenth step of the open step L-WITTPOLY; lib/PolWLen). Assuming only exact division up to n,
      evalW L (inter a a) (N_n) = (−a)_n.
    numNeg, wittNegW, wNegW           the numerators −w_m(X), N_n and its value (lang/WittPoly wittNeg, wNeg, verbatim)
    eval_numNeg                       evalW (numNeg m) = −w_m(a)
    supp_wittNegW                     N_n uses only the variables below 2(n + 1)
    wNeg_eq2                          wNegW = wneg
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolWLen

namespace LibPolWNeg
open DetChain LibRing LibSum LibZp LibRingHm LibFrobRing LibGhostInt LibFrobTower LibWittFun LibWittAny LibWittExist
  LibPolWEval LibPolWMul LibPolWGhost LibPolWDiv LibPolWRec LibPolWSupp LibPolWLen

/-- the numerators −w_m(X). -/
def numNeg (p : Nat) (m : Nat) : PolW := scW (-1) (ghostW p m xW)

/-- the Witt negation polynomial N_n (as wittNeg in lang/WittPoly). -/
def wittNegW (p n : Nat) : PolW := nthW (wittList p (numNeg p) n) n

/-- the negative of a Witt vector by the polynomials (as wNeg in lang/WittPoly). -/
def wNegW {R : Type} (K : CRing R) (p : Nat) (a : Nat → R) : Nat → R := fun n => evalW K (inter a a) (wittNegW p n)

theorem eval_numNeg {R : Type} (K : CRing R) (k : Nat) (a : Nat → R) (m : Nat) :
    evalW K (inter a a) (numNeg (k + 2) m) = K.neg (ghost K k a m) := by
  show evalW K (inter a a) (scW _ _) = _
  rw [eval_scW, eval_ghostW, ghost_ext K k _ a m (fun i _ => eval_xW K a a i)]
  show K.mul (K.neg (K.add K.zero K.one)) _ = _
  generalize ghost K k a m = u; lib_ring

theorem supp_wittNegW (p n : Nat) : SuppP (2 * (n + 1)) (wittNegW p n) :=
  supp_wittList _ p _ n (fun m hm => supp_scW _ _ _
    (supp_ghostW _ p m _ (fun i hi => supp_varW _ _ (two_lt i n (Nat.lt_of_lt_of_le hi hm))))) n

variable {k : Nat} (hp : Prime1 (k + 1))

/-- **Polynomial Witt negative = wneg, assuming only exact division.** -/
theorem wNeg_eq2 {S : Type} (L : CRing S) (a : Nat → S) (n : Nat)
    (hok : ∀ j, j < n → divOK (Int.ofNat ((k + 2) ^ (j + 1))) (numRest (k + 2) (numNeg (k + 2)) j) = true) :
    wNegW L (k + 2) a n = wneg hp L a n := by
  let B := tw hp (3 * (n + 1))
  let V := VV hp n
  let E : Ex := .neg (.v .x)
  let φ := evT hp L (asg (pr a a)) (3 * (n + 1))
  let q : Nat → B.T := fun i => evalW B.K (inter (V .x) (V .x)) (nthW (wittList (k + 2) (numNeg (k + 2)) n) i)
  have hg : ∀ m, m < n + 1 → ghost B.K k q m = Ph B.K k E V m := fun m hm =>
    ((rec_ghost B.K k (numNeg (k + 2)) (inter (V .x) (V .x)) n hok m (Nat.le_of_lt_succ hm)).symm).trans
      (eval_numNeg B.K k (V .x) m)
  have hq : q n = wc B.F (Ph B.K k E V) n := wc_uniq B.F hp _ (adm_vv hp n E) q n hg n (Nat.lt_succ_self n)
  show evalW L (inter a a) (wittNegW (k + 2) n) = φ.f (wc B.F (Ph B.K k E V) n)
  rw [← hq]
  show _ = φ.f (evalW B.K (inter (V .x) (V .x)) (wittNegW (k + 2) n))
  rw [hm_evalW B.K φ]
  exact (eval_suppP L _ _ (2 * (n + 1))
    (inter_agree φ.f (V .x) (V .x) a a n (fun i hi => ev_vv hp L (pr a a) n .x i hi) (fun i hi => ev_vv hp L (pr a a) n .x i hi))
    _ (supp_wittNegW _ n)).symm

theorem okn2_0 : divOK (Int.ofNat (2 ^ 1)) (numRest 2 (numNeg 2) 0) = true := rfl
theorem okn2_1 : divOK (Int.ofNat (2 ^ 2)) (numRest 2 (numNeg 2) 1) = true := rfl

/-- **For p = 2: the second polynomial coordinate is the Witt negative coordinate.** -/
theorem wNeg_eq_two (hp2 : Prime1 (0 + 1)) {S : Type} (L : CRing S) (a : Nat → S) : wNegW L 2 a 2 = wneg hp2 L a 2 :=
  wNeg_eq2 hp2 L a 2 (fun j hj => match j, hj with
    | 0, _ => okn2_0
    | 1, _ => okn2_1
    | j + 2, h => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)) (Nat.not_lt_zero j))

end LibPolWNeg

#print axioms LibPolWNeg.numNeg
#print axioms LibPolWNeg.wittNegW
#print axioms LibPolWNeg.wNegW
#print axioms LibPolWNeg.eval_numNeg
#print axioms LibPolWNeg.supp_wittNegW
#print axioms LibPolWNeg.wNeg_eq2
#print axioms LibPolWNeg.okn2_0
#print axioms LibPolWNeg.okn2_1
#print axioms LibPolWNeg.wNeg_eq_two
