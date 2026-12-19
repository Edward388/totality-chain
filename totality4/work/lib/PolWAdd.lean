/-
  lib/PolWAdd.lean — T46 shared library: window 1's Witt sum polynomials compute the Witt sum of lib/WittAny
  (seventh step of the open step L-WITTPOLY; lib/PolWRec, lib/PolWSupp). For any commutative ring L, if the
  division steps up to n are exact and the polynomial S_n uses only the variables below 2(n + 1) (two Bool tests,
  checked by computation for given p, n), then
      evalW L (inter a b) (S_n) = (a + b)_n   (the sum of WittAny).
    numAdd, wittAddW, wAddW           the numerators, S_n and its value (lang/WittPoly wittAdd, wAdd, verbatim)
    eval_numAdd                       evalW (numAdd m) = w_m(a) + w_m(b)
    wAdd_eq                           wAddW = wadd
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolWSupp
import lib.WittAny

namespace LibPolWAdd
open DetChain LibRing LibZp LibRingHm LibFrobRing LibGhostInt LibFrobTower LibWittFun LibWittAny LibWittExist
  LibPolWEval LibPolWMul LibPolWGhost LibPolWDiv LibPolWRec LibPolWSupp

/-- the numerators w_m(X) + w_m(Y). -/
def numAdd (p : Nat) (m : Nat) : PolW := addW (ghostW p m xW) (ghostW p m yW)

/-- the Witt sum polynomial S_n (as wittAdd in lang/WittPoly). -/
def wittAddW (p n : Nat) : PolW := nthW (wittList p (numAdd p) n) n

/-- the sum of Witt vectors by the polynomials (as wAdd in lang/WittPoly). -/
def wAddW {R : Type} (K : CRing R) (p : Nat) (a b : Nat → R) : Nat → R := fun n => evalW K (inter a b) (wittAddW p n)

theorem eval_numAdd {R : Type} (K : CRing R) (k : Nat) (a b : Nat → R) (m : Nat) :
    evalW K (inter a b) (numAdd (k + 2) m) = K.add (ghost K k a m) (ghost K k b m) := by
  show evalW K (inter a b) (addW _ _) = _
  rw [eval_addW, eval_ghostW, eval_ghostW]
  rw [ghost_ext K k _ a m (fun i _ => eval_xW K a b i), ghost_ext K k _ b m (fun i _ => eval_yW K a b i)]

variable {k : Nat} (hp : Prime1 (k + 1))

/-- **The polynomial Witt sum is the Witt sum of WittAny.** -/
theorem wAdd_eq {S : Type} (L : CRing S) (a b : Nat → S) (n : Nat)
    (hok : ∀ j, j < n → divOK (Int.ofNat ((k + 2) ^ (j + 1))) (numRest (k + 2) (numAdd (k + 2)) j) = true)
    (hs : suppOK (2 * (n + 1)) (wittAddW (k + 2) n) = true) :
    wAddW L (k + 2) a b n = wadd hp L a b n := by
  let B := tw hp (3 * (n + 1))
  let V := VV hp n
  let E : Ex := .add (.v .x) (.v .y)
  let φ := evT hp L (asg (pr a b)) (3 * (n + 1))
  let q : Nat → B.T := fun i => evalW B.K (inter (V .x) (V .y)) (nthW (wittList (k + 2) (numAdd (k + 2)) n) i)
  have hg : ∀ m, m < n + 1 → ghost B.K k q m = Ph B.K k E V m := fun m hm =>
    ((rec_ghost B.K k (numAdd (k + 2)) (inter (V .x) (V .y)) n hok m (Nat.le_of_lt_succ hm)).symm).trans
      (eval_numAdd B.K k (V .x) (V .y) m)
  have hq : q n = wc B.F (Ph B.K k E V) n := wc_uniq B.F hp _ (adm_vv hp n E) q n hg n (Nat.lt_succ_self n)
  show evalW L (inter a b) (wittAddW (k + 2) n) = φ.f (wc B.F (Ph B.K k E V) n)
  rw [← hq]
  show _ = φ.f (evalW B.K (inter (V .x) (V .y)) (wittAddW (k + 2) n))
  rw [hm_evalW B.K φ]
  exact (eval_supp L _ _ (2 * (n + 1))
    (inter_agree φ.f (V .x) (V .y) a b n (fun i hi => ev_vv hp L (pr a b) n .x i hi) (fun i hi => ev_vv hp L (pr a b) n .y i hi))
    _ hs).symm

/-! ## The tests hold for p = 2, n ≤ 2 (checked by evaluation) -/

theorem ok2_0 : divOK (Int.ofNat (2 ^ 1)) (numRest 2 (numAdd 2) 0) = true := rfl
theorem ok2_1 : divOK (Int.ofNat (2 ^ 2)) (numRest 2 (numAdd 2) 1) = true := rfl
theorem supp2_2 : suppOK (2 * (2 + 1)) (wittAddW 2 2) = true := rfl

/-- **For p = 2: the second polynomial coordinate is the Witt sum coordinate.** -/
theorem wAdd_eq_two (hp2 : Prime1 (0 + 1)) {S : Type} (L : CRing S) (a b : Nat → S) :
    wAddW L 2 a b 2 = wadd hp2 L a b 2 :=
  wAdd_eq hp2 L a b 2 (fun j hj => match j, hj with
    | 0, _ => ok2_0
    | 1, _ => ok2_1
    | j + 2, h => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)) (Nat.not_lt_zero j)) supp2_2

end LibPolWAdd

#print axioms LibPolWAdd.numAdd
#print axioms LibPolWAdd.wittAddW
#print axioms LibPolWAdd.wAddW
#print axioms LibPolWAdd.eval_numAdd
#print axioms LibPolWAdd.wAdd_eq
#print axioms LibPolWAdd.ok2_0
#print axioms LibPolWAdd.ok2_1
#print axioms LibPolWAdd.supp2_2
#print axioms LibPolWAdd.wAdd_eq_two
