/-
  stmt/clay/TanSU2 — T45C-b2: the Lie algebra T of SU(2) in the form of stmt/clay/GaugeGrp.
  A rational complex 2 x 2 matrix X is in T (InT SU2 X) exactly when X is skew-Hermitian with trace 0
  (inT_su2).  Method: the t^1 coefficient of f(exp_1(tX)) is the derivative of f at the identity along X
  (CoefT.c1_subst, CoefT.deriv_ok); the base variables are set to the identity matrix by a substitution, and the
  resulting linear form of each of the ten equations of SU(2) is checked in the kernel against an explicit one by the
  normal-form procedure of stmt/clay/MPNorm (data: work/cert/clay/tan_su2.py).  Lean 4 core only, no axioms.
-/
import stmt.clay.CoefT
import stmt.clay.MPNorm
import stmt.clay.SU2Mem

namespace Open.YangMillsC.TanSU2

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.CoefT Open.YangMillsC.Norm LibRing

/-! ## the entries of exp_1(tX) -/

/-- the substitution of the matrix exp_1(tX) = I + tX for the coordinate variables -/
def sX (X : LM) : Nat → MP := sMat 2 (expT 2 X 1)

def ci (i k : Nat) : Q := cond (Nat.beq i k) oneQ zeroQ

theorem expT_re (X : LM) (i j : Nat) : (expT 2 X 1 i j).1 =
    [(qdiv (lmPow 2 X 0 i j).1 (qN (factN 0)), []), (qdiv (lmPow 2 X 1 i j).1 (qN (factN 1)), [0])] := rfl

theorem expT_im (X : LM) (i j : Nat) : (expT 2 X 1 i j).2 =
    [(qdiv (lmPow 2 X 0 i j).2 (qN (factN 0)), []), (qdiv (lmPow 2 X 1 i j).2 (qN (factN 1)), [0])] := rfl

theorem coef0_two (a0 a1 : Q) : coefT 0 [(a0, []), (a1, [0])] = a0 := by
  show ratR.add a0 (ratR.add ratR.zero ratR.zero) = a0; lib_ring

theorem coef1_two (a0 a1 : Q) : coefT 1 [(a0, []), (a1, [0])] = a1 := by
  show ratR.add ratR.zero (ratR.add a1 ratR.zero) = a1; lib_ring

theorem inv0 : invQ (qN (factN 0)) = oneQ := rfl
theorem inv1 : invQ (qN (factN 1)) = oneQ := rfl

theorem qdiv0 (y : Q) : qdiv y (qN (factN 0)) = y := by
  show ratR.mul y (invQ (qN (factN 0))) = y; rw [inv0]; show ratR.mul y ratR.one = y; lib_ring

theorem qdiv1 (y : Q) : qdiv y (qN (factN 1)) = y := by
  show ratR.mul y (invQ (qN (factN 1))) = y; rw [inv1]; show ratR.mul y ratR.one = y; lib_ring

theorem lp1_re (X : LM) (i j : Nat) :
    (lmPow 2 X 1 i j).1 = ratR.add (ratR.mul (ci i 0) (X 0 j).1) (ratR.mul (ci i 1) (X 1 j).1) := by
  show ratR.add (ratR.add ratR.zero
      (ratR.add (ratR.mul (ci i 0) (X 0 j).1) (ratR.neg (ratR.mul ratR.zero (X 0 j).2))))
      (ratR.add (ratR.mul (ci i 1) (X 1 j).1) (ratR.neg (ratR.mul ratR.zero (X 1 j).2))) = _
  lib_ring

theorem lp1_im (X : LM) (i j : Nat) :
    (lmPow 2 X 1 i j).2 = ratR.add (ratR.mul (ci i 0) (X 0 j).2) (ratR.mul (ci i 1) (X 1 j).2) := by
  show ratR.add (ratR.add ratR.zero
      (ratR.add (ratR.mul (ci i 0) (X 0 j).2) (ratR.mul ratR.zero (X 0 j).1)))
      (ratR.add (ratR.mul (ci i 1) (X 1 j).2) (ratR.mul ratR.zero (X 1 j).1)) = _
  lib_ring

theorem c0E_re (X : LM) (i j : Nat) : coefT 0 (expT 2 X 1 i j).1 = ci i j := by
  show coefT 0 [(qdiv (ci i j) (qN (factN 0)), []), (qdiv (lmPow 2 X 1 i j).1 (qN (factN 1)), [0])] = ci i j
  rw [coef0_two, qdiv0]

theorem c0E_im (X : LM) (i j : Nat) : coefT 0 (expT 2 X 1 i j).2 = zeroQ := by
  show coefT 0 [(qdiv zeroQ (qN (factN 0)), []), (qdiv (lmPow 2 X 1 i j).2 (qN (factN 1)), [0])] = zeroQ
  rw [coef0_two, qdiv0]

theorem c1E_re (X : LM) (i j : Nat) :
    coefT 1 (expT 2 X 1 i j).1 = ratR.add (ratR.mul (ci i 0) (X 0 j).1) (ratR.mul (ci i 1) (X 1 j).1) := by
  rw [expT_re, coef1_two, qdiv1, lp1_re]

theorem c1E_im (X : LM) (i j : Nat) :
    coefT 1 (expT 2 X 1 i j).2 = ratR.add (ratR.mul (ci i 0) (X 0 j).2) (ratR.mul (ci i 1) (X 1 j).2) := by
  rw [expT_im, coef1_two, qdiv1, lp1_im]

/-! ## value (identity) and direction (X) of the coordinate variables -/

/-- the coordinates of the identity matrix: x_00 (variable 0) and x_11 (variable 6) are 1 -/
def idv (v : Nat) : Q := cond (Nat.beq v 0) oneQ (cond (Nat.beq v 6) oneQ zeroQ)

theorem c0_id (X : LM) (v : Nat) (h : Nat.blt v 8 = true) : c0 (sX X) v = idv v := by
  cases v with
  | zero => show coefT 0 (expT 2 X 1 0 0).1 = oneQ; exact (c0E_re X 0 0).trans rfl
  | succ v =>
    cases v with
    | zero => show coefT 0 (expT 2 X 1 0 0).2 = zeroQ; exact c0E_im X 0 0
    | succ v =>
      cases v with
      | zero => show coefT 0 (expT 2 X 1 0 1).1 = zeroQ; exact (c0E_re X 0 1).trans rfl
      | succ v =>
        cases v with
        | zero => show coefT 0 (expT 2 X 1 0 1).2 = zeroQ; exact c0E_im X 0 1
        | succ v =>
          cases v with
          | zero => show coefT 0 (expT 2 X 1 1 0).1 = zeroQ; exact (c0E_re X 1 0).trans rfl
          | succ v =>
            cases v with
            | zero => show coefT 0 (expT 2 X 1 1 0).2 = zeroQ; exact c0E_im X 1 0
            | succ v =>
              cases v with
              | zero => show coefT 0 (expT 2 X 1 1 1).1 = oneQ; exact (c0E_re X 1 1).trans rfl
              | succ v =>
                cases v with
                | zero => show coefT 0 (expT 2 X 1 1 1).2 = zeroQ; exact c0E_im X 1 1
                | succ v =>
                  exact Bool.noConfusion h

theorem c1v0 (X : LM) : c1 (sX X) 0 = (X 0 0).1 := by
  show coefT 1 (expT 2 X 1 0 0).1 = _; rw [c1E_re]
  show ratR.add (ratR.mul ratR.one (X 0 0).1) (ratR.mul ratR.zero (X 1 0).1) = _; lib_ring
theorem c1v1 (X : LM) : c1 (sX X) 1 = (X 0 0).2 := by
  show coefT 1 (expT 2 X 1 0 0).2 = _; rw [c1E_im]
  show ratR.add (ratR.mul ratR.one (X 0 0).2) (ratR.mul ratR.zero (X 1 0).2) = _; lib_ring
theorem c1v2 (X : LM) : c1 (sX X) 2 = (X 0 1).1 := by
  show coefT 1 (expT 2 X 1 0 1).1 = _; rw [c1E_re]
  show ratR.add (ratR.mul ratR.one (X 0 1).1) (ratR.mul ratR.zero (X 1 1).1) = _; lib_ring
theorem c1v3 (X : LM) : c1 (sX X) 3 = (X 0 1).2 := by
  show coefT 1 (expT 2 X 1 0 1).2 = _; rw [c1E_im]
  show ratR.add (ratR.mul ratR.one (X 0 1).2) (ratR.mul ratR.zero (X 1 1).2) = _; lib_ring
theorem c1v4 (X : LM) : c1 (sX X) 4 = (X 1 0).1 := by
  show coefT 1 (expT 2 X 1 1 0).1 = _; rw [c1E_re]
  show ratR.add (ratR.mul ratR.zero (X 0 0).1) (ratR.mul ratR.one (X 1 0).1) = _; lib_ring
theorem c1v5 (X : LM) : c1 (sX X) 5 = (X 1 0).2 := by
  show coefT 1 (expT 2 X 1 1 0).2 = _; rw [c1E_im]
  show ratR.add (ratR.mul ratR.zero (X 0 0).2) (ratR.mul ratR.one (X 1 0).2) = _; lib_ring
theorem c1v6 (X : LM) : c1 (sX X) 6 = (X 1 1).1 := by
  show coefT 1 (expT 2 X 1 1 1).1 = _; rw [c1E_re]
  show ratR.add (ratR.mul ratR.zero (X 0 1).1) (ratR.mul ratR.one (X 1 1).1) = _; lib_ring
theorem c1v7 (X : LM) : c1 (sX X) 7 = (X 1 1).2 := by
  show coefT 1 (expT 2 X 1 1 1).2 = _; rw [c1E_im]
  show ratR.add (ratR.mul ratR.zero (X 0 1).2) (ratR.mul ratR.one (X 1 1).2) = _; lib_ring

/-! ## the derivative at the identity as a linear form in the direction variables 8 .. 15 -/

/-- base variables (v < 8) to the identity matrix, direction variables kept -/
def sig8 (v : Nat) : MP := cond (Nat.blt v 8) (mpC (idv v)) (mpV v)

theorem evMono_congr (ρ1 ρ2 : Nat → Q) (h : ∀ v, ρ1 v = ρ2 v) : ∀ m, evMono ρ1 m = evMono ρ2 m
  | [] => rfl
  | v :: m => by
    show ratR.mul (ρ1 v) (evMono ρ1 m) = ratR.mul (ρ2 v) (evMono ρ2 m)
    rw [h v, evMono_congr ρ1 ρ2 h m]

theorem evP_congr (ρ1 ρ2 : Nat → Q) (h : ∀ v, ρ1 v = ρ2 v) : ∀ p, evP ρ1 p = evP ρ2 p
  | [] => rfl
  | (c, m) :: r => by
    show ratR.add (ratR.mul c (evMono ρ1 m)) (evP ρ1 r) = ratR.add (ratR.mul c (evMono ρ2 m)) (evP ρ2 r)
    rw [evMono_congr ρ1 ρ2 h m, evP_congr ρ1 ρ2 h r]

theorem dual_split (X : LM) (v : Nat) : dualV 8 (sX X) v = evP (dualV 8 (sX X)) (sig8 v) := by
  cases hb : Nat.blt v 8 with
  | true =>
    show _ = evP _ (cond (Nat.blt v 8) (mpC (idv v)) (mpV v))
    rw [hb]
    show _ = evP (dualV 8 (sX X)) (mpC (idv v))
    rw [evP_C, dualV_lo 8 _ v hb, c0_id X v hb]
  | false =>
    show _ = evP _ (cond (Nat.blt v 8) (mpC (idv v)) (mpV v))
    rw [hb]
    show _ = evP (dualV 8 (sX X)) (mpV v)
    rw [evP_V]

/-- the t^1 coefficient of f(I + tX): the derivative of f at I, a polynomial in the direction variables -/
theorem t1_key (X : LM) (f : MP) (hf : AllBelow 8 f) :
    coefT 1 (atM 2 (expT 2 X 1) f) = evP (dualV 8 (sX X)) (subst sig8 (deriv 8 f)) := by
  show coefT 1 (subst (sX X) f) = _
  rw [c1_subst, ← deriv_ok 8 (sX X) f hf, evP_subst]
  exact evP_congr _ _ (dual_split X) _

def belowB (B : Nat) : List Nat → Bool
  | [] => true
  | v :: m => Nat.blt v B && belowB B m

def allBelowB (B : Nat) : MP → Bool
  | [] => true
  | (_, m) :: r => belowB B m && allBelowB B r

theorem belowB_ok (B : Nat) : ∀ m, belowB B m = true → Below B m
  | [], _ => fun _ hv => nomatch hv
  | v :: m, h => by
    have h' : (Nat.blt v B && belowB B m) = true := h
    cases hv : Nat.blt v B with
    | false => rw [hv] at h'; exact Bool.noConfusion h'
    | true =>
      rw [hv] at h'
      intro w hw
      cases hw with
      | head => exact hv
      | tail _ hw' => exact belowB_ok B m h' w hw'

theorem allBelowB_ok (B : Nat) : ∀ p, allBelowB B p = true → AllBelow B p
  | [], _ => fun _ ht => nomatch ht
  | (c, m) :: r, h => by
    have h' : (belowB B m && allBelowB B r) = true := h
    cases hm : belowB B m with
    | false => rw [hm] at h'; exact Bool.noConfusion h'
    | true =>
      rw [hm] at h'
      intro t ht
      cases ht with
      | head => exact belowB_ok B m hm
      | tail _ ht' => exact allBelowB_ok B r h' t ht'

/-- the n-th element (empty polynomial past the end); a recursion of its own instead of List.getD, whose
    definition brings in propext -/
def nthL : List MP → Nat → MP
  | [] => fun _ => []
  | x :: l => fun n => match n with
    | 0 => x
    | m + 1 => nthL l m

theorem nth_mem (l : List MP) : ∀ i, Nat.blt i l.length = true → nthL l i ∈ l := by
  induction l with
  | nil => intro i h; exact Bool.noConfusion h
  | cons a l ih =>
    intro i h
    cases i with
    | zero => exact List.Mem.head _
    | succ i => exact List.Mem.tail _ (ih i h)

/-- the derivatives at I of the ten equations of SU2.all (unitarity entries (0,0), (0,1), (1,0), (1,1), real and
    imaginary part, then det - 1), variable 8 + v = direction of variable v (checked by tan_su2.py) -/
def LIN : List MP :=
  [[(qN 2, [8])], [], [(oneQ, [10]), (oneQ, [12])], [(oneQ, [11]), (negQ oneQ, [13])],
   [(oneQ, [10]), (oneQ, [12])], [(negQ oneQ, [11]), (oneQ, [13])], [(qN 2, [14])], [],
   [(oneQ, [8]), (oneQ, [14])], [(oneQ, [9]), (oneQ, [15])]]

theorem lin_k (X : LM) (k : Nat) (hk1 : allBelowB 8 (nthL SU2.all k) = true)
    (hk2 : check (subst sig8 (deriv 8 (nthL SU2.all k))) (nthL LIN k) = true) :
    coefT 1 (atM 2 (expT 2 X 1) (nthL SU2.all k)) = evP (dualV 8 (sX X)) (nthL LIN k) := by
  exact (t1_key X _ (allBelowB_ok 8 _ hk1)).trans (Norm.sound _ _ hk2 (dualV 8 (sX X)))

theorem evP1 (ρ : Nat → Q) (c : Q) (w : Nat) : evP ρ [(c, [w])] = ratR.mul c (ρ w) := by
  show ratR.add (ratR.mul c (ratR.mul (ρ w) ratR.one)) ratR.zero = _; lib_ring

theorem evP2 (ρ : Nat → Q) (c1 : Q) (w1 : Nat) (c2 : Q) (w2 : Nat) :
    evP ρ [(c1, [w1]), (c2, [w2])] = ratR.add (ratR.mul c1 (ρ w1)) (ratR.mul c2 (ρ w2)) := by
  show ratR.add (ratR.mul c1 (ratR.mul (ρ w1) ratR.one))
    (ratR.add (ratR.mul c2 (ratR.mul (ρ w2) ratR.one)) ratR.zero) = _; lib_ring

/-! ## the ten derivatives -/

abbrev D1 (X : LM) (k : Nat) : Q := coefT 1 (atM 2 (expT 2 X 1) (nthL SU2.all k))

theorem d0 (X : LM) : D1 X 0 = ratR.mul (qN 2) (X 0 0).1 := by
  have e := (lin_k X 0 (by decide +kernel) (by decide +kernel)).trans (evP1 (dualV 8 (sX X)) (qN 2) 8)
  rw [show D1 X 0 = _ from e, dualV_hi 8 (sX X) 0, c1v0]

theorem d1 (X : LM) : D1 X 1 = zeroQ := lin_k X 1 (by decide +kernel) (by decide +kernel)

theorem d2 (X : LM) : D1 X 2 = ratR.add (ratR.mul oneQ (X 0 1).1) (ratR.mul oneQ (X 1 0).1) := by
  have e := (lin_k X 2 (by decide +kernel) (by decide +kernel)).trans
    (evP2 (dualV 8 (sX X)) oneQ 10 oneQ 12)
  rw [show D1 X 2 = _ from e, dualV_hi 8 (sX X) 2, dualV_hi 8 (sX X) 4, c1v2, c1v4]

theorem d3 (X : LM) : D1 X 3 = ratR.add (ratR.mul oneQ (X 0 1).2) (ratR.mul (negQ oneQ) (X 1 0).2) := by
  have e := (lin_k X 3 (by decide +kernel) (by decide +kernel)).trans
    (evP2 (dualV 8 (sX X)) oneQ 11 (negQ oneQ) 13)
  rw [show D1 X 3 = _ from e, dualV_hi 8 (sX X) 3, dualV_hi 8 (sX X) 5, c1v3, c1v5]

theorem d4 (X : LM) : D1 X 4 = ratR.add (ratR.mul oneQ (X 0 1).1) (ratR.mul oneQ (X 1 0).1) := by
  have e := (lin_k X 4 (by decide +kernel) (by decide +kernel)).trans
    (evP2 (dualV 8 (sX X)) oneQ 10 oneQ 12)
  rw [show D1 X 4 = _ from e, dualV_hi 8 (sX X) 2, dualV_hi 8 (sX X) 4, c1v2, c1v4]

theorem d5 (X : LM) : D1 X 5 = ratR.add (ratR.mul (negQ oneQ) (X 0 1).2) (ratR.mul oneQ (X 1 0).2) := by
  have e := (lin_k X 5 (by decide +kernel) (by decide +kernel)).trans
    (evP2 (dualV 8 (sX X)) (negQ oneQ) 11 oneQ 13)
  rw [show D1 X 5 = _ from e, dualV_hi 8 (sX X) 3, dualV_hi 8 (sX X) 5, c1v3, c1v5]

theorem d6 (X : LM) : D1 X 6 = ratR.mul (qN 2) (X 1 1).1 := by
  have e := (lin_k X 6 (by decide +kernel) (by decide +kernel)).trans (evP1 (dualV 8 (sX X)) (qN 2) 14)
  rw [show D1 X 6 = _ from e, dualV_hi 8 (sX X) 6, c1v6]

theorem d7 (X : LM) : D1 X 7 = zeroQ := lin_k X 7 (by decide +kernel) (by decide +kernel)

theorem d8 (X : LM) : D1 X 8 = ratR.add (ratR.mul oneQ (X 0 0).1) (ratR.mul oneQ (X 1 1).1) := by
  have e := (lin_k X 8 (by decide +kernel) (by decide +kernel)).trans
    (evP2 (dualV 8 (sX X)) oneQ 8 oneQ 14)
  rw [show D1 X 8 = _ from e, dualV_hi 8 (sX X) 0, dualV_hi 8 (sX X) 6, c1v0, c1v6]

theorem d9 (X : LM) : D1 X 9 = ratR.add (ratR.mul oneQ (X 0 0).2) (ratR.mul oneQ (X 1 1).2) := by
  have e := (lin_k X 9 (by decide +kernel) (by decide +kernel)).trans
    (evP2 (dualV 8 (sX X)) oneQ 9 oneQ 15)
  rw [show D1 X 9 = _ from e, dualV_hi 8 (sX X) 1, dualV_hi 8 (sX X) 7, c1v1, c1v7]

/-! ## the characterisation -/

theorem two_zero (a : Q) (h : a = negQ a) : ratR.mul (qN 2) a = ratR.zero := by
  have e : qN 2 = ratR.add ratR.one ratR.one := rfl
  calc ratR.mul (qN 2) a = ratR.mul (ratR.add ratR.one ratR.one) a := congrArg (fun z => ratR.mul z a) e
    _ = ratR.add a a := by lib_ring
    _ = ratR.add a (ratR.neg a) := congrArg (ratR.add a) h
    _ = ratR.zero := by lib_ring

theorem zero_of_neg (a : Q) (h : a = negQ a) : a = ratR.zero := by
  have h2 : ratR.mul (invQ (qN 2)) (qN 2) = ratR.one := rfl
  calc a = ratR.mul (ratR.mul (invQ (qN 2)) (qN 2)) a := by rw [h2]; lib_ring
    _ = ratR.mul (invQ (qN 2)) (ratR.mul (qN 2) a) := by lib_ring
    _ = ratR.mul (invQ (qN 2)) ratR.zero := by rw [two_zero a h]
    _ = ratR.zero := by lib_ring

theorem l0 : 0 < 2 := Nat.zero_lt_succ 1
theorem l1 : 1 < 2 := Nat.lt_succ_self 1

theorem mem_k (k : Nat) (h : Nat.blt k SU2.all.length = true) : nthL SU2.all k ∈ SU2.all :=
  nth_mem SU2.all k h

/-- **the Lie algebra of SU(2)**: X is in T exactly when X is skew-Hermitian with trace 0 -/
theorem inT_su2 (X : LM) : InT SU2 X ↔ (SkewH 2 X ∧ ratR.add (X 0 0).2 (X 1 1).2 = ratR.zero) := by
  constructor
  · intro hX
    refine ⟨hX.1, ?_⟩
    have h9 : D1 X 9 = zeroQ := hX.2 _ (mem_k 9 (by decide +kernel))
    rw [d9] at h9
    have e : ratR.add (X 0 0).2 (X 1 1).2 = ratR.add (ratR.mul oneQ (X 0 0).2) (ratR.mul oneQ (X 1 1).2) := by
      show ratR.add (X 0 0).2 (X 1 1).2 = ratR.add (ratR.mul ratR.one (X 0 0).2) (ratR.mul ratR.one (X 1 1).2)
      lib_ring
    rw [e]; exact h9
  · intro hX
    have hs := hX.1
    have a00 := zero_of_neg _ (hs 0 0 l0 l0).1
    have a11 := zero_of_neg _ (hs 1 1 l1 l1).1
    have b01 := (hs 0 1 l0 l1).1
    have c01 := (hs 0 1 l0 l1).2
    refine ⟨hs, SU2Mem.allL_mem _ SU2.all ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩⟩
    · show D1 X 0 = zeroQ; rw [d0, a00]; show ratR.mul (qN 2) ratR.zero = ratR.zero; lib_ring
    · exact d1 X
    · show D1 X 2 = zeroQ; rw [d2, b01]; show ratR.add (ratR.mul ratR.one (X 0 1).1)
        (ratR.mul ratR.one (ratR.neg (X 0 1).1)) = ratR.zero; lib_ring
    · show D1 X 3 = zeroQ; rw [d3, c01]; show ratR.add (ratR.mul ratR.one (X 0 1).2)
        (ratR.mul (ratR.neg ratR.one) (X 0 1).2) = ratR.zero; lib_ring
    · show D1 X 4 = zeroQ; rw [d4, b01]; show ratR.add (ratR.mul ratR.one (X 0 1).1)
        (ratR.mul ratR.one (ratR.neg (X 0 1).1)) = ratR.zero; lib_ring
    · show D1 X 5 = zeroQ; rw [d5, c01]; show ratR.add (ratR.mul (ratR.neg ratR.one) (X 0 1).2)
        (ratR.mul ratR.one (X 0 1).2) = ratR.zero; lib_ring
    · show D1 X 6 = zeroQ; rw [d6, a11]; show ratR.mul (qN 2) ratR.zero = ratR.zero; lib_ring
    · exact d7 X
    · show D1 X 8 = zeroQ; rw [d8, a00, a11]
      show ratR.add (ratR.mul ratR.one ratR.zero) (ratR.mul ratR.one ratR.zero) = ratR.zero; lib_ring
    · show D1 X 9 = zeroQ; rw [d9]
      have e : ratR.add (ratR.mul oneQ (X 0 0).2) (ratR.mul oneQ (X 1 1).2) = ratR.add (X 0 0).2 (X 1 1).2 := by
        show ratR.add (ratR.mul ratR.one (X 0 0).2) (ratR.mul ratR.one (X 1 1).2) = _; lib_ring
      rw [e]; exact hX.2

end Open.YangMillsC.TanSU2

#print axioms Open.YangMillsC.TanSU2.expT_re
#print axioms Open.YangMillsC.TanSU2.expT_im
#print axioms Open.YangMillsC.TanSU2.coef0_two
#print axioms Open.YangMillsC.TanSU2.coef1_two
#print axioms Open.YangMillsC.TanSU2.inv0
#print axioms Open.YangMillsC.TanSU2.inv1
#print axioms Open.YangMillsC.TanSU2.qdiv0
#print axioms Open.YangMillsC.TanSU2.qdiv1
#print axioms Open.YangMillsC.TanSU2.lp1_re
#print axioms Open.YangMillsC.TanSU2.lp1_im
#print axioms Open.YangMillsC.TanSU2.c0E_re
#print axioms Open.YangMillsC.TanSU2.c0E_im
#print axioms Open.YangMillsC.TanSU2.c1E_re
#print axioms Open.YangMillsC.TanSU2.c1E_im
#print axioms Open.YangMillsC.TanSU2.c0_id
#print axioms Open.YangMillsC.TanSU2.c1v0
#print axioms Open.YangMillsC.TanSU2.c1v1
#print axioms Open.YangMillsC.TanSU2.c1v2
#print axioms Open.YangMillsC.TanSU2.c1v3
#print axioms Open.YangMillsC.TanSU2.c1v4
#print axioms Open.YangMillsC.TanSU2.c1v5
#print axioms Open.YangMillsC.TanSU2.c1v6
#print axioms Open.YangMillsC.TanSU2.c1v7
#print axioms Open.YangMillsC.TanSU2.evMono_congr
#print axioms Open.YangMillsC.TanSU2.evP_congr
#print axioms Open.YangMillsC.TanSU2.dual_split
#print axioms Open.YangMillsC.TanSU2.t1_key
#print axioms Open.YangMillsC.TanSU2.belowB_ok
#print axioms Open.YangMillsC.TanSU2.allBelowB_ok
#print axioms Open.YangMillsC.TanSU2.lin_k
#print axioms Open.YangMillsC.TanSU2.evP1
#print axioms Open.YangMillsC.TanSU2.evP2
#print axioms Open.YangMillsC.TanSU2.d0
#print axioms Open.YangMillsC.TanSU2.d1
#print axioms Open.YangMillsC.TanSU2.d2
#print axioms Open.YangMillsC.TanSU2.d3
#print axioms Open.YangMillsC.TanSU2.d4
#print axioms Open.YangMillsC.TanSU2.d5
#print axioms Open.YangMillsC.TanSU2.d6
#print axioms Open.YangMillsC.TanSU2.d7
#print axioms Open.YangMillsC.TanSU2.d8
#print axioms Open.YangMillsC.TanSU2.d9
#print axioms Open.YangMillsC.TanSU2.two_zero
#print axioms Open.YangMillsC.TanSU2.zero_of_neg
#print axioms Open.YangMillsC.TanSU2.l0
#print axioms Open.YangMillsC.TanSU2.l1
#print axioms Open.YangMillsC.TanSU2.nth_mem
#print axioms Open.YangMillsC.TanSU2.mem_k
#print axioms Open.YangMillsC.TanSU2.inT_su2
