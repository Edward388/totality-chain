/-
  T330 piece 2290. found/Pnp2290 -- decision within a time bound given as a function (M5 route (b), step 1).

  DecRMT D T L is DecRM with the polynomial bound pe e replaced by any time bound T : Nat -> Nat; with T = pe e it is
  DecRM itself (decRM_T). A decision within T is a decision within every larger bound (decT_mono). InPrmT T L and
  InNPrmT T b L are the deterministic and nondeterministic classes for the time bound T (the certificate bound b
  stays a function too). lg n is the number of halvings of n down to 1 (hv halves by structural recursion), by fuel recursion (lgF), and the
  quasi-polynomial bound qpT c a n = (a + 1) * 2^((lg n + 1)^c). InNQPrm L: L is decided nondeterministically
  within some qpT c a with a certificate bound b below some qpT c' a'. Every NP_RM language is in this class once
  polynomials are below quasi-polynomials (np_nqp, from a hypothesis pe e n <= qpT c a n that the next piece proves).
    * DecRMT, decRM_T, decT_mono, InPrmT, InNPrmT, hv, lgF, lg, qpT, InNQPrm, np_nqp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2289

namespace Found.Pnp2290

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins)
open Found.Owf4 (DecRM InPrm InNPrm outBit)
open Found.Pnp20 (Cfg)
open Found.Pnp21 (Runs)
open Found.Pnp68 (Inside)
open Found.Pnp59 (inpR)

/-- Decision within the time bound T (a function of the input length). -/
def DecRMT (D : List Ins) (T : Nat -> Nat) (L : List Bool -> Bool) : Prop :=
  forall x, Exists fun N => Exists fun y => N <= T x.length /\ Runs D N 0 (inpR x) D.length y /\
    Inside D N (Cfg.mk 0 (inpR x)) /\ outBit (y 16) = L x

theorem decRM_T (D : List Ins) (e : PE) (L : List Bool -> Bool) : Iff (DecRM D e L) (DecRMT D (pe e) L) := Iff.rfl

theorem decT_mono (D : List Ins) (T T' : Nat -> Nat) (L : List Bool -> Bool) (hT : forall n, T n <= T' n)
    (h : DecRMT D T L) : DecRMT D T' L := fun x =>
  match h x with
  | Exists.intro N (Exists.intro y hy) => Exists.intro N (Exists.intro y (And.intro (Nat.le_trans hy.1 (hT x.length)) hy.2))

def InPrmT (T : Nat -> Nat) (L : List Bool -> Bool) : Prop := Exists fun D => DecRMT D T L

def InNPrmT (T b : Nat -> Nat) (L : List Bool -> Bool) : Prop :=
  Exists fun V : List Bool -> Bool => InPrmT T V /\
    forall x, L x = true <-> Exists fun w : List Bool => w.length <= b x.length /\ V (Found.Pnp4.enc x w) = true

/-- Half of n rounded down, by structural recursion (no division). -/
def hv : Nat -> Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => hv n + 1

/-- Halvings of n down to 1, with fuel. -/
def lgF : Nat -> Nat -> Nat
  | 0, _ => 0
  | k + 1, n => match Nat.ble n 1 with
    | true => 0
    | false => lgF k (hv n) + 1

def lg (n : Nat) : Nat := lgF n n

/-- The quasi-polynomial bound (a + 1) * 2^((lg n + 1)^c). -/
def qpT (c a : Nat) (n : Nat) : Nat := (a + 1) * pow2 ((lg n + 1) ^ c)

/-- Nondeterministic quasi-polynomial time: time qpT c a, certificate bound b below some qpT c' a'. -/
def InNQPrm (L : List Bool -> Bool) : Prop :=
  Exists fun c => Exists fun a => Exists fun b : Nat -> Nat => Exists fun c' => Exists fun a' =>
    (forall n, b n <= qpT c' a' n) /\ InNPrmT (qpT c a) b L

/-- NP_RM inside the quasi-polynomial class, given that every polynomial is below some quasi-polynomial bound. -/
theorem np_nqp (hq : forall e : PE, Exists fun c => Exists fun a => forall n, pe e n <= qpT c a n)
    (L : List Bool -> Bool) (h : InNPrm L) : InNQPrm L :=
  match h with
  | Exists.intro V (Exists.intro b (And.intro (Exists.intro D (Exists.intro e hD)) hL)) =>
    match hq e, hq b with
    | Exists.intro c (Exists.intro a he), Exists.intro c' (Exists.intro a' hb) =>
      Exists.intro c (Exists.intro a (Exists.intro (pe b) (Exists.intro c' (Exists.intro a' (And.intro hb
        (Exists.intro V (And.intro (Exists.intro D (decT_mono D (pe e) (qpT c a) V he hD)) hL)))))))

end Found.Pnp2290

#print axioms Found.Pnp2290.DecRMT
#print axioms Found.Pnp2290.decRM_T
#print axioms Found.Pnp2290.decT_mono
#print axioms Found.Pnp2290.InPrmT
#print axioms Found.Pnp2290.InNPrmT
#print axioms Found.Pnp2290.hv
#print axioms Found.Pnp2290.lgF
#print axioms Found.Pnp2290.lg
#print axioms Found.Pnp2290.qpT
#print axioms Found.Pnp2290.InNQPrm
#print axioms Found.Pnp2290.np_nqp
