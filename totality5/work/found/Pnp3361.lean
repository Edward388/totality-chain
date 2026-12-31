/-
  T330 piece 3361. found/Pnp3361 -- chain 3, step 18t-11h-20f: choosing the widths of window 4's decider.
  dec_satDecQ (Pnp3295) needs a bound Bm on the moduli (AllLe), and word widths w + 1 + k1 with Bm Bm, Bm + Bm,
  S + 2 Bm + 1 and |L| pw2 n' all below 2^(w+1+k1) (resp. 2^(w+1)). Take Bm the sum of the moduli (all_le_sum),
  k1 = 0 and w = Q, the sum of these quantities: since Q < 2^Q <= 2^(Q+1) (lt_pow2 of Pnp2549, pow_le_succ of Pnp2934), every
  condition holds (params_ok). In the TL model numbers are unary, so the width Q costs a polynomial in the values that
  the front term already computes.
    * sumL, all_le_mono, all_le_sum, Qp, lt_Q, params_ok.
  CIC dependence: none.
-/
import found.Pnp2936
import found.Pnp2549
import found.Pnp2893
import found.Pnp2934
import lib.Semi
namespace Found.Pnp3361
set_option autoImplicit false
open Found.Pnp2936 (AllLe)

/-- the sum of a list. -/
def sumL : List Nat -> Nat
  | [] => 0
  | M :: Ms => M + sumL Ms

theorem all_le_mono (B B' : Nat) (h : B <= B') : forall l : List Nat, AllLe B l -> AllLe B' l
  | [], _ => True.intro
  | _ :: l, hl => And.intro (Nat.le_trans hl.1 h) (all_le_mono B B' h l hl.2)

theorem all_le_sum : forall l : List Nat, AllLe (sumL l) l
  | [] => True.intro
  | M :: Ms => And.intro (Nat.le_add_right M (sumL Ms))
      (all_le_mono (sumL Ms) (M + sumL Ms) (Nat.le_add_left (sumL Ms) M) Ms (all_le_sum Ms))

/-- the width. -/
def Qp (Bm S Lt P : Nat) : Nat := (Bm * Bm + (Bm + Bm)) + ((S + 2 * Bm + 1) + Lt * P)

theorem lt_Q (a Q : Nat) (h : a <= Q) : a < 2 ^ (Q + 1 + 0) :=
  Nat.lt_of_le_of_lt h (Nat.lt_of_lt_of_le (Found.Pnp2549.lt_pow2 Q) (Found.Pnp2934.pow_le_succ Q))

/-- **the choice Bm = sum of the moduli, k1 = 0, w = Qp satisfies the width conditions of dec_satDecQ.** -/
theorem params_ok (Ms : List Nat) (S Lt n' : Nat) :
    AllLe (sumL Ms) Ms /\
    sumL Ms * sumL Ms < 2 ^ (Qp (sumL Ms) S Lt (Found.Pnp2893.pw2 n') + 1 + 0) /\
    sumL Ms + sumL Ms <= 2 ^ (Qp (sumL Ms) S Lt (Found.Pnp2893.pw2 n') + 1 + 0) /\
    S + 2 * sumL Ms + 1 < 2 ^ (Qp (sumL Ms) S Lt (Found.Pnp2893.pw2 n') + 1 + 0) /\
    Lt * Found.Pnp2893.pw2 n' < 2 ^ (Qp (sumL Ms) S Lt (Found.Pnp2893.pw2 n') + 1) := by
  have h0 := all_le_sum Ms
  generalize sumL Ms = B at *
  have a1 : B * B <= Qp B S Lt (Found.Pnp2893.pw2 n') := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have a2 : B + B <= Qp B S Lt (Found.Pnp2893.pw2 n') := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have a3 : S + 2 * B + 1 <= Qp B S Lt (Found.Pnp2893.pw2 n') := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have a4 : Lt * Found.Pnp2893.pw2 n' <= Qp B S Lt (Found.Pnp2893.pw2 n') := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)
  exact And.intro h0 (And.intro (lt_Q _ _ a1) (And.intro (Nat.le_of_lt (lt_Q _ _ a2))
    (And.intro (lt_Q _ _ a3) (lt_Q _ _ a4))))

end Found.Pnp3361

#print axioms Found.Pnp3361.all_le_mono
#print axioms Found.Pnp3361.all_le_sum
#print axioms Found.Pnp3361.lt_Q
#print axioms Found.Pnp3361.params_ok
