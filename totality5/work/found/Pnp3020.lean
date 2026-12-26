/-
  T330 piece 3020. found/Pnp3020 -- cell 3, step C3-7 (s3, TL6w): the value bound of the table program is a fixed
  polynomial in one size parameter N.
  dbl K m = 2^K m (dbl_eq) and K < 2^K (lt_pow). If 2^K, Lc, M' and B are at most N, every summand of Wt Lc K M' B is at
  most the same summand with N (or N*N) in place of its arguments (wt_le); the result WtN N is pe QW N for one fixed
  polynomial expression QW (wtN_pe). So Wt Lc K M' B <= pe QW N (wt_pe), and with Pnp3019 the step count of the table
  program is at most a fixed polynomial in N (cst_tableN).
    * e1, e2, dbl_eq, lt_pow, cLp, cPp, cLLp, cPPp, WtN, QW, wtN_pe, wt_le, wt_pe, cst_tableN.
  CIC dependence: none.
-/
import found.Pnp3019
namespace Found.Pnp3020
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3 (PE pe comp)
open Found.Pnp2971 (cst)
open Found.Pnp2995 (pow_succ2)
open Found.Pnp2997 (tableT)
open Found.Pnp3001 (VB)
open Found.Pnp3005 (cL)
open Found.Pnp3006 (cP)
open Found.Pnp3007 (allBB cLL)
open Found.Pnp3008 (cPP)
open Found.Pnp3009 (dbl cL_mono cP_mono cLL_mono cPP_mono)
open Found.Pnp3012 (pw_mono)
open Found.Pnp3013 (cB)
open Found.Pnp3017 (Wt)
open Found.Pnp3019 (cpe cst_table)

theorem e1 (m : Nat) : m = 1 * m := by lib_nat
theorem e2 (a m : Nat) : a * m + a * m = (a + a) * m := by lib_nat

theorem dbl_eq (m : Nat) : forall K : Nat, dbl K m = 2 ^ K * m
  | 0 => e1 m
  | K + 1 => by
    show dbl K m + dbl K m = 2 ^ (K + 1) * m
    rw [dbl_eq m K, pow_succ2]
    exact e2 _ _

theorem lt_pow : forall K : Nat, K < 2 ^ K
  | 0 => Nat.le_refl 1
  | K + 1 => by
    rw [pow_succ2]
    exact Nat.add_lt_add_of_lt_of_le (lt_pow K) (pw_mono (Nat.zero_le K))

def cLp (m n : PE) : PE := .add (.mul n (.add (.add (.add (.mul (.c 6) m) (.c 2)) (.add (.mul (.c 6) m) (.c 2))) (.c 2))) (.c 2)
def cPp (m n : PE) : PE := .add (.add (.add (cLp m n) (cLp m n)) (.c 2)) (cLp m n)
def cLLp (m b k : PE) : PE := .add (.mul k (.add (.add (cLp m b) (cLp m b)) (.c 2))) (.c 2)
def cPPp (m b k : PE) : PE := .add (.add (.add (cLLp m b k) (cLLp m b k)) (.c 2)) (cLLp m b k)

/-- the value bound with every argument replaced by N or N*N. -/
def WtN (N : Nat) : Nat :=
  8 + ((6 * N + 2) + (N * (8 + 8 + 2) + 2 + (cL 1 N + (cP N N + ((6 * N + 2) + (cL N N + (cPP (N * N) (N * N) N
    + (cP (N * N) (N * N) + (6 * (N * N) + 2)))))))))

def QW : PE :=
  .add (.c 8) (.add (.add (.mul (.c 6) .x) (.c 2)) (.add (.add (.mul .x (.c (8 + 8 + 2))) (.c 2)) (.add (cLp (.c 1) .x)
    (.add (cPp .x .x) (.add (.add (.mul (.c 6) .x) (.c 2)) (.add (cLp .x .x) (.add (cPPp (.mul .x .x) (.mul .x .x) .x)
    (.add (cPp (.mul .x .x) (.mul .x .x)) (.add (.mul (.c 6) (.mul .x .x)) (.c 2))))))))))

theorem wtN_pe (N : Nat) : pe QW N = WtN N := rfl

theorem wt_le (Lc K M' B N : Nat) (h2 : 2 ^ K <= N) (hL : Lc <= N) (hM : M' <= N) (hB : B <= N) : Wt Lc K M' B <= WtN N := by
  have hK : K <= N := Nat.le_trans (Nat.le_of_lt (lt_pow K)) h2
  have hN1 : 1 <= N := Nat.le_trans (pw_mono (Nat.zero_le K)) h2
  have hd1 : dbl K Lc <= N * N := Nat.le_trans (Nat.le_of_eq (dbl_eq Lc K)) (Nat.mul_le_mul h2 hL)
  have hd2 : dbl K 1 <= N * N := Nat.le_trans (Nat.le_of_eq (dbl_eq 1 K)) (Nat.mul_le_mul h2 hN1)
  have h6 : forall a b : Nat, a <= b -> 6 * a + 2 <= 6 * b + 2 := fun a b h => Nat.add_le_add_right (Nat.mul_le_mul_left 6 h) 2
  exact Nat.add_le_add_left (Nat.add_le_add (h6 _ _ hM) (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right _ hK) 2)
    (Nat.add_le_add (cL_mono 1 1 _ _ (Nat.le_refl 1) h2) (Nat.add_le_add (cP_mono _ _ _ _ hL h2)
    (Nat.add_le_add (h6 _ _ hL) (Nat.add_le_add (cL_mono _ _ _ _ hM hB) (Nat.add_le_add (cPP_mono _ _ _ _ _ _ hd1 hd2 h2)
    (Nat.add_le_add (cP_mono _ _ _ _ hd1 hd2) (h6 _ _ hd1))))))))) 8

theorem wt_pe (Lc K M' B N : Nat) (h2 : 2 ^ K <= N) (hL : Lc <= N) (hM : M' <= N) (hB : B <= N) : Wt Lc K M' B <= pe QW N :=
  Nat.le_trans (wt_le Lc K M' B N h2 hL hM hB) (Nat.le_of_eq (wtN_pe N).symm)

/-- **the step count of the table program is a fixed polynomial in N.** -/
theorem cst_tableN {G : List Ty} (Lc K M' B N : Nat) (hKM' : K <= M') (h2 : 2 ^ K <= N) (hL : Lc <= N) (hM : M' <= N) (hB : B <= N)
    (L : Tm G (.list (.list .nat))) (k : Tm G .nat) (r : Env G)
    (hLV : VB (Wt Lc K M' B) L r) (hkV : VB (Wt Lc K M' B) k r) (hk : den k r = K)
    (hLB : allBB M' B (den L r)) (hLn : (den L r).length <= Lc) :
    cst (tableT L k) r <= pe (comp (cpe (tableT L k)) QW) N :=
  cst_table Lc K M' B hKM' L k r hLV hkV hk hLB hLn QW N (wt_pe Lc K M' B N h2 hL hM hB)

end Found.Pnp3020

#print axioms Found.Pnp3020.e1
#print axioms Found.Pnp3020.e2
#print axioms Found.Pnp3020.dbl_eq
#print axioms Found.Pnp3020.lt_pow
#print axioms Found.Pnp3020.wtN_pe
#print axioms Found.Pnp3020.wt_le
#print axioms Found.Pnp3020.wt_pe
#print axioms Found.Pnp3020.cst_tableN
