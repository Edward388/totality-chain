/-
  T330 piece 1200. found/Pnp1200 -- the run of the simulator with the pre-check, apart from the
  pre-check itself, is at most Z^28 (T' + 1) (route (a)-2, PNP_MAP note 91 progress 15, step (s4b):
  zc_total of Pnp1199 with the real quantities of Pnp1197: S = sumF P, p = |P|, Z = p + S + 2, the
  header fields w, K, a, c at most S, and each derived quantity (costP, S0of, cbOf, cP, cOk, qK, cF,
  SB2, MT, FuT, rgB, SxT, UT) bounded by its definition, by the bounds of Pnp1171 and Pnp1178, or by
  the linear forms fullP_eq and univP_eq of Pnp1160).

  Zn, a_le, c_le, s_le, p_le, bz, tq, run_le.
    * a_le, c_le, s_le, p_le, bz, tq; run_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1197
import found.Pnp1199
import found.Pnp1171
import found.Pnp1178
import found.Pnp1160

namespace Found.Pnp1200

set_option autoImplicit false

open Found.Pnp774 (IIns)
open Found.Pnp843 (costF sumA)
open Found.Pnp847 (costP)
open Found.Pnp1174 (sumF)
open Found.Pnp1179 (pw)
open Found.Pnp1193 (nf SB2)
open Found.Pnp1197 (PfT cfT MT cbT FuT SxT UT)

/-- The base of the pre-check. -/
def Zn (w K a c : Nat) (P' : List IIns) : Nat := (nf w K a c P').length + sumF (nf w K a c P') + 2

theorem a_le (w K a c : Nat) (P' : List IIns) : a <= sumF (nf w K a c P') := by
  show a <= sumF P' + (((((0 + 2) + 2) + 2) + c) + a) + (((((0 + 1) + 1) + 1) + K) + w)
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_left a _) (Nat.le_add_left _ _)) (Nat.le_add_right _ _)

theorem c_le (w K a c : Nat) (P' : List IIns) : c <= sumF (nf w K a c P') := by
  show c <= sumF P' + (((((0 + 2) + 2) + 2) + c) + a) + (((((0 + 1) + 1) + 1) + K) + w)
  exact Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_left c _) (Nat.le_add_right _ a)) (Nat.le_add_left _ _))
    (Nat.le_add_right _ _)

theorem s_le (p S : Nat) : S <= p + S + 2 := Nat.le_trans (Nat.le_add_left S p) (Nat.le_add_right _ 2)

theorem p_le (p S : Nat) : p <= p + S + 2 := Nat.le_trans (Nat.le_add_right p S) (Nat.le_add_right _ 2)

theorem bz (v Z : Nat) (h : v <= Z) : v <= 1 * pw Z 1 := by
  show v <= 1 * (Z * 1)
  rw [Nat.one_mul, Nat.mul_one]
  exact h

theorem tq (Z T : Nat) : T <= 1 * pw Z 0 * (T + 1) := by
  show T <= 1 * 1 * (T + 1)
  rw [Nat.one_mul]
  first
  | exact Nat.le_succ T
  | (rw [Nat.one_mul]; exact Nat.le_succ T)

theorem run_le (w K a c : Nat) (P' : List IIns) (T' : Nat) :
    1 + SB2 w K a c (nf w K a c P') (T' + 1) + UT w K a c P' T' + (MT w K a c P' T' + UT w K a c P' T' + 3) <=
      pw (Zn w K a c P') 28 * (T' + 1) :=
  let P := nf w K a c P'
  let N := P.length + costP P
  let S0 := Found.Pnp1167.S0of P
  have hS : sumF P <= Zn w K a c P' := s_le _ _
  Found.Pnp1199.zc_total (Zn w K a c P') (T' + 1) (sumF P) P.length w K a c T' (costP P) N S0
    (Found.Pnp1018.cRE S0 S0 K) (Found.Pnp1171.cRestB S0 N K) (Found.Pnp1171.tB S0 w N K) (cbT w K a c P')
    (Found.Pnp1143.cP w) (Found.Pnp1148.cOk P w) (Found.Pnp1072.kBK N) (Found.Pnp1072.bBK N) (Found.Pnp1072.jK P)
    (Found.Pnp1072.qK P w) (cfT w T') (Found.Pnp1037.cF w (cfT w T')) (costF [w, K, 1, 1, 1]) (costF [a, c, 2, 2, 2])
    (SB2 w K a c P (T' + 1)) (MT w K a c P' T') (FuT w K a c P' T') (Found.Pnp1095.rgB (MT w K a c P' T') (FuT w K a c P' T') K)
    (SxT w K a c P' T') (UT w K a c P' T')
    (1 + SB2 w K a c P (T' + 1) + UT w K a c P' T' + (MT w K a c P' T' + UT w K a c P' T' + 3))
    (Nat.le_add_left 2 _) (Nat.le_trans (Nat.le_succ 1) (Nat.le_add_left 2 _)) (Nat.succ_le_succ (Nat.zero_le T'))
    (bz _ _ hS) (bz _ _ (p_le _ _)) (bz _ _ (Nat.le_trans (Found.Pnp1178.w_le w K a c P') hS))
    (bz _ _ (Nat.le_trans (Found.Pnp1178.K_le w K a c P') hS)) (bz _ _ (Nat.le_trans (a_le w K a c P') hS))
    (bz _ _ (Nat.le_trans (c_le w K a c P') hS)) (tq _ T')
    (Found.Pnp1178.costP_sum P) (Nat.le_refl _) (Found.Pnp1171.S0of_le P) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    (Found.Pnp1171.cbOf_le P w K S0) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_of_eq (Found.Pnp1160.fullP_eq P T' w (cfT w T') (MT w K a c P' T') 0)) (Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_of_eq (Found.Pnp1160.univP_eq P T' w (cfT w T') 0 (MT w K a c P' T') K (cbT w K a c P') (SxT w K a c P' T')))
    (Nat.le_refl _)

end Found.Pnp1200

#print axioms Found.Pnp1200.a_le
#print axioms Found.Pnp1200.c_le
#print axioms Found.Pnp1200.s_le
#print axioms Found.Pnp1200.p_le
#print axioms Found.Pnp1200.bz
#print axioms Found.Pnp1200.tq
#print axioms Found.Pnp1200.run_le
