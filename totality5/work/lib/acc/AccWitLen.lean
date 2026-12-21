/-
  lib/acc/AccWitLen.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: on well-formed L′ inputs the
  witness length fits (window 5 question, 2026-12-20 00:36 PST). The field natI N alone has length 2N + 2, so
  N < |preT t N B … ++ jb| (lt_len_preT); with the advice bound (|A| + 1) 2^m ≤ N of adv_clamp / easy_tab_szc,
  2^m ≤ |preT t N B … ++ jb| (wl_fits), hence Nat.ble (2^m) |u| = true (wl_ble).
    lt_len_preT, wl_fits, wl_ble
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEasyL

namespace LibAccWitLen
open LibAccLEnc LibAccLEncT LibAccEncW LibAccEncLenA

theorem lt_len_preT (t N B : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (tg : List Bool) (K : Nat) (A : List Nat)
    (bs jb : List Bool) : N < (preT t N B ta tm i0 i1 tg K A bs ++ jb).length := by
  unfold preT
  simp only [len_app, len_natI, len_itemP]
  generalize (tabI ta).length = a; generalize (tabI tm).length = b; generalize (listI A).length = c
  generalize jb.length = J; generalize 2 * t + 2 = u1; generalize 2 * B + 2 = u3; generalize 2 * i0 + 2 = v0
  generalize 2 * i1 + 2 = v1; generalize 2 * tg.length + 2 = u4; generalize 2 * K + 2 = u5
  generalize 2 * bs.length + 2 = u6
  have e : u1 + (2 * N + 2) + u3 + a + b + v0 + v1 + u4 + u5 + c + u6 + J =
      N + 1 + (N + 1 + u1 + u3 + a + b + v0 + v1 + u4 + u5 + c + u6 + J) := by lib_nat
  rw [e]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (Nat.le_add_right _ _)

theorem wl_fits (t N B : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (tg : List Bool) (K : Nat) (A : List Nat)
    (bs jb : List Bool) (m : Nat) (hA : (A.length + 1) * 2 ^ m ≤ N) :
    2 ^ m ≤ (preT t N B ta tm i0 i1 tg K A bs ++ jb).length := by
  have h1 : 2 ^ m ≤ (A.length + 1) * 2 ^ m := by
    have e : (A.length + 1) * 2 ^ m = 2 ^ m + A.length * 2 ^ m := by generalize 2 ^ m = p; generalize A.length = a; lib_nat
    rw [e]; exact Nat.le_add_right _ _
  exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans h1 hA) (lt_len_preT t N B ta tm i0 i1 tg K A bs jb))

theorem wl_ble (t N B : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (tg : List Bool) (K : Nat) (A : List Nat)
    (bs jb : List Bool) (m : Nat) (hA : (A.length + 1) * 2 ^ m ≤ N) :
    Nat.ble (2 ^ m) (preT t N B ta tm i0 i1 tg K A bs ++ jb).length = true :=
  ble_of_le _ _ (wl_fits t N B ta tm i0 i1 tg K A bs jb m hA)

end LibAccWitLen

#print axioms LibAccWitLen.lt_len_preT
#print axioms LibAccWitLen.wl_fits
#print axioms LibAccWitLen.wl_ble
