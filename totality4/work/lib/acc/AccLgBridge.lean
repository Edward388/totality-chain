/-
  lib/acc/AccLgBridge.lean — T46 shared library, P vs NP cell 3 (window 5 request 2026-12-20 10:20): the bridge between
  4's depth (LibAccAmpDepth, least j with n < 2^j) and 5's lgC n = clog (n + 2) (least L with n + 2 ≤ 2^L, found/Owf73,
  Owf77; there 2^ is pow2). Only the two defining properties of lgC are used (hup: clog_up, hmin: clog_le), so the
  bridge does not import 5's tree.
    lg_bridge   n + 2 ≤ 2^L, (∀ j, n + 2 ≤ 2^j → L ≤ j)  ⇒  depth n ≤ L ∧ L ≤ depth n + 1
    qp_bridge   the same hypotheses ⇒ 2^((depth n)^c) ≤ 2^(L^c) ≤ 2^((depth n + 1)^c)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatQP

namespace LibAccLgBridge
open LibAccAmpDepth

theorem lg_bridge (n L : Nat) (hup : n + 2 ≤ 2 ^ L) (hmin : ∀ j, n + 2 ≤ 2 ^ j → L ≤ j) :
    depth n ≤ L ∧ L ≤ depth n + 1 := by
  refine ⟨LibAccClosedArith.depth_min (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_succ n)) hup), hmin _ ?_⟩
  have h1 : n + 1 ≤ 2 ^ depth n := depth_spec n
  have h2 : 1 ≤ 2 ^ depth n := Nat.le_trans (Nat.le_add_left 1 n) h1
  show n + 2 ≤ 2 ^ depth n * 2
  have h3 : n + 1 + 1 ≤ 2 ^ depth n + 2 ^ depth n := Nat.add_le_add h1 h2
  have e : 2 ^ depth n + 2 ^ depth n = 2 ^ depth n * 2 := by generalize 2 ^ depth n = P; lib_nat
  exact Nat.le_trans h3 (Nat.le_of_eq e)

theorem qp_bridge (n L c : Nat) (hup : n + 2 ≤ 2 ^ L) (hmin : ∀ j, n + 2 ≤ 2 ^ j → L ≤ j) :
    2 ^ (depth n ^ c) ≤ 2 ^ (L ^ c) ∧ 2 ^ (L ^ c) ≤ 2 ^ ((depth n + 1) ^ c) :=
  have hb := lg_bridge n L hup hmin
  ⟨LibAccSatCost.pow2_mono (LibAccSatQP.pow_le_base hb.1 c), LibAccSatCost.pow2_mono (LibAccSatQP.pow_le_base hb.2 c)⟩

end LibAccLgBridge

#print axioms LibAccLgBridge.lg_bridge
#print axioms LibAccLgBridge.qp_bridge
