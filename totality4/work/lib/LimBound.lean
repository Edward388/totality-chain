/-
  lib/LimBound.lean — T46 shared library: bounds pass to limits (ordered field, approximate form).
    lim_bound               |x_n| ≤ c for all n, x_n → L ⇒ |L| ≤ c + e for every e > 0
    lim_tail_bound          |x_m − x_n| ≤ b for all m ≥ n, x_m → L ⇒ |x_n − L| ≤ b + e for every e > 0
    alt_err                 alternating series: |Σ_{k<n} (−1)^k a_k − S| ≤ a_n + e for every e > 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LeibnizTest

namespace LibLimBound
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibLeibnizTest

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P)

theorem lim_bound {x : Nat → R} {L c : R} (hc : ∀ n, Close K P c (x n) K.zero) (hx : SConv K P (kSp K P) x L) :
    ∀ e, PosE K P e → Close K P (K.add e c) L K.zero := fun e he => by
  obtain ⟨N, hN⟩ := hx e he
  exact close_tri K P (close_symm K P (hN N (Nat.le_refl N))) (hc N)

theorem lim_tail_bound {x : Nat → R} {L b : R} (n : Nat) (hb : ∀ j, Close K P b (x (n + j)) (x n))
    (hx : SConv K P (kSp K P) x L) : ∀ e, PosE K P e → Close K P (K.add b e) (x n) L := fun e he => by
  obtain ⟨N, hN⟩ := hx e he
  exact close_tri K P (close_symm K P (hb N)) (hN (n + N) (Nat.le_add_left N n))

/-- **Error bound for alternating series.** -/
theorem alt_err (a : Nat → R) (hnn : ∀ k, P.nn (a k)) (hdec : ∀ k, le K P (a (k + 1)) (a k)) {S : R}
    (hS : SConv K P (kSp K P) (alt K a) S) (n : Nat) :
    ∀ e, PosE K P e → Close K P (K.add (a n) e) (alt K a n) S :=
  lim_tail_bound K P n (fun j => alt_close K P a hnn hdec n j) hS

end LibLimBound

#print axioms LibLimBound.lim_bound
#print axioms LibLimBound.lim_tail_bound
#print axioms LibLimBound.alt_err
