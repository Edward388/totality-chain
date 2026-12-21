/-
  T330 piece 2240. found/Pnp2240 -- the gap theorem for a cube-zero test by weighted sum-check (gap
  reduction, window 5 side, assembled for an abstract polynomial W).

  W has degree at most d in every coordinate. The verifier picks weights beta and random points r in
  els^m and runs sum-check on Wb beta = eqL beta * W with the claim zero. Completeness (gap_complete): if W
  vanishes on the Boolean cube, the explicit honest prover is accepted for every beta and r. Soundness
  (gap_sound): if W is nonzero at some Boolean point, then for every family of prover strategies P beta,
  the accepted pairs (beta, r) number at most (m (1 + d) + m) |els|^(2m) / |els|: the weighted sum is the
  multilinear extension of the table of W at beta (sum_eq_mle), nonzero for most beta (sz_mle), and for
  those beta the false claim zero is accepted at few r (sc_sound).
    * Wb, per_Wb, gap_complete, ar_g1, ar_g2, gap_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2239

namespace Found.Pnp2240

set_option autoImplicit false

open DetChain
open LibPoly (Dist)
open Found.Pnp2225 (embB)
open Found.Pnp2226 (mleR sumB)
open Found.Pnp2227 (eqL sum_eq_mle sum_zero)
open Found.Pnp2228 (cnt zc PwNe cnt_le)
open Found.Pnp2229 (sz_mle)
open Found.Pnp2230 (pw_dist)
open Found.Pnp2231 (accS acnt acnt_le sc_sound)
open Found.Pnp2233 (PerVar per_has)
open Found.Pnp2234 (per_mul)
open Found.Pnp2236 (eqL_per)
open Found.Pnp2238 (honest sc_honest)
open Found.Pnp2239 (tsum tsum_mono_len tsum_add tsum_mul_r tsum_const zc_tsum)

variable {R : Type} (K : CRing R)

/-- The weighted polynomial. -/
def Wb (W : List R -> R) (beta : List R) (x : List R) : R := K.mul (eqL K beta x) (W x)

theorem per_Wb (d m : Nat) (W : List R -> R) (h : PerVar K d m W) (beta : List R) : PerVar K (1 + d) m (Wb K W beta) :=
  per_mul K 1 d m _ _ (eqL_per K m beta) h

theorem gap_complete (hK : NoZD K) (h10 : Not (K.one = K.zero)) (inv : R -> R)
    (hinv : forall a, Not (a = K.zero) -> K.mul (inv a) a = K.one)
    (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero)
    (d m : Nat) (W : List R -> R) (h : PerVar K d m W) (pts : List R) (hd : Dist pts) (hl : pts.length = 1 + d + 1)
    (hz : forall y : List Bool, y.length = m -> W (y.map (embB K)) = K.zero)
    (beta rs : List R) (hr : rs.length = m) :
    accS K deq (1 + d) m (Wb K W beta) (honest K inv pts m (Wb K W beta)) K.zero rs = true := by
  have e : sumB K m (Wb K W beta) = K.zero := sum_zero K m beta W hz
  rw [<- e]
  exact sc_honest K hK h10 inv hinv deq hdeq (1 + d) pts hd hl m _ (per_Wb K d m W h beta) rs hr

theorem ar_g1 (Z P N : Nat) : Z * (P * N) = Z * N * P := by lib_nat
theorem ar_g2 (P m e : Nat) : P * (m * e * P) + m * P * P = (m * e + m) * (P * P) := by lib_nat

theorem gap_sound (hK : NoZD K) (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero)
    (els : List R) (hd : PwNe els) (d m : Nat) (W : List R -> R) (h : PerVar K d m W)
    (y : List Bool) (hy : y.length = m) (hne : Not (W (y.map (embB K)) = K.zero))
    (P : List R -> List R -> List R) :
    tsum els m (fun beta => acnt els m (accS K deq (1 + d) m (Wb K W beta) (P beta) K.zero)) * els.length <=
      (m * (1 + d) + m) * (els.length ^ m * els.length ^ m) := by
  have hdist : Dist els := pw_dist els hd
  have hb : forall beta : List R, beta.length = m ->
      acnt els m (accS K deq (1 + d) m (Wb K W beta) (P beta) K.zero) * els.length <=
        m * (1 + d) * els.length ^ m + cnt (deq (mleR K m (fun z => W (z.map (embB K))) beta)) * (els.length ^ m * els.length) := by
    intro beta hbl
    cases hq : deq (mleR K m (fun z => W (z.map (embB K))) beta) with
    | false =>
      have hc : Not (K.zero = sumB K m (Wb K W beta)) := fun e => by
        have e2 : sumB K m (Wb K W beta) = mleR K m (fun z => W (z.map (embB K))) beta := sum_eq_mle K m beta W hbl
        rw [<- e2, <- e, (hdeq K.zero).2 rfl] at hq
        exact Bool.noConfusion hq
      exact Nat.le_trans
        (sc_sound K hK deq hdeq (1 + d) els hdist m _ (P beta) K.zero (per_has K _ m _ (per_Wb K d m W h beta)) hc)
        (Nat.le_add_right _ _)
    | true =>
      show _ <= m * (1 + d) * els.length ^ m + 1 * (els.length ^ m * els.length)
      rw [Nat.one_mul]
      exact Nat.le_trans (Nat.mul_le_mul_right els.length (acnt_le els m _)) (Nat.le_add_left _ _)
  have hz := sz_mle K hK deq hdeq els hd m (fun z => W (z.map (embB K))) y hy hne
  rw [tsum_mul_r]
  refine Nat.le_trans (tsum_mono_len els m _ _ hb) ?_
  rw [tsum_add, tsum_const, <- tsum_mul_r els (els.length ^ m * els.length) m
      (fun beta => cnt (deq (mleR K m (fun z => W (z.map (embB K))) beta))),
    <- zc_tsum, ar_g1 (zc deq els m (mleR K m (fun z => W (z.map (embB K))))) (els.length ^ m) els.length,
    <- ar_g2 (els.length ^ m) m (1 + d)]
  exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right (els.length ^ m) hz)

end Found.Pnp2240

#print axioms Found.Pnp2240.Wb
#print axioms Found.Pnp2240.per_Wb
#print axioms Found.Pnp2240.gap_complete
#print axioms Found.Pnp2240.ar_g1
#print axioms Found.Pnp2240.ar_g2
#print axioms Found.Pnp2240.gap_sound
