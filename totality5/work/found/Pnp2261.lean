/-
  T330 piece 2261. found/Pnp2261 -- the zero test on H^m by quotient polynomials, soundness (one random
  point; the H-ary one-point version of the gap reduction, PNP_MAP note 902).

  poly_roots: a univariate polynomial of degree at most d that is nonzero at one point has at most d roots
  in a list without repeats. sz_per: Schwartz-Zippel for functions of degree at most d in every coordinate
  (PerVar): nonzero at one point gives zc * |els| <= m d |els|^m. zq Z Q x is sum_i Z(x_i) Q_i(x), and the
  test accepts at x when W(x) = zq Z Q x. If Z vanishes on H and W is nonzero at a point y of H^m, then
  W - zq is nonzero at y (dq_at), so for any oracles Q_i making W - zq of degree at most d per coordinate,
  the accepted points number at most m d |els|^m / |els| (qz_sound). No weights and no sum-check: the
  randomness is one point.
    * poly_roots, ar_sz, sz_per, zq, Dq, neg_zero', zq_zero, dq_at, qz_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2260

namespace Found.Pnp2261

set_option autoImplicit false

open DetChain
open LibPoly (ev AllZ Dist)
open Found.Pnp237 (Mem)
open Found.Pnp2228 (sumN cnt cntL PwNe zc zc_le sumN_congr)
open Found.Pnp2229 (sumN_mul_r sumN_mono sumN_add sumN_const)
open Found.Pnp2230 (roots_cnt ev_allZ pw_dist)
open Found.Pnp2233 (PolyIn PerVar)

variable {R : Type} (K : CRing R)

/-- A polynomial of degree at most d, nonzero at one point, has at most d roots. -/
theorem poly_roots (hK : NoZD K) (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero)
    (els : List R) (hd : Dist els) (d : Nat) (f : R -> R) (hf : PolyIn K d f) (a : R) (ha : Not (f a = K.zero)) :
    cntL (fun x => deq (f x)) els <= d := by
  cases hf with
  | intro p hp =>
    have hz : Not (AllZ K p) := fun hz => ha ((hp.2 a).symm.trans (ev_allZ K a p hz))
    have hc := roots_cnt K hK deq hdeq p els hz hd
    have e : cntL (fun x => deq (f x)) els = cntL (fun x => deq (ev K p x)) els :=
      sumN_congr _ _ (fun x => by show cnt (deq (f x)) = cnt (deq (ev K p x)); rw [hp.2 x]) els
    rw [e]
    exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hc hp.1)

theorem ar_sz (N P m d : Nat) : N * (m * d * P) + d * (P * N) = (m + 1) * d * (P * N) := by lib_nat

/-- Schwartz-Zippel for degree at most d in every coordinate. -/
theorem sz_per (hK : NoZD K) (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero)
    (els : List R) (hd : PwNe els) (d : Nat) :
    forall (m : Nat) (W : List R -> R) (y : List R), PerVar K d m W -> y.length = m -> Not (W y = K.zero) ->
      zc deq els m W * els.length <= m * d * els.length ^ m
  | 0, W, [], _, _, hne => by
    show cnt (deq (W [])) * els.length <= 0 * d * els.length ^ 0
    cases h : deq (W []) with
    | true => exact False.elim (hne ((hdeq _).1 h))
    | false =>
      show 0 * els.length <= _
      rw [Nat.zero_mul]
      exact Nat.zero_le _
  | 0, _, _ :: _, _, hl, _ => Nat.noConfusion hl
  | _ + 1, _, [], _, hl, _ => Nat.noConfusion hl
  | m + 1, W, y0 :: ys, hW, hl, hne => by
    have hy : ys.length = m := Nat.succ.inj hl
    have hx : forall x : R, zc deq els m (fun xs => W (x :: xs)) * els.length <=
        m * d * els.length ^ m + cnt (deq (W (x :: ys))) * (els.length ^ m * els.length) := by
      intro x
      cases h : deq (W (x :: ys)) with
      | false =>
        have gne : Not (W (x :: ys) = K.zero) := fun e => by
          have t := (hdeq _).2 e
          rw [h] at t
          exact Bool.noConfusion t
        exact Nat.le_trans (sz_per hK deq hdeq els hd d m (fun xs => W (x :: xs)) ys (hW.2 x) hy gne) (Nat.le_add_right _ _)
      | true =>
        show _ <= m * d * els.length ^ m + 1 * (els.length ^ m * els.length)
        rw [Nat.one_mul]
        exact Nat.le_trans (Nat.mul_le_mul_right els.length (zc_le deq els m _)) (Nat.le_add_left _ _)
    have h1 : sumN (fun x => cnt (deq (W (x :: ys)))) els <= d :=
      poly_roots K hK deq hdeq els (pw_dist els hd) d (fun X => W (X :: ys)) (hW.1 ys) y0 hne
    show sumN (fun x => zc deq els m (fun xs => W (x :: xs))) els * els.length <=
      (m + 1) * d * (els.length ^ m * els.length)
    rw [sumN_mul_r]
    refine Nat.le_trans (sumN_mono _ _ hx els) ?_
    rw [sumN_add, sumN_const, <- sumN_mul_r (fun x => cnt (deq (W (x :: ys)))), <- ar_sz]
    exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ h1)

/-- sum_i Z(x_i) Q_i(x) over the coordinates as of x, indices from i. -/
def zq (Z : R -> R) (Q : Nat -> List R -> R) (x : List R) : List R -> Nat -> R
  | [], _ => K.zero
  | a :: as, i => K.add (K.mul (Z a) (Q i x)) (zq Z Q x as (i + 1))

/-- The tested difference W(x) - sum_i Z(x_i) Q_i(x). -/
def Dq (W : List R -> R) (Z : R -> R) (Q : Nat -> List R -> R) (x : List R) : R :=
  K.add (W x) (K.neg (zq K Z Q x x 0))

theorem neg_zero' : K.neg K.zero = K.zero := by
  have e := K.add_neg K.zero
  rw [K.zero_add] at e
  exact e

theorem zq_zero (Z : R -> R) (Q : Nat -> List R -> R) (x : List R) :
    forall (as : List R) (i : Nat), (forall a, Mem a as -> Z a = K.zero) -> zq K Z Q x as i = K.zero
  | [], _, _ => rfl
  | a :: as, i, h => by
    show K.add (K.mul (Z a) (Q i x)) (zq K Z Q x as (i + 1)) = K.zero
    rw [h a (Or.inl rfl), zero_mul' K, zq_zero Z Q x as (i + 1) (fun b hb => h b (Or.inr hb)), K.zero_add]

/-- At a point of H^m the tested difference is W itself. -/
theorem dq_at (W : List R -> R) (Z : R -> R) (Q : Nat -> List R -> R) (y : List R)
    (hH : forall a, Mem a y -> Z a = K.zero) : Dq K W Z Q y = W y := by
  show K.add (W y) (K.neg (zq K Z Q y y 0)) = W y
  rw [zq_zero K Z Q y y 0 hH, neg_zero', add_zero' K]

/-- Soundness of the quotient zero test: W nonzero at a point of H^m gives few accepted points. -/
theorem qz_sound (hK : NoZD K) (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero)
    (els : List R) (hd : PwNe els) (d m : Nat) (W : List R -> R) (Z : R -> R) (Q : Nat -> List R -> R)
    (hD : PerVar K d m (Dq K W Z Q)) (y : List R) (hy : y.length = m)
    (hH : forall a, Mem a y -> Z a = K.zero) (hne : Not (W y = K.zero)) :
    zc deq els m (Dq K W Z Q) * els.length <= m * d * els.length ^ m :=
  sz_per K hK deq hdeq els hd d m (Dq K W Z Q) y hD hy (fun e => hne ((dq_at K W Z Q y hH).symm.trans e))

end Found.Pnp2261

#print axioms Found.Pnp2261.poly_roots
#print axioms Found.Pnp2261.ar_sz
#print axioms Found.Pnp2261.sz_per
#print axioms Found.Pnp2261.zq
#print axioms Found.Pnp2261.Dq
#print axioms Found.Pnp2261.neg_zero'
#print axioms Found.Pnp2261.zq_zero
#print axioms Found.Pnp2261.dq_at
#print axioms Found.Pnp2261.qz_sound
