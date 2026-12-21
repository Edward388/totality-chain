/-
  T330 piece 2229. found/Pnp2229 -- the multilinear Schwartz-Zippel bound for mleR (gap reduction,
  window 5 side: soundness of the weighted cube sum).

  Over an integral domain, for a list els of distinct points and a zero test deq (deq a = true exactly when
  a = zero), if the table f is nonzero at some point of the Boolean cube then its multilinear extension
  vanishes at few points of els^m: zc (mleR m f) * |els| <= m * |els|^m (sz_mle). Proof by the first
  coordinate: at x the extension is the extension of the table g x = (1 - x) f(false, _) + x f(true, _)
  (mle_lin); g x is nonzero at the rest of the given point for all x but at most one (the line through
  (f(false, y'), f(true, y')) has at most one root, Pnp2228.cnt_one), and induction applies to the others.
  With sum_eq_mle (Pnp2227): a tableau with a falsified clause has weighted cube sum zero for at most an
  m / |els| fraction of the weights.
    * sumN_mul_r, sumN_mono, sumN_add, sumN_const, ar_d, ar_s, ar_c, ar_fin, sz_mle.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2228
import lib.Semi

namespace Found.Pnp2229

set_option autoImplicit false

open DetChain
open Found.Pnp237 (Mem)
open Found.Pnp2226 (mleR eqF)
open Found.Pnp2228 (sumN cnt cntL zc zc_congr zc_le mle_lin eLine root_uniq PwNe cnt_one cnt_le)

theorem ar_d (a b c : Nat) : (a + b) * c = a * c + b * c := by lib_nat
theorem ar_s (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by lib_nat
theorem ar_c (n c : Nat) : (n + 1) * c = c + n * c := by lib_nat
theorem ar_fin (N m P : Nat) : N * (m * P) + 1 * (P * N) = (m + 1) * (P * N) := by lib_nat

theorem sumN_mul_r {β : Type} (g : β -> Nat) (c : Nat) : forall l : List β, sumN g l * c = sumN (fun x => g x * c) l
  | [] => Nat.zero_mul c
  | x :: l => by
    show (g x + sumN g l) * c = g x * c + sumN (fun x => g x * c) l
    rw [ar_d, sumN_mul_r g c l]

theorem sumN_mono {β : Type} (g h : β -> Nat) (hl : forall x, g x <= h x) : forall l : List β, sumN g l <= sumN h l
  | [] => Nat.le_refl 0
  | x :: l => Nat.add_le_add (hl x) (sumN_mono g h hl l)

theorem sumN_add {β : Type} (g h : β -> Nat) : forall l : List β, sumN (fun x => g x + h x) l = sumN g l + sumN h l
  | [] => rfl
  | x :: l => by
    show (g x + h x) + sumN (fun x => g x + h x) l = (g x + sumN g l) + (h x + sumN h l)
    rw [sumN_add g h l, ar_s]

theorem sumN_const {β : Type} (c : Nat) : forall l : List β, sumN (fun _ => c) l = l.length * c
  | [] => (Nat.zero_mul c).symm
  | _ :: l => by
    show c + sumN (fun _ => c) l = (l.length + 1) * c
    rw [sumN_const c l, ar_c]

variable {R : Type} (K : CRing R)

theorem sz_mle (hK : NoZD K) (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero)
    (els : List R) (hd : PwNe els) :
    forall (m : Nat) (f : List Bool -> R) (y : List Bool), y.length = m -> Not (f y = K.zero) ->
      zc deq els m (mleR K m f) * els.length <= m * els.length ^ m
  | 0, f, [], _, hne => by
    show cnt (deq (f [])) * els.length <= 0 * els.length ^ 0
    cases h : deq (f []) with
    | true => exact False.elim (hne ((hdeq _).1 h))
    | false => show 0 * els.length <= 0 * els.length ^ 0; rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl 0
  | 0, _, _ :: _, hl, _ => Nat.noConfusion hl
  | _ + 1, _, [], hl, _ => Nat.noConfusion hl
  | m + 1, f, b :: y, hl, hne => by
    have hy : y.length = m := Nat.succ.inj hl
    -- the two values at the rest of the point
    have hAB : Not (f (false :: y) = K.zero /\ f (true :: y) = K.zero) := fun h => by
      cases b with
      | false => exact hne h.1
      | true => exact hne h.2
    -- per-point bound
    have hx : forall x : R,
        zc deq els m (fun xs => mleR K (m + 1) f (x :: xs)) * els.length <=
          m * els.length ^ m + cnt (deq (eLine K (f (false :: y)) (f (true :: y)) x)) * (els.length ^ m * els.length) := by
      intro x
      have hc : zc deq els m (fun xs => mleR K (m + 1) f (x :: xs)) =
          zc deq els m (mleR K m (fun z => K.add (K.mul (eqF K x false) (f (false :: z))) (K.mul (eqF K x true) (f (true :: z))))) :=
        zc_congr deq els m _ _ (fun xs => (mle_lin K (eqF K x false) (eqF K x true) m
          (fun z => f (false :: z)) (fun z => f (true :: z)) xs).symm)
      rw [hc]
      cases h : deq (eLine K (f (false :: y)) (f (true :: y)) x) with
      | false =>
        have gne : Not (K.add (K.mul (eqF K x false) (f (false :: y))) (K.mul (eqF K x true) (f (true :: y))) = K.zero) :=
          fun e => by
            have t := (hdeq _).2 e
            have t' : deq (eLine K (f (false :: y)) (f (true :: y)) x) = true := t
            rw [h] at t'
            exact Bool.noConfusion t'
        exact Nat.le_trans (sz_mle hK deq hdeq els hd m _ y hy gne) (Nat.le_add_right _ _)
      | true =>
        show _ <= m * els.length ^ m + 1 * (els.length ^ m * els.length)
        rw [Nat.one_mul]
        exact Nat.le_trans (Nat.mul_le_mul_right els.length (zc_le deq els m _)) (Nat.le_add_left _ _)
    -- at most one bad point
    have h1 : cntL (fun x => deq (eLine K (f (false :: y)) (f (true :: y)) x)) els <= 1 :=
      cnt_one _ els (fun x1 x2 _ _ p1 p2 =>
        match root_uniq K hK _ _ x1 x2 ((hdeq _).1 p1) ((hdeq _).1 p2) with
        | Or.inl e => e
        | Or.inr ab => False.elim (hAB ab)) hd
    show sumN (fun x => zc deq els m (fun xs => mleR K (m + 1) f (x :: xs))) els * els.length <=
      (m + 1) * els.length ^ (m + 1)
    rw [sumN_mul_r, Nat.pow_succ]
    refine Nat.le_trans (sumN_mono _ _ hx els) ?_
    rw [sumN_add, sumN_const, <- sumN_mul_r (fun x => cnt (deq (eLine K (f (false :: y)) (f (true :: y)) x))), <- ar_fin]
    exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ h1)

end Found.Pnp2229

#print axioms Found.Pnp2229.ar_d
#print axioms Found.Pnp2229.ar_s
#print axioms Found.Pnp2229.ar_c
#print axioms Found.Pnp2229.ar_fin
#print axioms Found.Pnp2229.sumN_mul_r
#print axioms Found.Pnp2229.sumN_mono
#print axioms Found.Pnp2229.sumN_add
#print axioms Found.Pnp2229.sumN_const
#print axioms Found.Pnp2229.sz_mle
