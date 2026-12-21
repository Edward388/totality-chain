/-
  T330 piece 2231. found/Pnp2231 -- soundness of the sum-check protocol over the Boolean cube (gap
  reduction, window 5 side: the verifier cannot compute the weighted cube sum, the prover proves it).

  HasRound K d m W: in every round the true round polynomial exists with at most d + 1 coefficients
  (X |-> sum over the rest of the cube of W (X :: _)), and this holds again after fixing the first point
  (a Prop; no choice of the polynomial is needed). accS: the verifier with claim c and prover strategy P
  (prefix of random points -> coefficient list) checks |P []| <= d + 1 and P [] (0) + P [] (1) = c,
  then continues with the claim P [] (r) at the random point r; at the end it compares the claim with
  W at the random point. acnt counts the accepted random strings in els^m. If the claim is false, few
  random strings are accepted: acnt * |els| <= m d |els|^m (sc_sound), with distinct els over an
  integral domain and a zero test deq.
    * HasRound, accS, acnt, acnt_congr, acnt_le, acnt_false, ar_f, ble_ok, sub_self', sc_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2230

namespace Found.Pnp2231

set_option autoImplicit false

open DetChain
open LibPoly (ev Dist)
open Found.Pnp2226 (sumB)
open Found.Pnp2228 (sumN cnt cntL cnt_le sumN_congr sumN_le sub_zero_eq)
open Found.Pnp2229 (sumN_mul_r sumN_mono sumN_add sumN_const)
open Found.Pnp2230 (agree_le)

variable {R : Type} (K : CRing R)

/-- Every round polynomial exists with at most d + 1 coefficients. -/
def HasRound (d : Nat) : Nat -> (List R -> R) -> Prop
  | 0, _ => True
  | m + 1, W => (Exists fun h : List R => h.length <= d + 1 /\
      forall X, ev K h X = sumB K m (fun xs => W (X :: xs))) /\ forall r, HasRound d m (fun xs => W (r :: xs))

/-- The sum-check verifier. -/
def accS (deq : R -> Bool) (d : Nat) : Nat -> (List R -> R) -> (List R -> List R) -> R -> List R -> Bool
  | 0, W, _, c, _ => deq (K.add c (K.neg (W [])))
  | _ + 1, _, _, _, [] => false
  | m + 1, W, P, c, r :: rs =>
    (Nat.ble (P []).length (d + 1) && deq (K.add (K.add (ev K (P []) K.zero) (ev K (P []) K.one)) (K.neg c))) &&
      accS deq d m (fun xs => W (r :: xs)) (fun pre => P (r :: pre)) (ev K (P []) r) rs

/-- The number of accepted points of els^m. -/
def acnt (els : List R) : Nat -> (List R -> Bool) -> Nat
  | 0, Q => cnt (Q [])
  | m + 1, Q => sumN (fun x => acnt els m (fun xs => Q (x :: xs))) els

theorem acnt_congr (els : List R) : forall (m : Nat) (Q Q' : List R -> Bool), (forall xs, Q xs = Q' xs) ->
    acnt els m Q = acnt els m Q'
  | 0, Q, Q', h => by show cnt (Q []) = cnt (Q' []); rw [h []]
  | m + 1, Q, Q', h => sumN_congr _ _ (fun x => acnt_congr els m _ _ (fun xs => h (x :: xs))) els

theorem acnt_le (els : List R) : forall (m : Nat) (Q : List R -> Bool), acnt els m Q <= els.length ^ m
  | 0, Q => cnt_le (Q [])
  | m + 1, Q => by
    show sumN (fun x => acnt els m (fun xs => Q (x :: xs))) els <= els.length ^ (m + 1)
    rw [Nat.pow_succ, Nat.mul_comm]
    exact sumN_le _ _ (fun x => acnt_le els m _) els

theorem acnt_false (els : List R) : forall m : Nat, acnt els m (fun _ => false) = 0
  | 0 => rfl
  | m + 1 => by
    show sumN (fun x => acnt els m (fun _ => false)) els = 0
    rw [sumN_congr _ (fun _ => 0) (fun x => acnt_false els m) els, sumN_const, Nat.mul_zero]

theorem ar_f (N m d P : Nat) : N * (m * d * P) + d * (P * N) = (m + 1) * d * (P * N) := by lib_nat

theorem ble_ok (a b : Nat) (h : Nat.ble a b = true) : a <= b := Nat.le_of_ble_eq_true h

theorem sub_self' (a : R) : K.add a (K.neg a) = K.zero := K.add_neg a

theorem and_l (a b : Bool) (h : (a && b) = true) : a = true :=
  match a, b, h with
  | true, _, _ => rfl

theorem and_r (a b : Bool) (h : (a && b) = true) : b = true :=
  match a, b, h with
  | true, true, _ => rfl

theorem sc_sound (hK : NoZD K) (deq : R -> Bool) (hdeq : forall a, deq a = true <-> a = K.zero)
    (d : Nat) (els : List R) (hd : Dist els) :
    forall (m : Nat) (W : List R -> R) (P : List R -> List R) (c : R), HasRound K d m W ->
      Not (c = sumB K m W) -> acnt els m (accS K deq d m W P c) * els.length <= m * d * els.length ^ m
  | 0, W, P, c, _, hne => by
    show cnt (deq (K.add c (K.neg (W [])))) * els.length <= 0 * d * els.length ^ 0
    cases h : deq (K.add c (K.neg (W []))) with
    | true => exact False.elim (hne (sub_zero_eq K _ _ ((hdeq _).1 h)))
    | false => show 0 * els.length <= 0 * d * els.length ^ 0; rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl 0
  | m + 1, W, P, c, hr, hne => by
    have ⟨h, hl, hev⟩ := hr.1
    show sumN (fun r => acnt els m (fun xs => accS K deq d (m + 1) W P c (r :: xs))) els * els.length <=
      (m + 1) * d * els.length ^ (m + 1)
    cases ht : (Nat.ble (P []).length (d + 1) && deq (K.add (K.add (ev K (P []) K.zero) (ev K (P []) K.one)) (K.neg c))) with
    | false =>
      have z : sumN (fun r => acnt els m (fun xs => accS K deq d (m + 1) W P c (r :: xs))) els = 0 := by
        rw [sumN_congr _ (fun _ => 0) (fun r => by
          rw [acnt_congr els m _ (fun _ => false) (fun xs => by
            show (Nat.ble (P []).length (d + 1) && deq (K.add (K.add (ev K (P []) K.zero) (ev K (P []) K.one)) (K.neg c)) &&
              accS K deq d m (fun xs => W (r :: xs)) (fun pre => P (r :: pre)) (ev K (P []) r) xs) = false
            rw [ht]; rfl)]
          exact acnt_false els m) els, sumN_const, Nat.mul_zero]
      rw [z, Nat.zero_mul]
      exact Nat.zero_le _
    | true =>
      have hpl : (P []).length <= d + 1 := ble_ok _ _ (and_l _ _ ht)
      have hpc : K.add (ev K (P []) K.zero) (ev K (P []) K.one) = c := sub_zero_eq K _ _ ((hdeq _).1 (and_r _ _ ht))
      -- the prover polynomial differs from the true one at 0 or at 1
      have hdiff : Exists fun a : R => Not (ev K (P []) a = ev K h a) := by
        cases h0 : deq (K.add (ev K (P []) K.zero) (K.neg (ev K h K.zero))) with
        | false => exact Exists.intro K.zero (fun e => by rw [e, sub_self' K] at h0; rw [(hdeq K.zero).2 rfl] at h0; exact Bool.noConfusion h0)
        | true =>
          cases h1 : deq (K.add (ev K (P []) K.one) (K.neg (ev K h K.one))) with
          | false => exact Exists.intro K.one (fun e => by rw [e, sub_self' K] at h1; rw [(hdeq K.zero).2 rfl] at h1; exact Bool.noConfusion h1)
          | true =>
            have e0 := sub_zero_eq K _ _ ((hdeq _).1 h0)
            have e1 := sub_zero_eq K _ _ ((hdeq _).1 h1)
            exact False.elim (hne (by
              show c = K.add (sumB K m (fun xs => W (K.zero :: xs))) (sumB K m (fun xs => W (K.one :: xs)))
              rw [<- hev K.zero, <- hev K.one, <- e0, <- e1, hpc]))
      have ⟨a, ha⟩ := hdiff
      have hx : forall r : R, acnt els m (fun xs => accS K deq d (m + 1) W P c (r :: xs)) * els.length <=
          m * d * els.length ^ m + cnt (deq (K.add (ev K (P []) r) (K.neg (ev K h r)))) * (els.length ^ m * els.length) := by
        intro r
        have hc : acnt els m (fun xs => accS K deq d (m + 1) W P c (r :: xs)) =
            acnt els m (accS K deq d m (fun xs => W (r :: xs)) (fun pre => P (r :: pre)) (ev K (P []) r)) :=
          acnt_congr els m _ _ (fun xs => by
            show (Nat.ble (P []).length (d + 1) && deq (K.add (K.add (ev K (P []) K.zero) (ev K (P []) K.one)) (K.neg c)) &&
              accS K deq d m (fun xs => W (r :: xs)) (fun pre => P (r :: pre)) (ev K (P []) r) xs) = _
            rw [ht]; rfl)
        rw [hc]
        cases hq : deq (K.add (ev K (P []) r) (K.neg (ev K h r))) with
        | false =>
          have hne' : Not (ev K (P []) r = sumB K m (fun xs => W (r :: xs))) := fun e => by
            rw [e, <- hev r, sub_self' K, (hdeq K.zero).2 rfl] at hq
            exact Bool.noConfusion hq
          exact Nat.le_trans (sc_sound hK deq hdeq d els hd m _ _ _ (hr.2 r) hne') (Nat.le_add_right _ _)
        | true =>
          show _ <= m * d * els.length ^ m + 1 * (els.length ^ m * els.length)
          rw [Nat.one_mul]
          exact Nat.le_trans (Nat.mul_le_mul_right els.length (acnt_le els m _)) (Nat.le_add_left _ _)
      have hcnt : cntL (fun x => deq (K.add (ev K (P []) x) (K.neg (ev K h x)))) els <= d :=
        agree_le K hK deq hdeq d (P []) h els hpl hl a ha hd
      rw [sumN_mul_r, Nat.pow_succ]
      refine Nat.le_trans (sumN_mono _ _ hx els) ?_
      rw [sumN_add, sumN_const, <- sumN_mul_r (fun x => cnt (deq (K.add (ev K (P []) x) (K.neg (ev K h x))))), <- ar_f]
      exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ hcnt)

end Found.Pnp2231

#print axioms Found.Pnp2231.HasRound
#print axioms Found.Pnp2231.accS
#print axioms Found.Pnp2231.acnt
#print axioms Found.Pnp2231.acnt_congr
#print axioms Found.Pnp2231.acnt_le
#print axioms Found.Pnp2231.acnt_false
#print axioms Found.Pnp2231.ar_f
#print axioms Found.Pnp2231.ble_ok
#print axioms Found.Pnp2231.sub_self'
#print axioms Found.Pnp2231.and_l
#print axioms Found.Pnp2231.and_r
#print axioms Found.Pnp2231.sc_sound
