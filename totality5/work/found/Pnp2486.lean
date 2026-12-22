/-
  T330 piece 2486. found/Pnp2486 -- W37 tool (z), step 5: a good restriction exists.
  Walls avoided: W46 (counting, no approximation); bottom layer of W43.
  For a list G of bottom gates (each a pair predicate pair (T, A) where every read pair allows at most 2 of its 4
  fixings), if
    |G| * 5^m * 2^b + 9^m * 3^q < 5^m * 3^q * 2^b     (a + b = m)
  then some restriction rho of m pairs keeps more than a pairs alive and, for every gate of G, either kills it or
  leaves it reading fewer than q alive pairs (good_rho). Union bound over Pnp2485.bad_count and Pnp2483.low_alive.
    * Gate, badG, anyB, sumG, cnt_or, cnt_false, cnt_any, sumG_le, exists_false, anyB_false, good_rho.
  CIC dependence: none.
-/
import found.Pnp2485
import lib.Semi
namespace Found.Pnp2486
set_option autoImplicit false
open Found.Pnp2482 (alive)
open Found.Pnp2483 (RR allR cntB len_allR len_mem low_alive)
open Found.Pnp2485 (cnt4 nd atN bad_count)
open LibAccMcsp (Mem)

abbrev Gate := Prod (Nat -> Bool) (Nat -> Prod Bool Bool -> Bool)

def badG (q : Nat) (g : Gate) (r : RR) : Bool := nd g.2 r && Nat.ble q (atN g.1 r)

def anyB (q : Nat) (r : RR) : List Gate -> Bool
  | [] => false
  | g :: G => badG q g r || anyB q r G

theorem cnt_or {α : Type} (p1 p2 : α -> Bool) : forall L : List α, cntB (fun x => p1 x || p2 x) L <= cntB p1 L + cntB p2 L
  | [] => Nat.le_refl 0
  | x :: L => by
    show cond (p1 x || p2 x) 1 0 + cntB (fun x => p1 x || p2 x) L <= cond (p1 x) 1 0 + cntB p1 L + (cond (p2 x) 1 0 + cntB p2 L)
    have ih := cnt_or p1 p2 L
    have e : cond (p1 x) 1 0 + cntB p1 L + (cond (p2 x) 1 0 + cntB p2 L) =
        (cond (p1 x) 1 0 + cond (p2 x) 1 0) + (cntB p1 L + cntB p2 L) := by
      generalize cond (p1 x) 1 0 = u; generalize cond (p2 x) 1 0 = v; lib_nat
    rw [e]
    apply Nat.add_le_add _ ih
    cases p1 x <;> cases p2 x <;> exact Nat.le_of_ble_eq_true rfl

def sumG (q : Nat) (L : List RR) : List Gate -> Nat
  | [] => 0
  | g :: G => cntB (badG q g) L + sumG q L G

theorem cnt_false {α : Type} : forall L : List α, cntB (fun _ => false) L = 0
  | [] => rfl
  | _ :: L => by show 0 + cntB (fun _ => false) L = 0; rw [cnt_false L]

theorem cnt_any (q : Nat) (L : List RR) : forall G : List Gate, cntB (fun r => anyB q r G) L <= sumG q L G
  | [] => Nat.le_of_eq (cnt_false L)
  | g :: G => Nat.le_trans (cnt_or (badG q g) (fun r => anyB q r G) L) (Nat.add_le_add_left (cnt_any q L G) _)

theorem sumG_le (m q : Nat) : forall G : List Gate, (forall g, Mem g G -> forall j, g.1 j = true -> cnt4 (g.2 j) <= 2) ->
    sumG q (allR m) G * 3 ^ q <= G.length * 5 ^ m
  | [], _ => by show 0 * 3 ^ q <= 0 * 5 ^ m; rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl 0
  | g :: G, h => by
    show (cntB (badG q g) (allR m) + sumG q (allR m) G) * 3 ^ q <= (G.length + 1) * 5 ^ m
    have h1 := bad_count m q g.1 g.2 (h g (Or.inl rfl))
    have h2 := sumG_le m q G (fun g' hg => h g' (Or.inr hg))
    have e1 : (cntB (badG q g) (allR m) + sumG q (allR m) G) * 3 ^ q =
        cntB (badG q g) (allR m) * 3 ^ q + sumG q (allR m) G * 3 ^ q := by
      generalize cntB (badG q g) (allR m) = u; generalize sumG q (allR m) G = v; generalize 3 ^ q = w; lib_nat
    have e2 : (G.length + 1) * 5 ^ m = 5 ^ m + G.length * 5 ^ m := by
      generalize G.length = u; generalize 5 ^ m = w; lib_nat
    rw [e1, e2]
    exact Nat.add_le_add h1 h2

theorem exists_false {α : Type} (p : α -> Bool) : forall L : List α, cntB p L < L.length -> Exists fun x => Mem x L /\ p x = false
  | [], h => nomatch h
  | x :: L, h => by
    cases e : p x with
    | false => exact ⟨x, Or.inl rfl, e⟩
    | true =>
      have h' : 1 + cntB p L < L.length + 1 := by
        have q : cntB p (x :: L) = 1 + cntB p L := by show cond (p x) 1 0 + cntB p L = _; rw [e]; rfl
        rw [← q]; exact h
      have h'' : cntB p L < L.length := Nat.lt_of_succ_lt_succ (by rw [Nat.add_comm 1] at h'; exact h')
      match exists_false p L h'' with
      | ⟨y, hy, ey⟩ => exact ⟨y, Or.inr hy, ey⟩

theorem anyB_false (q : Nat) (r : RR) : forall G : List Gate, anyB q r G = false -> forall g, Mem g G -> badG q g r = false
  | [], _, _, hg => nomatch hg
  | g :: G, h, g', hg => by
    have h' : (badG q g r || anyB q r G) = false := h
    cases e1 : badG q g r with
    | true => rw [e1] at h'; exact Bool.noConfusion h'
    | false =>
      rw [e1] at h'
      match hg with
      | Or.inl e => rw [e]; exact e1
      | Or.inr hg' => exact anyB_false q r G h' g' hg'

/-- **A good restriction exists.** -/
theorem good_rho (m q a b : Nat) (hab : a + b = m) (G : List Gate)
    (hG : forall g, Mem g G -> forall j, g.1 j = true -> cnt4 (g.2 j) <= 2)
    (hc : G.length * 5 ^ m * 2 ^ b + 9 ^ m * 3 ^ q < 5 ^ m * 3 ^ q * 2 ^ b) :
    Exists fun r : RR => r.length = m /\ a < alive r /\ forall g, Mem g G -> badG q g r = false := by
  have hcnt : cntB (fun r => anyB q r G || Nat.ble (alive r) a) (allR m) < (allR m).length := by
    cases Nat.lt_or_ge (cntB (fun r => anyB q r G || Nat.ble (alive r) a) (allR m)) (allR m).length with
    | inl h => exact h
    | inr h =>
      apply absurd hc
      apply Nat.not_lt_of_le
      have u1 := cnt_or (fun r => anyB q r G) (fun r => Nat.ble (alive r) a) (allR m)
      have u2 := cnt_any q (allR m) G
      have u3 := sumG_le m q G hG
      have u4 := low_alive m a b hab
      rw [len_allR] at h
      generalize cntB (fun r => anyB q r G || Nat.ble (alive r) a) (allR m) = C at h u1
      generalize cntB (fun r => anyB q r G) (allR m) = C1 at u1 u2
      generalize cntB (fun r => Nat.ble (alive r) a) (allR m) = C2 at u1 u4
      generalize sumG q (allR m) G = C3 at u2 u3
      have v1 : C * (3 ^ q * 2 ^ b) <= (C1 + C2) * (3 ^ q * 2 ^ b) := Nat.mul_le_mul_right _ u1
      have v2 : (C1 + C2) * (3 ^ q * 2 ^ b) = C1 * 3 ^ q * 2 ^ b + C2 * 2 ^ b * 3 ^ q := by
        generalize 3 ^ q = x; generalize 2 ^ b = y; lib_nat
      have v3 : C1 * 3 ^ q * 2 ^ b <= G.length * 5 ^ m * 2 ^ b :=
        Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_right _ u2) u3)
      have v4 : C2 * 2 ^ b * 3 ^ q <= 9 ^ m * 3 ^ q := Nat.mul_le_mul_right _ u4
      have v5 : 5 ^ m * 3 ^ q * 2 ^ b <= C * (3 ^ q * 2 ^ b) := by
        have w : 5 ^ m * 3 ^ q * 2 ^ b = 5 ^ m * (3 ^ q * 2 ^ b) := by
          generalize 5 ^ m = x; generalize 3 ^ q = y; generalize 2 ^ b = z; lib_nat
        rw [w]; exact Nat.mul_le_mul_right _ h
      rw [v2] at v1
      exact Nat.le_trans v5 (Nat.le_trans v1 (Nat.add_le_add v3 v4))
  match exists_false _ (allR m) hcnt with
  | ⟨r, hr, hp⟩ =>
    have hp' : (anyB q r G || Nat.ble (alive r) a) = false := hp
    have e1 : anyB q r G = false := by
      cases e : anyB q r G with
      | false => rfl
      | true => rw [e] at hp'; exact Bool.noConfusion hp'
    have e2 : Nat.ble (alive r) a = false := by
      rw [e1] at hp'; exact hp'
    refine ⟨r, len_mem m r hr, ?_, anyB_false q r G e1⟩
    cases Nat.lt_or_ge a (alive r) with
    | inl h => exact h
    | inr h => rw [Nat.ble_eq_true_of_le h] at e2; exact Bool.noConfusion e2

end Found.Pnp2486

#print axioms Found.Pnp2486.cnt_or
#print axioms Found.Pnp2486.cnt_false
#print axioms Found.Pnp2486.cnt_any
#print axioms Found.Pnp2486.sumG_le
#print axioms Found.Pnp2486.exists_false
#print axioms Found.Pnp2486.anyB_false
#print axioms Found.Pnp2486.good_rho
