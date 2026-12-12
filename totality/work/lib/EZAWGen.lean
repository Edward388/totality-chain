/-
  lib/EZAWGen.lean — T46 shared library: EZ^* after AW^* is the identity on bicochain families normalized in both
  arguments (agent1 SC S4e, chain-level Künneth). For a family G p q a b (bidegree (p, q)) put
      awG m G τ = Σ_((p,q), p+q=m) G p q (p1 front_p τ, p2 back_p τ).
    sum_pairs_one    a sum over decompositions with one surviving term
    ez_awG           EZ^*(awG G) at bidegree (P, Q) = G P Q: the other decompositions are degenerate by pigeonhole
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AWEZGen
import lib.AWCob
import lib.ShufSign
import lib.EZRec

namespace LibEZAWGen
open DetChain LibRing LibSum SimpCup SimpCob LibNormCochain LibShufPath LibAWEZ LibShufSign LibEZRec LibAWCob LibAWEZGen

variable {R : Type} (K : CRing R)

theorem sum_pairs_zero (f : Nat × Nat → R) (m : Nat) (h : ∀ p q, p + q = m → f (p, q) = K.zero) :
    sum (toSemi K) f (pairs m) = K.zero :=
  (sum_pairs_ext K f (fun _ => K.zero) m h).trans (sum_zero (toSemi K) _)

theorem sum_pairs_one : ∀ (m P Q : Nat) (f : Nat × Nat → R), P + Q = m →
    (∀ p q, p + q = m → p ≠ P → f (p, q) = K.zero) → sum (toSemi K) f (pairs m) = f (P, Q)
  | 0, 0, Q, f, hPQ, _ => by
    have hQ : Q = 0 := (Nat.zero_add Q).symm.trans hPQ
    subst hQ
    show K.add (f (0, 0)) K.zero = f (0, 0); lib_ring
  | 0, P + 1, Q, _, hPQ, _ => absurd ((succ_add' P Q).symm.trans hPQ) (fun h => Nat.noConfusion h)
  | m + 1, 0, Q, f, hPQ, h => by
    have hQ : Q = m + 1 := (Nat.zero_add Q).symm.trans hPQ
    subst hQ
    show K.add (f (0, m + 1)) (sum (toSemi K) f ((pairs m).map (fun e => (e.1 + 1, e.2)))) = f (0, m + 1)
    rw [sum_map, sum_pairs_zero K _ m (fun p q hpq => h (p + 1) q (by rw [succ_add' p q, hpq]) (fun e => Nat.noConfusion e))]
    lib_ring
  | m + 1, P + 1, Q, f, hPQ, h => by
    show K.add (f (0, m + 1)) (sum (toSemi K) f ((pairs m).map (fun e => (e.1 + 1, e.2)))) = f (P + 1, Q)
    have h0 : f (0, m + 1) = K.zero := h 0 (m + 1) (Nat.zero_add _) (fun e => Nat.noConfusion e)
    have hPQ' : P + Q = m := Nat.succ.inj ((succ_add' P Q).symm.trans hPQ)
    rw [sum_map, h0, sum_pairs_one m P Q (fun e => f (e.1 + 1, e.2)) hPQ'
      (fun p q hpq hne => h (p + 1) q (by rw [succ_add' p q, hpq]) (fun e => hne (Nat.succ.inj e)))]
    show K.add K.zero (f (P + 1, Q)) = f (P + 1, Q)
    lib_ring

/-- the Alexander–Whitney map on a family of bicochains. -/
def awG (p1 p2 : Nat → Nat) (m : Nat) (G : Nat → Nat → List Nat → List Nat → R) (τ : List Nat) : R :=
  sum (toSemi K) (fun e => G e.1 e.2 ((τ.take (e.1 + 1)).map p1) ((τ.drop e.1).map p2)) (pairs m)

theorem lt_or_gt_ne : ∀ (p P : Nat), p ≠ P → p < P ∨ P < p
  | 0, 0, h => absurd rfl h
  | 0, _ + 1, _ => Or.inl (Nat.succ_le_succ (Nat.zero_le _))
  | _ + 1, 0, _ => Or.inr (Nat.succ_le_succ (Nat.zero_le _))
  | p + 1, P + 1, h =>
    match lt_or_gt_ne p P (fun e => h (congrArg Nat.succ e)) with
    | Or.inl l => Or.inl (Nat.succ_lt_succ l)
    | Or.inr l => Or.inr (Nat.succ_lt_succ l)

theorem le_add_r : ∀ (p q : Nat), p ≤ p + q
  | _, 0 => Nat.le_refl _
  | p, q + 1 => Nat.le_succ_of_le (le_add_r p q)

variable (pr : Nat → Nat → Nat) (p1 p2 : Nat → Nat) (hp1 : ∀ x y, p1 (pr x y) = x) (hp2 : ∀ x y, p2 (pr x y) = y)

include hp1 hp2 in
/-- **EZ^* after AW^* is the identity** on families normalized in both arguments. -/
theorem ez_awG (G : Nat → Nat → List Nat → List Nat → R)
    (hG1 : ∀ p q a b, Deg a → G p q a b = K.zero) (hG2 : ∀ p q a b, Deg b → G p q a b = K.zero)
    (P Q : Nat) (x : Nat) (a : List Nat) (y : Nat) (b : List Nat) (ha : a.length = P) (hb : b.length = Q) :
    ezp K pr P Q (awG K p1 p2 (P + Q) G) (x :: a) (y :: b) = G P Q (x :: a) (y :: b) := by
  show sum (toSemi K) (fun w => K.mul (ssg K w) (awG K p1 p2 (P + Q) G (walk pr (x :: a) (y :: b) w))) (sh (P + Q) P) = _
  rw [sum_sh_ext K P Q _ (fun w => K.mul (ssg K w) (G P Q (((walk pr (x :: a) (y :: b) w).take (P + 1)).map p1)
      (((walk pr (x :: a) (y :: b) w).drop P).map p2))) (fun w hw => by
    show K.mul (ssg K w) (awG K p1 p2 (P + Q) G (walk pr (x :: a) (y :: b) w)) = _
    rw [show awG K p1 p2 (P + Q) G (walk pr (x :: a) (y :: b) w)
        = G P Q (((walk pr (x :: a) (y :: b) w).take (P + 1)).map p1) (((walk pr (x :: a) (y :: b) w).drop P).map p2) from
      sum_pairs_one K (P + Q) P Q _ rfl (fun p q hpq hne => by
        show G p q (((walk pr (x :: a) (y :: b) w).take (p + 1)).map p1) (((walk pr (x :: a) (y :: b) w).drop p).map p2) = K.zero
        cases lt_or_gt_ne p P hne with
        | inl l => exact hG2 p q _ _ (back_deg_lt pr p2 hp2 hw x a y b ha hb p l)
        | inr l => exact hG1 p q _ _ (front_deg_gt pr p1 hp1 hw x a y b ha hb p l (hpq ▸ le_add_r p q)))])]
  rw [aw_ez_gen pr p1 p2 hp1 hp2 K P Q (ssg K) (G P Q) (hG1 P Q) x a y b ha hb, ssg_idw]
  lib_ring

end LibEZAWGen

#print axioms LibEZAWGen.sum_pairs_one
#print axioms LibEZAWGen.lt_or_gt_ne
#print axioms LibEZAWGen.ez_awG
