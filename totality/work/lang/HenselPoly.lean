/-
  lang/HenselPoly — Hensel's lemma (Newton lifting of a simple root) over any commutative ring, the first tool
  for item P2d-0 (existence of an AlgClos tower) and for the uniqueness of the lifts in RhoLocal/DeRham.
  Polynomials are lib/Poly coefficient lists. dq p a is the quotient of p by (x − a) (synthetic division).
    derivP p                 the formal derivative
    taylor1                  p(x) = p(y) + (x − y) · (dq p y)(x)
    dq_at                    (dq p a)(a) = p'(a)
    henselStep               if p(a) = m^(k+1) c and p'(a) u = 1 + m d, then a' = a − p(a) u has p(a') = m^(k+2) c'
                             and a' − a = m^(k+1) e
    deriv_step               p'(a') u = 1 + m d' (the same u still works after the step)
    henselSeq, hensel        the Newton sequence a_(k+1) = a_k − p(a_k) u: p(a_k) ∈ m^(k+1) R and
                             a_(k+1) − a_k ∈ m^(k+1) R for every k
  Lean 4 core plus lib/Poly; proofs by hand (lib_ring), no axioms.
-/
import lib.Poly

namespace HenselPoly

open DetChain LibRing LibPoly

variable {R : Type} (K : CRing R)

/-- the quotient of p by (x − a). -/
def dq (a : R) (p : List R) : List R := (divLin K a p).1

/-- the formal derivative: (c + x P)' = P + x P'. -/
def derivP : List R → List R
  | [] => []
  | _ :: p => addP K p (K.zero :: derivP p)

theorem ev_derivP_cons (c x : R) (p : List R) :
    ev K (derivP K (c :: p)) x = K.add (ev K p x) (K.mul x (ev K (derivP K p) x)) := by
  show ev K (addP K p (K.zero :: derivP K p)) x = _
  rw [ev_addP, ev_cons]; lib_ring

/-- p(x) = p(y) + (x − y) (dq p y)(x). -/
theorem taylor1 (x y : R) (p : List R) : ev K p x = K.add (ev K p y) (K.mul (sub K x y) (ev K (dq K y p) x)) := by
  rw [div_spec K y x p, remainder]; show K.add _ _ = K.add (ev K p y) (K.mul (sub K x y) (ev K (divLin K y p).1 x))
  lib_ring

/-- (dq p a)(a) = p'(a). -/
theorem dq_at (a : R) : ∀ p : List R, ev K (dq K a p) a = ev K (derivP K p) a
  | [] => rfl
  | [c] => by
    show K.zero = ev K (addP K [] (K.zero :: derivP K [])) a
    show K.zero = K.add K.zero (K.mul a K.zero); lib_ring
  | c :: d :: p => by
    show K.add (divLin K a (d :: p)).2 (K.mul a (ev K (divLin K a (d :: p)).1 a)) = ev K (derivP K (c :: d :: p)) a
    rw [ev_derivP_cons, remainder]
    have h := dq_at a (d :: p)
    unfold dq at h
    rw [h]

/-- one Newton step. -/
theorem henselStep (p : List R) (m a u c d : R) (k : Nat) (hp : ev K p a = K.mul (pw K m (k + 1)) c)
    (hu : K.mul (ev K (derivP K p) a) u = K.add K.one (K.mul m d)) :
    (Exists fun c' : R => ev K p (sub K a (K.mul (ev K p a) u)) = K.mul (pw K m (k + 2)) c') ∧
    sub K (sub K a (K.mul (ev K p a) u)) a = K.mul (pw K m (k + 1)) (K.neg (K.mul c u)) := by
  have hq : ev K (dq K a p) a = ev K (derivP K p) a := dq_at K a p
  have t1 := taylor1 K (sub K a (K.mul (ev K p a) u)) a p
  have t2 := taylor1 K (sub K a (K.mul (ev K p a) u)) a (dq K a p)
  have hm2 : pw K m (k + 2) = K.mul (pw K m (k + 1)) m := rfl
  constructor
  · refine ⟨K.add (K.neg (K.mul c d))
      (K.mul (pw K m k) (K.mul (K.mul c (K.mul c (K.mul u u))) (ev K (dq K a (dq K a p)) (sub K a (K.mul (ev K p a) u))))), ?_⟩
    rw [t1, t2, hq, hp, hm2]
    have hk : pw K m (k + 1) = K.mul (pw K m k) m := rfl
    have hu' : K.mul (ev K (derivP K p) a) u = K.add K.one (K.mul m d) := hu
    generalize ev K (derivP K p) a = D at hu'
    generalize ev K (dq K a (dq K a p)) (sub K a (K.mul (K.mul (pw K m (k + 1)) c) u)) = Q
    rw [hk]
    generalize pw K m k = P
    calc _ = K.add (K.mul (K.mul P m) c) (K.add (K.neg (K.mul (K.mul (K.mul P m) c) (K.mul D u)))
              (K.mul (K.mul (K.mul (K.mul P m) c) u) (K.mul (K.mul (K.mul P m) c) (K.mul u Q)))) := by lib_ring
      _ = _ := by rw [hu']; lib_ring
  · rw [hp]; lib_ring

/-- the same u still inverts p' modulo m after a step of size m e. -/
theorem deriv_step (p : List R) (m a a' u d e : R) (hu : K.mul (ev K (derivP K p) a) u = K.add K.one (K.mul m d))
    (he : sub K a' a = K.mul m e) :
    K.mul (ev K (derivP K p) a') u
      = K.add K.one (K.mul m (K.add d (K.mul e (K.mul (ev K (dq K a (derivP K p)) a') u)))) := by
  rw [taylor1 K a' a (derivP K p), he]
  generalize ev K (dq K a (derivP K p)) a' = W
  calc _ = K.add (K.mul (ev K (derivP K p) a) u) (K.mul m (K.mul e (K.mul W u))) := by lib_ring
    _ = _ := by rw [hu]; lib_ring

/-- the Newton sequence a_(k+1) = a_k − p(a_k) u. -/
def henselSeq (p : List R) (u a0 : R) : Nat → R
  | 0 => a0
  | k + 1 => sub K (henselSeq p u a0 k) (K.mul (ev K p (henselSeq p u a0 k)) u)

/-- **Hensel's lemma**: from p(a_0) ∈ m R and p'(a_0) u ∈ 1 + m R, the Newton sequence has p(a_k) ∈ m^(k+1) R,
  p'(a_k) u ∈ 1 + m R, and a_(k+1) − a_k ∈ m^(k+1) R. -/
theorem hensel (p : List R) (m u a0 c0 d0 : R) (h0 : ev K p a0 = K.mul m c0)
    (hu0 : K.mul (ev K (derivP K p) a0) u = K.add K.one (K.mul m d0)) : ∀ k : Nat,
    (Exists fun c : R => ev K p (henselSeq K p u a0 k) = K.mul (pw K m (k + 1)) c) ∧
    (Exists fun d : R => K.mul (ev K (derivP K p) (henselSeq K p u a0 k)) u = K.add K.one (K.mul m d)) ∧
    (Exists fun e : R => sub K (henselSeq K p u a0 (k + 1)) (henselSeq K p u a0 k) = K.mul (pw K m (k + 1)) e)
  | 0 => by
    have hc : ev K p a0 = K.mul (pw K m (0 + 1)) c0 := by
      rw [h0]; show K.mul m c0 = K.mul (K.mul K.one m) c0; lib_ring
    exact ⟨⟨c0, hc⟩, ⟨d0, hu0⟩, ⟨_, (henselStep K p m a0 u c0 d0 0 hc hu0).2⟩⟩
  | k + 1 => by
    match hensel p m u a0 c0 d0 h0 hu0 k with
    | ⟨⟨c, hc⟩, ⟨d, hd⟩, _⟩ =>
      have st := henselStep K p m (henselSeq K p u a0 k) u c d k hc hd
      match st.1 with
      | ⟨c', hc'⟩ =>
        have he : sub K (henselSeq K p u a0 (k + 1)) (henselSeq K p u a0 k)
            = K.mul m (K.mul (pw K m k) (K.neg (K.mul c u))) := by
          rw [show henselSeq K p u a0 (k + 1)
              = sub K (henselSeq K p u a0 k) (K.mul (ev K p (henselSeq K p u a0 k)) u) from rfl, st.2]
          show K.mul (K.mul (pw K m k) m) (K.neg (K.mul c u)) = _
          lib_ring
        have hd' := deriv_step K p m (henselSeq K p u a0 k) (henselSeq K p u a0 (k + 1)) u d _ hd he
        exact ⟨⟨c', hc'⟩, ⟨_, hd'⟩, ⟨_, (henselStep K p m (henselSeq K p u a0 (k + 1)) u c' _ (k + 1) hc' hd').2⟩⟩

end HenselPoly

#print axioms HenselPoly.dq
#print axioms HenselPoly.derivP
#print axioms HenselPoly.ev_derivP_cons
#print axioms HenselPoly.taylor1
#print axioms HenselPoly.dq_at
#print axioms HenselPoly.henselStep
#print axioms HenselPoly.deriv_step
#print axioms HenselPoly.henselSeq
#print axioms HenselPoly.hensel
