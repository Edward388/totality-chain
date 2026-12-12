/-
  ym/S2cSplit — T27, cycle 35 (S2c, step 6): the term of a mask as t^|m|·[n + Σ_m q even], and evenness of disjoint sums.
    selS n P m        n + Σ_{q selected by m} q
    GM_eq             GM t n P m = t^(cnt m) · [evenAll (selS n P m)]       (|P| = |m|)
    disj a b          at every link a or b vanishes
    evenAll_disj      disj a b ⇒ evenAll (a + b) = evenAll a && evenAll b
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.S2cCov

namespace S2cSplit

open YMChain LinkIntegral GKS StrongZ2 S2cMask S2cComp

variable {R : Type} (K : DetChain.CRing R)

def selS : List Nat → List (List Nat) → List Bool → List Nat
  | n, [], _ => n
  | n, _ :: _, [] => n
  | n, q :: P, b :: m => if b = true then selS (zadd n q) P m else selS n P m

def ind (b : Bool) : R := if b = true then K.one else K.zero

theorem GM_eq (t : R) : ∀ (n : List Nat) (P : List (List Nat)) (m : List Bool), P.length = m.length →
    GM K t n P m = K.mul (pwR K t (cnt m)) (ind K (evenAll (selS n P m)))
  | n, [], [], _ => by show (if evenAll n = true then K.one else K.zero) = K.mul K.one _; rw [K.one_mul]; rfl
  | n, q :: P, b :: m, h => by
    have h' : P.length = m.length := Nat.succ.inj h
    by_cases hb : b = true
    · show (if b = true then K.mul t (GM K t (zadd n q) P m) else GM K t n P m) =
        K.mul (pwR K t ((if b = true then 1 else 0) + cnt m)) (ind K (evenAll (if b = true then selS (zadd n q) P m else selS n P m)))
      rw [FiniteRecChain.ite_pos' _ _ hb, FiniteRecChain.ite_pos' _ _ hb, FiniteRecChain.ite_pos' _ _ hb, GM_eq t (zadd n q) P m h', pwR_add]
      show _ = K.mul (K.mul (K.mul K.one t) _) _
      rw [K.one_mul, K.mul_assoc]
    · show (if b = true then K.mul t (GM K t (zadd n q) P m) else GM K t n P m) =
        K.mul (pwR K t ((if b = true then 1 else 0) + cnt m)) (ind K (evenAll (if b = true then selS (zadd n q) P m else selS n P m)))
      rw [FiniteRecChain.ite_neg' _ _ hb, FiniteRecChain.ite_neg' _ _ hb, FiniteRecChain.ite_neg' _ _ hb, GM_eq t n P m h', Nat.zero_add]

def disj : List Nat → List Nat → Prop
  | [], _ => True
  | _ :: _, [] => True
  | a :: x, b :: y => (a = 0 ∨ b = 0) ∧ disj x y

theorem evenAll_disj : ∀ a b : List Nat, disj a b → evenAll (zadd a b) = (evenAll a && evenAll b)
  | [], b, _ => by show evenAll b = (true && evenAll b); cases evenAll b <;> rfl
  | x :: a, [], _ => by
    show evenAll (x :: a) = (evenAll (x :: a) && true)
    cases evenAll (x :: a) <;> rfl
  | x :: a, y :: b, h => by
    show (parity (x + y) && evenAll (zadd a b)) = ((parity x && evenAll a) && (parity y && evenAll b))
    rw [evenAll_disj a b h.2]
    rcases h.1 with e | e
    · rw [e, Nat.zero_add]; show _ = ((true && evenAll a) && _)
      cases evenAll a <;> cases parity y <;> cases evenAll b <;> rfl
    · rw [e, Nat.add_zero]; show _ = (_ && (true && evenAll b))
      cases evenAll a <;> cases parity x <;> cases evenAll b <;> rfl

end S2cSplit

#print axioms S2cSplit.selS
#print axioms S2cSplit.ind
#print axioms S2cSplit.GM_eq
#print axioms S2cSplit.disj
#print axioms S2cSplit.evenAll_disj
