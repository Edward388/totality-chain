/-
  ym/VLrRec — T45, G78m 6f-A′-2c (the L = ∞ piece of heat-lr), the algebra of the two-step recursion.  Let
      c(n+2) = c(n) + 2·Q^((n+2)²)·G(n+2)                (G(j) = S2 − j²·S0, the moments of the parity class of j)
      T(n)   = (n+2)·Q^(2n+3)·c(n) − (n+1)·c(n+1)         (heat-lr is T ≥ 0)
      KK(n)  = (n+2)(n+3) − (n+1)(n+4)·Q⁴,   P(n) = (n+4)·Q²·G(n+2) − (n+3)·G(n+3)
      I(n)   = 2·Q^((n+3)²)·(n+2)·P(n) − KK(n)·c(n+1)
      J(n)   = (n+2)·P(n)·KK(n+2) − Q^(4n+16)·(n+4)·P(n+2)·KK(n) + KK(n)·KK(n+2)·G(n+3)
    t_step    (n+2)·T(n+2) = (n+4)·Q⁴·T(n) + I(n)
    i_step    KK(n)·I(n+2) = KK(n+2)·I(n) − 2·Q^((n+3)²)·J(n)
  so the sign of T along n, n+2, n+4, … is governed by the explicit J (VOneCut).  Lean 4 core only, no axioms.
-/
import ym.VOneCut
import ym.RingZ

namespace VLrRec

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R)

def KK (Q : R) (n : Nat) : R :=
  K.add (K.mul (cN K (n + 2)) (cN K (n + 3))) (K.neg (K.mul (K.mul (cN K (n + 1)) (cN K (n + 4))) (pwR K Q 4)))

def PP (Q : R) (G : Nat → R) (n : Nat) : R :=
  K.add (K.mul (K.mul (cN K (n + 4)) (pwR K Q 2)) (G (n + 2))) (K.neg (K.mul (cN K (n + 3)) (G (n + 3))))

def TT (Q : R) (c : Nat → R) (n : Nat) : R :=
  K.add (K.mul (K.mul (cN K (n + 2)) (pwR K Q (2 * n + 3))) (c n)) (K.neg (K.mul (cN K (n + 1)) (c (n + 1))))

def II (Q : R) (G c : Nat → R) (n : Nat) : R :=
  K.add (K.mul (K.mul (cN K 2) (pwR K Q ((n + 3) * (n + 3)))) (K.mul (cN K (n + 2)) (PP K Q G n))) (K.neg (K.mul (KK K Q n) (c (n + 1))))

def JJ (Q : R) (G : Nat → R) (n : Nat) : R :=
  K.add (K.add (K.mul (K.mul (cN K (n + 2)) (PP K Q G n)) (KK K Q (n + 2)))
      (K.neg (K.mul (pwR K Q (4 * n + 16)) (K.mul (K.mul (cN K (n + 4)) (PP K Q G (n + 2))) (KK K Q n)))))
    (K.mul (K.mul (KK K Q n) (KK K Q (n + 2))) (G (n + 3)))

/-- the recursion of c -/
def Rec (Q : R) (G c : Nat → R) (n : Nat) : Prop :=
  c (n + 2) = K.add (c n) (K.mul (K.mul (cN K 2) (pwR K Q ((n + 2) * (n + 2)))) (G (n + 2)))

theorem cs (n : Nat) : cN K (n + 1) = K.add K.one (cN K n) := rfl

theorem t_step (Q : R) (G c : Nat → R) (n : Nat) (r0 : Rec K Q G c n) (r1 : Rec K Q G c (n + 1)) :
    K.mul (cN K (n + 2)) (TT K Q c (n + 2)) = K.add (K.mul (K.mul (cN K (n + 4)) (pwR K Q 4)) (TT K Q c n)) (II K Q G c n) := by
  have r1' : c (n + 2 + 1) = K.add (c (n + 1)) (K.mul (K.mul (cN K 2) (pwR K Q ((n + 3) * (n + 3)))) (G (n + 3))) := r1
  have r0' : c (n + 2) = K.add (c n) (K.mul (K.mul (cN K 2) (pwR K Q ((n + 2) * (n + 2)))) (G (n + 2))) := r0
  have e1 : pwR K Q (2 * (n + 2) + 3) = K.mul (pwR K Q (2 * n + 3)) (pwR K Q 4) := by
    rw [← GKS.pwR_add K Q (2 * n + 3) 4, show 2 * (n + 2) + 3 = 2 * n + 3 + 4 by lib_nat]
  have e2 : K.mul (pwR K Q ((n + 3) * (n + 3))) (pwR K Q 2)
      = K.mul (K.mul (pwR K Q (2 * n + 3)) (pwR K Q 4)) (pwR K Q ((n + 2) * (n + 2))) := by
    rw [← GKS.pwR_add, ← GKS.pwR_add, ← GKS.pwR_add, show (n + 3) * (n + 3) + 2 = 2 * n + 3 + 4 + (n + 2) * (n + 2) by lib_nat]
  unfold II TT KK PP
  rw [r1', r0', e1, show n + 2 + 2 = n + 4 by rfl, show n + 2 + 1 = n + 3 by rfl]
  have c2 : cN K (n + 2) = K.add K.one (cN K (n + 1)) := rfl
  have c3 : cN K (n + 3) = K.add K.one (K.add K.one (cN K (n + 1))) := rfl
  have c4 : cN K (n + 4) = K.add K.one (K.add K.one (K.add K.one (cN K (n + 1)))) := rfl
  rw [c2, c3, c4]
  have key : ∀ N c0 c1 g2 g3 q3 q4 q2 A B : R, K.mul B q2 = K.mul (K.mul q3 q4) A →
      K.mul (K.add K.one N) (K.add (K.mul (K.mul (K.add K.one (K.add K.one (K.add K.one N))) (K.mul q3 q4)) (K.add c0 (K.mul (K.mul (cN K 2) A) g2)))
          (K.neg (K.mul (K.add K.one (K.add K.one N)) (K.add c1 (K.mul (K.mul (cN K 2) B) g3)))))
        = K.add (K.mul (K.mul (K.add K.one (K.add K.one (K.add K.one N))) q4) (K.add (K.mul (K.mul (K.add K.one N) q3) c0) (K.neg (K.mul N c1))))
          (K.add (K.mul (K.mul (cN K 2) B) (K.mul (K.add K.one N)
              (K.add (K.mul (K.mul (K.add K.one (K.add K.one (K.add K.one N))) q2) g2) (K.neg (K.mul (K.add K.one (K.add K.one N)) g3)))))
            (K.neg (K.mul (K.add (K.mul (K.add K.one N) (K.add K.one (K.add K.one N))) (K.neg (K.mul (K.mul N (K.add K.one (K.add K.one (K.add K.one N)))) q4))) c1))) := by
    intro N c0 c1 g2 g3 q3 q4 q2 A B h
    have s : K.mul (K.mul (cN K 2) B) (K.mul (K.add K.one N)
              (K.add (K.mul (K.mul (K.add K.one (K.add K.one (K.add K.one N))) q2) g2) (K.neg (K.mul (K.add K.one (K.add K.one N)) g3))))
        = K.add (K.mul (K.mul B q2) (K.mul (K.mul (cN K 2) (K.add K.one N)) (K.mul (K.add K.one (K.add K.one (K.add K.one N))) g2)))
          (K.neg (K.mul (K.mul (cN K 2) B) (K.mul (K.add K.one N) (K.mul (K.add K.one (K.add K.one N)) g3)))) := by
      generalize cN K 2 = two
      ring_z
    rw [s, h]
    unfold SU2Char.cN
    ring_z
  exact key _ _ _ _ _ _ _ _ _ _ e2

theorem i_step (Q : R) (G c : Nat → R) (n : Nat) (r1 : Rec K Q G c (n + 1)) :
    K.mul (KK K Q n) (II K Q G c (n + 2))
      = K.add (K.mul (KK K Q (n + 2)) (II K Q G c n)) (K.neg (K.mul (K.mul (cN K 2) (pwR K Q ((n + 3) * (n + 3)))) (JJ K Q G n))) := by
  have r1' : c (n + 2 + 1) = K.add (c (n + 1)) (K.mul (K.mul (cN K 2) (pwR K Q ((n + 3) * (n + 3)))) (G (n + 3))) := r1
  have e : pwR K Q ((n + 2 + 3) * (n + 2 + 3)) = K.mul (pwR K Q ((n + 3) * (n + 3))) (pwR K Q (4 * n + 16)) := by
    rw [← GKS.pwR_add, show (n + 2 + 3) * (n + 2 + 3) = (n + 3) * (n + 3) + (4 * n + 16) by lib_nat]
  unfold II JJ
  rw [r1', e, show n + 2 + 2 = n + 4 by rfl]
  generalize pwR K Q ((n + 3) * (n + 3)) = A
  generalize pwR K Q (4 * n + 16) = B
  generalize PP K Q G n = p
  generalize PP K Q G (n + 2) = p'
  generalize KK K Q n = k
  generalize KK K Q (n + 2) = k'
  generalize cN K (n + 2) = N
  generalize cN K (n + 4) = N'
  generalize c (n + 1) = x
  generalize G (n + 3) = g
  generalize cN K 2 = two
  ring_z

end VLrRec

#print axioms VLrRec.t_step
#print axioms VLrRec.i_step
