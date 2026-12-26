/-
  bsd/KQuo.lean — BSD goal T39F-E1e-3a (a computable quotient, toward a field datum for K = Q[t]/(g)): the remainder
  pmodAux g f a of stmt/bsdf/Sha subtracts (top coefficient) t^k g at each step; pquoAux g f a adds up these
  multiples, so that
      a = pmodAux g f a + pquoAux g f a * g        coefficientwise                              (quo_spec)
  for every fuel f. This is the witness that bsd/KRed.pmodAux_cong only asserts to exist, written as a function, so
  that the extended Euclid algorithm (and the inverse in K) can be computed.
    pquoAux, pquo   the quotient
    q4              the coefficient identity of one step
    quo_spec        the statement
  Lean 4 core plus bsd/KRed. Proofs by hand.
-/
import bsd.KRed

namespace KQuo
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed

/-- The quotient accumulated by pmodAux. -/
def pquoAux (g : QP) : Nat → QP → QP
  | 0, _ => []
  | f + 1, a =>
    if (pnorm a).length < g.length then []
    else padd (pscale (lastD (pnorm a) zeroQ) (pshift ((pnorm a).length - g.length) [oneQ]))
      (pquoAux g f (padd (pnorm a) (pscale (negQ (lastD (pnorm a) zeroQ)) (pshift ((pnorm a).length - g.length) g))))

/-- The quotient of a by the monic g. -/
def pquo (g a : QP) : QP := pquoAux g (a.length + 1) a

theorem q4 (a a1 r q c s : Q) (h1 : a1 = addQ a (mulQ (negQ c) s)) (h2 : a1 = addQ r q) :
    a = addQ r (addQ (mulQ c s) q) := by
  have e : a = addQ a1 (mulQ c s) := by
    rw [h1]
    show a = ratR.add (ratR.add a (ratR.mul (ratR.neg c) s)) (ratR.mul c s)
    lib_ring
  rw [e, h2]
  show ratR.add (ratR.add r q) (ratR.mul c s) = ratR.add r (ratR.add (ratR.mul c s) q)
  lib_ring

theorem q5 (a b : Q) (h : a = b) : a = addQ b zeroQ := by
  rw [h]
  show b = ratR.add b ratR.zero
  lib_ring

theorem base (g a : QP) : CEq a (padd (pnorm a) (pmul [] g)) := fun j => by
  rw [coef_padd]
  exact q5 _ _ (coef_pnorm a j).symm

/-- **a = pmodAux g f a + pquoAux g f a * g.** -/
theorem quo_spec (g : QP) : ∀ (f : Nat) (a : QP), CEq a (padd (pmodAux g f a) (pmul (pquoAux g f a) g))
  | 0, a => base g a
  | f + 1, a => by
    show CEq a (padd (if (pnorm a).length < g.length then pnorm a
        else pmodAux g f (padd (pnorm a) (pscale (negQ (lastD (pnorm a) zeroQ)) (pshift ((pnorm a).length - g.length) g))))
      (pmul (if (pnorm a).length < g.length then []
        else padd (pscale (lastD (pnorm a) zeroQ) (pshift ((pnorm a).length - g.length) [oneQ]))
          (pquoAux g f (padd (pnorm a) (pscale (negQ (lastD (pnorm a) zeroQ)) (pshift ((pnorm a).length - g.length) g))))) g))
    cases Nat.lt_or_ge (pnorm a).length g.length with
    | inl hl =>
      rw [ite_eq_left hl, ite_eq_left hl]
      exact base g a
    | inr hg =>
      have hn : ¬ (pnorm a).length < g.length := fun hl => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hl hg)
      rw [ite_eq_right hn, ite_eq_right hn]
      generalize lastD (pnorm a) zeroQ = c
      generalize (pnorm a).length - g.length = k
      have ih := quo_spec g f (padd (pnorm a) (pscale (negQ c) (pshift k g)))
      generalize pmodAux g f (padd (pnorm a) (pscale (negQ c) (pshift k g))) = R at ih ⊢
      generalize pquoAux g f (padd (pnorm a) (pscale (negQ c) (pshift k g))) = Qr at ih ⊢
      intro j
      have e1 := ih j
      rw [coef_padd, coef_padd, coef_pscale] at e1
      rw [coef_padd, pmul_padd g _ _ j, coef_padd, pmul_pscale c g (pshift k [oneQ]) j, coef_pscale,
        ← pshift_mul g k j]
      rw [coef_pnorm a j] at e1
      exact q4 _ _ _ _ _ _ rfl e1

end KQuo

#print axioms KQuo.pquoAux
#print axioms KQuo.pquo
#print axioms KQuo.q4
#print axioms KQuo.q5
#print axioms KQuo.base
#print axioms KQuo.quo_spec
