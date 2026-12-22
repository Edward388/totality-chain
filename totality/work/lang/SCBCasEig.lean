/-
  lang/SCBCasEig — SC_MAP step S11-B5m: the eigenvalues of X = Λ L + L Λ on Lefschetz strings and their separation.
  On w_t = L^t p_t and on L^(s+t) p_t the operator Λ L + L Λ acts by μ_t = 2t(t + s + 1) + s (muC). For t < t' with
  t' = t + g + 1 the difference is μ_t' − μ_t = Q + 1 with Q = 2(g + 1)(2t + g + s + 1) + 2g + 1 (q_form, mu_up), so
  with the inverses of the positive integers given as a function inv, the inverse of μ_t − μ_t' is written down
  (invC, invC_spec), as lang/SCBSepGen.lefB_of_eig needs.
    muC, Qn, q_form, mu_up, diff_upC, invC, invC_spec
  Lean 4 core plus lang/SCBSep; proofs by hand (lib_nat, lib_ring), no axioms.
-/
import lang.SCBSep
import lib.RingTac
import lib.Semi

namespace SCBCasEig

open DetChain LibRing SCBLag
open SCBEig (ofN ofN_add)
open SCBSep (gap gap_spec)

/-- the integer Q with μ_(t+g+1) − μ_t = Q + 1. -/
def Qn (s t g : Nat) : Nat := 2 * (g + 1) * (2 * t + g + s + 1) + 2 * g + 1

theorem q_form (s t g : Nat) :
    2 * (t + g + 1) * (t + g + 1 + s + 1) + s = (2 * t * (t + s + 1) + s) + (2 * (g + 1) * (2 * t + g + s + 1) + 2 * g + 1 + 1) := by
  lib_nat

section
variable {R : Type} (K : CRing R)

/-- μ_t = 2t(t + s + 1) + s. -/
def muC (s t : Nat) : R := ofN K (2 * t * (t + s + 1) + s)

theorem mu_up (s t g : Nat) : muC K s (t + g + 1) = K.add (muC K s t) (ofN K (Qn s t g + 1)) := by
  show ofN K (2 * (t + g + 1) * (t + g + 1 + s + 1) + s) = K.add (ofN K (2 * t * (t + s + 1) + s))
    (ofN K (2 * (g + 1) * (2 * t + g + s + 1) + 2 * g + 1 + 1))
  rw [q_form s t g, ofN_add K (2 * t * (t + s + 1) + s) (2 * (g + 1) * (2 * t + g + s + 1) + 2 * g + 1 + 1)]

theorem diff_upC (s t g : Nat) :
    K.add (muC K s t) (K.neg (muC K s (t + g + 1))) = K.neg (ofN K (Qn s t g + 1)) := by
  rw [mu_up K s t g]
  lib_ring

/-- the inverse of μ_t − μ_t', written down from inv. -/
def invC (inv : Nat → R) (s t t' : Nat) : R :=
  match Nat.decLt t t' with
  | isTrue _ => K.neg (inv (Qn s t (gap t t')))
  | isFalse _ => inv (Qn s t' (gap t' t))

/-- **invC t t' inverts μ_t − μ_t' for t ≠ t'.** -/
theorem invC_spec (inv : Nat → R) (hinv : ∀ n, K.mul (inv n) (ofN K (n + 1)) = K.one) (s t t' : Nat) (hne : t ≠ t') :
    K.mul (invC K inv s t t') (K.add (muC K s t) (K.neg (muC K s t'))) = K.one := by
  show K.mul (match Nat.decLt t t' with
    | isTrue _ => K.neg (inv (Qn s t (gap t t')))
    | isFalse _ => inv (Qn s t' (gap t' t))) _ = K.one
  cases Nat.decLt t t' with
  | isTrue hlt =>
    show K.mul (K.neg (inv (Qn s t (gap t t')))) (K.add (muC K s t) (K.neg (muC K s t'))) = K.one
    have key : ∀ g, t + g + 1 = t' →
        K.add (muC K s t) (K.neg (muC K s t')) = K.neg (ofN K (Qn s t g + 1)) := by
      intro g hg
      subst hg
      exact diff_upC K s t g
    rw [key (gap t t') (gap_spec t t' hlt),
      show K.mul (K.neg (inv (Qn s t (gap t t')))) (K.neg (ofN K (Qn s t (gap t t') + 1)))
        = K.mul (inv (Qn s t (gap t t'))) (ofN K (Qn s t (gap t t') + 1)) from by lib_ring]
    exact hinv _
  | isFalse hn =>
    have hle : t' ≤ t := match Nat.lt_or_ge t t' with
      | Or.inl hl => absurd hl hn
      | Or.inr hge => hge
    have hlt : t' < t := lt_of_le_ne t' t hle (fun e => hne e.symm)
    show K.mul (inv (Qn s t' (gap t' t))) (K.add (muC K s t) (K.neg (muC K s t'))) = K.one
    have key : ∀ g, t' + g + 1 = t →
        K.add (muC K s t) (K.neg (muC K s t')) = ofN K (Qn s t' g + 1) := by
      intro g hg
      subst hg
      rw [mu_up K s t' g]
      lib_ring
    rw [key (gap t' t) (gap_spec t' t hlt)]
    exact hinv _

end

end SCBCasEig

#print axioms SCBCasEig.Qn
#print axioms SCBCasEig.q_form
#print axioms SCBCasEig.muC
#print axioms SCBCasEig.mu_up
#print axioms SCBCasEig.diff_upC
#print axioms SCBCasEig.invC
#print axioms SCBCasEig.invC_spec
