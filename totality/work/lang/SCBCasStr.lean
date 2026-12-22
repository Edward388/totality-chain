/-
  lang/SCBCasStr — SC_MAP step S11-B5n: Λ L + L Λ on a Lefschetz string over any ring. With c_r = (r + 1)(k − r)
  (cE) and the hypotheses of lang/SCBStringR, the operator X = Λ L + L Λ (casX) acts on L^r p by c_r + c_(r−1)
  (c_(−1) = 0; cP, cas_string): Λ L^(r+1) p = c_r L^r p is lang/SCBStringR.lam_stringR and L Λ L^(r+1) p = c_r L^(r+1) p
  follows by additivity. Writing ofN through sums and products (ofN_mul, two_eq, muC_form), for k = s + 2t the
  eigenvalue on w_t = L^t p is μ_t = 2t(t + s + 1) + s of lang/SCBCasEig (cas_lo), as SCBSepGen.lefB_of_eig needs.
    cE, cP, casX, cas_string, ofN_mul, muC_form, cas_lo
  Lean 4 core plus lang/SCBStringR, lang/SCBCasEig; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBStringR
import lang.SCBCasEig
import lib.RingTac

namespace SCBCasStr

open DetChain LibRing SCBLag SCBStringR
open SCBEig (ofN ofN_add)
open SCBCasEig (muC)

section
variable {R : Type} (K : CRing R)

/-- c_r = (r + 1)(k − r). -/
def cE (r k : Nat) : R := K.mul (K.add (ofN K r) K.one) (K.add (ofN K k) (K.neg (ofN K r)))

/-- c_(r−1), with c_(−1) = 0. -/
def cP (k : Nat) : Nat → R
  | 0 => K.zero
  | r + 1 => cE K r k

/-- X = Λ L + L Λ. -/
def casX (L Λ : (Nat → R) → Nat → R) (v : Nat → R) (i : Nat) : R := K.add (Λ (L v) i) (L (Λ v) i)

/-- **X L^r p = (c_r + c_(r−1)) L^r p.** -/
theorem cas_string (wt : Nat → Nat) (m k : Nat) (L Λ : (Nat → R) → Nat → R) (hL : Lin1 K L)
    (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (L v))
    (hc : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (L (Λ v) i) (K.neg (Λ (L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K (m + k)))) (v i))
    (p : Nat → R) (hp : HomR K wt m p) (hΛp : ∀ j, Λ p j = K.zero) :
    ∀ r i, casX K L Λ (itR L r p) i = K.mul (K.add (cE K r k) (cP K k r)) (itR L r p i)
  | 0, i => by
    show K.add (Λ (itR L (0 + 1) p) i) (L (Λ p) i) = K.mul (K.add (cE K 0 k) K.zero) (p i)
    rw [lam_stringR K wt m k L Λ hL hLw hc p hp hΛp 0 i, zero_map K L hL (Λ p) hΛp i]
    show K.add (K.mul (cE K 0 k) (p i)) K.zero = _
    lib_ring
  | r + 1, i => by
    show K.add (Λ (itR L (r + 1 + 1) p) i) (L (Λ (itR L (r + 1) p)) i)
      = K.mul (K.add (cE K (r + 1) k) (cE K r k)) (itR L (r + 1) p i)
    have e2 : L (Λ (itR L (r + 1) p)) i = K.mul (cE K r k) (itR L (r + 1) p i) := by
      rw [hL.2.2 _ (fun j => K.mul (cE K r k) (itR L r p j)) (lam_stringR K wt m k L Λ hL hLw hc p hp hΛp r) i]
      exact hL.2.1 _ _ i
    rw [lam_stringR K wt m k L Λ hL hLw hc p hp hΛp (r + 1) i, e2]
    show K.add (K.mul (cE K (r + 1) k) (itR L (r + 1) p i)) (K.mul (cE K r k) (itR L (r + 1) p i)) = _
    lib_ring

theorem ofN_mul (a : Nat) : ∀ b, ofN K (a * b) = K.mul (ofN K a) (ofN K b)
  | 0 => by
    show K.zero = K.mul (ofN K a) K.zero
    lib_ring
  | b + 1 => by
    show ofN K (a * b + a) = K.mul (ofN K a) (K.add (ofN K b) K.one)
    rw [ofN_add K (a * b) a, ofN_mul a b]
    lib_ring

theorem two_eq : ofN K 2 = K.add K.one K.one := by
  show K.add (K.add K.zero K.one) K.one = K.add K.one K.one
  lib_ring

/-- μ_t through ofN t and ofN s. -/
theorem muC_form (s t : Nat) : muC K s t
    = K.add (K.mul (K.mul (K.add K.one K.one) (ofN K t)) (K.add (K.add (ofN K t) (ofN K s)) K.one)) (ofN K s) := by
  show ofN K (2 * t * (t + s + 1) + s) = _
  rw [ofN_add K (2 * t * (t + s + 1)) s, ofN_mul K (2 * t) (t + s + 1), ofN_mul K 2 t, two_eq K,
    show ofN K (t + s + 1) = K.add (ofN K (t + s)) K.one from rfl, ofN_add K t s]

/-- **for k = s + 2t the eigenvalue of X on w_t = L^t p is μ_t = 2t(t + s + 1) + s.** -/
theorem cas_lo (s : Nat) : ∀ t, K.add (cE K t (s + 2 * t)) (cP K (s + 2 * t) t) = muC K s t
  | 0 => by
    rw [muC_form K s 0]
    show K.add (K.mul (K.add (ofN K 0) K.one) (K.add (ofN K (s + 2 * 0)) (K.neg (ofN K 0)))) K.zero = _
    show K.add (K.mul (K.add K.zero K.one) (K.add (ofN K s) (K.neg K.zero))) K.zero
      = K.add (K.mul (K.mul (K.add K.one K.one) K.zero) (K.add (K.add K.zero (ofN K s)) K.one)) (ofN K s)
    lib_ring
  | t + 1 => by
    rw [muC_form K s (t + 1)]
    show K.add (K.mul (K.add (ofN K (t + 1)) K.one) (K.add (ofN K (s + 2 * (t + 1))) (K.neg (ofN K (t + 1)))))
      (K.mul (K.add (ofN K t) K.one) (K.add (ofN K (s + 2 * (t + 1))) (K.neg (ofN K t)))) = _
    rw [ofN_add K s (2 * (t + 1)), ofN_mul K 2 (t + 1), two_eq K,
      show ofN K (t + 1) = K.add (ofN K t) K.one from rfl]
    lib_ring

end

end SCBCasStr

#print axioms SCBCasStr.cE
#print axioms SCBCasStr.cP
#print axioms SCBCasStr.casX
#print axioms SCBCasStr.cas_string
#print axioms SCBCasStr.ofN_mul
#print axioms SCBCasStr.two_eq
#print axioms SCBCasStr.muC_form
#print axioms SCBCasStr.cas_lo
