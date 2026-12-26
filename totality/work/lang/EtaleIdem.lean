/-
  lang/EtaleIdem — LGL Shimura step, piece E1 (a rational root splits off an étale algebra). In a commutative ring P
  (for example R[x]) let f = (x − r) q, and let β be a constant with q β − 1 = (x − r) h (β = q(r)⁻¹ = b(r), which
  exists for an étale certificate since q(r) = f'(r) is a unit, lang/StdEtaleLift). Then e = q β satisfies
      e² − e = f (β h)          (idem: e is an idempotent modulo f)
      (x − r) e = f β           (kill: e is supported at the root, (x − r) e ≡ 0 mod f)
      1 − e = −(x − r) h        (one_minus: 1 − e lies in the ideal (x − r))
  so modulo f the ring splits as P/(f) = e P/(f) × (1 − e) P/(f), the first factor being P/(x − r) = R (evaluation
  at r) and the second P/(q): Spec of an étale algebra is a disjoint union of the rational point and the rest.
    idem, kill, one_minus, orth
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace EtaleIdem

open DetChain LibRing

section
variable {P : Type} (K : CRing P)

/-- **e = q β is an idempotent modulo f = (x − r) q.** -/
theorem idem (f x r q β h : P) (hf : f = K.mul (K.add x (K.neg r)) q)
    (hh : K.add (K.mul q β) (K.neg K.one) = K.mul (K.add x (K.neg r)) h) :
    K.add (K.mul (K.mul q β) (K.mul q β)) (K.neg (K.mul q β)) = K.mul f (K.mul β h) := by
  have e : K.add (K.mul (K.mul q β) (K.mul q β)) (K.neg (K.mul q β))
      = K.mul (K.mul q β) (K.add (K.mul q β) (K.neg K.one)) := by lib_ring
  rw [e, hh, hf]
  lib_ring

/-- **(x − r) e = f β.** -/
theorem kill (f x r q β : P) (hf : f = K.mul (K.add x (K.neg r)) q) :
    K.mul (K.add x (K.neg r)) (K.mul q β) = K.mul f β := by
  rw [hf]
  lib_ring

/-- **1 − e = −(x − r) h lies in the ideal (x − r).** -/
theorem one_minus (x r q β h : P) (hh : K.add (K.mul q β) (K.neg K.one) = K.mul (K.add x (K.neg r)) h) :
    K.add K.one (K.neg (K.mul q β)) = K.neg (K.mul (K.add x (K.neg r)) h) := by
  rw [← hh]
  lib_ring

/-- **e (1 − e) = − f (β h): the two idempotents are orthogonal modulo f.** -/
theorem orth (f x r q β h : P) (hf : f = K.mul (K.add x (K.neg r)) q)
    (hh : K.add (K.mul q β) (K.neg K.one) = K.mul (K.add x (K.neg r)) h) :
    K.mul (K.mul q β) (K.add K.one (K.neg (K.mul q β))) = K.neg (K.mul f (K.mul β h)) := by
  rw [← idem K f x r q β h hf hh]
  lib_ring

end

end EtaleIdem

#print axioms EtaleIdem.idem
#print axioms EtaleIdem.kill
#print axioms EtaleIdem.one_minus
#print axioms EtaleIdem.orth
