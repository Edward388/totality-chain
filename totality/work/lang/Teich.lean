/-
  lang/Teich — T54, cycle 828 (step 4): **the Teichmüller root modulo p²**, by the square-zero binomial:
    sq0_pow     x² = 0 ⇒ (1 + x)^n = 1 + n·x
    teich       P² = 0 (P = p·1, e.g. in ℤ/p²) ⇒ (1 + P t)^p = 1
  So if r^ℓ = 1 + P t (r^ℓ ≡ 1 mod p), z = r^p has z^ℓ = (r^ℓ)^p = 1 in ℤ/p², and z ≡ r mod p (Fermat): z is the root
  that GEval evaluates at (ι₂(ζ) = z, red(z) = r^t's base).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.GEval
import lib.RingTac

namespace Teich

open Frobenius

variable {A : Type} (K : DetChain.CRing A)

theorem nsm_mulx (n : Nat) (a b : A) : K.mul (nsm K n a) b = nsm K n (K.mul a b) := by
  induction n with
  | zero => show K.mul K.zero b = K.zero; lib_ring
  | succ n ih =>
    show K.mul (K.add (nsm K n a) a) b = K.add (nsm K n (K.mul a b)) (K.mul a b)
    rw [← ih]; lib_ring

theorem nsm_zero (n : Nat) : nsm K n K.zero = K.zero := by
  induction n with
  | zero => rfl
  | succ n ih => show K.add (nsm K n K.zero) K.zero = K.zero; rw [ih]; lib_ring

theorem nsm_one_mul (n : Nat) (x : A) : nsm K n x = K.mul (nsm K n K.one) x := by
  rw [nsm_mulx]
  show nsm K n x = nsm K n (K.mul K.one x)
  rw [show K.mul K.one x = x by lib_ring]

theorem sq0_pow (x : A) (hx : K.mul x x = K.zero) : ∀ n : Nat, pw K (K.add K.one x) n = K.add K.one (nsm K n x)
  | 0 => by show K.one = K.add K.one K.zero; lib_ring
  | n + 1 => by
    show K.mul (pw K (K.add K.one x) n) (K.add K.one x) = K.add K.one (K.add (nsm K n x) x)
    rw [sq0_pow x hx n]
    calc K.mul (K.add K.one (nsm K n x)) (K.add K.one x)
        = K.add (K.add K.one (K.add (nsm K n x) x)) (K.mul (nsm K n x) x) := by lib_ring
      _ = K.add (K.add K.one (K.add (nsm K n x) x)) (nsm K n (K.mul x x)) := by rw [nsm_mulx K n x x]
      _ = _ := by rw [hx, nsm_zero K n]; lib_ring

/-- **(1 + P t)^p = 1 when P = p·1 and P² = 0.** -/
theorem teich (p : Nat) (t : A) (hP : K.mul (nsm K p K.one) (nsm K p K.one) = K.zero) :
    pw K (K.add K.one (K.mul (nsm K p K.one) t)) p = K.one := by
  have hx : K.mul (K.mul (nsm K p K.one) t) (K.mul (nsm K p K.one) t) = K.zero := by
    calc K.mul (K.mul (nsm K p K.one) t) (K.mul (nsm K p K.one) t)
        = K.mul (K.mul (nsm K p K.one) (nsm K p K.one)) (K.mul t t) := by lib_ring
      _ = K.zero := by rw [hP]; lib_ring
  rw [sq0_pow K _ hx p, nsm_one_mul K p (K.mul (nsm K p K.one) t)]
  calc K.add K.one (K.mul (nsm K p K.one) (K.mul (nsm K p K.one) t))
      = K.add K.one (K.mul (K.mul (nsm K p K.one) (nsm K p K.one)) t) := by lib_ring
    _ = K.one := by rw [hP]; lib_ring

end Teich

#print axioms Teich.nsm_mulx
#print axioms Teich.nsm_zero
#print axioms Teich.nsm_one_mul
#print axioms Teich.sq0_pow
#print axioms Teich.teich
