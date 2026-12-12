/-
  lib/HomCert.lean — T46 shared library: resultant certificates for two binary forms (agent2 BSD E1c-3
  "no common zero", generalizing bsd/ResDiv). Any commutative ring; F, G stand for values of the two forms at (X, Z).
    Cop u w                 ∃ s t, s u + t w = 1
    cop_mul, cop_pw         Cop u w, Cop u w' ⇒ Cop u (w w');  Cop X Z ⇒ Cop (X^a) (Z^b)
    cert_zero               u F + v G = c X^N, u' F + v' G = c Z^N, F = G = 0 ⇒ c X^N = c Z^N = 0
    cert_nozd               no zero divisors, c ≠ 0, common zero ⇒ X = Z = 0
    cert_dvd                d ∣ F, d ∣ G ⇒ d ∣ c X^N and d ∣ c Z^N
    cert_gcd                and Cop X Z ⇒ d ∣ c
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RootZeroTest

namespace LibHomCert
open DetChain LibRing

variable {R : Type} (K : CRing R)

def Cop (u w : R) : Prop := Exists fun s => Exists fun t => K.add (K.mul s u) (K.mul t w) = K.one
def Dv (d x : R) : Prop := Exists fun e => x = K.mul d e

/-- **Cop u w, Cop u w' ⇒ Cop u (w w').** -/
theorem cop_mul (u w w' : R) (h1 : Cop K u w) (h2 : Cop K u w') : Cop K u (K.mul w w') :=
  match h1, h2 with
  | ⟨s, t, e1⟩, ⟨s', t', e2⟩ => ⟨K.add (K.mul s (K.add (K.mul s' u) (K.mul t' w'))) (K.mul (K.mul t w) s'), K.mul t t', by
      have e : K.add (K.mul (K.add (K.mul s (K.add (K.mul s' u) (K.mul t' w'))) (K.mul (K.mul t w) s')) u)
          (K.mul (K.mul t t') (K.mul w w'))
          = K.mul (K.add (K.mul s u) (K.mul t w)) (K.add (K.mul s' u) (K.mul t' w')) := by lib_ring
      rw [e, e1, e2]; lib_ring⟩

theorem cop_symm (u w : R) (h : Cop K u w) : Cop K w u :=
  match h with
  | ⟨s, t, e⟩ => ⟨t, s, by rw [← e]; lib_ring⟩

theorem cop_one (u : R) : Cop K u K.one := ⟨K.zero, K.one, by lib_ring⟩

theorem cop_pw_r (u w : R) (h : Cop K u w) : ∀ b, Cop K u (pw K w b)
  | 0 => cop_one K u
  | b + 1 => cop_mul K u (pw K w b) w (cop_pw_r u w h b) h

/-- **Cop X Z ⇒ Cop (X^a) (Z^b).** -/
theorem cop_pw (x z : R) (h : Cop K x z) (a b : Nat) : Cop K (pw K x a) (pw K z b) :=
  cop_symm K _ _ (cop_pw_r K (pw K z b) x (cop_symm K _ _ (cop_pw_r K x z h b)) a)

/-- **A common zero kills both certificate right sides.** -/
theorem cert_zero (F G x z c u v u' v' : R) (N : Nat)
    (h1 : K.add (K.mul u F) (K.mul v G) = K.mul c (pw K x N)) (h2 : K.add (K.mul u' F) (K.mul v' G) = K.mul c (pw K z N))
    (hF : F = K.zero) (hG : G = K.zero) :
    K.mul c (pw K x N) = K.zero ∧ K.mul c (pw K z N) = K.zero := by
  rw [hF, hG] at h1 h2
  exact ⟨h1.symm.trans (by lib_ring), h2.symm.trans (by lib_ring)⟩

/-- **No zero divisors and c ≠ 0: a common zero has X = Z = 0.** -/
theorem cert_nozd (hK : NoZD K) (F G x z c u v u' v' : R) (N : Nat)
    (h1 : K.add (K.mul u F) (K.mul v G) = K.mul c (pw K x N)) (h2 : K.add (K.mul u' F) (K.mul v' G) = K.mul c (pw K z N))
    (hc : ¬ c = K.zero) (hF : F = K.zero) (hG : G = K.zero) : x = K.zero ∧ z = K.zero :=
  match cert_zero K F G x z c u v u' v' N h1 h2 hF hG with
  | ⟨ex, ez⟩ =>
    have kx : pw K x N = K.zero := match hK _ _ ex with
      | Or.inl h => absurd h hc
      | Or.inr h => h
    have kz : pw K z N = K.zero := match hK _ _ ez with
      | Or.inl h => absurd h hc
      | Or.inr h => h
    ⟨LibRootZeroTest.pw_eq_zero K hK x N kx, LibRootZeroTest.pw_eq_zero K hK z N kz⟩

/-- **A common divisor of F and G divides c X^N and c Z^N.** -/
theorem cert_dvd (F G x z c u v u' v' d : R) (N : Nat)
    (h1 : K.add (K.mul u F) (K.mul v G) = K.mul c (pw K x N)) (h2 : K.add (K.mul u' F) (K.mul v' G) = K.mul c (pw K z N))
    (hF : Dv K d F) (hG : Dv K d G) : Dv K d (K.mul c (pw K x N)) ∧ Dv K d (K.mul c (pw K z N)) :=
  match hF, hG with
  | ⟨f, ef⟩, ⟨g, eg⟩ =>
    ⟨⟨K.add (K.mul u f) (K.mul v g), by rw [← h1, ef, eg]; lib_ring⟩,
     ⟨K.add (K.mul u' f) (K.mul v' g), by rw [← h2, ef, eg]; lib_ring⟩⟩

/-- **With X, Z coprime, a common divisor of F and G divides c.** -/
theorem cert_gcd (F G x z c u v u' v' d : R) (N : Nat)
    (h1 : K.add (K.mul u F) (K.mul v G) = K.mul c (pw K x N)) (h2 : K.add (K.mul u' F) (K.mul v' G) = K.mul c (pw K z N))
    (hxz : Cop K x z) (hF : Dv K d F) (hG : Dv K d G) : Dv K d c :=
  match cert_dvd K F G x z c u v u' v' d N h1 h2 hF hG, cop_pw K x z hxz N N with
  | ⟨⟨a, ea⟩, ⟨b, eb⟩⟩, ⟨s, t, est⟩ => ⟨K.add (K.mul s a) (K.mul t b), by
      have e : c = K.add (K.mul s (K.mul c (pw K x N))) (K.mul t (K.mul c (pw K z N))) := by
        have e0 : K.add (K.mul s (K.mul c (pw K x N))) (K.mul t (K.mul c (pw K z N)))
            = K.mul c (K.add (K.mul s (pw K x N)) (K.mul t (pw K z N))) := by lib_ring
        rw [e0, est]; lib_ring
      rw [e, ea, eb]; lib_ring⟩

end LibHomCert

#print axioms LibHomCert.cop_mul
#print axioms LibHomCert.cop_symm
#print axioms LibHomCert.cop_one
#print axioms LibHomCert.cop_pw_r
#print axioms LibHomCert.cop_pw
#print axioms LibHomCert.cert_zero
#print axioms LibHomCert.cert_nozd
#print axioms LibHomCert.cert_dvd
#print axioms LibHomCert.cert_gcd
