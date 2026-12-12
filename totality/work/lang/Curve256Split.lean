/-
  lang/Curve256Split — T48, cycle 733: **256a at the primes with √−1 and √(−√−1) in 𝔽_p (p ≡ 1 mod 8): S² = (2 Re π)²**,
  S = Σ_z χ(z³ + 4z² + 2z), π ∈ ℤ[√−2] of norm p — i.e. a_p(256a)² = (π + π̄)², the curve side up to sign.
    t_m1     T(−1) = 2χ(σ³h)·S                 (Split256)
    t_one    T(−1) = χ(s)·T(1)                  (−1 = s⁴, Jac1)
    curve256_split_sq   S² = 4 (Re π)²          (Jac6.jac_sum, Jac7a.par, Jac7a.uniq_re)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.Jac6
import lang.Jac7a
import lang.Split256

namespace Curve256Split

open FTAChain ZMod YMChain FiniteRecChain DetChain QChar SqCount ConicSum

variable (m : Nat)

theorem t_m1 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h : Zp (2 * m + 1 + 1)) (hh : (K m).add h h = (K m).one) (i s : Zp (2 * m + 1 + 1)) (hi : ((K m).add ((K m).mul i i) (K m).one) = (K m).zero) (hs : ((K m).add ((K m).mul s s) i) = (K m).zero) :
    Jac1.T m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = 2 * (chi m ((K m).mul ((K m).mul ((K m).mul ((K m).mul ((K m).add s s) i) ((K m).mul ((K m).add s s) i)) ((K m).mul ((K m).add s s) i)) h) * (sumK LibInt.intR (fun z => chi m ((K m).mul z ((K m).add ((K m).add ((K m).mul z z) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) z)) ((K m).add (K m).one (K m).one)))) (L m))) := by
  have e := Split256.split256 m hpr h hh i s hi hs
  unfold Jac1.T
  rw [← e]
  exact sumK_ext LibInt.intR _ _ (fun x => by rw [show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) x = (ring (2 * m + 1 + 1)).neg x by lib_ring]) _

theorem t_one (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (i s : Zp (2 * m + 1 + 1)) (hi : ((K m).add ((K m).mul i i) (K m).one) = (K m).zero) (hs : ((K m).add ((K m).mul s s) i) = (K m).zero) (hs0 : s ≠ (ring (2 * m + 1 + 1)).zero) :
    Jac1.T m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = chi m s * Jac1.T m (ring (2 * m + 1 + 1)).one := by
  have e := Jac1.tw_cls m hpr s (ring (2 * m + 1 + 1)).one hs0
  rw [show (ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul s s) ((ring (2 * m + 1 + 1)).mul s s)) = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one by
    rw [show (ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul s s) ((ring (2 * m + 1 + 1)).mul s s)) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul s s) i) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul s s) ((ring (2 * m + 1 + 1)).neg i))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul i i) (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) by lib_ring,
      show ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul s s) i) = (ring (2 * m + 1 + 1)).zero from hs, show ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul i i) (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).zero from hi]; lib_ring] at e
  exact e

/-- **S² = 4 (Re π)²** for 256a at p ≡ 1 (mod 8). -/
theorem curve256_split_sq (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h : Zp (2 * m + 1 + 1)) (hh : (K m).add h h = (K m).one) (i s : Zp (2 * m + 1 + 1)) (hi : ((K m).add ((K m).mul i i) (K m).one) = (K m).zero) (hs : ((K m).add ((K m).mul s s) i) = (K m).zero)
    (g : Zp (2 * m + 1 + 1)) (hg : chi m g = -1) (π : Int × Int) (hπ : Sq2Euclid.nrm π = 2 * m + 1 + 1 + 1) :
    (sumK LibInt.intR (fun z => chi m ((K m).mul z ((K m).add ((K m).add ((K m).mul z z) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) z)) ((K m).add (K m).one (K m).one)))) (L m)) * (sumK LibInt.intR (fun z => chi m ((K m).mul z ((K m).add ((K m).add ((K m).mul z z) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) z)) ((K m).add (K m).one (K m).one)))) (L m)) = 4 * (π.1 * π.1) := by
  obtain ⟨hi0, hs0, hsi, h2⟩ := Genus2.nz m hpr h hh i s hi hs
  have hsg : ((K m).mul ((K m).add s s) i) ≠ (ring (2 * m + 1 + 1)).zero := fun e0 => hsi (by
    have : (K m).mul ((K m).add (K m).one (K m).one) ((K m).mul s i) = (K m).zero := by rw [← e0]; lib_ring
    rcases G4Gen.mul_eq_zero m hpr _ _ this with e1 | e1
    · exact absurd e1 h2
    · exact e1)
  have hh0 : h ≠ (ring (2 * m + 1 + 1)).zero := fun e => PowerSum.one_ne_zero' (2 * m + 1) (by rw [← hh, e]; lib_ring)
  have hs3 : ((K m).mul ((K m).mul ((K m).mul ((K m).mul ((K m).add s s) i) ((K m).mul ((K m).add s s) i)) ((K m).mul ((K m).add s s) i)) h) ≠ (ring (2 * m + 1 + 1)).zero := Jac5.nz_mul m hpr _ _ (Jac5.nz_mul m hpr _ _ (Jac5.nz_mul m hpr _ _ hsg hsg) hsg) hh0
  have hA : Jac1.T m (ring (2 * m + 1 + 1)).one * Jac1.T m (ring (2 * m + 1 + 1)).one = 4 * ((sumK LibInt.intR (fun z => chi m ((K m).mul z ((K m).add ((K m).add ((K m).mul z z) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) z)) ((K m).add (K m).one (K m).one)))) (L m)) * (sumK LibInt.intR (fun z => chi m ((K m).mul z ((K m).add ((K m).add ((K m).mul z z) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) z)) ((K m).add (K m).one (K m).one)))) (L m))) := by
    have e1 := t_one m hpr i s hi hs hs0
    have e2 := t_m1 m hpr h hh i s hi hs
    rw [e1] at e2
    calc Jac1.T m (ring (2 * m + 1 + 1)).one * Jac1.T m (ring (2 * m + 1 + 1)).one = (chi m s * Jac1.T m (ring (2 * m + 1 + 1)).one) * (chi m s * Jac1.T m (ring (2 * m + 1 + 1)).one) := (Jac5.sq_T _ _ (Jac5.chi_unit m hpr s hs0)).symm
      _ = (2 * (chi m ((K m).mul ((K m).mul ((K m).mul ((K m).mul ((K m).add s s) i) ((K m).mul ((K m).add s s) i)) ((K m).mul ((K m).add s s) i)) h) * (sumK LibInt.intR (fun z => chi m ((K m).mul z ((K m).add ((K m).add ((K m).mul z z) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) z)) ((K m).add (K m).one (K m).one)))) (L m)))) * (2 * (chi m ((K m).mul ((K m).mul ((K m).mul ((K m).mul ((K m).add s s) i) ((K m).mul ((K m).add s s) i)) ((K m).mul ((K m).add s s) i)) h) * (sumK LibInt.intR (fun z => chi m ((K m).mul z ((K m).add ((K m).add ((K m).mul z z) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) z)) ((K m).add (K m).one (K m).one)))) (L m)))) := by rw [e2]
      _ = 4 * ((chi m ((K m).mul ((K m).mul ((K m).mul ((K m).mul ((K m).add s s) i) ((K m).mul ((K m).add s s) i)) ((K m).mul ((K m).add s s) i)) h) * (sumK LibInt.intR (fun z => chi m ((K m).mul z ((K m).add ((K m).add ((K m).mul z z) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) z)) ((K m).add (K m).one (K m).one)))) (L m))) * (chi m ((K m).mul ((K m).mul ((K m).mul ((K m).mul ((K m).add s s) i) ((K m).mul ((K m).add s s) i)) ((K m).mul ((K m).add s s) i)) h) * (sumK LibInt.intR (fun z => chi m ((K m).mul z ((K m).add ((K m).add ((K m).mul z z) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) z)) ((K m).add (K m).one (K m).one)))) (L m)))) := by lib_int
      _ = 4 * ((sumK LibInt.intR (fun z => chi m ((K m).mul z ((K m).add ((K m).add ((K m).mul z z) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) z)) ((K m).add (K m).one (K m).one)))) (L m)) * (sumK LibInt.intR (fun z => chi m ((K m).mul z ((K m).add ((K m).add ((K m).mul z z) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) z)) ((K m).add (K m).one (K m).one)))) (L m))) := by rw [Jac5.sq_T _ _ (Jac5.chi_unit m hpr _ hs3)]
  have hsum := Jac6.jac_sum m hpr h hh i s hi hs g hg
  rw [hA] at hsum
  generalize (sumK LibInt.intR (fun z => chi m ((K m).mul z ((K m).add ((K m).add ((K m).mul z z) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) z)) ((K m).add (K m).one (K m).one)))) (L m)) = S at hsum ⊢
  generalize Jac1.T m g = Tg at hsum
  have w0 : 2 * (S * S) + Tg * Tg + -(8 * JacobMoment.P m) = 0 := Jac7a.kill 1 _ (by
    show (2 : Int) * _ = 0
    rw [show (2 : Int) * (2 * (S * S) + Tg * Tg + -(8 * JacobMoment.P m)) = 4 * (S * S) + 2 * (Tg * Tg) + -(16 * JacobMoment.P m) by lib_int, hsum]
    lib_int)
  have h8 : 2 * (S * S) + Tg * Tg = 8 * JacobMoment.P m := by
    calc 2 * (S * S) + Tg * Tg = (2 * (S * S) + Tg * Tg + -(8 * JacobMoment.P m)) + 8 * JacobMoment.P m := by lib_int
      _ = _ := by rw [w0]; lib_int
  obtain ⟨a, b, ha, _, hab⟩ := Jac7a.par _ _ _ h8
  have hu := Jac7a.uniq_re (2 * m + 1) hpr π hπ a b hab
  rw [ha, show 2 * a * (2 * a) = 4 * (a * a) by lib_int, hu]

end Curve256Split

#print axioms Curve256Split.t_m1
#print axioms Curve256Split.t_one
#print axioms Curve256Split.curve256_split_sq
