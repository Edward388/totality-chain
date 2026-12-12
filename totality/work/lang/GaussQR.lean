/-
  lang/GaussQR — G1 (T43): quadratic reciprocity from the Gauss sum.

  p = 2m + 3, q = 2r + 3 distinct odd primes, p* = (−1/p)·p, g = Σ χ_p(a) ζ^a ∈ 𝔽_q[C_p]. In 𝔽_q[C_p]:
    g ⋆ g = p*·ζ⁰ − (−1/p)·N   (GaussSum.gauss_sq, cast to 𝔽_q),   g ⋆ N = 0   (Σ χ_p = 0)
  so g^q = (g ⋆ g)^((q−1)/2) ⋆ g = (p*)^((q−1)/2) g, while g^q = (q/p) g (GaussFrob.gauss_frob). The ζ¹ coefficient of g is 1, so
  (q/p) ≡ (p*)^((q−1)/2) ≡ (p*/q) (mod q) (Euler), and both are ±1:
      qr_gauss     (q/p) = (p*/q)
  This is the law of quadratic reciprocity, proved through ℚ(√p*) ⊂ ℚ(ζ_p): the Frobenius of q acts on √p* = g as ζ ↦ ζ^q.
    sq_coef, gB_coef, sq_split, pow_kill, pw_odd, nsm_zero', mono0_mul, castZ_one', cast_chi_q, chi_pm, qr_gauss
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.GaussFrob

namespace GaussQR

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing GroupRingFrob Frobenius QChar ConicSum GaussSum GaussFrob
open LibRing (castZ castN)

variable (m r : Nat)

/-- p* as an element of 𝔽_q. -/
def P : Zp (2 * r + 1 + 1) := castZ (ring (2 * r + 1 + 1)) (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) * Int.ofNat (2 * m + 1 + 1 + 1))
/-- (−1/p) in 𝔽_q. -/
def E : Zp (2 * r + 1 + 1) := castZ (ring (2 * r + 1 + 1)) (chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))
/-- (−1/p)·N. -/
def Bv : V (Zp (2 * r + 1 + 1)) ((2 * m + 1 + 1) + 1) := tb (2 * m + 1 + 1) (fun _ => E m r)
/-- p*·ζ⁰. -/
def Av : V (Zp (2 * r + 1 + 1)) ((2 * m + 1 + 1) + 1) := mono (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (ring (2 * m + 1 + 1)).zero (P m r)

theorem castZ_one' {S : Type} (Kr : CRing S) : castZ Kr 1 = Kr.one := add_zero' Kr Kr.one

theorem gq_coef (a : Zp (2 * m + 1 + 1)) : gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (gq m r) a = castZ (ring (2 * r + 1 + 1)) (chi m a) := by unfold gq; rw [gt_tb]

theorem sq_coef (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (c : Zp (2 * m + 1 + 1)) :
    gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (gmul (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (gq m r) (gq m r)) c = (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul (P m r) (delta (ring (2 * r + 1 + 1)) c (ring (2 * m + 1 + 1)).zero)) ((ring (2 * r + 1 + 1)).neg (E m r)) := by
  rw [gt_mul]
  have e : sumK (ring (2 * r + 1 + 1)) (fun a => (ring (2 * r + 1 + 1)).mul (gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (gq m r) a) (gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (gq m r) ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg a)))) (L (2 * m + 1 + 1))
      = castZ (ring (2 * r + 1 + 1)) (conv m (chi m) (chi m) c) := by
    rw [show conv m (chi m) (chi m) c = sumK LibInt.intR (fun a => chi m a * chi m ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg a))) (ConicSum.L m) from rfl,
      IntCast.castZ_sum]
    exact sumK_ext (ring (2 * r + 1 + 1)) _ _ (fun a => by rw [gq_coef, gq_coef, HasseDavenport.castZ_mul]) _
  rw [e]
  by_cases hc : c = (ring (2 * m + 1 + 1)).zero
  · rw [hc, gauss_zero m hpr]
    unfold delta; rw [ite_pos' _ _ rfl]
    unfold P E
    rw [show chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) * (Int.ofNat (2 * m + 1 + 1 + 1) - 1) = chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) * Int.ofNat (2 * m + 1 + 1 + 1) + -chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) by lib_int,
      IntCast.castZ_add, HasseDavenport.castZ_neg]
    lib_ring
  · rw [gauss_ne m hpr c hc]
    unfold delta; rw [ite_neg' _ _ hc]
    unfold E
    rw [HasseDavenport.castZ_neg]
    lib_ring

theorem gB_coef (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (c : Zp (2 * m + 1 + 1)) : gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (gmul (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (gq m r) (Bv m r)) c = (ring (2 * r + 1 + 1)).zero := by
  rw [gt_mul]
  have e : sumK (ring (2 * r + 1 + 1)) (fun a => (ring (2 * r + 1 + 1)).mul (gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (gq m r) a) (gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (Bv m r) ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg a)))) (L (2 * m + 1 + 1))
      = (ring (2 * r + 1 + 1)).mul (castZ (ring (2 * r + 1 + 1)) (sumK LibInt.intR (chi m) (ConicSum.L m))) (E m r) := by
    rw [IntCast.castZ_sum, sumK_mul]
    exact sumK_ext (ring (2 * r + 1 + 1)) _ _ (fun a => by unfold Bv; rw [gq_coef, gt_tb]) _
  rw [e, show sumK LibInt.intR (chi m) (ConicSum.L m) = 0 from chi_sum m hpr]
  show (ring (2 * r + 1 + 1)).mul (ring (2 * r + 1 + 1)).zero (E m r) = (ring (2 * r + 1 + 1)).zero
  exact zero_mul' (ring (2 * r + 1 + 1)) _

theorem sq_split (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : gmul (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (gq m r) (gq m r) = gadd (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (Av m r) (gneg (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (Bv m r)) :=
  ext (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) _ _ (fun c => by
    rw [sq_coef m r hpr]
    unfold gadd gneg Av Bv
    rw [gt_tb, gt_mono, gt_tb, gt_tb])

theorem pow_kill {S : Type} (G : CRing S) (A B g : S) (h : G.mul B g = G.zero) : ∀ k,
    G.mul (pw G (G.add A (G.neg B)) k) g = G.mul (pw G A k) g
  | 0 => rfl
  | k + 1 => by
    show G.mul (G.mul (pw G (G.add A (G.neg B)) k) (G.add A (G.neg B))) g = G.mul (G.mul (pw G A k) A) g
    have e1 : G.mul (G.mul (pw G (G.add A (G.neg B)) k) (G.add A (G.neg B))) g
        = G.add (G.mul A (G.mul (pw G (G.add A (G.neg B)) k) g)) (G.neg (G.mul (pw G (G.add A (G.neg B)) k) (G.mul B g))) := by lib_ring
    rw [e1, h, pow_kill G A B g h k]
    lib_ring

theorem pw_odd {S : Type} (G : CRing S) (x : S) : ∀ k, pw G x (2 * k + 1) = G.mul (pw G (G.mul x x) k) x
  | 0 => rfl
  | k + 1 => by
    show G.mul (G.mul (pw G x (2 * k + 1)) x) x = G.mul (G.mul (pw G (G.mul x x) k) (G.mul x x)) x
    rw [pw_odd G x k]; lib_ring

theorem nsm_zero' {S : Type} (G : CRing S) : ∀ k, nsm G k G.zero = G.zero
  | 0 => rfl
  | k + 1 => by show G.add (nsm G k G.zero) G.zero = G.zero; rw [nsm_zero' G k]; exact add_zero' G _

theorem mono0_mul (s : Zp (2 * r + 1 + 1)) (u : V (Zp (2 * r + 1 + 1)) ((2 * m + 1 + 1) + 1)) (c : Zp (2 * m + 1 + 1)) :
    gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (gmul (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (mono (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (ring (2 * m + 1 + 1)).zero s) u) c = (ring (2 * r + 1 + 1)).mul s (gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) u c) := by
  rw [gt_mul]
  have e : sumK (ring (2 * r + 1 + 1)) (fun a => (ring (2 * r + 1 + 1)).mul (gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (mono (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (ring (2 * m + 1 + 1)).zero s) a) (gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) u ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg a)))) (L (2 * m + 1 + 1))
      = sumK (ring (2 * r + 1 + 1)) (fun a => (ring (2 * r + 1 + 1)).mul (delta (ring (2 * r + 1 + 1)) a (ring (2 * m + 1 + 1)).zero) ((fun b => (ring (2 * r + 1 + 1)).mul s (gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) u ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg b)))) a)) (L (2 * m + 1 + 1)) :=
    sumK_ext (ring (2 * r + 1 + 1)) _ _ (fun a => by
      rw [gt_mono]
      show (ring (2 * r + 1 + 1)).mul ((ring (2 * r + 1 + 1)).mul s (delta (ring (2 * r + 1 + 1)) a (ring (2 * m + 1 + 1)).zero)) (gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) u ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg a))) = (ring (2 * r + 1 + 1)).mul (delta (ring (2 * r + 1 + 1)) a (ring (2 * m + 1 + 1)).zero) ((ring (2 * r + 1 + 1)).mul s (gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) u ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg a))))
      lib_ring) _
  rw [e]
  refine (pick (ring (2 * r + 1 + 1)) _ (CMInert.complete_allZ (2 * m + 1 + 1) (ring (2 * r + 1 + 1))) _ (ring (2 * m + 1 + 1)).zero).trans ?_
  show (ring (2 * r + 1 + 1)).mul s (gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) u ((ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).zero))) = _
  rw [show (ring (2 * m + 1 + 1)).add c ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).zero) = c by lib_ring]

theorem cast_chi_q (hq : ∀ d, Dv d (2 * r + 1 + 1 + 1) → d = 1 ∨ d = 2 * r + 1 + 1 + 1) (x : Zp (2 * r + 1 + 1)) (hx : x ≠ (ring (2 * r + 1 + 1)).zero) : castZ (ring (2 * r + 1 + 1)) (chi r x) = pw (ring (2 * r + 1 + 1)) x (r + 1) := by
  cases Euler.euler_pm r hq x hx with
  | inl h => rw [chi_one_of r x hx h, h]; exact castZ_one' (ring (2 * r + 1 + 1))
  | inr h =>
    rw [chi_neg_of r x hx (by rw [h]; exact ne_pm r), h]
    show (ring (2 * r + 1 + 1)).neg (castN (ring (2 * r + 1 + 1)) 1) = _
    rw [show castN (ring (2 * r + 1 + 1)) 1 = (ring (2 * r + 1 + 1)).one from add_zero' (ring (2 * r + 1 + 1)) (ring (2 * r + 1 + 1)).one]

theorem chi_pm (n : Nat) (x : Zp (2 * n + 1 + 1)) (hx : x ≠ (ring (2 * n + 1 + 1)).zero) : chi n x = 1 ∨ chi n x = -1 := by
  by_cases h : pw (ring (2 * n + 1 + 1)) x (n + 1) = (ring (2 * n + 1 + 1)).one
  · exact Or.inl (chi_one_of n x hx h)
  · exact Or.inr (chi_neg_of n x hx h)

/-- **Quadratic reciprocity**: (q/p) = (p*/q), p* = (−1/p)·p, through the Gauss sum √p* ∈ ℤ[ζ_p]. -/
theorem qr_gauss (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hq : ∀ d, Dv d (2 * r + 1 + 1 + 1) → d = 1 ∨ d = 2 * r + 1 + 1 + 1) (hQ : nsm (ring (2 * m + 1 + 1)) (2 * r + 1 + 1 + 1) (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero) (hP : P m r ≠ (ring (2 * r + 1 + 1)).zero) :
    chi m (nsm (ring (2 * m + 1 + 1)) (2 * r + 1 + 1 + 1) (ring (2 * m + 1 + 1)).one) = chi r (P m r) := by
  have hB : (gring (ring (2 * r + 1 + 1)) (2 * m + 1 + 1)).mul (Bv m r) (gq m r) = (gring (ring (2 * r + 1 + 1)) (2 * m + 1 + 1)).zero :=
    ext (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) _ _ (fun c => by
      show gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (gmul (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (Bv m r) (gq m r)) c = gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (tb (2 * m + 1 + 1) (fun _ => (ring (2 * r + 1 + 1)).zero)) c
      rw [gm_comm, gB_coef m r hpr, gt_tb])
  have key : gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (pw (gring (ring (2 * r + 1 + 1)) (2 * m + 1 + 1)) (gq m r) (2 * r + 1 + 1 + 1)) (ring (2 * m + 1 + 1)).one = (ring (2 * r + 1 + 1)).mul (pw (ring (2 * r + 1 + 1)) (P m r) (r + 1)) (ring (2 * r + 1 + 1)).one := by
    rw [show 2 * r + 1 + 1 + 1 = 2 * (r + 1) + 1 by lib_nat, pw_odd (gring (ring (2 * r + 1 + 1)) (2 * m + 1 + 1))]
    show gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) ((gring (ring (2 * r + 1 + 1)) (2 * m + 1 + 1)).mul (pw (gring (ring (2 * r + 1 + 1)) (2 * m + 1 + 1)) (gmul (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (gq m r) (gq m r)) (r + 1)) (gq m r)) (ring (2 * m + 1 + 1)).one = _
    rw [sq_split m r hpr]
    show gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) ((gring (ring (2 * r + 1 + 1)) (2 * m + 1 + 1)).mul (pw (gring (ring (2 * r + 1 + 1)) (2 * m + 1 + 1)) ((gring (ring (2 * r + 1 + 1)) (2 * m + 1 + 1)).add (Av m r) ((gring (ring (2 * r + 1 + 1)) (2 * m + 1 + 1)).neg (Bv m r))) (r + 1)) (gq m r)) (ring (2 * m + 1 + 1)).one = _
    rw [pow_kill (gring (ring (2 * r + 1 + 1)) (2 * m + 1 + 1)) _ _ _ hB]
    unfold Av
    rw [mono_pow, nsm_zero']
    show gt (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (gmul (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (mono (ring (2 * r + 1 + 1)) (2 * m + 1 + 1) (ring (2 * m + 1 + 1)).zero (pw (ring (2 * r + 1 + 1)) (P m r) (r + 1))) (gq m r)) (ring (2 * m + 1 + 1)).one = _
    rw [mono0_mul, gq_coef, chi_one m, castZ_one']
  rw [gauss_frob m r hpr hq hQ, gq_coef, chi_one m, castZ_one', (ring (2 * r + 1 + 1)).mul_comm, (ring (2 * r + 1 + 1)).one_mul, (ring (2 * r + 1 + 1)).mul_comm, (ring (2 * r + 1 + 1)).one_mul,
    ← cast_chi_q r hq _ hP] at key
  cases chi_pm m _ (fun e => hQ e) with
  | inl h1 =>
    cases chi_pm r _ hP with
    | inl h2 => rw [h1, h2]
    | inr h2 =>
      rw [h1, h2, castZ_one'] at key
      exact absurd key (fun e => GaussSplit.one_ne_negone (2 * r) (e.trans (by show (ring (2 * r + 1 + 1)).neg (castN (ring (2 * r + 1 + 1)) 1) = _; rw [show castN (ring (2 * r + 1 + 1)) 1 = (ring (2 * r + 1 + 1)).one from add_zero' (ring (2 * r + 1 + 1)) (ring (2 * r + 1 + 1)).one])))
  | inr h1 =>
    cases chi_pm r _ hP with
    | inr h2 => rw [h1, h2]
    | inl h2 =>
      rw [h1, h2, castZ_one'] at key
      exact absurd key.symm (fun e => GaussSplit.one_ne_negone (2 * r) (e.trans (by show (ring (2 * r + 1 + 1)).neg (castN (ring (2 * r + 1 + 1)) 1) = _; rw [show castN (ring (2 * r + 1 + 1)) 1 = (ring (2 * r + 1 + 1)).one from add_zero' (ring (2 * r + 1 + 1)) (ring (2 * r + 1 + 1)).one])))

end GaussQR

#print axioms GaussQR.castZ_one'
#print axioms GaussQR.gq_coef
#print axioms GaussQR.sq_coef
#print axioms GaussQR.gB_coef
#print axioms GaussQR.sq_split
#print axioms GaussQR.pow_kill
#print axioms GaussQR.pw_odd
#print axioms GaussQR.nsm_zero'
#print axioms GaussQR.mono0_mul
#print axioms GaussQR.cast_chi_q
#print axioms GaussQR.chi_pm
#print axioms GaussQR.qr_gauss
