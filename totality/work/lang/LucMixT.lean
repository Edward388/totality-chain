/-
  lang/LucMixT — T43, cycle 526: K1, K2, K5′, Q1 at the Gaussian point x = n + t·i (second coordinate t instead of 1).

    gauss_root_t   f_d(n + ti) = A + Bi, A² + B² = 0 (no zero divisors), ι² = −1 ⇒ f_d(n + ιt) = 0 or f_d(n − ιt) = 0
    red_sum_t      r | F = A² + B² (A + Bi = f_d(n + ti) ∈ ℤ[i]) ⇒ Q₁² + Q₂² = 0 in 𝔽_r
    k2_t           r ≡ 1 (mod 4) prime, r | F ⇒ ℓ | r − 1, ℓ | r + 1 or ℓ·1 = 0
    k5_t, no_r3_t  ℓ ≡ 3, r ≡ 3 (mod 4), r ≠ ℓ, r ∤ t ⇒ r ∤ F
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.LucQ1
import lang.LucMix

namespace Cheb

open FTAChain ZMod LibRing LibInt

section G
variable {R : Type} (K : DetChain.CRing R)

theorem gauss_root_t (hnz : ∀ a b : R, K.mul a b = K.zero → a = K.zero ∨ b = K.zero)
    (ι n t : R) (hι : K.mul ι ι = K.neg K.one) (d : Nat)
    (h0 : K.add (K.mul (fd (Cyclo4.cyc4 K) (n, t) d).1 (fd (Cyclo4.cyc4 K) (n, t) d).1)
      (K.mul (fd (Cyclo4.cyc4 K) (n, t) d).2 (fd (Cyclo4.cyc4 K) (n, t) d).2) = K.zero) :
    fd K (K.add n (K.mul ι t)) d = K.zero ∨ fd K (K.add n (K.mul (K.neg ι) t)) d = K.zero := by
  have hι' : K.mul (K.neg ι) (K.neg ι) = K.neg K.one := by rw [← hι]; lib_ring
  have hadd : ∀ (j : R) (x y : R × R), gmap K j ((Cyclo4.cyc4 K).add x y) = K.add (gmap K j x) (gmap K j y) := fun j x y => by
    show K.add (K.add x.1 y.1) (K.mul j (K.add x.2 y.2)) = K.add (K.add x.1 (K.mul j x.2)) (K.add y.1 (K.mul j y.2)); lib_ring
  have hneg : ∀ (j : R) (x : R × R), gmap K j ((Cyclo4.cyc4 K).neg x) = K.neg (gmap K j x) := fun j x => by
    show K.add (K.neg x.1) (K.mul j (K.neg x.2)) = K.neg (K.add x.1 (K.mul j x.2)); lib_ring
  have hone : ∀ j : R, gmap K j (Cyclo4.cyc4 K).one = K.one := fun j => by
    show K.add K.one (K.mul j K.zero) = K.one; lib_ring
  have e1 := fd_map (Cyclo4.cyc4 K) K (gmap K ι) (hadd ι) (gmap_mul K ι hι) (hneg ι) (hone ι) (n, t) d
  have e2 := fd_map (Cyclo4.cyc4 K) K (gmap K (K.neg ι)) (hadd _) (gmap_mul K _ hι') (hneg _) (hone _) (n, t) d
  have g1 : gmap K ι (n, t) = K.add n (K.mul ι t) := rfl
  have g2 : gmap K (K.neg ι) (n, t) = K.add n (K.mul (K.neg ι) t) := rfl
  rw [g1] at e1; rw [g2] at e2
  generalize fd (Cyclo4.cyc4 K) (n, t) d = P at h0 e1 e2
  have hprod : K.mul (gmap K ι P) (gmap K (K.neg ι) P) = K.zero := by
    show K.mul (K.add P.1 (K.mul ι P.2)) (K.add P.1 (K.mul (K.neg ι) P.2)) = K.zero
    rw [← h0]
    calc _ = K.add (K.add (K.mul P.1 P.1) (K.mul P.2 P.2)) (K.mul (K.mul P.2 P.2) (K.add (K.neg (K.mul ι ι)) (K.neg K.one))) := by lib_ring
      _ = _ := by rw [hι]; lib_ring
  rcases hnz _ _ hprod with h | h
  · exact Or.inl (e1.symm.trans h)
  · exact Or.inr (e2.symm.trans h)

end G

theorem red_sum_t (m n t d N : Nat)
    (hN : (fd (Cyclo4.cyc4 intR) (Int.ofNat n, Int.ofNat t) d).1 * (fd (Cyclo4.cyc4 intR) (Int.ofNat n, Int.ofNat t) d).1 +
      (fd (Cyclo4.cyc4 intR) (Int.ofNat n, Int.ofNat t) d).2 * (fd (Cyclo4.cyc4 intR) (Int.ofNat n, Int.ofNat t) d).2 = Int.ofNat N)
    (hr : Dv (m + 1) N) :
    (ring m).add ((ring m).mul (fd (Cyclo4.cyc4 (ring m)) (castN (ring m) n, castN (ring m) t) d).1 (fd (Cyclo4.cyc4 (ring m)) (castN (ring m) n, castN (ring m) t) d).1)
      ((ring m).mul (fd (Cyclo4.cyc4 (ring m)) (castN (ring m) n, castN (ring m) t) d).2 (fd (Cyclo4.cyc4 (ring m)) (castN (ring m) n, castN (ring m) t) d).2) = (ring m).zero := by
  have hmap := fd_map (Cyclo4.cyc4 intR) (Cyclo4.cyc4 (ring m)) (cpair (ring m)) (cpair_add _) (cpair_mul _) (cpair_neg _) (cpair_one _) (Int.ofNat n, Int.ofNat t) d
  have hc : cpair (ring m) ((Int.ofNat n, Int.ofNat t) : Int × Int) = (castN (ring m) n, castN (ring m) t) := rfl
  rw [hc] at hmap
  rw [← hmap]
  generalize fd (Cyclo4.cyc4 intR) (Int.ofNat n, Int.ofNat t) d = P at hN
  show (ring m).add ((ring m).mul (castZ (ring m) P.1) (castZ (ring m) P.1)) ((ring m).mul (castZ (ring m) P.2) (castZ (ring m) P.2)) = _
  rw [← HasseDavenport.castZ_mul, ← HasseDavenport.castZ_mul, ← IntCast.castZ_add, hN]
  show castN (ring m) N = _
  rw [IntCast.castN_mk]
  exact Subtype.ext (dv_md_zero m N hr)

theorem k2_t (m n t d N j : Nat) (hpr : ∀ e, Dv e (2 * m + 1 + 1 + 1) → e = 1 ∨ e = 2 * m + 1 + 1 + 1)
    (h4 : ∃ k, m + 1 = 2 * k) (hl : ∀ e, Dv e (j + 1 + 1) → e = 1 ∨ e = j + 1 + 1) (hjd : j + 1 + 1 = 2 * d + 1)
    (hN : (fd (Cyclo4.cyc4 intR) (Int.ofNat n, Int.ofNat t) d).1 * (fd (Cyclo4.cyc4 intR) (Int.ofNat n, Int.ofNat t) d).1 +
      (fd (Cyclo4.cyc4 intR) (Int.ofNat n, Int.ofNat t) d).2 * (fd (Cyclo4.cyc4 intR) (Int.ofNat n, Int.ofNat t) d).2 = Int.ofNat N)
    (hr : Dv (2 * m + 1 + 1 + 1) N) :
    Dv (j + 1 + 1) (2 * m + 1 + 1) ∨ Dv (j + 1 + 1) (2 * m + 1 + 1 + 1 + 1) ∨
      geo (ring (2 * m + 1 + 1)) (ring (2 * m + 1 + 1)).one (j + 1 + 1) = (ring (2 * m + 1 + 1)).zero := by
  obtain ⟨k, hk⟩ := h4
  have hm1 : Frobenius.pw (ring (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) (m + 1) = (ring (2 * m + 1 + 1)).one := by
    rw [hk, ← TwoPower.pwpow]
    have e : Frobenius.pw (ring (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) 2 = (ring (2 * m + 1 + 1)).one := by
      show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one _) _ = _; lib_ring
    rw [e]; exact TwoPower.pwone _ k
  obtain ⟨ι, hι⟩ := EulerHard.euler_hard m hpr _ hm1
  rcases gauss_root_t (ring (2 * m + 1 + 1)) (ZMod.nozd (2 * m + 1) hpr) ι _ _ hι d (red_sum_t (2 * m + 1 + 1) n t d N hN hr) with h | h
  · exact root m hpr j d hl hjd (Fp2Sqrt.two_ne m) _ h
  · exact root m hpr j d hl hjd (Fp2Sqrt.two_ne m) _ h

variable (e : Nat)

local notation "𝔽" => ring (2 * (2 * e) + 1 + 1)
local notation "𝔾" => Cyclo4.cyc4 (ring (2 * (2 * e) + 1 + 1))

theorem k5_t (c : Nat) (hpr : ∀ d, Dv d (2 * (2 * e) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * e) + 1 + 1 + 1)
    (hl : ∀ d, Dv d (2 * (2 * c) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * c) + 1 + 1 + 1)
    (hlr : Dv (2 * (2 * c) + 1 + 1 + 1) (2 * (2 * e) + 1 + 1 + 1) → False) (n t : Zp (2 * (2 * e) + 1 + 1))
    (ht : t ≠ (𝔽).zero) (hf : fd 𝔾 (n, t) (2 * c + 1) = (𝔾).zero) : False := by
  have hp : Frobenius.nsm 𝔾 (2 * (2 * e) + 1 + 1 + 1) (𝔾).one = (𝔾).zero := by
    show Frobenius.nsm _ _ ((𝔽).one, (𝔽).zero) = _
    rw [c_nsm_e, char_p]; rfl
  have hk := euler_nat (2 * c) (2 * (2 * e) + 1 + 1 + 1) hl hlr
  rw [show 2 * (2 * c) + 1 + 1 + 1 = 2 * (2 * c + 1) + 1 by lib_nat] at hk
  have hfix := root_fix 𝔾 (2 * (2 * e) + 1) (2 * c + 1) (2 * e + 1) hpr (by lib_nat) hp (n, t) hf (2 * c + 1) hk
  rw [(conj_iter e hpr n t c).2] at hfix
  have h1 : (𝔽).neg t = t := congrArg Prod.snd hfix
  have h2 : (𝔽).mul ((𝔽).add (𝔽).one (𝔽).one) t = (𝔽).zero := by
    calc _ = (𝔽).add t t := by lib_ring
      _ = (𝔽).add t ((𝔽).neg t) := by rw [h1]
      _ = _ := by lib_ring
  rcases nozd (2 * (2 * e) + 1) hpr _ _ h2 with h | h
  · exact Fp2Sqrt.two_ne (2 * e) h
  · exact ht h

theorem no_r3_t (c n t N : Nat) (hpr : ∀ d, Dv d (2 * (2 * e) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * e) + 1 + 1 + 1)
    (hl : ∀ d, Dv d (2 * (2 * c) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * c) + 1 + 1 + 1)
    (hlr : Dv (2 * (2 * c) + 1 + 1 + 1) (2 * (2 * e) + 1 + 1 + 1) → False)
    (hrt : Dv (2 * (2 * e) + 1 + 1 + 1) t → False)
    (hN : (fd (Cyclo4.cyc4 intR) (Int.ofNat n, Int.ofNat t) (2 * c + 1)).1 * (fd (Cyclo4.cyc4 intR) (Int.ofNat n, Int.ofNat t) (2 * c + 1)).1 +
      (fd (Cyclo4.cyc4 intR) (Int.ofNat n, Int.ofNat t) (2 * c + 1)).2 * (fd (Cyclo4.cyc4 intR) (Int.ofNat n, Int.ofNat t) (2 * c + 1)).2 = Int.ofNat N)
    (hr : Dv (2 * (2 * e) + 1 + 1 + 1) N) : False := by
  have hs := red_sum_t (2 * (2 * e) + 1 + 1) n t (2 * c + 1) N hN hr
  obtain ⟨h1, h2⟩ := sq_sum_zero e hpr _ _ hs
  have ht : castN (𝔽) t ≠ (𝔽).zero := fun h0 => hrt (dv_of_emb _ t (by rw [emb_mk, ← IntCast.castN_mk]; exact h0))
  exact k5_t e c hpr hl hlr (castN (𝔽) n) (castN (𝔽) t) ht (Prod.ext h1 h2)

end Cheb

#print axioms Cheb.gauss_root_t
#print axioms Cheb.red_sum_t
#print axioms Cheb.k2_t
#print axioms Cheb.k5_t
#print axioms Cheb.no_r3_t
