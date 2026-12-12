/-
  lang/LucGaussZ — T43, cycle 515: the integer Gaussian value of f_d and its reduction mod r (step K1, and K2 for r ≡ 1 mod 4).

  P = f_d(n + i) ∈ ℤ[i] (Cyclo4.cyc4 intR), F = P₁² + P₂².
    cpair            (a, b) ↦ (castZ a, castZ b) is a ring map ℤ[i] → K[i]
    red_sum          r | F (F = N ∈ ℕ) ⇒ Q₁² + Q₂² = 0 in 𝔽_r for Q = f_d(n̄ + i) ∈ 𝔽_r[i]
    k2_one           r ≡ 1 (mod 4) prime, r | F ⇒ f_d(n̄ ± ι) = 0 in 𝔽_r for some ι with ι² = −1
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.LucGauss
import lang.HasseDavenport
import lang.IntCast
import lang.EulerHard

namespace Cheb

open FTAChain ZMod LibRing LibInt

variable {R : Type} (K : DetChain.CRing R)

def cpair (x : Int × Int) : R × R := (castZ K x.1, castZ K x.2)

theorem cpair_add (x y : Int × Int) : cpair K ((Cyclo4.cyc4 intR).add x y) = (Cyclo4.cyc4 K).add (cpair K x) (cpair K y) :=
  Prod.ext (IntCast.castZ_add K x.1 y.1) (IntCast.castZ_add K x.2 y.2)

theorem cpair_neg (x : Int × Int) : cpair K ((Cyclo4.cyc4 intR).neg x) = (Cyclo4.cyc4 K).neg (cpair K x) :=
  Prod.ext (HasseDavenport.castZ_neg K x.1) (HasseDavenport.castZ_neg K x.2)

theorem cpair_mul (x y : Int × Int) : cpair K ((Cyclo4.cyc4 intR).mul x y) = (Cyclo4.cyc4 K).mul (cpair K x) (cpair K y) := by
  apply Prod.ext
  · show castZ K (x.1 * y.1 + -(x.2 * y.2)) = K.add (K.mul (castZ K x.1) (castZ K y.1)) (K.neg (K.mul (castZ K x.2) (castZ K y.2)))
    rw [IntCast.castZ_add, HasseDavenport.castZ_neg, HasseDavenport.castZ_mul, HasseDavenport.castZ_mul]
  · show castZ K (x.1 * y.2 + x.2 * y.1) = K.add (K.mul (castZ K x.1) (castZ K y.2)) (K.mul (castZ K x.2) (castZ K y.1))
    rw [IntCast.castZ_add, HasseDavenport.castZ_mul, HasseDavenport.castZ_mul]

theorem cpair_one : cpair K (Cyclo4.cyc4 intR).one = (Cyclo4.cyc4 K).one :=
  Prod.ext (show K.add K.one K.zero = K.one by lib_ring) rfl

theorem red_sum (m n d N : Nat)
    (hN : (fd (Cyclo4.cyc4 intR) (Int.ofNat n, 1) d).1 * (fd (Cyclo4.cyc4 intR) (Int.ofNat n, 1) d).1 +
      (fd (Cyclo4.cyc4 intR) (Int.ofNat n, 1) d).2 * (fd (Cyclo4.cyc4 intR) (Int.ofNat n, 1) d).2 = Int.ofNat N)
    (hr : Dv (m + 1) N) :
    (ring m).add ((ring m).mul (fd (Cyclo4.cyc4 (ring m)) (castN (ring m) n, (ring m).one) d).1 (fd (Cyclo4.cyc4 (ring m)) (castN (ring m) n, (ring m).one) d).1)
      ((ring m).mul (fd (Cyclo4.cyc4 (ring m)) (castN (ring m) n, (ring m).one) d).2 (fd (Cyclo4.cyc4 (ring m)) (castN (ring m) n, (ring m).one) d).2) = (ring m).zero := by
  have hmap := fd_map (Cyclo4.cyc4 intR) (Cyclo4.cyc4 (ring m)) (cpair (ring m)) (cpair_add _) (cpair_mul _) (cpair_neg _) (cpair_one _) (Int.ofNat n, 1) d
  have hc : cpair (ring m) ((Int.ofNat n, 1) : Int × Int) = (castN (ring m) n, (ring m).one) :=
    Prod.ext rfl (show (ring m).add (ring m).one (ring m).zero = (ring m).one by lib_ring)
  rw [hc] at hmap
  rw [← hmap]
  generalize fd (Cyclo4.cyc4 intR) (Int.ofNat n, 1) d = P at hN
  show (ring m).add ((ring m).mul (castZ (ring m) P.1) (castZ (ring m) P.1)) ((ring m).mul (castZ (ring m) P.2) (castZ (ring m) P.2)) = _
  rw [← HasseDavenport.castZ_mul, ← HasseDavenport.castZ_mul, ← IntCast.castZ_add, hN]
  show castN (ring m) N = _
  rw [IntCast.castN_mk]
  exact Subtype.ext (dv_md_zero m N hr)

theorem k2_one (m n d N : Nat) (hpr : ∀ e, Dv e (2 * m + 1 + 1 + 1) → e = 1 ∨ e = 2 * m + 1 + 1 + 1)
    (h4 : ∃ k, m + 1 = 2 * k)
    (hN : (fd (Cyclo4.cyc4 intR) (Int.ofNat n, 1) d).1 * (fd (Cyclo4.cyc4 intR) (Int.ofNat n, 1) d).1 +
      (fd (Cyclo4.cyc4 intR) (Int.ofNat n, 1) d).2 * (fd (Cyclo4.cyc4 intR) (Int.ofNat n, 1) d).2 = Int.ofNat N)
    (hr : Dv (2 * m + 1 + 1 + 1) N) :
    ∃ ι : Zp (2 * m + 1 + 1), (ring (2 * m + 1 + 1)).mul ι ι = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one ∧
      (fd (ring (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).add (castN (ring (2 * m + 1 + 1)) n) ι) d = (ring (2 * m + 1 + 1)).zero ∨
       fd (ring (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).add (castN (ring (2 * m + 1 + 1)) n) ((ring (2 * m + 1 + 1)).neg ι)) d = (ring (2 * m + 1 + 1)).zero) := by
  obtain ⟨k, hk⟩ := h4
  have hm1 : Frobenius.pw (ring (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) (m + 1) = (ring (2 * m + 1 + 1)).one := by
    rw [hk, ← TwoPower.pwpow]
    have e : Frobenius.pw (ring (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) 2 = (ring (2 * m + 1 + 1)).one := by
      show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).one _) _ = _; lib_ring
    rw [e]; exact TwoPower.pwone _ k
  obtain ⟨ι, hι⟩ := EulerHard.euler_hard m hpr _ hm1
  exact ⟨ι, hι, gauss_root (ring (2 * m + 1 + 1)) (ZMod.nozd (2 * m + 1) hpr) _ _ hι d (red_sum (2 * m + 1 + 1) n d N hN hr)⟩

end Cheb

#print axioms Cheb.cpair_add
#print axioms Cheb.cpair_neg
#print axioms Cheb.cpair_mul
#print axioms Cheb.cpair_one
#print axioms Cheb.red_sum
#print axioms Cheb.k2_one
