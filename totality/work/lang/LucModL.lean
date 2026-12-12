/-
  lang/LucModL — T43, cycle 528: F(n) ≡ −1 (mod ℓ) at n = 2 + mt (ℓ = 4c + 3, (m² + 1)^d = −1, ℓ ∤ t).

    val_sum      castN N = Q₁² + Q₂² for Q = f_d(n̄ + t̄i) ∈ 𝔽_r[i] when F = A² + B² = N
    nrm_mul, nrm_pw   the norm a² + b² on K[i] is multiplicative
    modl         emb N = −1 in 𝔽_ℓ
  In 𝔽_ℓ[i] (characteristic ℓ) f_d(x) = (x − 2)^d (LucChar2.fd_char), N(x − 2) = t̄²(m̄² + 1), and t̄^(ℓ−1) = 1.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.LucMixT
import lang.LucNonRes

namespace Cheb

open FTAChain ZMod LibRing LibInt

theorem val_sum (m n t d N : Nat)
    (hN : (fd (Cyclo4.cyc4 intR) (Int.ofNat n, Int.ofNat t) d).1 * (fd (Cyclo4.cyc4 intR) (Int.ofNat n, Int.ofNat t) d).1 +
      (fd (Cyclo4.cyc4 intR) (Int.ofNat n, Int.ofNat t) d).2 * (fd (Cyclo4.cyc4 intR) (Int.ofNat n, Int.ofNat t) d).2 = Int.ofNat N) :
    emb (ring m) N = (ring m).add ((ring m).mul (fd (Cyclo4.cyc4 (ring m)) (emb (ring m) n, emb (ring m) t) d).1 (fd (Cyclo4.cyc4 (ring m)) (emb (ring m) n, emb (ring m) t) d).1)
      ((ring m).mul (fd (Cyclo4.cyc4 (ring m)) (emb (ring m) n, emb (ring m) t) d).2 (fd (Cyclo4.cyc4 (ring m)) (emb (ring m) n, emb (ring m) t) d).2) := by
  have hmap := fd_map (Cyclo4.cyc4 intR) (Cyclo4.cyc4 (ring m)) (cpair (ring m)) (cpair_add _) (cpair_mul _) (cpair_neg _) (cpair_one _) (Int.ofNat n, Int.ofNat t) d
  have hc : cpair (ring m) ((Int.ofNat n, Int.ofNat t) : Int × Int) = (emb (ring m) n, emb (ring m) t) := by
    show (castN (ring m) n, castN (ring m) t) = _
    rw [IntCast.castN_mk, IntCast.castN_mk, emb_mk, emb_mk]
  rw [hc] at hmap
  rw [← hmap]
  generalize fd (Cyclo4.cyc4 intR) (Int.ofNat n, Int.ofNat t) d = P at hN
  show _ = (ring m).add ((ring m).mul (castZ (ring m) P.1) (castZ (ring m) P.1)) ((ring m).mul (castZ (ring m) P.2) (castZ (ring m) P.2))
  rw [← HasseDavenport.castZ_mul, ← HasseDavenport.castZ_mul, ← IntCast.castZ_add, hN]
  show _ = castN (ring m) N
  rw [IntCast.castN_mk, emb_mk]

section N
variable {R : Type} (K : DetChain.CRing R)

def nrm (x : R × R) : R := K.add (K.mul x.1 x.1) (K.mul x.2 x.2)

theorem nrm_mul (x y : R × R) : nrm K ((Cyclo4.cyc4 K).mul x y) = K.mul (nrm K x) (nrm K y) := by
  show K.add (K.mul (K.add (K.mul x.1 y.1) (K.neg (K.mul x.2 y.2))) (K.add (K.mul x.1 y.1) (K.neg (K.mul x.2 y.2))))
    (K.mul (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.add (K.mul x.1 y.2) (K.mul x.2 y.1))) =
    K.mul (K.add (K.mul x.1 x.1) (K.mul x.2 x.2)) (K.add (K.mul y.1 y.1) (K.mul y.2 y.2))
  lib_ring

theorem nrm_pw (x : R × R) : ∀ n, nrm K (Frobenius.pw (Cyclo4.cyc4 K) x n) = Frobenius.pw K (nrm K x) n
  | 0 => by show K.add (K.mul K.one K.one) (K.mul K.zero K.zero) = K.one; lib_ring
  | n + 1 => by
    show nrm K ((Cyclo4.cyc4 K).mul (Frobenius.pw (Cyclo4.cyc4 K) x n) x) = K.mul (Frobenius.pw K (nrm K x) n) (nrm K x)
    rw [nrm_mul, nrm_pw x n]
end N

variable (c : Nat)

local notation "𝔽" => ring (2 * (2 * c) + 1 + 1)
local notation "𝔾" => Cyclo4.cyc4 (ring (2 * (2 * c) + 1 + 1))

theorem modl (m t N : Nat) (hl : ∀ d, Dv d (2 * (2 * c) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * c) + 1 + 1 + 1)
    (hm : Frobenius.pw (𝔽) (emb (𝔽) (m * m + 1)) (2 * c + 1) = (𝔽).neg (𝔽).one)
    (hlt : Dv (2 * (2 * c) + 1 + 1 + 1) t → False)
    (hN : (fd (Cyclo4.cyc4 intR) (Int.ofNat (2 + m * t), Int.ofNat t) (2 * c + 1)).1 * (fd (Cyclo4.cyc4 intR) (Int.ofNat (2 + m * t), Int.ofNat t) (2 * c + 1)).1 +
      (fd (Cyclo4.cyc4 intR) (Int.ofNat (2 + m * t), Int.ofNat t) (2 * c + 1)).2 * (fd (Cyclo4.cyc4 intR) (Int.ofNat (2 + m * t), Int.ofNat t) (2 * c + 1)).2 = Int.ofNat N) :
    emb (𝔽) N = (𝔽).neg (𝔽).one := by
  have hv := val_sum (2 * (2 * c) + 1 + 1) (2 + m * t) t (2 * c + 1) N hN
  have hp : Frobenius.nsm 𝔾 (2 * (2 * c) + 1 + 1 + 1) (𝔾).one = (𝔾).zero := by
    show Frobenius.nsm _ _ ((𝔽).one, (𝔽).zero) = _
    rw [c_nsm_e, char_p]; rfl
  have hfc := fd_char 𝔾 (2 * (2 * c) + 1) (2 * c + 1) hl (by lib_nat) hp (emb (𝔽) (2 + m * t), emb (𝔽) t)
  rw [hfc] at hv
  have hx2 : (𝔾).add (emb (𝔽) (2 + m * t), emb (𝔽) t) ((𝔾).neg ((𝔾).add (𝔾).one (𝔾).one)) =
      ((𝔽).mul (emb (𝔽) m) (emb (𝔽) t), emb (𝔽) t) := by
    apply Prod.ext
    · show (𝔽).add (emb (𝔽) (2 + m * t)) ((𝔽).neg ((𝔽).add (𝔽).one (𝔽).one)) = (𝔽).mul (emb (𝔽) m) (emb (𝔽) t)
      rw [emb_add, emb_mul]
      show (𝔽).add ((𝔽).add ((𝔽).add ((𝔽).add (𝔽).zero (𝔽).one) (𝔽).one) ((𝔽).mul (emb (𝔽) m) (emb (𝔽) t)))
        ((𝔽).neg ((𝔽).add (𝔽).one (𝔽).one)) = (𝔽).mul (emb (𝔽) m) (emb (𝔽) t); lib_ring
    · show (𝔽).add (emb (𝔽) t) ((𝔽).neg ((𝔽).add (𝔽).zero (𝔽).zero)) = emb (𝔽) t; lib_ring
  rw [hx2] at hv
  have hnr := nrm_pw (𝔽) ((𝔽).mul (emb (𝔽) m) (emb (𝔽) t), emb (𝔽) t) (2 * c + 1)
  have hv' : emb (𝔽) N = nrm (𝔽) (Frobenius.pw 𝔾 ((𝔽).mul (emb (𝔽) m) (emb (𝔽) t), emb (𝔽) t) (2 * c + 1)) := hv
  rw [hv', hnr]
  have ht0 : emb (𝔽) t ≠ (𝔽).zero := fun h0 => hlt (dv_of_emb _ t h0)
  have hu := unit_pow (2 * (2 * c) + 1) hl _ ht0
  have hsplit : nrm (𝔽) ((𝔽).mul (emb (𝔽) m) (emb (𝔽) t), emb (𝔽) t) =
      (𝔽).mul ((𝔽).mul (emb (𝔽) t) (emb (𝔽) t)) (emb (𝔽) (m * m + 1)) := by
    show (𝔽).add ((𝔽).mul ((𝔽).mul (emb (𝔽) m) (emb (𝔽) t)) ((𝔽).mul (emb (𝔽) m) (emb (𝔽) t))) ((𝔽).mul (emb (𝔽) t) (emb (𝔽) t)) = _
    rw [emb_add, emb_mul]; show _ = (𝔽).mul _ ((𝔽).add _ ((𝔽).add (𝔽).zero (𝔽).one)); lib_ring
  rw [hsplit, Frobenius.pw_mul, hm]
  have htt : Frobenius.pw (𝔽) ((𝔽).mul (emb (𝔽) t) (emb (𝔽) t)) (2 * c + 1) = (𝔽).one := by
    rw [← hu]
    show _ = Frobenius.pw (𝔽) (emb (𝔽) t) (2 * (2 * c) + 1 + 1)
    rw [show 2 * (2 * c) + 1 + 1 = 2 * (2 * c + 1) by lib_nat, ← TwoPower.pwpow]
    congr 1; show _ = (𝔽).mul ((𝔽).mul (𝔽).one _) _; lib_ring
  rw [htt]; lib_ring

end Cheb

#print axioms Cheb.val_sum
#print axioms Cheb.nrm_mul
#print axioms Cheb.nrm_pw
#print axioms Cheb.modl
