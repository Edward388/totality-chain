/-
  lang/Two2Root — T43, cycle 414: a root of v_k (v₀ = x, v_{j+1} = v_j² − 2) in 𝔽_q forces q ≡ ±1 (mod 2^(k+2)).
    root2_sq, it_hom, root2_nsq, root2q    (the cases of ChebRoot with Two2.root2 and Two2.ord2 in place of phi_fd and key)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.ChebRoot
import lang.Two2

namespace Cheb

open FTAChain ZMod YMChain ConicSum G4Gen G4Map

variable (m : Nat)

theorem root2_sq (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (k : Nat)
    (h2 : ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero) (x : Zp (2 * m + 1 + 1)) (hf : Two2.it (ring (2 * m + 1 + 1)) x k = (ring (2 * m + 1 + 1)).zero)
    (s : Zp (2 * m + 1 + 1)) (hs : (ring (2 * m + 1 + 1)).mul s s = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) :
    Dv (2 ^ (k + 1 + 1)) (2 * m + 1 + 1) := by
  have ei : (ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr _ h2
  generalize iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) = i at ei
  obtain ⟨u, hu⟩ : ∃ u : Zp (2 * m + 1 + 1), u = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x s) i := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Zp (2 * m + 1 + 1), v = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg s)) i := ⟨_, rfl⟩
  have huv : (ring (2 * m + 1 + 1)).mul u v = (ring (2 * m + 1 + 1)).one := by
    rw [hu, hv]
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i i) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul s s)))) (ring (2 * m + 1 + 1)).zero := by lib_ring
      _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) := by rw [hs]; lib_ring
      _ = (ring (2 * m + 1 + 1)).one := by rw [ei]; lib_ring
  have hsum : (ring (2 * m + 1 + 1)).add u v = x := by
    rw [hu, hv]
    calc _ = (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) := by lib_ring
      _ = x := by rw [ei]; lib_ring
  have hp := Two2.root2 (ring (2 * m + 1 + 1)) u v huv k (by rw [hsum]; exact hf)
  have hu0 : u ≠ (ring (2 * m + 1 + 1)).zero := fun e => one_ne m (by rw [← huv, e]; lib_ring)
  have hferm : Frobenius.pw (ring (2 * m + 1 + 1)) u (2 * m + 1 + 1) = (ring (2 * m + 1 + 1)).one := by
    have hF := ZMod.fermat (2 * m + 1) hpr u
    have hz : (ring (2 * m + 1 + 1)).mul u ((ring (2 * m + 1 + 1)).add (Frobenius.pw (ring (2 * m + 1 + 1)) u (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero := by
      calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (Frobenius.pw (ring (2 * m + 1 + 1)) u (2 * m + 1 + 1)) u) ((ring (2 * m + 1 + 1)).neg u) := by lib_ring
        _ = (ring (2 * m + 1 + 1)).zero := by rw [show (ring (2 * m + 1 + 1)).mul (Frobenius.pw (ring (2 * m + 1 + 1)) u (2 * m + 1 + 1)) u = u from hF]; lib_ring
    rcases mul_eq_zero m hpr _ _ hz with e | e
    · exact absurd e hu0
    · calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (Frobenius.pw (ring (2 * m + 1 + 1)) u (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) (ring (2 * m + 1 + 1)).one := by lib_ring
        _ = (ring (2 * m + 1 + 1)).one := by rw [e]; lib_ring
  exact Two2.ord2 (ring (2 * m + 1 + 1)) h2 (k + 1) u _ hp hferm

variable (n : Zp (2 * m + 1 + 1))

theorem it_hom (x : Zp (2 * m + 1 + 1)) : ∀ k, Two2.it (Fq2.G2 (2 * m + 1) n) (x, (ring (2 * m + 1 + 1)).zero) k = (Two2.it (ring (2 * m + 1 + 1)) x k, (ring (2 * m + 1 + 1)).zero)
  | 0 => rfl
  | k + 1 => by
    show (Fq2.G2 (2 * m + 1) n).add ((Fq2.G2 (2 * m + 1) n).mul (Two2.it (Fq2.G2 (2 * m + 1) n) (x, (ring (2 * m + 1 + 1)).zero) k) (Two2.it (Fq2.G2 (2 * m + 1) n) (x, (ring (2 * m + 1 + 1)).zero) k))
      ((Fq2.G2 (2 * m + 1) n).neg ((Fq2.G2 (2 * m + 1) n).add ((ring (2 * m + 1 + 1)).one, (ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).one, (ring (2 * m + 1 + 1)).zero))) = _
    rw [it_hom x k, Fq2.embed_mul, e_add, e_neg, e_add]
    rfl

theorem root2_nsq (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (k : Nat)
    (h2 : ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero) (x : Zp (2 * m + 1 + 1)) (hf : Two2.it (ring (2 * m + 1 + 1)) x k = (ring (2 * m + 1 + 1)).zero)
    (hn : Frobenius.pw (ring (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) (m + 1) = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) :
    Dv (2 ^ (k + 1 + 1)) (2 * m + 1 + 1 + 1 + 1) := by
  generalize hDD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) = DD at hn
  have ei : (ring (2 * m + 1 + 1)).mul (iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr _ h2
  generalize iv m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) = i at ei
  have hzw : (Fq2.G2 (2 * m + 1) DD).mul ((ring (2 * m + 1 + 1)).mul x i, i) ((ring (2 * m + 1 + 1)).mul x i, (ring (2 * m + 1 + 1)).neg i) = (Fq2.G2 (2 * m + 1) DD).one := by
    apply Prod.ext
    · show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x i) ((ring (2 * m + 1 + 1)).mul x i)) ((ring (2 * m + 1 + 1)).mul DD ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).neg i))) = (ring (2 * m + 1 + 1)).one
      rw [← hDD]
      calc _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) := by lib_ring
        _ = (ring (2 * m + 1 + 1)).one := by rw [ei]; lib_ring
    · show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x i) ((ring (2 * m + 1 + 1)).neg i)) ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul x i)) = (ring (2 * m + 1 + 1)).zero
      lib_ring
  have hsum : (Fq2.G2 (2 * m + 1) DD).add ((ring (2 * m + 1 + 1)).mul x i, i) ((ring (2 * m + 1 + 1)).mul x i, (ring (2 * m + 1 + 1)).neg i) = (x, (ring (2 * m + 1 + 1)).zero) := by
    apply Prod.ext
    · show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x i) ((ring (2 * m + 1 + 1)).mul x i) = x
      calc _ = (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) := by lib_ring
        _ = x := by rw [ei]; lib_ring
    · show (ring (2 * m + 1 + 1)).add i ((ring (2 * m + 1 + 1)).neg i) = (ring (2 * m + 1 + 1)).zero
      lib_ring
  have hp := Two2.root2 (Fq2.G2 (2 * m + 1) DD) _ _ hzw k (by
    rw [hsum, it_hom m DD x k, hf]; rfl)
  have hq := Fq2.pw_p1 (2 * m + 1) DD (m + 1) hpr rfl hn ((ring (2 * m + 1 + 1)).mul x i, i)
  have hN : Frobenius.pw (Fq2.G2 (2 * m + 1) DD) ((ring (2 * m + 1 + 1)).mul x i, i) (2 * m + 1 + 1 + 1 + 1) = (Fq2.G2 (2 * m + 1) DD).one := by
    rw [hq]
    apply Prod.ext
    · show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x i) ((ring (2 * m + 1 + 1)).mul x i)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul DD ((ring (2 * m + 1 + 1)).mul i i))) = (ring (2 * m + 1 + 1)).one
      rw [← hDD]
      calc _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) := by lib_ring
        _ = (ring (2 * m + 1 + 1)).one := by rw [ei]; lib_ring
    · rfl
  exact Two2.ord2 (Fq2.G2 (2 * m + 1) DD) (fun e => h2 (congrArg Prod.fst
    ((show (((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one, (ring (2 * m + 1 + 1)).zero) : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) = (Fq2.G2 (2 * m + 1) DD).add (Fq2.G2 (2 * m + 1) DD).one (Fq2.G2 (2 * m + 1) DD).one
      from (e_add m DD (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one).symm).trans e))) (k + 1) _ _ hp hN

/-- **A root of f_d in 𝔽_q** (q = 2m + 3, ℓ = 2d + 1 prime): ℓ | q − 1, ℓ | q + 1, or ℓ·1 = 0 in 𝔽_q. -/
theorem root2q (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (k : Nat)
    (h2 : ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero) (x : Zp (2 * m + 1 + 1)) (hf : Two2.it (ring (2 * m + 1 + 1)) x k = (ring (2 * m + 1 + 1)).zero) :
    Dv (2 ^ (k + 1 + 1)) (2 * m + 1 + 1) ∨ Dv (2 ^ (k + 1 + 1)) (2 * m + 1 + 1 + 1 + 1) := by
  by_cases hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) = (ring (2 * m + 1 + 1)).zero
  · exact Or.inl (root2_sq m hpr k h2 x hf (ring (2 * m + 1 + 1)).zero (by rw [hD]; lib_ring))
  · rcases Euler.euler_pm m hpr _ hD with h | h
    · obtain ⟨s, hs⟩ := EulerHard.euler_hard m hpr _ h
      exact Or.inl (root2_sq m hpr k h2 x hf s hs)
    · exact Or.inr (root2_nsq m hpr k h2 x hf h)

end Cheb

#print axioms Cheb.root2_sq
#print axioms Cheb.it_hom
#print axioms Cheb.root2_nsq
#print axioms Cheb.root2q
