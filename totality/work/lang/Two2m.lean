/-
  lang/Two2m — T43, cycle 503: a root of v_j(x² + 2) in 𝔽_q forces q ≡ 1 or 2^(j+2) − 1 (mod 2^(j+3)).

  v_j(x² + 2) = 0 is the minimal polynomial of ζ − ζ⁻¹, ζ of order 2^(j+3): with ζ² − xζ − 1 = 0 (D = x² + 4), Z = ζ², W = ζ⁻²
  satisfy ZW = 1, Z + W = x² + 2, so ζ^(2^(j+2)) = −1 (Two2.root2). If D is a square, ζ ∈ 𝔽_q and 2^(j+3) | q − 1; otherwise
  ζ ∈ 𝔽_q[√D] has norm ζ^(q+1) = −1 = ζ^(2^(j+2)), so 2^(j+3) | q + 1 + 2^(j+2).
    sq_case, nsq_case, root2m
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Two2Root
import lang.HasseCM

namespace Cheb

open FTAChain ZMod YMChain ConicSum G4Gen G4Map

variable (m : Nat)

local notation "𝔽" => ring (2 * m + 1 + 1)

theorem pw_sq2 {R : Type} (K : DetChain.CRing R) (u : R) (j : Nat) :
    Frobenius.pw K u (2 ^ (j + 1 + 1)) = Frobenius.pw K (K.mul u u) (2 ^ (j + 1)) := by
  rw [show 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) from Nat.mul_comm _ _, ← TwoPower.pwpow]
  congr 1
  show K.mul (K.mul K.one u) u = _; lib_ring

theorem sq_case (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (j : Nat)
    (h2 : (𝔽).add (𝔽).one (𝔽).one ≠ (𝔽).zero) (x s : Zp (2 * m + 1 + 1))
    (hf : Two2.it (𝔽) ((𝔽).add ((𝔽).mul x x) ((𝔽).add (𝔽).one (𝔽).one)) j = (𝔽).zero)
    (hs : (𝔽).mul s s = (𝔽).add ((𝔽).mul x x) ((𝔽).mul ((𝔽).add (𝔽).one (𝔽).one) ((𝔽).add (𝔽).one (𝔽).one))) :
    Dv (2 ^ (j + 1 + 1 + 1)) (2 * m + 1 + 1) := by
  have ei : (𝔽).mul (iv m ((𝔽).add (𝔽).one (𝔽).one)) ((𝔽).add (𝔽).one (𝔽).one) = (𝔽).one := iv_mul_self m hpr _ h2
  generalize iv m ((𝔽).add (𝔽).one (𝔽).one) = i at ei
  have huv : (𝔽).mul ((𝔽).mul ((𝔽).add x s) i) ((𝔽).mul ((𝔽).add x ((𝔽).neg s)) i) = (𝔽).neg (𝔽).one := by
    calc _ = (𝔽).mul ((𝔽).mul i i) ((𝔽).add ((𝔽).mul x x) ((𝔽).neg ((𝔽).mul s s))) := by lib_ring
      _ = (𝔽).neg ((𝔽).mul ((𝔽).mul i ((𝔽).add (𝔽).one (𝔽).one)) ((𝔽).mul i ((𝔽).add (𝔽).one (𝔽).one))) := by rw [hs]; lib_ring
      _ = _ := by rw [ei]; lib_ring
  have hsum : (𝔽).add ((𝔽).mul ((𝔽).add x s) i) ((𝔽).mul ((𝔽).add x ((𝔽).neg s)) i) = x := by
    calc _ = (𝔽).mul x ((𝔽).mul i ((𝔽).add (𝔽).one (𝔽).one)) := by lib_ring
      _ = x := by rw [ei]; lib_ring
  generalize (𝔽).mul ((𝔽).add x s) i = u at huv hsum
  generalize (𝔽).mul ((𝔽).add x ((𝔽).neg s)) i = v at huv hsum
  have hZW : (𝔽).mul ((𝔽).mul u u) ((𝔽).mul v v) = (𝔽).one := by
    calc _ = (𝔽).mul ((𝔽).mul u v) ((𝔽).mul u v) := by lib_ring
      _ = _ := by rw [huv]; lib_ring
  have hZWs : (𝔽).add ((𝔽).mul u u) ((𝔽).mul v v) = (𝔽).add ((𝔽).mul x x) ((𝔽).add (𝔽).one (𝔽).one) := by
    rw [← hsum]
    calc _ = (𝔽).add ((𝔽).mul ((𝔽).add u v) ((𝔽).add u v)) ((𝔽).neg ((𝔽).mul ((𝔽).add (𝔽).one (𝔽).one) ((𝔽).mul u v))) := by lib_ring
      _ = _ := by rw [huv]; lib_ring
  have hp := Two2.root2 (𝔽) _ _ hZW j (by rw [hZWs]; exact hf)
  rw [← pw_sq2] at hp
  have hu0 : u ≠ (𝔽).zero := fun e => one_ne m (by
    calc (𝔽).one = (𝔽).neg ((𝔽).mul u v) := by rw [huv]; lib_ring
      _ = (𝔽).zero := by rw [e]; lib_ring)
  have hferm : Frobenius.pw (𝔽) u (2 * m + 1 + 1) = (𝔽).one := by
    have hF := ZMod.fermat (2 * m + 1) hpr u
    have hz : (𝔽).mul u ((𝔽).add (Frobenius.pw (𝔽) u (2 * m + 1 + 1)) ((𝔽).neg (𝔽).one)) = (𝔽).zero := by
      calc _ = (𝔽).add ((𝔽).mul (Frobenius.pw (𝔽) u (2 * m + 1 + 1)) u) ((𝔽).neg u) := by lib_ring
        _ = (𝔽).zero := by rw [show (𝔽).mul (Frobenius.pw (𝔽) u (2 * m + 1 + 1)) u = u from hF]; lib_ring
    rcases mul_eq_zero m hpr _ _ hz with e | e
    · exact absurd e hu0
    · calc _ = (𝔽).add ((𝔽).add (Frobenius.pw (𝔽) u (2 * m + 1 + 1)) ((𝔽).neg (𝔽).one)) (𝔽).one := by lib_ring
        _ = (𝔽).one := by rw [e]; lib_ring
  exact Two2.ord2 (𝔽) h2 (j + 1 + 1) u _ hp hferm

theorem nsq_case (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (j : Nat)
    (h2 : (𝔽).add (𝔽).one (𝔽).one ≠ (𝔽).zero) (x : Zp (2 * m + 1 + 1))
    (hf : Two2.it (𝔽) ((𝔽).add ((𝔽).mul x x) ((𝔽).add (𝔽).one (𝔽).one)) j = (𝔽).zero)
    (hn : Frobenius.pw (𝔽) ((𝔽).add ((𝔽).mul x x) ((𝔽).mul ((𝔽).add (𝔽).one (𝔽).one) ((𝔽).add (𝔽).one (𝔽).one))) (m + 1) = (𝔽).neg (𝔽).one) :
    Dv (2 ^ (j + 1 + 1 + 1)) (2 * m + 1 + 1 + 1 + 1 + 2 ^ (j + 1 + 1)) := by
  generalize hDD : (𝔽).add ((𝔽).mul x x) ((𝔽).mul ((𝔽).add (𝔽).one (𝔽).one) ((𝔽).add (𝔽).one (𝔽).one)) = DD at hn
  have ei : (𝔽).mul (iv m ((𝔽).add (𝔽).one (𝔽).one)) ((𝔽).add (𝔽).one (𝔽).one) = (𝔽).one := iv_mul_self m hpr _ h2
  generalize iv m ((𝔽).add (𝔽).one (𝔽).one) = i at ei
  have hzw : (Fq2.G2 (2 * m + 1) DD).mul ((𝔽).mul x i, i) ((𝔽).mul x i, (𝔽).neg i) = (Fq2.G2 (2 * m + 1) DD).neg (Fq2.G2 (2 * m + 1) DD).one := by
    apply Prod.ext
    · show (𝔽).add ((𝔽).mul ((𝔽).mul x i) ((𝔽).mul x i)) ((𝔽).mul DD ((𝔽).mul i ((𝔽).neg i))) = (𝔽).neg (𝔽).one
      rw [← hDD]
      calc _ = (𝔽).neg ((𝔽).mul ((𝔽).mul i ((𝔽).add (𝔽).one (𝔽).one)) ((𝔽).mul i ((𝔽).add (𝔽).one (𝔽).one))) := by lib_ring
        _ = _ := by rw [ei]; lib_ring
    · show (𝔽).add ((𝔽).mul ((𝔽).mul x i) ((𝔽).neg i)) ((𝔽).mul i ((𝔽).mul x i)) = (𝔽).neg (𝔽).zero
      lib_ring
  have hsum : (Fq2.G2 (2 * m + 1) DD).add ((𝔽).mul x i, i) ((𝔽).mul x i, (𝔽).neg i) = (x, (𝔽).zero) := by
    apply Prod.ext
    · show (𝔽).add ((𝔽).mul x i) ((𝔽).mul x i) = x
      calc _ = (𝔽).mul x ((𝔽).mul i ((𝔽).add (𝔽).one (𝔽).one)) := by lib_ring
        _ = x := by rw [ei]; lib_ring
    · show (𝔽).add i ((𝔽).neg i) = (𝔽).zero
      lib_ring
  have hxx : (Fq2.G2 (2 * m + 1) DD).add ((Fq2.G2 (2 * m + 1) DD).mul (x, (𝔽).zero) (x, (𝔽).zero))
      ((Fq2.G2 (2 * m + 1) DD).add (Fq2.G2 (2 * m + 1) DD).one (Fq2.G2 (2 * m + 1) DD).one) =
      ((𝔽).add ((𝔽).mul x x) ((𝔽).add (𝔽).one (𝔽).one), (𝔽).zero) := by
    rw [Fq2.embed_mul]
    show (Fq2.G2 (2 * m + 1) DD).add _ ((Fq2.G2 (2 * m + 1) DD).add ((𝔽).one, (𝔽).zero) ((𝔽).one, (𝔽).zero)) = _
    rw [e_add, e_add]
  have hN : Frobenius.pw (Fq2.G2 (2 * m + 1) DD) ((𝔽).mul x i, i) (2 * m + 1 + 1 + 1 + 1) = (Fq2.G2 (2 * m + 1) DD).neg (Fq2.G2 (2 * m + 1) DD).one := by
    rw [Fq2.pw_p1 (2 * m + 1) DD (m + 1) hpr rfl hn ((𝔽).mul x i, i)]
    apply Prod.ext
    · show (𝔽).add ((𝔽).mul ((𝔽).mul x i) ((𝔽).mul x i)) ((𝔽).neg ((𝔽).mul DD ((𝔽).mul i i))) = (𝔽).neg (𝔽).one
      rw [← hDD]
      calc _ = (𝔽).neg ((𝔽).mul ((𝔽).mul i ((𝔽).add (𝔽).one (𝔽).one)) ((𝔽).mul i ((𝔽).add (𝔽).one (𝔽).one))) := by lib_ring
        _ = _ := by rw [ei]; lib_ring
    · show (𝔽).zero = (𝔽).neg (𝔽).zero
      lib_ring
  generalize ((𝔽).mul x i, i) = z at hzw hsum hN
  generalize ((𝔽).mul x i, (𝔽).neg i) = w at hzw hsum
  have hZW : (Fq2.G2 (2 * m + 1) DD).mul ((Fq2.G2 (2 * m + 1) DD).mul z z) ((Fq2.G2 (2 * m + 1) DD).mul w w) = (Fq2.G2 (2 * m + 1) DD).one := by
    calc _ = (Fq2.G2 (2 * m + 1) DD).mul ((Fq2.G2 (2 * m + 1) DD).mul z w) ((Fq2.G2 (2 * m + 1) DD).mul z w) := by lib_ring
      _ = _ := by rw [hzw]; lib_ring
  have hZWs : (Fq2.G2 (2 * m + 1) DD).add ((Fq2.G2 (2 * m + 1) DD).mul z z) ((Fq2.G2 (2 * m + 1) DD).mul w w) =
      ((𝔽).add ((𝔽).mul x x) ((𝔽).add (𝔽).one (𝔽).one), (𝔽).zero) := by
    rw [← hxx, ← hsum]
    calc _ = (Fq2.G2 (2 * m + 1) DD).add ((Fq2.G2 (2 * m + 1) DD).mul ((Fq2.G2 (2 * m + 1) DD).add z w) ((Fq2.G2 (2 * m + 1) DD).add z w))
          ((Fq2.G2 (2 * m + 1) DD).neg ((Fq2.G2 (2 * m + 1) DD).mul ((Fq2.G2 (2 * m + 1) DD).add (Fq2.G2 (2 * m + 1) DD).one (Fq2.G2 (2 * m + 1) DD).one)
            ((Fq2.G2 (2 * m + 1) DD).mul z w))) := by lib_ring
      _ = _ := by rw [hzw]; lib_ring
  have hp := Two2.root2 (Fq2.G2 (2 * m + 1) DD) _ _ hZW j (by rw [hZWs, it_hom m DD _ j, hf]; rfl)
  rw [← pw_sq2] at hp
  have hfin : Frobenius.pw (Fq2.G2 (2 * m + 1) DD) z (2 * m + 1 + 1 + 1 + 1 + 2 ^ (j + 1 + 1)) = (Fq2.G2 (2 * m + 1) DD).one := by
    rw [HasseCM.pw_add', hN, hp]; lib_ring
  exact Two2.ord2 (Fq2.G2 (2 * m + 1) DD) (fun e => h2 (congrArg Prod.fst
    ((show (((𝔽).add (𝔽).one (𝔽).one, (𝔽).zero) : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) = (Fq2.G2 (2 * m + 1) DD).add (Fq2.G2 (2 * m + 1) DD).one (Fq2.G2 (2 * m + 1) DD).one
      from (e_add m DD (𝔽).one (𝔽).one).symm).trans e))) (j + 1 + 1) z _ hp hfin

theorem root2m (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (j : Nat)
    (h2 : (𝔽).add (𝔽).one (𝔽).one ≠ (𝔽).zero) (x : Zp (2 * m + 1 + 1))
    (hf : Two2.it (𝔽) ((𝔽).add ((𝔽).mul x x) ((𝔽).add (𝔽).one (𝔽).one)) j = (𝔽).zero) :
    Dv (2 ^ (j + 1 + 1 + 1)) (2 * m + 1 + 1) ∨ Dv (2 ^ (j + 1 + 1 + 1)) (2 * m + 1 + 1 + 1 + 1 + 2 ^ (j + 1 + 1)) := by
  by_cases hD : (𝔽).add ((𝔽).mul x x) ((𝔽).mul ((𝔽).add (𝔽).one (𝔽).one) ((𝔽).add (𝔽).one (𝔽).one)) = (𝔽).zero
  · exact Or.inl (sq_case m hpr j h2 x (𝔽).zero hf (by rw [hD]; lib_ring))
  · rcases Euler.euler_pm m hpr _ hD with h | h
    · obtain ⟨s, hs⟩ := EulerHard.euler_hard m hpr _ h
      exact Or.inl (sq_case m hpr j h2 x s hf hs)
    · exact Or.inr (nsq_case m hpr j h2 x hf h)

end Cheb

#print axioms Cheb.pw_sq2
#print axioms Cheb.sq_case
#print axioms Cheb.nsq_case
#print axioms Cheb.root2m
