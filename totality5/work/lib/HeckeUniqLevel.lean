/-
  lib/HeckeUniqLevel.lean — T46 shared library (G1498, G1500–G1501; agent1 T51): uniqueness and independence from prime data.

    unique_level   a, b normalized; good primes: T_q-eigen with the same factor c(q) and eigenvalue l(q);
                   bad primes: U_q-eigen with the same eigenvalue l(q)  ⇒  a = b on n > 0
    sigma_unique   a normalized T_q-eigen with c(q) = q and a(q) = 1 + q at every prime ⇒ a = σ₁ on n > 0
                   (any commutative ring: over ℤ/ℓ this is the congruence a ≡ σ₁ from the prime data)
    lin_indep_p    linear independence (HeckeEigInd.lin_indep) for normalized T_p-eigen sequences given by prime data
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeLevel
import lib.HeckeUnique
import lib.HeckeSigmaRel
import lib.HeckeEigInd

namespace LibHeckeUniqLevel
open DetChain LibRing LibMod LibSum LibHeckeOp LibHeckeLin LibPrimePow

variable {R : Type} (K : CRing R)

theorem unique_level (bad : Nat → Bool) (c l : Nat → R) (a b : Nat → R)
    (hga : ∀ q, Prime q → bad q = false → ∀ n, hk K q (c q) a n = K.mul (l q) (a n))
    (hgb : ∀ q, Prime q → bad q = false → ∀ n, hk K q (c q) b n = K.mul (l q) (b n))
    (hba : ∀ q, Prime q → bad q = true → ∀ n, up q a n = K.mul (l q) (a n))
    (hbb : ∀ q, Prime q → bad q = true → ∀ n, up q b n = K.mul (l q) (b n))
    (ha1 : a 1 = K.one) (hb1 : b 1 = K.one) {n : Nat} (hn : 0 < n) : a n = b n := by
  refine LibHeckeUnique.hecke_unique K (LibHeckeLevel.cl K bad c) l a b (fun q hq k => ?_) (fun q hq k => ?_) ha1 hb1 hn
  · unfold LibHeckeLevel.cl
    cases hb : bad q
    · exact hga q hq hb k
    · exact LibHeckeLevel.up_to_hk K q (l q) a (hba q hq hb) k
  · unfold LibHeckeLevel.cl
    cases hb : bad q
    · exact hgb q hq hb k
    · exact LibHeckeLevel.up_to_hk K q (l q) b (hbb q hq hb) k

theorem sig1_prime {q : Nat} (hq : Prime q) : LibDivFun.sig K 1 q = K.add K.one (castN K q) := by
  have h := LibHeckeSigma.sig1_pp K hq 1
  rw [LibHeckeTn.pow_one', LibHeckeSigma.gs_succ, LibHeckeSigma.gs_zero] at h
  rw [h]; generalize castN K q = x; lib_ring

theorem sigma_unique (a : Nat → R)
    (heig : ∀ q, Prime q → ∀ n, hk K q (castN K q) a n = K.mul (a q) (a n))
    (hq : ∀ q, Prime q → a q = K.add K.one (castN K q)) (h1 : a 1 = K.one) {n : Nat} (hn : 0 < n) :
    a n = LibDivFun.sig K 1 n :=
  LibHeckeUnique.hecke_unique K (fun q => castN K q) (fun q => K.add K.one (castN K q)) a (LibDivFun.sig K 1)
    (fun q hp k => by rw [← hq q hp]; exact heig q hp k)
    (fun q hp k => by rw [← sig1_prime K hp]; exact LibHeckeSigmaRel.sig_eig K q hp k)
    h1 (LibHeckeSigmaRel.sig_one K) hn

theorem lin_indep_p (c : Nat → R) (hc1 : c 1 = K.one) (hcm : ∀ x y, c (x * y) = K.mul (c x) (c y))
    (nzd : ∀ u v, K.mul u v = K.zero → u = K.zero ∨ v = K.zero) (A : Nat → Nat → R) (k : Nat)
    (h1 : ∀ i, i < k → A i 1 = K.one)
    (heig : ∀ i, i < k → ∀ q, Prime q → ∀ n, hk K q (c q) (A i) n = K.mul (A i q) (A i n))
    (hdist : ∀ i j, i < k → j < k → i ≠ j → ∃ n, 0 < n ∧ A i n ≠ A j n)
    (α : Nat → R) (hrel : ∀ x, 0 < x → sum (toSemi K) (fun i => K.mul (α i) (A i x)) (rng k) = K.zero)
    {i : Nat} (hi : i < k) : α i = K.zero :=
  LibHeckeEigInd.lin_indep K c nzd A k h1
    (fun i hi _ hn _ hy => LibHeckeTn.tn_eig K c (A i) (heig i hi) (h1 i hi) hc1 hcm hn hy)
    hdist α hrel i hi

end LibHeckeUniqLevel

#print axioms LibHeckeUniqLevel.unique_level
#print axioms LibHeckeUniqLevel.sig1_prime
#print axioms LibHeckeUniqLevel.sigma_unique
#print axioms LibHeckeUniqLevel.lin_indep_p
