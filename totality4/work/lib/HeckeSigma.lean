/-
  lib/HeckeSigma.lean — T46 shared library, cycle 827 (G801–G803): Hecke recursion t_p = 1 + p ⇒ divisor sum (elementary version of agent1 G4(b)).

    gs d k          Σ_{j≤k} d^j  (= (d^j) ∗ 1);  gs_succ: gs(k+1) = 1 + d·gs(k)
    hecke_geom      f₀ = 1, f₁ = 1 + d, f_{k+2} = (1 + d)f_{k+1} − d f_k  ⇒  f_k = gs d k
    sig1_pp         σ₁(p^k) = gs (castN p) k
    mult_unique_P   multiplicative f, g with f(1) = g(1) agreeing on prime powers of primes satisfying P agree on all n whose prime factors all satisfy P
    sigma_of_hecke  multiplicative f, f(1) = 1, Hecke recursion (t_p = 1 + p) for each P-prime ⇒ f(n) = σ₁(n) for n whose prime factors all satisfy P
  (11a mod 5: if a_p ≡ 1 + p (p ∤ 55), then a_n ≡ σ(n) for n coprime to 11.)
  Lean 4 core only, no axioms.
-/
import lib.DirAssoc

namespace LibHeckeSigma
open DetChain LibRing LibSum LibNewton LibCvAlg LibPrimePow LibDirConv

variable {R : Type} (K : CRing R)

def gs (d : R) (k : Nat) : R := cv K (pw K d) (fun _ => K.one) k

theorem gs_zero (d : R) : gs K d 0 = K.one := by show K.mul K.one K.one = K.one; lib_ring

theorem gs_succ (d : R) (k : Nat) : gs K d (k + 1) = K.add K.one (K.mul d (gs K d k)) := by
  show K.add (K.mul K.one K.one) (cv K (fun j => pw K d (j + 1)) (fun _ => K.one) k) = _
  rw [cv_ext K k (fun j => pw K d (j + 1)) (fun j => K.mul d (pw K d j)) _ _ (fun j => by
      show K.mul (pw K d j) d = K.mul d (pw K d j); exact K.mul_comm _ _) (fun _ => rfl), cv_smul_l]
  show K.add (K.mul K.one K.one) _ = K.add K.one (K.mul d (cv K (pw K d) (fun _ => K.one) k))
  generalize K.mul d (cv K (pw K d) (fun _ => K.one) k) = v; lib_ring

/-- **Solution of the Hecke recursion (t = 1 + d) = geometric sum.** -/
theorem hecke_geom (d : R) (f : Nat → R) (h0 : f 0 = K.one) (h1 : f 1 = K.add K.one d)
    (hr : ∀ k, f (k + 2) = K.add (K.mul (K.add K.one d) (f (k + 1))) (K.neg (K.mul d (f k)))) :
    ∀ k, f k = gs K d k ∧ f (k + 1) = gs K d (k + 1)
  | 0 => ⟨h0.trans (gs_zero K d).symm, by rw [h1, gs_succ, gs_zero]; generalize d = x; lib_ring⟩
  | k + 1 => by
    have ⟨ih0, ih1⟩ := hecke_geom d f h0 h1 hr k
    refine ⟨ih1, ?_⟩
    rw [hr k, ih0, ih1, gs_succ K d (k + 1), gs_succ K d k]
    generalize gs K d k = g; lib_ring

theorem castN_pow (p : Nat) : ∀ j, castN K (p ^ j) = pw K (castN K p) j
  | 0 => by show K.add K.one K.zero = K.one; lib_ring
  | j + 1 => by show castN K (p ^ j * p) = K.mul (pw K (castN K p) j) (castN K p); rw [LibRingZ.castN_mul', castN_pow p j]

theorem sig1_pp {p : Nat} (hp : Prime p) (k : Nat) : LibDivFun.sig K 1 (p ^ k) = gs K (castN K p) k := by
  rw [LibDivFun.sig_pp K hp 1 k]
  exact cv_ext K k _ _ _ _ (fun j => by
    show pw K (castN K (p ^ j)) 1 = pw K (castN K p) j
    rw [castN_pow]; show K.mul K.one (pw K (castN K p) j) = _; generalize pw K (castN K p) j = v; lib_ring) (fun _ => rfl)

/-- **Uniqueness restricted to a set of primes.** -/
theorem mult_unique_P (P : Nat → Prop) (f g : Nat → R) (hf : Mult K f) (hg : Mult K g) (h1 : f 1 = g 1)
    (hpp : ∀ p k, Prime p → P p → f (p ^ k) = g (p ^ k)) :
    ∀ N n, n ≤ N → 0 < n → (∀ q, Prime q → q ∣ n → P q) → f n = g n
  | 0, n, hN, hn, _ => absurd (Nat.lt_of_lt_of_le hn hN) (Nat.lt_irrefl 0)
  | N + 1, n, hN, hn, hP => by
    cases Nat.lt_or_ge n 2 with
    | inl h2 =>
      have : n = 1 := Nat.le_antisymm (Nat.le_of_lt_succ h2) hn
      subst this; exact h1
    | inr h2 =>
      obtain ⟨q, e, m, hq, he, hm, hm0, hlt⟩ := LibMultUnique.split_one h2
      have hc : LibCRTList.cop (q ^ (e + 1)) m := cop_pow hq hm (e + 1)
      have hq0 : 0 < q := Nat.lt_trans (Nat.lt_succ_self 0) hq.1
      have hqn : q ∣ n := ⟨q ^ e * m, by rw [he]; show q ^ e * q * m = q * (q ^ e * m); lib_nat⟩
      have hmn : m ∣ n := ⟨q ^ (e + 1), by rw [he, Nat.mul_comm]⟩
      rw [he, hf _ _ (LibMobiusPow.pw_pos hq0 _) hm0 hc, hg _ _ (LibMobiusPow.pw_pos hq0 _) hm0 hc, hpp q (e + 1) hq (hP q hq hqn),
        mult_unique_P P f g hf hg h1 hpp N m (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hN)) hm0
          (fun r hr hrm => hP r hr (LibCRTList.dvd_trans' hrm hmn))]

/-- **Hecke recursion (t_p = 1 + p) ⇒ f = σ₁ (on n with good primes only).** -/
theorem sigma_of_hecke (P : Nat → Prop) (f : Nat → R) (hf : Mult K f) (hf1 : f 1 = K.one)
    (hrec : ∀ p, Prime p → P p → f (p ^ 1) = K.add K.one (castN K p) ∧
      ∀ k, f (p ^ (k + 2)) = K.add (K.mul (K.add K.one (castN K p)) (f (p ^ (k + 1)))) (K.neg (K.mul (castN K p) (f (p ^ k))))) :
    ∀ n, 0 < n → (∀ q, Prime q → q ∣ n → P q) → f n = LibDivFun.sig K 1 n := fun n hn hP =>
  mult_unique_P K P f _ hf (LibDivFun.sig_mult K 1)
    (by rw [hf1]; show K.one = LibDivFun.sig K 1 (1 ^ 0); rw [show (1 : Nat) ^ 0 = 1 from rfl]
        exact (LibDivFun.sig_eq K 1 1).trans (by show K.add (pw K (castN K 1) 1) K.zero = K.one; show K.add (K.mul K.one (K.add K.one K.zero)) K.zero = K.one; lib_ring) |>.symm)
    (fun p k hp hPp => by
      have ⟨hp1, hpr⟩ := hrec p hp hPp
      rw [sig1_pp K hp k]
      exact (hecke_geom K (castN K p) (fun j => f (p ^ j)) hf1 hp1 hpr k).1)
    n n (Nat.le_refl n) hn hP

end LibHeckeSigma

#print axioms LibHeckeSigma.hecke_geom
#print axioms LibHeckeSigma.mult_unique_P
#print axioms LibHeckeSigma.sigma_of_hecke

#print axioms LibHeckeSigma.gs_zero
#print axioms LibHeckeSigma.gs_succ
#print axioms LibHeckeSigma.castN_pow
#print axioms LibHeckeSigma.sig1_pp
