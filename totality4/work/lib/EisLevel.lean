/-
  lib/EisLevel.lean — T46 shared library (G1499, agent1 T51 / 11a Eisenstein congruence): the level-q Eisenstein series.

  q prime.  gq(d) = d if q ∤ d, 0 if q ∣ d (completely multiplicative);  s(n) = Σ_{d ∣ n, q ∤ d} d  (= gq ⋆ 1).
    gq_mul, gq_one        gq is completely multiplicative, gq 1 = 1
    s_mult, s_one, s_zero s multiplicative, s 1 = 1, s 0 = 0
    s_pp                  s(p^e) = Σ_{j ≤ e} gq(p)^j                (every prime p)
    s_eig                 s is a T_p-eigenvector with factor gq(p) for every prime p (U_q-eigen, eigenvalue 1, at q)
    eis_unique            a normalized; p ≠ q: T_p a = (1 + p)·a with factor p; U_q a = a  ⇒  a = s on n > 0
                          (any commutative ring; over ℤ/ℓ: a ≡ s from prime data, e.g. 11a mod 5)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeSigmaRel
import lib.HeckeUniqLevel
import lib.DirCMultInv

namespace LibEisLevel
open DetChain LibRing LibMod LibSum LibDivs LibHeckeOp LibHeckeLin LibPrimePow

variable {R : Type} (K : CRing R)

def gq (q d : Nat) : R := cond (Nat.beq (md q d) 0) K.zero (castN K d)

theorem gq_dvd {q d : Nat} (hq : 0 < q) (h : q ∣ d) : gq K q d = K.zero := by
  unfold gq; rw [md_zero_of_dvd hq h]; rfl

theorem gq_ndvd {q d : Nat} (hq : 0 < q) (h : ¬ q ∣ d) : gq K q d = castN K d := by
  obtain ⟨r, hr⟩ := LibHeckeOp.md_ne_of_not_dvd hq h
  unfold gq; rw [hr]; rfl

theorem gq_mul {q : Nat} (hq : Prime q) (x y : Nat) : gq K q (x * y) = K.mul (gq K q x) (gq K q y) := by
  have hq0 : 0 < q := Nat.lt_trans (Nat.zero_lt_succ 0) hq.1
  cases dvd_dec q x hq0 with
  | inl hx =>
    rw [gq_dvd K hq0 hx, gq_dvd K hq0 (LibCRTList.dvd_trans' hx ⟨y, rfl⟩)]
    generalize gq K q y = z; lib_ring
  | inr hx =>
    cases dvd_dec q y hq0 with
    | inl hy =>
      rw [gq_dvd K hq0 hy, gq_dvd K hq0 (LibCRTList.dvd_trans' hy ⟨x, Nat.mul_comm x y⟩)]
      generalize gq K q x = z; lib_ring
    | inr hy =>
      rw [gq_ndvd K hq0 hx, gq_ndvd K hq0 hy,
        gq_ndvd K hq0 (fun h => (LibGcd.euclid_prime hq.2 h).elim hx hy), LibFrob.castN_mul]

theorem gq_one {q : Nat} (hq : Prime q) : gq K q 1 = K.one := by
  have hq0 : 0 < q := Nat.lt_trans (Nat.zero_lt_succ 0) hq.1
  rw [gq_ndvd K hq0 (fun h => Nat.lt_irrefl 1 (Nat.lt_of_lt_of_le hq.1 (le_of_dvd (Nat.zero_lt_succ 0) h)))]
  show K.add K.one K.zero = K.one; lib_ring

theorem gq_cmult {q : Nat} (hq : Prime q) : LibDirTwist.CMult K (gq K q) := ⟨gq_one K hq, gq_mul K hq⟩

def s (q : Nat) (n : Nat) : R := LibDirConv.dconv K (gq K q) (LibDivFun.one1 K) n

theorem s_mult {q : Nat} (hq : Prime q) : LibDirConv.Mult K (s K q) := fun a b ha hb hc =>
  LibDirConv.dconv_mult K _ _ (LibDirTwist.cmult_mult K _ (gq_cmult K hq)) (LibDivFun.one1_mult K) a b ha hb hc

theorem s_zero (q : Nat) : s K q 0 = K.zero := rfl

theorem s_pp {q : Nat} (hq : Prime q) {p : Nat} (hp : Prime p) (e : Nat) :
    s K q (p ^ e) = LibHeckeSigma.gs K (gq K q p) e := by
  show LibDirConv.dconv K (gq K q) (LibDivFun.one1 K) (p ^ e) = _
  rw [LibDirConvPow.dconv_pow K hp]
  exact LibNewton.cv_ext K e _ _ _ _ (fun j => LibDirTwist.cmult_pow K _ (gq_cmult K hq) p j) (fun _ => rfl)

theorem s_one {q : Nat} (hq : Prime q) : s K q 1 = K.one := by
  have h := LibDirConvPow.dconv_pow K (p := 2) (by
      refine ⟨Nat.lt_succ_self 1, fun d hd => ?_⟩
      have hd2 := le_of_dvd (Nat.zero_lt_succ 1) hd
      have hd0 := pos_of_dvd (Nat.zero_lt_succ 1) hd
      cases Nat.lt_or_ge d 2 with
      | inl h1 => exact Or.inl (Nat.le_antisymm (Nat.le_of_lt_succ h1) hd0)
      | inr h2 => exact Or.inr (Nat.le_antisymm hd2 h2)) (gq K q) (LibDivFun.one1 K) 0
  show LibDirConv.dconv K (gq K q) (LibDivFun.one1 K) (2 ^ 0) = K.one
  rw [h]
  show K.mul (gq K q (2 ^ 0)) K.one = K.one
  show K.mul (gq K q 1) K.one = K.one
  rw [gq_one K hq]; lib_ring

theorem s_mul_prime {q : Nat} (hq : Prime q) {m n : Nat} (hm : 0 < m) (h : ∀ r, Prime r → r ∣ m → ¬ r ∣ n) :
    s K q (m * n) = K.mul (s K q m) (s K q n) := by
  cases n with
  | zero =>
    have e := LibHeckeSigmaRel.one_of_primes hm h
    subst e
    rw [s_one K hq]
    show s K q 0 = K.mul K.one (s K q 0)
    rw [s_zero]; lib_ring
  | succ n' => exact s_mult K hq m (n' + 1) hm (Nat.zero_lt_succ n') (LibHeckeSigmaRel.cop_of_primes hm (Nat.zero_lt_succ n') h)

theorem s_eig {q : Nat} (hq : Prime q) : ∀ p, Prime p → ∀ n, hk K p (gq K q p) (s K q) n = K.mul (s K q p) (s K q n) :=
  LibHeckeConverse2.eig_all K (gq K q) (s K q)
    (fun m n hm h => s_mul_prime K hq hm h)
    (fun p hp r => by
      rw [LibHeckeMult.pp_pow, LibHeckeMult.pp_pow, LibHeckeMult.pp_pow, s_pp K hq hp (r + 2), s_pp K hq hp (r + 1),
        s_pp K hq hp r]
      have hp1 : s K q p = LibHeckeSigma.gs K (gq K q p) 1 := by
        have h := s_pp K hq hp 1
        rw [LibHeckeTn.pow_one'] at h; exact h
      rw [hp1, LibHeckeSigma.gs_succ K _ (r + 1), LibHeckeSigma.gs_succ K _ r, LibHeckeSigma.gs_succ K _ 0,
        LibHeckeSigma.gs_zero]
      generalize gq K q p = P
      generalize LibHeckeSigma.gs K P r = G
      lib_ring)
    (fun p _ => by
      rw [s_zero]
      generalize gq K q p = C
      generalize s K q p = S
      lib_ring)

theorem eis_unique {q : Nat} (hq : Prime q) (a : Nat → R)
    (hgood : ∀ p, Prime p → p ≠ q → ∀ n, hk K p (castN K p) a n = K.mul (K.add K.one (castN K p)) (a n))
    (hbad : ∀ n, up q a n = a n) (h1 : a 1 = K.one) {n : Nat} (hn : 0 < n) : a n = s K q n := by
  have hq0 : 0 < q := Nat.lt_trans (Nat.zero_lt_succ 0) hq.1
  refine LibHeckeUnique.hecke_unique K (gq K q) (s K q) a (s K q) (fun p hp k => ?_) (s_eig K hq) h1 (s_one K hq) hn
  have hsp : s K q p = K.add K.one (gq K q p) := by
    have h := s_pp K hq hp 1
    rw [LibHeckeTn.pow_one', LibHeckeSigma.gs_succ, LibHeckeSigma.gs_zero] at h
    rw [h]; generalize gq K q p = x; lib_ring
  rw [hsp]
  cases Nat.decEq p q with
  | isTrue e =>
    subst e
    rw [gq_dvd K hq0 ⟨1, (Nat.mul_one p).symm⟩, LibHeckeLevel.hk_zero, hbad]
    generalize a k = x; lib_ring
  | isFalse ne =>
    have hnd : ¬ q ∣ p := fun h => (hp.2 q h).elim (fun e => Nat.lt_irrefl 1 (e ▸ hq.1)) (fun e => ne e.symm)
    rw [gq_ndvd K hq0 hnd]
    exact hgood p hp ne k

end LibEisLevel

#print axioms LibEisLevel.gq_dvd
#print axioms LibEisLevel.gq_ndvd
#print axioms LibEisLevel.gq_mul
#print axioms LibEisLevel.gq_one
#print axioms LibEisLevel.s_mult
#print axioms LibEisLevel.s_pp
#print axioms LibEisLevel.s_one
#print axioms LibEisLevel.s_mul_prime
#print axioms LibEisLevel.s_eig
#print axioms LibEisLevel.eis_unique

#print axioms LibEisLevel.gq_cmult
#print axioms LibEisLevel.s_zero
