/-
  lib/HeckeRel.lean — T46 shared library (G1472, agent1 T51): the general Hecke relation.

    fgcd_comm   gcd(m, n) = gcd(n, m)                                (0 < m, 0 < n)
    hs_comm     HS(m, n) = HS(n, m)
    hs_one      HS(1, n) = a(n)                                      (c 1 = 1)
    hecke_rel   a normalized eigenvector of every T_p (a_1 = 1, T_p a = a_p·a, factor c(p)),
                c completely multiplicative with c 1 = 1  ⇒  for 0 < m, 0 < n:
                  a(m)·a(n) = Σ_{d ∣ gcd(m,n)} c(d)·a((m/d)·(n/d))
  Proof: strong induction on m; split off the p-part of m and n for a prime p ∣ m
  (HeckeRelSplit.hs_split + HeckeRelPP.rel_pp + HeckeMult.hecke_mult).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeRelSplit
import lib.HeckeRelPP

namespace LibHeckeRel
open DetChain LibRing LibSum LibDivs LibDivSum LibFastGcd LibCRTList LibCopDiv LibCopDivSum LibHeckeOp LibHeckeRelSplit

variable {R : Type} (K : CRing R)

theorem ex_add {a b : Nat} (h : a ≤ b) : ∃ s, b = s + a :=
  match Nat.le.dest h with
  | ⟨k, hk⟩ => ⟨k, by rw [← hk, Nat.add_comm]⟩

theorem fgcd_comm {m n : Nat} (hm : 0 < m) (_hn : 0 < n) : fgcd m n = fgcd n m :=
  fgcd_eq_bez hm (fgcd_dvd_right m n) (fgcd_dvd_left m n) (fun _ h1 h2 => dvd_fgcd h2 h1)

theorem hs_comm (c a : Nat → R) {m n : Nat} (hm : 0 < m) (hn : 0 < n) : HS K c a m n = HS K c a n m := by
  unfold HS
  rw [fgcd_comm hm hn]
  exact sum_ext_mem (toSemi K) _ _ _ (fun d _ => by
    show K.mul (c d) (a (cof m d * cof n d)) = K.mul (c d) (a (cof n d * cof m d))
    rw [Nat.mul_comm (cof m d) (cof n d)])

theorem fgcd_one {n : Nat} (hn : 0 < n) : fgcd 1 n = 1 :=
  (fgcd_eq_bez hn ⟨1, rfl⟩ ⟨n, (Nat.one_mul n).symm⟩ (fun _ h1 _ => h1)).symm

theorem hs_one (c a : Nat → R) (hc1 : c 1 = K.one) {n : Nat} (hn : 0 < n) : HS K c a 1 n = a n := by
  unfold HS
  rw [fgcd_one hn]
  show K.add (K.mul (c 1) (a (cof 1 1 * cof n 1))) K.zero = a n
  rw [LibHeckeRelPP.cof_one, LibHeckeRelPP.cof_one, Nat.one_mul, hc1]
  generalize a n = x
  lib_ring

theorem mult_cop (c a : Nat → R)
    (heig : ∀ q, LibPrimePow.Prime q → ∀ n, hk K q (c q) a n = K.mul (a q) (a n)) (h1 : a 1 = K.one)
    {x y : Nat} (hx : 0 < x) (hc : cop x y) : a (x * y) = K.mul (a x) (a y) :=
  LibHeckeMult.hecke_mult K c a a heig h1 hx (fun q hq h1q h2q =>
    absurd (hc q h1q h2q) (fun e => Nat.lt_irrefl 1 (e ▸ hq.1)))

theorem not_dvd_mul {p x y : Nat} (hp : LibPrimePow.Prime p) (hx : ¬ p ∣ x) (hy : ¬ p ∣ y) : ¬ p ∣ x * y :=
  fun h => (LibVal.euclid hp h).elim hx hy

theorem cop_pp {p x : Nat} (hp : LibPrimePow.Prime p) (hx : ¬ p ∣ x) (e : Nat) : cop (p ^ e) x :=
  fun d h1 h2 => LibPrimePow.cop_pow hp hx e d h1 h2

theorem rel_pp' {p : Nat} (hp : LibPrimePow.Prime p) (c a : Nat → R)
    (heig : ∀ q, LibPrimePow.Prime q → ∀ n, hk K q (c q) a n = K.mul (a q) (a n)) (h1 : a 1 = K.one)
    (hc1 : c 1 = K.one) (hcm : ∀ x y, c (x * y) = K.mul (c x) (c y)) (e t : Nat) :
    K.mul (a (p ^ e)) (a (p ^ t)) = HS K c a (p ^ e) (p ^ t) := by
  have hp0 : 0 < p := Nat.lt_trans (Nat.zero_lt_succ 0) hp.1
  cases Nat.lt_or_ge e t with
  | inl hlt =>
    obtain ⟨s, hs⟩ := ex_add (Nat.le_of_lt hlt)
    subst hs
    rw [hs_comm K c a (LibPrimePow.pow_pos hp0 e) (LibPrimePow.pow_pos hp0 (s + e))]
    have r := LibHeckeRelPP.rel_pp K hp c a (heig p hp) h1 hc1 hcm s e
    refine Eq.trans ?_ r
    generalize a (p ^ e) = X
    generalize a (p ^ (s + e)) = Y
    lib_ring
  | inr hge =>
    obtain ⟨s, hs⟩ := ex_add hge
    subst hs
    exact LibHeckeRelPP.rel_pp K hp c a (heig p hp) h1 hc1 hcm s t

theorem hecke_rel_aux (c a : Nat → R)
    (heig : ∀ q, LibPrimePow.Prime q → ∀ n, hk K q (c q) a n = K.mul (a q) (a n)) (h1 : a 1 = K.one)
    (hc1 : c 1 = K.one) (hcm : ∀ x y, c (x * y) = K.mul (c x) (c y)) :
    ∀ N m n, m ≤ N → 0 < m → 0 < n → K.mul (a m) (a n) = HS K c a m n
  | 0, _, _, hmN, hm, _ => absurd (Nat.lt_of_lt_of_le hm hmN) (Nat.lt_irrefl 0)
  | N + 1, m, n, hmN, hm, hn => by
    cases Nat.lt_or_ge m 2 with
    | inl hm2 =>
      have e1 : m = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hm2) hm
      subst e1
      rw [hs_one K c a hc1 hn, h1]
      generalize a n = x
      lib_ring
    | inr hm2 =>
      obtain ⟨p, hp, hpm⟩ := LibPrimePow.exists_prime_dvd m m (Nat.le_refl m) hm2
      have hp0 : 0 < p := Nat.lt_trans (Nat.zero_lt_succ 0) hp.1
      obtain ⟨e, m', hme, hm'⟩ := LibPrimePow.split_q hp m m (Nat.le_refl m) hm
      obtain ⟨t, n', hnt, hn'⟩ := LibPrimePow.split_q hp n n (Nat.le_refl n) hn
      have hpe : 0 < p ^ e := LibPrimePow.pow_pos hp0 e
      have hpt : 0 < p ^ t := LibPrimePow.pow_pos hp0 t
      have hm'0 : 0 < m' := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at hme; exact Nat.lt_irrefl 0 (hme ▸ hm))
      have hn'0 : 0 < n' := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at hnt; exact Nat.lt_irrefl 0 (hnt ▸ hn))
      -- e ≥ 1, so m' < m
      have he : 0 < e := Nat.pos_of_ne_zero (fun h => by
        rw [h, Nat.pow_zero, Nat.one_mul] at hme; rw [hme] at hpm; exact hm' hpm)
      have hlt : m' < m := by
        obtain ⟨e', he'⟩ := ex_add he
        rw [hme, he', Nat.pow_succ]
        have h2 : 2 * m' ≤ p ^ e' * p * m' :=
          Nat.mul_le_mul_right m' (Nat.le_trans (Nat.mul_le_mul_right 2 (LibPrimePow.pow_pos hp0 e')) (Nat.mul_le_mul_left _ hp.1))
        have h3 : m' < 2 * m' := by
          rw [Nat.two_mul]; exact Nat.lt_add_of_pos_right hm'0
        exact Nat.lt_of_lt_of_le h3 h2
      have ih := hecke_rel_aux c a heig h1 hc1 hcm N m' n'
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hmN)) hm'0 hn'0
      have hcop : cop (p ^ e * p ^ t) (m' * n') := by
        rw [← LibHeckeRelPP.pow_add']
        exact cop_pp hp (not_dvd_mul hp hm' hn') (e + t)
      rw [hme, hnt, hs_split K c a (fun x y _ => hcm x y)
          (fun x y hx _ hc => mult_cop K c a heig h1 hx hc) hpe hm'0 hpt hn'0 hcop,
        ← rel_pp' K hp c a heig h1 hc1 hcm e t, ← ih,
        mult_cop K c a heig h1 hpe (cop_pp hp hm' e), mult_cop K c a heig h1 hpt (cop_pp hp hn' t)]
      generalize a (p ^ e) = A1
      generalize a (p ^ t) = A2
      generalize a m' = A3
      generalize a n' = A4
      lib_ring

theorem hecke_rel (c a : Nat → R)
    (heig : ∀ q, LibPrimePow.Prime q → ∀ n, hk K q (c q) a n = K.mul (a q) (a n)) (h1 : a 1 = K.one)
    (hc1 : c 1 = K.one) (hcm : ∀ x y, c (x * y) = K.mul (c x) (c y)) {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    K.mul (a m) (a n) = sum (toSemi K) (fun d => K.mul (c d) (a (cof m d * cof n d))) (divs (fgcd m n)) :=
  hecke_rel_aux K c a heig h1 hc1 hcm m m n (Nat.le_refl m) hm hn

end LibHeckeRel

#print axioms LibHeckeRel.ex_add
#print axioms LibHeckeRel.fgcd_comm
#print axioms LibHeckeRel.hs_comm
#print axioms LibHeckeRel.fgcd_one
#print axioms LibHeckeRel.hs_one
#print axioms LibHeckeRel.mult_cop
#print axioms LibHeckeRel.not_dvd_mul
#print axioms LibHeckeRel.cop_pp
#print axioms LibHeckeRel.rel_pp'
#print axioms LibHeckeRel.hecke_rel_aux
#print axioms LibHeckeRel.hecke_rel
