/-
  lib/HeckeTn.lean — T46 shared library (G1474–G1475, agent1 T51): the Hecke operator T_n and the converse.

    tn c a n m     (T_n a)(m) = Σ_{d ∣ gcd(m,n)} c(d)·a((m/d)·(n/d))        (= HeckeRelSplit.HS c a m n)
    hs_p           p prime, c 1 = 1, 0 < m ⇒ (T_p a)(m) = hk p (c p) a m     (agrees with HeckeOp.hk)
    tn_eig         normalized eigenvector of every T_p, c completely multiplicative ⇒ T_n a = a(n)·a on m > 0
    eig_of_rel     converse: if a(m)a(n) = HS(m,n) for all 0 < m, n then hk p (c p) a m = a(p)·a(m) for 0 < m
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeRel

namespace LibHeckeTn
open DetChain LibRing LibMod LibSum LibDivs LibDivSum LibFastGcd LibCRTList LibCopDiv LibHeckeOp LibHeckeRelSplit

variable {R : Type} (K : CRing R)

def tn (c a : Nat → R) (n m : Nat) : R := HS K c a m n

theorem pow_one' (p : Nat) : p ^ 1 = p := Nat.one_mul p

theorem cof_pu {p u : Nat} (hp : 0 < p) : cof (p * u) p = u := by
  have h := LibHeckeRelPP.cof_cancel (X := u) (Y := 1) (p := p) (Nat.zero_lt_succ 0) hp
  rw [Nat.one_mul, Nat.mul_comm u p, LibHeckeRelPP.cof_one] at h
  exact h

theorem hs_p {p : Nat} (hp : LibPrimePow.Prime p) (c a : Nat → R) (hc1 : c 1 = K.one) {n : Nat} (hn : 0 < n) :
    HS K c a n p = hk K p (c p) a n := by
  have hp0 : 0 < p := Nat.lt_trans (Nat.zero_lt_succ 0) hp.1
  cases LibPrimePow.dvd_dec p n hp0 with
  | inl hd =>
    obtain ⟨u, hu⟩ := hd
    subst hu
    have hg : fgcd (p * u) p = p :=
      (fgcd_eq_bez hp0 ⟨u, rfl⟩ ⟨1, (Nat.mul_one p).symm⟩ (fun _ _ h2 => h2)).symm
    have hd1 : divs p = divs (p ^ 1) := by rw [pow_one']
    unfold HS
    rw [hg, hd1, LibDirConvPow.divs_pow_sum K hp _ 1, hk_mul K hp0]
    show K.add (K.mul (c (p ^ 0)) (a (cof (p * u) (p ^ 0) * cof p (p ^ 0))))
        (K.add (K.mul (c (p ^ 1)) (a (cof (p * u) (p ^ 1) * cof p (p ^ 1)))) K.zero)
      = K.add (a (p * (p * u))) (K.mul (c p) (a u))
    have e1 : cof p p = 1 := by
      have h := cof_pu (u := 1) hp0; rw [Nat.mul_one] at h; exact h
    rw [Nat.pow_zero, pow_one', LibHeckeRelPP.cof_one, LibHeckeRelPP.cof_one, cof_pu hp0, e1, Nat.mul_one,
      hc1, Nat.mul_comm (p * u) p]
    generalize a (p * (p * u)) = X
    generalize a u = Y
    generalize c p = C
    lib_ring
  | inr hnd =>
    have hg : fgcd n p = 1 := by
      refine (fgcd_eq_bez hp0 ⟨n, (Nat.one_mul n).symm⟩ ⟨p, (Nat.one_mul p).symm⟩ (fun e h1 h2 => ?_)).symm
      cases hp.2 e h2 with
      | inl h => rw [h]; exact ⟨1, rfl⟩
      | inr h => rw [h] at h1; exact absurd h1 hnd
    obtain ⟨r, hr⟩ := md_ne_of_not_dvd hp0 hnd
    unfold HS
    rw [hg, hk_nd K hr, show divs 1 = [1] by decide]
    show K.add (K.mul (c 1) (a (cof n 1 * cof p 1))) K.zero = K.add (a (p * n)) K.zero
    rw [LibHeckeRelPP.cof_one, LibHeckeRelPP.cof_one, hc1, Nat.mul_comm n p]
    generalize a (p * n) = X
    lib_ring

theorem tn_p {p : Nat} (hp : LibPrimePow.Prime p) (c a : Nat → R) (hc1 : c 1 = K.one) {m : Nat} (hm : 0 < m) :
    tn K c a p m = hk K p (c p) a m :=
  hs_p K hp c a hc1 hm

theorem tn_eig (c a : Nat → R)
    (heig : ∀ q, LibPrimePow.Prime q → ∀ n, hk K q (c q) a n = K.mul (a q) (a n)) (h1 : a 1 = K.one)
    (hc1 : c 1 = K.one) (hcm : ∀ x y, c (x * y) = K.mul (c x) (c y)) {n m : Nat} (hn : 0 < n) (hm : 0 < m) :
    tn K c a n m = K.mul (a n) (a m) := by
  have h := LibHeckeRel.hecke_rel K c a heig h1 hc1 hcm hm hn
  show HS K c a m n = _
  unfold HS
  rw [← h]
  generalize a m = X
  generalize a n = Y
  lib_ring

theorem eig_of_rel (c a : Nat → R) (hc1 : c 1 = K.one)
    (hrel : ∀ m n, 0 < m → 0 < n → K.mul (a m) (a n) = HS K c a m n)
    {p : Nat} (hp : LibPrimePow.Prime p) {m : Nat} (hm : 0 < m) :
    hk K p (c p) a m = K.mul (a p) (a m) := by
  have hp0 : 0 < p := Nat.lt_trans (Nat.zero_lt_succ 0) hp.1
  rw [← hs_p K hp c a hc1 hm, ← hrel m p hm hp0]
  generalize a m = X
  generalize a p = Y
  lib_ring

end LibHeckeTn

#print axioms LibHeckeTn.pow_one'
#print axioms LibHeckeTn.cof_pu
#print axioms LibHeckeTn.hs_p
#print axioms LibHeckeTn.tn_p
#print axioms LibHeckeTn.tn_eig
#print axioms LibHeckeTn.eig_of_rel
