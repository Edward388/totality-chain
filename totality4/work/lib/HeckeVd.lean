/-
  lib/HeckeVd.lean — T46 shared library (G1461, agent1 T51): the level-raising operator V_d on coefficient sequences.

    vd d a n = a(n/d) if d ∣ n, else 0          (f(z) ↦ f(dz) on q-expansions)
    vd_mul, vd_nd   values at d·m and at n with d ∤ n
    up_vd           U_d V_d = id
    hk_vd           T_p V_d = V_d T_p  for a prime p ∤ d     (oldforms are Hecke-stable away from the level)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeLin

namespace LibHeckeVd
open DetChain LibRing LibMod LibHeckeOp LibHeckeLin

variable {R : Type} (K : CRing R)

def vd (d : Nat) (a : Nat → R) (n : Nat) : R :=
  cond (Nat.beq (md d n) 0) (a (dv d n)) K.zero

theorem vd_mul {d : Nat} (hd : 0 < d) (a : Nat → R) (m : Nat) : vd K d a (d * m) = a m := by
  have h := md_unique (n := d) (a := d * m) (q := m) (r := 0) hd (by lib_nat)
  unfold vd
  rw [h.1, h.2]
  rfl

theorem vd_nd {d n r : Nat} (h : md d n = r + 1) (a : Nat → R) : vd K d a n = K.zero := by
  unfold vd
  rw [h]
  rfl

theorem up_vd {d : Nat} (hd : 0 < d) (a : Nat → R) (n : Nat) : up d (vd K d a) n = a n :=
  vd_mul K hd a n

theorem cop_of_prime {p d : Nat} (hp : ∀ e, e ∣ p → e = 1 ∨ e = p) (hpd : ¬ p ∣ d) :
    ∀ e, e ∣ d → e ∣ p → e = 1 := by
  intro e hed hep
  cases hp e hep with
  | inl h => exact h
  | inr h => rw [h] at hed; exact absurd hed hpd

theorem hk_vd {p d : Nat} (hp1 : 1 < p) (hp : ∀ e, e ∣ p → e = 1 ∨ e = p) (hpd : ¬ p ∣ d) (hd : 0 < d)
    (c : R) (a : Nat → R) (n : Nat) : hk K p c (vd K d a) n = vd K d (hk K p c a) n := by
  have hp0 : 0 < p := Nat.lt_trans (Nat.zero_lt_succ 0) hp1
  cases split (p := d) (n := n) hd with
  | inl h =>
    obtain ⟨r, hr⟩ := h
    have hdn : ¬ d ∣ n := not_dvd_of_md hd hr
    rw [vd_nd K hr]
    have hdpn : ¬ d ∣ p * n := fun h' =>
      hdn (LibGcd.gauss (cop_of_prime hp hpd) (by rw [show n * p = p * n by lib_nat]; exact h'))
    obtain ⟨r1, hr1⟩ := md_ne_of_not_dvd hd hdpn
    cases split (p := p) (n := n) hp0 with
    | inl h2 =>
      obtain ⟨r2, hr2⟩ := h2
      rw [hk_nd K hr2, vd_nd K hr1]
      lib_ring
    | inr h2 =>
      generalize dv p n = u at h2
      subst h2
      have hdu : ¬ d ∣ u := fun h' => hdn (dvd_mul_left' d u h' p)
      obtain ⟨r3, hr3⟩ := md_ne_of_not_dvd hd hdu
      rw [hk_mul K hp0, vd_nd K hr1, vd_nd K hr3]
      lib_ring
  | inr h =>
    generalize dv d n = m at h
    subst h
    rw [vd_mul K hd]
    cases split (p := p) (n := m) hp0 with
    | inl h2 =>
      obtain ⟨r2, hr2⟩ := h2
      have hpm : ¬ p ∣ m := not_dvd_of_md hp0 hr2
      have hpdm : ¬ p ∣ d * m := fun h' => by
        cases LibGcd.euclid_prime hp h' with
        | inl h3 => exact hpd h3
        | inr h3 => exact hpm h3
      obtain ⟨r4, hr4⟩ := md_ne_of_not_dvd hp0 hpdm
      rw [hk_nd K hr2, hk_nd K hr4, show p * (d * m) = d * (p * m) by lib_nat, vd_mul K hd]
    | inr h2 =>
      generalize dv p m = u at h2
      subst h2
      rw [show d * (p * u) = p * (d * u) by lib_nat, hk_mul K hp0, hk_mul K hp0,
        show p * (p * (d * u)) = d * (p * (p * u)) by lib_nat, vd_mul K hd, vd_mul K hd]

end LibHeckeVd

#print axioms LibHeckeVd.vd_mul
#print axioms LibHeckeVd.up_vd
#print axioms LibHeckeVd.hk_vd

#print axioms LibHeckeVd.vd_nd
#print axioms LibHeckeVd.cop_of_prime
