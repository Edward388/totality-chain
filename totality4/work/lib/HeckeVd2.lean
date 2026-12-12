/-
  lib/HeckeVd2.lean — T46 shared library (G1462, agent1 T51): more on V_d.

    up_vd_comm   U_p V_d = V_d U_p  when p, d are coprime
    vd_vd        V_d V_e = V_(d·e)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeVd

namespace LibHeckeVd2
open DetChain LibRing LibMod LibHeckeOp LibHeckeLin LibHeckeVd

variable {R : Type} (K : CRing R)

theorem up_vd_comm {p d : Nat} (hcop : ∀ e, e ∣ d → e ∣ p → e = 1) (hd : 0 < d) (a : Nat → R) (n : Nat) :
    up p (vd K d a) n = vd K d (up p a) n := by
  cases split (p := d) (n := n) hd with
  | inl h =>
    obtain ⟨r, hr⟩ := h
    have hdn : ¬ d ∣ n := not_dvd_of_md hd hr
    have hdpn : ¬ d ∣ p * n := fun h' =>
      hdn (LibGcd.gauss hcop (by rw [show n * p = p * n by lib_nat]; exact h'))
    obtain ⟨r1, hr1⟩ := md_ne_of_not_dvd hd hdpn
    show vd K d a (p * n) = _
    rw [vd_nd K hr, vd_nd K hr1]
  | inr h =>
    generalize dv d n = m at h
    subst h
    show vd K d a (p * (d * m)) = _
    rw [vd_mul K hd, show p * (d * m) = d * (p * m) by lib_nat, vd_mul K hd]
    rfl

theorem cancel_dvd {d e m : Nat} (hd : 0 < d) (h : d * e ∣ d * m) : e ∣ m := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, Nat.eq_of_mul_eq_mul_left hd (by rw [hk]; lib_nat)⟩

theorem vd_vd {d e : Nat} (hd : 0 < d) (he : 0 < e) (a : Nat → R) (n : Nat) :
    vd K d (vd K e a) n = vd K (d * e) a n := by
  have hde : 0 < d * e := Nat.mul_le_mul hd he
  cases split (p := d) (n := n) hd with
  | inl h =>
    obtain ⟨r, hr⟩ := h
    have hdn : ¬ d ∣ n := not_dvd_of_md hd hr
    have hden : ¬ d * e ∣ n := fun ⟨k, hk⟩ => hdn ⟨e * k, by rw [hk]; lib_nat⟩
    obtain ⟨r1, hr1⟩ := md_ne_of_not_dvd hde hden
    rw [vd_nd K hr, vd_nd K hr1]
  | inr h =>
    generalize dv d n = m at h
    subst h
    rw [vd_mul K hd]
    cases split (p := e) (n := m) he with
    | inl h2 =>
      obtain ⟨r2, hr2⟩ := h2
      have hem : ¬ e ∣ m := not_dvd_of_md he hr2
      have hdem : ¬ d * e ∣ d * m := fun h' => hem (cancel_dvd hd h')
      obtain ⟨r3, hr3⟩ := md_ne_of_not_dvd hde hdem
      rw [vd_nd K hr2, vd_nd K hr3]
    | inr h2 =>
      generalize dv e m = k at h2
      subst h2
      rw [vd_mul K he, show d * (e * k) = d * e * k by lib_nat, vd_mul K hde]

end LibHeckeVd2

#print axioms LibHeckeVd2.up_vd_comm
#print axioms LibHeckeVd2.cancel_dvd
#print axioms LibHeckeVd2.vd_vd
