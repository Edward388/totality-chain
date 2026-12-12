/-
  lib/ResSymInt.lean — T46 shared library (G1612): the residue symbol on rational integers and powers.
  Setting of LibResSym: F finite-field data, |F^×| = ℓ·M, ζ^ℓ = 1, q = p1 + 1 the characteristic.

    rs_const       (a/Q) = (a·1)^M
    rs_pow         (α^k/Q) = (α/Q)^k
    rs_neg_one     (−1/Q) = (−1)^M
    prime_fer      x^q = x, x ≠ 0, domain ⇒ x^(q−1) = 1
    rs_rat_one     (q − 1) ∣ M, a·1 ≠ 0 ⇒ (a/Q) = 1      (rational integers are ℓ-th power residues when ℓ ∤ (q−1)·…)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResSym

namespace LibResSymInt
open DetChain LibRing LibTPoly LibKumFrob LibCycloRed LibFrobCyc LibKumTower LibKumTowerList LibMuEll LibHeckeHom LibResSym

variable {T : Type} (F : FFData T) (N M : Nat) (ζ : T) (hζ : pw F.K ζ (N + 1) = F.K.one)

theorem rs_const (a : Int) : rs F N M ζ (mono LibInt.intR N 0 a) = pw F.K (castZ F.K a) M := by
  show pw F.K (red F.K N ζ (mono LibInt.intR N 0 a)) M = _
  rw [red_mono0]

include hζ in
theorem rs_pow (α : TP Int N) (k : Nat) : rs F N M ζ (pw (cycR N) α k) = pw F.K (rs F N M ζ α) k := by
  show pw F.K (red F.K N ζ (pw (cycR N) α k)) M = pw F.K (pw F.K (red F.K N ζ α) M) k
  rw [hom_pw (cycR N) F.K _ (red_hom F.K N ζ hζ), ← LibEuler.pw_mul_r, ← LibEuler.pw_mul_r, Nat.mul_comm]

theorem rs_neg_one : rs F N M ζ (mono LibInt.intR N 0 (-1)) = pw F.K (F.K.neg F.K.one) M := by
  rw [rs_const]
  show pw F.K (F.K.neg (F.K.add F.K.one F.K.zero)) M = _
  rw [show F.K.add F.K.one F.K.zero = F.K.one by lib_ring]

/-- x^q = x, x ≠ 0 ⇒ x^(q−1) = 1 in a domain. -/
theorem prime_fer {R : Type} (K : CRing R) (hK : NoZD K) (p1 : Nat) (x : R) (hx : x ≠ K.zero)
    (h : pw K x (p1 + 1) = x) : pw K x p1 = K.one := by
  have z : K.mul x (sub K (pw K x p1) K.one) = K.zero := by
    rw [show K.mul x (sub K (pw K x p1) K.one) = sub K (K.mul (pw K x p1) x) x by
      generalize pw K x p1 = a; lib_ring]
    show sub K (pw K x (p1 + 1)) x = K.zero
    rw [h]; lib_ring
  cases hK _ _ z with
  | inl h0 => exact absurd h0 hx
  | inr h1 => rw [show pw K x p1 = K.add (sub K (pw K x p1) K.one) K.one by lib_ring, h1]; lib_ring

/-- **Rational integers are residues when (q − 1) ∣ M.** -/
theorem rs_rat_one (a : Int) (ha : castZ F.K a ≠ F.K.zero) (k : Nat) (hM : M = F.p1 * k) :
    rs F N M ζ (mono LibInt.intR N 0 a) = F.K.one := by
  rw [rs_const, hM, LibEuler.pw_mul_r,
    prime_fer F.K F.nozd F.p1 _ ha (LibFrobCastZ.castZ_frob F.K F.p1 F.hp F.hch a)]
  exact LibFermat.pw_one F.K k

end LibResSymInt

#print axioms LibResSymInt.rs_const
#print axioms LibResSymInt.rs_pow
#print axioms LibResSymInt.rs_neg_one
#print axioms LibResSymInt.prime_fer
#print axioms LibResSymInt.rs_rat_one
