/-
  lib/EulerCor.lean — T46 shared library, cycle 216: corollaries of Euler's theorem — the order divides φ(n), and exponents reduce mod φ(n).

    ord_dvd_phi      IsOrd (mk a) N ⇒ N ∣ φ(n)
    pow_reduce       in ℤ/n, (mk a)^e = (mk a)^(e mod φ(n))
    md_pow_reduce    md n (a^e) = md n (a^(e mod φ(n)))      (n ≥ 2, gcd(a, n) = 1)
  Lean 4 core only, no axioms.
-/
import lib.EulerPhi

namespace LibEulerCor
open LibSemi LibOrd LibMod LibFastGcd LibPhi LibEulerPhi

variable (k : Nat)

theorem ord_dvd_phi (hk : 1 ≤ k) {a N : Nat} (ha : fgcd a (k + 1) = 1)
    (ho : IsOrd (LibSum.toSemi (znR k)) (mk k a) N) : N ∣ phi (k + 1) :=
  (ord_dvd _ ho _).1 (by rw [pw_eq]; exact euler_zn k hk ha)

theorem pow_reduce (hk : 1 ≤ k) {a : Nat} (ha : fgcd a (k + 1) = 1) (e : Nat) :
    LibRing.pw (znR k) (mk k a) e = LibRing.pw (znR k) (mk k a) (md (phi (k + 1)) e) := by
  have hE : pw (LibSum.toSemi (znR k)) (mk k a) (phi (k + 1)) = (LibSum.toSemi (znR k)).one := by
    rw [pw_eq]; exact euler_zn k hk ha
  have hs := spec (phi (k + 1)) e
  rw [← pw_eq, ← pw_eq]
  conv => lhs; rw [hs]
  rw [pw_add, pw_mul, hE, one_pw (LibSum.toSemi (znR k))]
  exact (LibSum.toSemi (znR k)).one_mul _

theorem md_pow_reduce {n a : Nat} (hn : 2 ≤ n) (ha : fgcd a n = 1) (e : Nat) :
    md n (a ^ e) = md n (a ^ md (phi n) e) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (LibNatSub.sub_add (show 1 ≤ n from Nat.le_trans (by decide) hn)).symm⟩
  have e1 := congrArg Subtype.val (pow_reduce k (Nat.le_of_succ_le_succ hn) ha e)
  rw [LibLegC.pw_val, LibLegC.pw_val] at e1
  exact e1

end LibEulerCor

#print axioms LibEulerCor.ord_dvd_phi
#print axioms LibEulerCor.md_pow_reduce

#print axioms LibEulerCor.pow_reduce
