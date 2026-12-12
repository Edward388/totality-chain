/-
  lang/CycSig — σ_a : ζ ↦ ζ^a ∈ Aut ℚ(ζ_p) for every 1 ≤ a < p (P1b'). The inverse of a mod p is a^(p−2)
  (Fermat: FrobChain.fermat, QRChain.rem_cancel_mul), so a · a^(p−2) = 1 + p k and CycAut.sigA applies; the
  automorphism itself (y ↦ y^a, denominator 1) does not depend on the inverse.
    not_dvd     1 ≤ a < p ⇒ p ∤ a
    inv_mod     a · b = 1 + p k for some b, k
    sig         σ_a ∈ Aut ℚ(ζ_p)
  Lean 4 core plus lang/CycAut and QRChain; proofs by hand, no axioms.
-/
import lang.CycAut
import QRChain

namespace CycSig

open NumField GalFin FTAChain FrobChain QRChain

theorem not_dvd (j a : Nat) (ha1 : 1 ≤ a) (ha : a < j + 1 + 1) : ¬ Dv (j + 1 + 1) a := fun ⟨q, hq⟩ =>
  match q, hq with
  | 0, hq => by
    have h0 : a = 0 := hq.trans (by lib_nat)
    rw [h0] at ha1
    exact Nat.not_succ_le_zero 0 ha1
  | q + 1, hq => by
    have hle : j + 1 + 1 ≤ a := by
      rw [hq, (by lib_nat : (q + 1) * (j + 1 + 1) = q * (j + 1 + 1) + (j + 1 + 1))]
      exact Nat.le_add_left _ _
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hle ha)

/-- **the inverse of a mod p**: a · a^(p−2) = 1 + p k. -/
theorem inv_mod (j : Nat) (hp : PrimeN (j + 1 + 1)) (a : Nat) (ha1 : 1 ≤ a) (ha : a < j + 1 + 1) :
    Exists fun b : Nat => Exists fun k : Nat => a * b = 1 + (j + 1 + 1) * k := by
  have hP : Pr (j + 1 + 1) := ⟨⟨j, rfl⟩, SplitI.hpr_of _ hp⟩
  have f := fermat (j + 1 + 1) hP a
  have f' : rem (j + 1 + 1) (a * a ^ (j + 1)) = rem (j + 1 + 1) (a * 1) := by
    rw [nmul_comm a (a ^ (j + 1)), nmul_one a]
    exact f
  have h1 : rem (j + 1 + 1) (a ^ (j + 1)) = 1 :=
    (rem_cancel_mul (j + 1) a _ 1 hP (not_dvd j a ha1 ha) f').trans (rem_one (j + 1) (Nat.succ_pos j))
  match rem_spec (j + 1) (a ^ (j + 1)) with
  | ⟨q, r, _, hn, _, hr⟩ =>
    have hr1 : r = 1 := hr.symm.trans h1
    refine ⟨a ^ j, q, ?_⟩
    rw [hr1] at hn
    calc a * a ^ j = a ^ (j + 1) := nmul_comm a (a ^ j)
      _ = q * (j + 1 + 1) + 1 := hn
      _ = 1 + (j + 1 + 1) * q := by lib_nat

/-- **σ_a : ζ ↦ ζ^a ∈ Aut ℚ(ζ_p)**, 1 ≤ a < p. -/
def sig (j : Nat) (hp : PrimeN (j + 1 + 1)) (a : Nat) (ha1 : 1 ≤ a) (ha : a < j + 1 + 1) :
    Aut (CycloIrr.nfCyc j hp) where
  s := CycAut.mono a
  d := 1
  pos := Nat.le_refl 1
  root := match inv_mod j hp a ha1 ha with
    | ⟨b, k, hab⟩ => (CycAut.sigA j hp a b k hab).root

end CycSig

#print axioms CycSig.not_dvd
#print axioms CycSig.inv_mod
#print axioms CycSig.sig
