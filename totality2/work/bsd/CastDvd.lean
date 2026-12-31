/-
  bsd/CastDvd.lean — T39 goal BB-1j-1 (integers that vanish in Z/p are multiples of p): for p = kk + 1 and the ring
  znR kk = Z/p of lib/ModN,
      castN n = 0 in Z/p   gives   n = p c for a natural c                      (nat_dvd)
      castZ x = 0 in Z/p   gives   x = p c for an integer c                     (int_dvd)
  This is the step from congruences in Z/p (products vanish only if a factor does, lib/ZpField.zp_noZD) back to
  divisibility of integers, used to pin the trace of y^2 = x^3 - x from p = a^2 + b^2 (BB-1j).
  Lean 4 core plus lib/CastZ, lib/Fermat, lib/ZpField, lib/IntRing. Proofs by hand.
-/
import lib.CastZ
import lib.Fermat
import lib.ZpField
import lib.IntRing

namespace CastDvd
open DetChain LibRing LibMod LibZp

/-- **castN n = 0 in Z/p gives n = p c.** -/
theorem nat_dvd (kk n : Nat) (h : castN (znR kk) n = (znR kk).zero) : ∃ c : Nat, n = (kk + 1) * c :=
  dvd_of_md_zero ((LibFermat.castN_val kk n).symm.trans (val_of_eq_zero kk h))

/-- **castZ x = 0 in Z/p gives x = p c.** -/
theorem int_dvd (kk : Nat) (x : Int) (h : castZ (znR kk) x = (znR kk).zero) :
    ∃ c : Int, x = Int.ofNat (kk + 1) * c := by
  cases x with
  | ofNat n =>
    obtain ⟨c, hc⟩ := nat_dvd kk n h
    exact ⟨Int.ofNat c, by rw [hc]; rfl⟩
  | negSucc n =>
    have h' : (znR kk).neg (castN (znR kk) (n + 1)) = (znR kk).zero := h
    have h1 : castN (znR kk) (n + 1) = (znR kk).zero := by
      revert h'
      generalize castN (znR kk) (n + 1) = y
      intro h'
      have e : y = (znR kk).neg ((znR kk).neg y) := by lib_ring
      rw [e, h']
      lib_ring
    obtain ⟨c, hc⟩ := nat_dvd kk (n + 1) h1
    refine ⟨-Int.ofNat c, ?_⟩
    have e : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
    rw [e, hc]
    show -(Int.ofNat (kk + 1) * Int.ofNat c) = Int.ofNat (kk + 1) * -Int.ofNat c
    generalize Int.ofNat (kk + 1) = P
    generalize Int.ofNat c = C
    lib_int

end CastDvd

#print axioms CastDvd.nat_dvd
#print axioms CastDvd.int_dvd
