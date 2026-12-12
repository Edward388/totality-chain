/-
  lang/Euc7K — T49 (ℓ = 7, degree-one primes): **the exponents k_c of lang/EisFqF exist**.
  Port of lang/Euc5K. With g a primitive root mod p = 7(t + 1) + 1, w = g^(t+1) has order 7; for y ≠ 0 write
  y = g^m (DLogF), so y^(t+1) = w^m, and k_c = m·c⁵ gives (w^c)^(k_c) = (w^m)^(c⁶) = w^m because c⁶ ≡ 1 (mod 7).
    k_ex
  Lean 4 core only, proofs by hand (lib_nat, lib_ring), concrete values by rfl, no axioms.
-/
import lang.DLogF
import lang.GEval
import lang.SymB1
import lib.RingTac
import lib.Semi

namespace Euc7K

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius

/-- **∃ k, (w^c)^(k c) = y^(t+1)** for 1 ≤ c < 7, w = g^(t+1). -/
theorem k_ex (j t : Nat) (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (g : Zp (j + 1 + 1)) (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1)) (hN : j + 1 + 1 = 7 * (t + 1))
    (y : Zp (j + 1 + 1)) (hy : y ≠ (ring (j + 1 + 1)).zero) :
    ∃ k : Nat → Nat, ∀ c, 1 ≤ c → c < 7 →
      pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (t + 1)) c) (k c)
        = pw (ring (j + 1 + 1)) y (t + 1) := by
  obtain ⟨hgm, _⟩ := DLogF.dlog_spec (j + 1) hpr g hg y hy
  have hw5 : pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (t + 1)) 7 = (ring (j + 1 + 1)).one := by
    have e5 : (t + 1) * 7 = j + 1 + 1 := by
      rw [hN]
      lib_nat
    rw [TwoPower.pwpow, e5]
    exact hg.1
  have hX5 : pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (t + 1)) (DLogF.dlog (j + 1) g y)) (6 + 1)
      = (ring (j + 1 + 1)).one := by
    rw [SymB1.pw_pw_comm, hw5]
    exact SymG.one_pw _ _
  have ht : pw (ring (j + 1 + 1)) y (t + 1)
      = pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (t + 1)) (DLogF.dlog (j + 1) g y)) 1 := by
    calc pw (ring (j + 1 + 1)) y (t + 1)
        = pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (DLogF.dlog (j + 1) g y)) (t + 1) := by rw [hgm]
      _ = pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (t + 1)) (DLogF.dlog (j + 1) g y) := by rw [SymB1.pw_pw_comm]
      _ = _ := ((ring (j + 1 + 1)).one_mul _).symm
  refine ⟨fun c => DLogF.dlog (j + 1) g y * (c * c * c * c * c), fun c h1 h5 => ?_⟩
  have hmd : md 6 (c * c * c * c * c * c) = 1 := by
    match c, h1, h5 with
    | 0, h, _ => exact absurd h (fun h' => nomatch h')
    | 1, _, _ => rfl
    | 2, _, _ => exact (md_add_mul 6 1 9).trans rfl
    | 3, _, _ => exact (md_add_mul 6 1 104).trans rfl
    | 4, _, _ => exact (md_add_mul 6 1 585).trans rfl
    | 5, _, _ => exact (md_add_mul 6 1 2232).trans rfl
    | 6, _, _ => exact (md_add_mul 6 1 6665).trans rfl
    | c + 7, _, h => exact absurd h (fun h' => Nat.lt_irrefl 7 (Nat.lt_of_le_of_lt (Nat.le_add_left 7 c) h'))
  show pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (t + 1)) c) ((DLogF.dlog (j + 1) g y) * (c * c * c * c * c)) = _
  calc pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (t + 1)) c) ((DLogF.dlog (j + 1) g y) * (c * c * c * c * c))
      = pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (t + 1)) (c * ((DLogF.dlog (j + 1) g y) * (c * c * c * c * c))) := TwoPower.pwpow _ _ c _
    _ = pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (t + 1)) ((DLogF.dlog (j + 1) g y) * (c * c * c * c * c * c)) := by rw [show c * ((DLogF.dlog (j + 1) g y) * (c * c * c * c * c)) = (DLogF.dlog (j + 1) g y) * (c * c * c * c * c * c) by lib_nat]
    _ = pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (t + 1)) (DLogF.dlog (j + 1) g y)) (c * c * c * c * c * c) := (TwoPower.pwpow _ _ _ _).symm
    _ = pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (t + 1)) (DLogF.dlog (j + 1) g y)) (md 6 (c * c * c * c * c * c)) := (GEval.pw_md _ 6 _ hX5 _).symm
    _ = pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (t + 1)) (DLogF.dlog (j + 1) g y)) 1 := by rw [hmd]
    _ = pw (ring (j + 1 + 1)) y (t + 1) := ht.symm

end Euc7K

#print axioms Euc7K.k_ex
