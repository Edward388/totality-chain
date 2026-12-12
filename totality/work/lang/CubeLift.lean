/-
  lang/CubeLift — T43, cycle 119: cubes at a split prime p = 6t + 7: in 𝔽_p and in 𝔽_{p²}.

    cubic_euler     c ∈ 𝔽_p^×, c^((p−1)/3) = 1 ⇒ c = s³ for some s ∈ 𝔽_p                 (primitive root of 𝔽_p, Ord)
    lift_cube       (c, 0) = z³ in 𝔽_{p²} ⇒ c^((p−1)/3) = 1                              (v = c^((p−1)/3): v³ = 1, v^(p+1) = v² = 1)
    cube_down       (c, 0) is a cube in 𝔽_{p²} ⇒ c is a cube in 𝔽_p
  So −D has a cube root in 𝔽_{p²} exactly when it has one in 𝔽_p, and ψ_{𝔽_{p²}}(D) ≡ ψ_{𝔽_p}(D) (mod 2) (CubeCount).

  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.CubeCount
import lang.SplitHasseD

namespace CubeLift

open FTAChain ZMod YMChain FiniteRecChain OrdMul

theorem cubic_euler (t : Nat) (hpr : ∀ d, Dv d (2 * (3 * t + 2) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (3 * t + 2) + 1 + 1 + 1)) (c : Zp (2 * (3 * t + 2) + 1 + 1))
    (hc : c ≠ (ring (2 * (3 * t + 2) + 1 + 1)).zero) (h : Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) c (2 * t + 2) = (ring (2 * (3 * t + 2) + 1 + 1)).one) :
    ∃ s, s ≠ (ring (2 * (3 * t + 2) + 1 + 1)).zero ∧ (ring (2 * (3 * t + 2) + 1 + 1)).mul s ((ring (2 * (3 * t + 2) + 1 + 1)).mul s s) = c := by
  match FinCyclic.primitive_root_ff (FinField.ffp (3 * t + 2) hpr) with
  | ⟨g, hg⟩ =>
    have hg0 := FinDLog.g_ne_zero (FinField.ffp (3 * t + 2) hpr) g hg
    match FinDLog.mem_pows (FinField.ffp (3 * t + 2) hpr) g c _ (FinDLog.every_unit_ff (FinField.ffp (3 * t + 2) hpr) g hg c hc) with
    | ⟨k, _, hk⟩ =>
      have hk' : c = Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) g k := hk
      have hdiv : (2 * (FinField.ffp (3 * t + 2) hpr).h) ∣ k * (2 * t + 2) := by
        apply hg.2
        show Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) g (k * (2 * t + 2)) = (ring (2 * (3 * t + 2) + 1 + 1)).one
        rw [← TwoPower.pwpow, ← hk']; exact h
      match hdiv with
      | ⟨m', hm⟩ =>
        have hk3 : k = 3 * m' := by
          apply Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_succ (2 * t + 1))
          rw [hm]; show 2 * (3 * t + 2 + 1) * m' = 3 * m' * (2 * t + 1 + 1); lib_nat
        refine ⟨Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) g m', FinDLog.pw_ne_zero (FinField.ffp (3 * t + 2) hpr) g hg0 m', ?_⟩
        rw [hk', hk3, show 3 * m' = m' * 3 by lib_nat, ← TwoPower.pwpow]
        show _ = (ring (2 * (3 * t + 2) + 1 + 1)).mul ((ring (2 * (3 * t + 2) + 1 + 1)).mul ((ring (2 * (3 * t + 2) + 1 + 1)).mul (ring (2 * (3 * t + 2) + 1 + 1)).one (Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) g m')) (Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) g m')) (Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) g m')
        lib_ring

theorem lift_cube (t : Nat) (hpr : ∀ d, Dv d (2 * (3 * t + 2) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (3 * t + 2) + 1 + 1 + 1)) (n : Zp (2 * (3 * t + 2) + 1 + 1))
    (hn : Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) n (3 * t + 2 + 1) = (ring (2 * (3 * t + 2) + 1 + 1)).neg (ring (2 * (3 * t + 2) + 1 + 1)).one) (c : Zp (2 * (3 * t + 2) + 1 + 1)) (hc : c ≠ (ring (2 * (3 * t + 2) + 1 + 1)).zero)
    (z : Zp (2 * (3 * t + 2) + 1 + 1) × Zp (2 * (3 * t + 2) + 1 + 1)) (hz : (Fq2.G2 (2 * (3 * t + 2) + 1) n).mul z ((Fq2.G2 (2 * (3 * t + 2) + 1) n).mul z z) = (c, (ring (2 * (3 * t + 2) + 1 + 1)).zero)) :
    Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) c (2 * t + 2) = (ring (2 * (3 * t + 2) + 1 + 1)).one := by
  have hz0 : z ≠ (Fq2.G2 (2 * (3 * t + 2) + 1) n).zero := fun e => hc (by
    have h' : (c, (ring (2 * (3 * t + 2) + 1 + 1)).zero) = (Fq2.G2 (2 * (3 * t + 2) + 1) n).zero := by
      rw [← hz, show z = (Fq2.G2 (2 * (3 * t + 2) + 1) n).zero from e]; exact DetChain.zero_mul' (Fq2.G2 (2 * (3 * t + 2) + 1) n) _
    exact congrArg Prod.fst h')
  have hf := FinCyclic.fermat_ff (Fq2Inst.ffq (3 * t + 2) hpr n hn) z hz0
  have h2h : 2 * (Fq2Inst.ffq (3 * t + 2) hpr n hn).h = 3 * ((2 * t + 2) * (2 * (3 * t + 2) + 1 + 1 + 1 + 1)) := by
    rw [CubicSuper2.h_eq (3 * t + 2) hpr n hn]; lib_nat
  rw [h2h, ← TwoPower.pwpow,
    show Frobenius.pw (Fq2Inst.ffq (3 * t + 2) hpr n hn).K z 3 = (c, (ring (2 * (3 * t + 2) + 1 + 1)).zero) by
      show (Fq2.G2 (2 * (3 * t + 2) + 1) n).mul ((Fq2.G2 (2 * (3 * t + 2) + 1) n).mul ((Fq2.G2 (2 * (3 * t + 2) + 1) n).mul (Fq2.G2 (2 * (3 * t + 2) + 1) n).one z) z) z = _
      rw [← hz]; show _ = (Fq2.G2 (2 * (3 * t + 2) + 1) n).mul z ((Fq2.G2 (2 * (3 * t + 2) + 1) n).mul z z); rw [(Fq2.G2 (2 * (3 * t + 2) + 1) n).one_mul, (Fq2.G2 (2 * (3 * t + 2) + 1) n).mul_assoc],
    show Frobenius.pw (Fq2Inst.ffq (3 * t + 2) hpr n hn).K (c, (ring (2 * (3 * t + 2) + 1 + 1)).zero) _ = Frobenius.pw (Fq2.G2 (2 * (3 * t + 2) + 1) n) (c, (ring (2 * (3 * t + 2) + 1 + 1)).zero) _ from rfl,
    QuadFrob.pw_embed (2 * (3 * t + 2) + 1) n, ← TwoPower.pwpow] at hf
  have hv := congrArg Prod.fst hf
  generalize hvdef : Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) c (2 * t + 2) = v at hv
  have hv2 : (ring (2 * (3 * t + 2) + 1 + 1)).mul v v = (ring (2 * (3 * t + 2) + 1 + 1)).one := by
    have e : Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) v (2 * (3 * t + 2) + 1 + 1 + 1 + 1) = (ring (2 * (3 * t + 2) + 1 + 1)).mul (Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) v (2 * (3 * t + 2) + 1 + 1 + 1)) v := rfl
    rw [e, ZMod.fermat (2 * (3 * t + 2) + 1) hpr] at hv
    exact hv
  have hv3 : (ring (2 * (3 * t + 2) + 1 + 1)).mul v ((ring (2 * (3 * t + 2) + 1 + 1)).mul v v) = (ring (2 * (3 * t + 2) + 1 + 1)).one := by
    rw [← hvdef]
    show (ring (2 * (3 * t + 2) + 1 + 1)).mul (Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) c (2 * t + 2)) ((ring (2 * (3 * t + 2) + 1 + 1)).mul (Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) c (2 * t + 2)) (Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) c (2 * t + 2))) = _
    rw [show (ring (2 * (3 * t + 2) + 1 + 1)).mul (Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) c (2 * t + 2)) ((ring (2 * (3 * t + 2) + 1 + 1)).mul (Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) c (2 * t + 2)) (Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) c (2 * t + 2)))
        = Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) (Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) c (2 * t + 2)) 3 by show _ = (ring (2 * (3 * t + 2) + 1 + 1)).mul ((ring (2 * (3 * t + 2) + 1 + 1)).mul ((ring (2 * (3 * t + 2) + 1 + 1)).mul (ring (2 * (3 * t + 2) + 1 + 1)).one _) _) _; lib_ring,
      TwoPower.pwpow, show (2 * t + 2) * 3 = 2 * (3 * t + 2) + 1 + 1 by lib_nat, ZMod.unit_pow (2 * (3 * t + 2) + 1) hpr c hc]
  rw [hv2, show (ring (2 * (3 * t + 2) + 1 + 1)).mul v (ring (2 * (3 * t + 2) + 1 + 1)).one = v by rw [(ring (2 * (3 * t + 2) + 1 + 1)).mul_comm, (ring (2 * (3 * t + 2) + 1 + 1)).one_mul]] at hv3
  exact hv3

/-- **(c, 0) a cube in 𝔽_{p²} ⇒ c a cube in 𝔽_p.** -/
theorem cube_down (t : Nat) (hpr : ∀ d, Dv d (2 * (3 * t + 2) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (3 * t + 2) + 1 + 1 + 1)) (n : Zp (2 * (3 * t + 2) + 1 + 1))
    (hn : Frobenius.pw (ring (2 * (3 * t + 2) + 1 + 1)) n (3 * t + 2 + 1) = (ring (2 * (3 * t + 2) + 1 + 1)).neg (ring (2 * (3 * t + 2) + 1 + 1)).one) (c : Zp (2 * (3 * t + 2) + 1 + 1)) (hc : c ≠ (ring (2 * (3 * t + 2) + 1 + 1)).zero)
    (z : Zp (2 * (3 * t + 2) + 1 + 1) × Zp (2 * (3 * t + 2) + 1 + 1)) (hz : (Fq2.G2 (2 * (3 * t + 2) + 1) n).mul z ((Fq2.G2 (2 * (3 * t + 2) + 1) n).mul z z) = (c, (ring (2 * (3 * t + 2) + 1 + 1)).zero)) :
    ∃ s, s ≠ (ring (2 * (3 * t + 2) + 1 + 1)).zero ∧ (ring (2 * (3 * t + 2) + 1 + 1)).mul s ((ring (2 * (3 * t + 2) + 1 + 1)).mul s s) = c :=
  cubic_euler t hpr c hc (lift_cube t hpr n hn c hc z hz)

end CubeLift

#print axioms CubeLift.cubic_euler
#print axioms CubeLift.lift_cube
#print axioms CubeLift.cube_down
