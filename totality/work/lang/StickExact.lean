/-
  lang/StickExact — T54, cycle 828 (assembly): **for 2t < ℓ the Jacobi sum lies in P_t and not in P_t²**, in computational form.
  R ∋ J(φ, φ) = Σ_x φ(x)φ(1 − x), J·J' = P_R; ι₂ : R → ℤ/p² (M + 1 = p², p = J + 2 prime) a ring map with ι₂(P_R) = p·1, and
  red ∘ ι₂ ∘ φ = (·)^(tn) on 𝔽_p (p − 1 = ℓn). Then
    red(ι₂ J(φ, φ)) = 0  and  ι₂ J(φ, φ) ≠ 0.
  (StickHom.jac_div through ι = red ∘ ι₂ (RedP2), StickVal.val_one and small_ne_zero.)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.StickHom
import lang.StickVal
import lang.RedP2
import lib.RingTac
import lib.Semi

namespace StickExact

open ZMod Frobenius

theorem exact_order {R : Type} (T : DetChain.CRing R) (J M : Nat) (hM : M + 1 = (J + 1 + 1) * (J + 1 + 1))
    (ι₂ : R → Zp M) (hadd : ∀ a b, ι₂ (T.add a b) = (ring M).add (ι₂ a) (ι₂ b))
    (hmul : ∀ a b, ι₂ (T.mul a b) = (ring M).mul (ι₂ a) (ι₂ b)) (hzero : ι₂ T.zero = (ring M).zero)
    (hpr : ∀ d, FTAChain.Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (l n t : Nat) (hp : J + 1 = l * n)
    (ht : 2 * t + 1 ≤ l) (h1 : 1 ≤ t) (hn : 1 ≤ n)
    (φ : Zp (J + 1) → R) (hφ : ∀ x, RedP2.red J M (ι₂ (φ x)) = pw (ring (J + 1)) x (t * n))
    (J' P : R) (hJJ : T.mul (YMChain.sumK T (fun x => T.mul (φ x) (φ ((ring (J + 1)).add ((ring (J + 1)).neg x) (ring (J + 1)).one)))
      (CMInert.allZ (J + 1) (J + 1 + 1))) J' = P)
    (hP : ι₂ P = nsm (ring M) (J + 1 + 1) (ring M).one) :
    RedP2.red J M (ι₂ (YMChain.sumK T (fun x => T.mul (φ x) (φ ((ring (J + 1)).add ((ring (J + 1)).neg x) (ring (J + 1)).one)))
        (CMInert.allZ (J + 1) (J + 1 + 1)))) = (ring (J + 1)).zero ∧
      ι₂ (YMChain.sumK T (fun x => T.mul (φ x) (φ ((ring (J + 1)).add ((ring (J + 1)).neg x) (ring (J + 1)).one)))
        (CMInert.allZ (J + 1) (J + 1 + 1))) ≠ (ring M).zero := by
  have hk : M + 1 = (J + 1 + 1) * (J + 1 + 1) := hM
  have hdiv := StickHom.jac_div T J (fun r => RedP2.red J M (ι₂ r))
    (fun a b => by show RedP2.red J M (ι₂ (T.add a b)) = _; rw [hadd, RedP2.red_add J M (J + 1 + 1) hk])
    (fun a b => by show RedP2.red J M (ι₂ (T.mul a b)) = _; rw [hmul, RedP2.red_mul J M (J + 1 + 1) hk])
    (by show RedP2.red J M (ι₂ T.zero) = _; rw [hzero, RedP2.red_zero J M (J + 1 + 1) hk])
    hpr l n t hp ht h1 hn φ hφ
  have hlt : J + 1 + 1 < M + 1 := by
    rw [hM]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left 1 (J * (J + 1 + 1) + J + 1)) (J + 1 + 1)) (Nat.le_of_eq (by lib_nat))
  have hPne : ι₂ P ≠ (ring M).zero := by
    rw [hP]; exact StickVal.small_ne_zero M (J + 1) hlt
  exact StickVal.val_one T (ring M) (ring (J + 1)) ι₂ (RedP2.red J M) hmul (fun b => by lib_ring) _ J' P hJJ hPne hdiv

end StickExact

#print axioms StickExact.exact_order
