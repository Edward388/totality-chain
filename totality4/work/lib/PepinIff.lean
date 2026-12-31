/-
  lib/PepinIff.lean — T46 shared library, cycle 697 (G561–G564): Pépin's test (equivalence).

  F = k(a'+a'+1) + 1 = 2^{2e+2} + 1 (F = 4(a'+1) + 1):
    md3_even    2^{2e+2} ≡ 1 (mod 3), hence F ≡ 2 (mod 3)
    sq_mod3     y² ≢ 2 (mod 3)
    three_nonsqF  F prime ⇒ ∀ x ∈ ℤ/F, x² ≠ 3      (LibQRSym.sym_of_even)
    pepin_conv  F prime ⇒ 3^{(F−1)/2} = −1
    pepin_iff   F prime ⇔ 3^{2^{2e+1}} = −1 (mod F)  (combined with ProthTest.pepin_test)
    f5_not_prime  2³² + 1 is not prime (equivalence + computation)
  Lean 4 core only, no axioms.
-/
import lib.LLIff
import lib.QRSym

set_option maxRecDepth 100000

namespace LibPepinIff
open DetChain LibRing LibMod LibEulerCrit

theorem md3_even : ∀ e, md 3 (2 ^ (2 * e + 2)) = 1
  | 0 => rfl
  | e + 1 => by
    show md 3 (2 ^ (2 * e + 2) * 2 * 2) = 1
    rw [show 2 ^ (2 * e + 2) * 2 * 2 = 2 ^ (2 * e + 2) + 3 * 2 ^ (2 * e + 2) by lib_nat, md_add_mul (by decide : 0 < 3)]
    exact md3_even e

theorem sq_mod3 (y : Nat) : md 3 (y * y) ≠ 2 := by
  rw [md_mul (by decide : 0 < 3)]
  have hr := md_lt (by decide : 0 < 3) y
  generalize md 3 y = r at hr
  cases r with
  | zero => decide
  | succ r => cases r with
    | zero => decide
    | succ r => cases r with
      | zero => decide
      | succ r => exact absurd hr (by show ¬ (r + 3 < 3); exact Nat.not_lt_of_le (Nat.le_add_left 3 r))

variable (e a' : Nat) (hF : k (a' + a' + 1) = 2 ^ (2 * e + 2))

theorem F_eq : k (a' + a' + 1) + 1 = (a' + 1) + (a' + 1) + ((a' + 1) + (a' + 1)) + 1 := by
  show 2 * (a' + a' + 1 + 1) + 1 = _; lib_nat

include hF in
theorem F_mod3 : md 3 (k (a' + a' + 1) + 1) = 2 := by
  rw [hF, ← md_add_l (by decide : 0 < 3), md3_even]; rfl

theorem three_valF : (castN (znR (k (a' + a' + 1))) 3).val = 3 := by
  show md (k (a' + a' + 1) + 1) (md (k (a' + a' + 1) + 1) 1 + md (k (a' + a' + 1) + 1) (md (k (a' + a' + 1) + 1) 1
    + md (k (a' + a' + 1) + 1) (md (k (a' + a' + 1) + 1) 1 + md (k (a' + a' + 1) + 1) 0))) = 3
  have h3 : 3 < k (a' + a' + 1) + 1 := by
    show 3 < 2 * (a' + a' + 1 + 1) + 1
    rw [show 2 * (a' + a' + 1 + 1) + 1 = 5 + (a' + a' + (a' + a')) by lib_nat]
    exact Nat.lt_of_lt_of_le (by decide : 3 < 5) (Nat.le_add_right _ _)
  have hpos := pos (k (a' + a' + 1))
  rw [md_of_lt hpos (Nat.lt_trans (by decide : 0 < 3) h3), md_of_lt hpos (Nat.lt_trans (by decide : 1 < 3) h3)]
  rw [md_of_lt hpos (Nat.lt_trans (by decide : 1 < 3) h3), md_of_lt hpos (Nat.lt_trans (by decide : 2 < 3) h3), md_of_lt hpos h3]

include hF in
theorem three_nonsqF (hp : LibZp.Prime1 (k (a' + a' + 1))) :
    ∀ x : ZN (k (a' + a' + 1)), (znR (k (a' + a' + 1))).mul x x ≠ castN (znR (k (a' + a' + 1))) 3 := by
  intro x hx
  have hv := congrArg Subtype.val hx
  rw [three_valF a'] at hv
  change md (k (a' + a' + 1) + 1) (x.val * x.val) = 3 at hv
  generalize x.val = v at hv
  have hPF : FTAChain.Pr ((a' + 1) + (a' + 1) + ((a' + 1) + (a' + 1)) + 1) := by
    rw [← F_eq]; exact LibLLNum.pr_of_prime1 _ (Nat.succ_le_succ (Nat.zero_le _)) hp
  have hP3 : FTAChain.Pr (1 + 1 + 1) := LibFTAB.pr_of_isPrimeB (by decide)
  have hne : (a' + 1) + (a' + 1) ≠ 1 := by
    intro h
    have e2 : (a' + 1) + (a' + 1) = Nat.succ (Nat.succ (a' + a')) := by lib_nat
    rw [e2] at h
    exact Nat.noConfusion (Nat.succ.inj h)
  have iff := LibQRSym.sym_of_even (a' + 1) 1 hPF hP3 hne
  have hsq : ∃ x, FTAChain.rem ((a' + 1) + (a' + 1) + ((a' + 1) + (a' + 1)) + 1) (x * x)
      = FTAChain.rem ((a' + 1) + (a' + 1) + ((a' + 1) + (a' + 1)) + 1) (1 + 1 + 1) := by
    refine ⟨v, ?_⟩
    rw [← F_eq, LibFTAB.rem_eq_md, LibFTAB.rem_eq_md, hv]
    exact (md_of_lt (pos (k (a' + a' + 1))) (by rw [← hv]; exact md_lt (pos _) _)).symm
  obtain ⟨y, hy⟩ := iff.mp hsq
  rw [← F_eq, show (1 + 1 + 1 : Nat) = 2 + 1 from rfl, LibFTAB.rem_eq_md, LibFTAB.rem_eq_md, F_mod3 e a' hF] at hy
  exact sq_mod3 y hy

include hF in
/-- **Pépin converse:** F prime ⇒ 3^{(F−1)/2} = −1. -/
theorem pepin_conv (hp : LibZp.Prime1 (k (a' + a' + 1))) :
    pw (znR (k (a' + a' + 1))) (castN (znR (k (a' + a' + 1))) 3) (a' + a' + 1 + 1) = (znR (k (a' + a' + 1))).neg (znR (k (a' + a' + 1))).one := by
  apply euler_nonsquare (a' + a' + 1) hp _ ?_ (three_nonsqF e a' hF hp)
  intro z
  have := congrArg Subtype.val z
  rw [three_valF a'] at this
  exact Nat.noConfusion this

include hF in
/-- **Pépin's test (equivalence).** -/
theorem pepin_iff : (∀ d, d ∣ k (a' + a' + 1) + 1 → d = 1 ∨ d = k (a' + a' + 1) + 1) ↔
    pw (znR (k (a' + a' + 1))) (mk (k (a' + a' + 1)) 3) (2 ^ (2 * e + 1)) = (znR (k (a' + a' + 1))).neg (znR (k (a' + a' + 1))).one := by
  have hidx : a' + a' + 1 + 1 = 2 ^ (2 * e + 1) := by
    apply LibLLIff.half_eq
    rw [show a' + a' + 1 + 1 + (a' + a' + 1 + 1) = k (a' + a' + 1) by show _ = 2 * (a' + a' + 1 + 1); rw [Nat.two_mul], hF]
    rw [show 2 * e + 2 = (2 * e + 1) + 1 from rfl, Nat.pow_succ, Nat.mul_two]
  have hmk : mk (k (a' + a' + 1)) 3 = castN (znR (k (a' + a' + 1))) 3 := ext _ (by rw [three_valF a']; exact md_of_lt (pos _) (by
    show 3 < 2 * (a' + a' + 1 + 1) + 1
    rw [show 2 * (a' + a' + 1 + 1) + 1 = 5 + (a' + a' + (a' + a')) by lib_nat]
    exact Nat.lt_of_lt_of_le (by decide : 3 < 5) (Nat.le_add_right _ _)))
  constructor
  · intro hp; rw [← hidx, hmk]; exact pepin_conv e a' hF hp
  · intro h; exact LibProth.pepin_test (2 * e + 1) (k (a' + a' + 1)) 3 hF h

theorem neg_one_val (N' : Nat) : ((znR N').neg (znR N').one).val = (N' * (1 % (N' + 1))) % (N' + 1) := by
  show md (N' + 1) (N' * md (N' + 1) 1) = _
  rw [← LibNatMod.mod_eq_md (pos N') 1, ← LibNatMod.mod_eq_md (pos N')]

/-- **F₅ = 2³² + 1 is not prime** (Pépin equivalence + computation: 3^{2³¹} ≢ −1). -/
theorem f5_not_prime : ¬ (∀ d, d ∣ k (1073741823 + 1073741823 + 1) + 1 → d = 1 ∨ d = k (1073741823 + 1073741823 + 1) + 1) := by
  intro h
  have e := (pepin_iff 15 1073741823 rfl).mp h
  have v := congrArg Subtype.val e
  rw [LibProth.sq_val] at v
  rw [neg_one_val] at v
  exact absurd v (by decide)

end LibPepinIff

#print axioms LibPepinIff.sq_mod3
#print axioms LibPepinIff.three_nonsqF
#print axioms LibPepinIff.pepin_conv
#print axioms LibPepinIff.pepin_iff
#print axioms LibPepinIff.f5_not_prime

#print axioms LibPepinIff.md3_even
#print axioms LibPepinIff.F_eq
#print axioms LibPepinIff.F_mod3
#print axioms LibPepinIff.three_valF
#print axioms LibPepinIff.neg_one_val
