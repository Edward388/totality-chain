/-
  lang/MixedZeta — T43, cycle 195: both CM zeta functions over the fields of order p^(3^b·2^(L+1)) (p > 3).

    MC, keyC, keyC_lt, keyC_inj    an injective bounded key on C m L b (base-M digits, as TowerTrace.keyT)
    mixed_zeta     y² = x³ − x:  a(G) = s_N(a_p, p)
    mixed_zeta3    y² = x³ + 1:  −ψ_G(1) = s_N(a_p, p)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.MixedTower

namespace MixedZeta

open FTAChain ZMod YMChain FiniteRecChain Frobenius GaussInt GaussFactor FieldTower TowerPow3 MixedTower ZetaAll

def MC (m L : Nat) : Nat → Nat
  | 0 => TowerTrace.M m (L + 1)
  | b + 1 => MC m L b * (MC m L b * MC m L b)

def keyC (m L : Nat) : (b : Nat) → C m L b → Nat
  | 0, x => TowerTrace.keyT m (L + 1) x
  | b + 1, x => keyC m L b x.1 * (MC m L b * MC m L b) + (keyC m L b x.2.1 * MC m L b + keyC m L b x.2.2)

theorem lt2 (M a b : Nat) (ha : a < M) (hb : b < M) : a * M + b < M * M :=
  calc a * M + b < a * M + M := Nat.add_lt_add_left hb _
    _ = (a + 1) * M := (Nat.succ_mul a M).symm
    _ ≤ M * M := Nat.mul_le_mul_right _ ha

theorem lt2g (M1 M2 a b : Nat) (ha : a < M1) (hb : b < M2) : a * M2 + b < M1 * M2 :=
  calc a * M2 + b < a * M2 + M2 := Nat.add_lt_add_left hb _
    _ = (a + 1) * M2 := (Nat.succ_mul a M2).symm
    _ ≤ M1 * M2 := Nat.mul_le_mul_right _ ha

theorem keyC_lt (m L : Nat) : ∀ b (x : C m L b), keyC m L b x < MC m L b
  | 0, x => TowerTrace.keyT_lt m (L + 1) x
  | b + 1, x => by
    show keyC m L b x.1 * (MC m L b * MC m L b) + (keyC m L b x.2.1 * MC m L b + keyC m L b x.2.2) < MC m L b * (MC m L b * MC m L b)
    exact lt2g _ _ _ _ (keyC_lt m L b x.1) (lt2 _ _ _ (keyC_lt m L b x.2.1) (keyC_lt m L b x.2.2))

theorem keyC_inj (m L : Nat) : ∀ b (x y : C m L b), keyC m L b x = keyC m L b y → x = y
  | 0, x, y, h => TowerTrace.keyT_inj m (L + 1) x y h
  | b + 1, x, y, h =>
    match Fp2Count.divmod_unique _ _ _ _ _ (lt2 _ _ _ (keyC_lt m L b x.2.1) (keyC_lt m L b x.2.2))
      (lt2 _ _ _ (keyC_lt m L b y.2.1) (keyC_lt m L b y.2.2)) h with
    | ⟨h1, h2⟩ =>
      match Fp2Count.divmod_unique _ _ _ _ _ (keyC_lt m L b x.2.2) (keyC_lt m L b y.2.2) h2 with
      | ⟨h3, h4⟩ => Prod.ext (keyC_inj m L b _ _ h1) (Prod.ext (keyC_inj m L b _ _ h3) (keyC_inj m L b _ _ h4))

/-- **y² = x³ − x over fields of order p^(3^b·2^(L+1)).** -/
theorem mixed_zeta (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = (2 * m + 1 + 1 + 1)) (h3 : (∃ t, m = 3 * t + 1) ∨ (∃ t, m = 3 * t + 2)) (L b : Nat) :
    ∃ G : @FinField.FF (C m L b) (instDecC m L b), ∃ N : Nat, Int.ofNat (2 * G.h + 1) = ipow (Int.ofNat (2 * m + 1 + 1 + 1)) (N + 1) ∧
      -(sumK LibInt.intR (fun x => @FinField.chi _ (instDecC m L b) G (@FinSign.f _ (instDecC m L b) G x)) G.els)
        = s (-(sumK LibInt.intR (fun x => QChar.chi m (CMInert.cub (ring (2 * m + 1 + 1)) x)) (ConicSum.L m))) (Int.ofNat (2 * m + 1 + 1 + 1)) (N + 1) := by
  match mixed m hpr h3 L b with
  | ⟨G, ⟨hc, hz, ⟨N, hN⟩⟩, _⟩ =>
    exact ⟨G, N, hN, @zeta_all _ (instDecC m L b) m hpr G hc hz N hN (keyC m L b) (keyC_inj m L b)⟩

/-- **y² = x³ + 1 over fields of order p^(3^b·2^(L+1)).** -/
theorem mixed_zeta3 (m : Nat) (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = (2 * m + 1 + 1 + 1)) (h3 : (∃ t, m = 3 * t + 1) ∨ (∃ t, m = 3 * t + 2)) (L b : Nat) :
    ∃ G : @FinField.FF (C m L b) (instDecC m L b), ∃ N : Nat, Int.ofNat (2 * G.h + 1) = ipow (Int.ofNat (2 * m + 1 + 1 + 1)) (N + 1) ∧
      -(@FinCubic.psi _ (instDecC m L b) G G.K.one)
        = s (-(FinCubic.psi (FinField.ffp m hpr) (FinField.ffp m hpr).K.one)) (Int.ofNat (2 * m + 1 + 1 + 1)) (N + 1) := by
  have hp3 : (2 * m + 1 + 1 + 1) ≠ 3 := fun e => by
    cases h3 with
    | inl h => match h with | ⟨t, ht⟩ => subst ht; exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj ((show 2 * (3 * t + 1) + 1 + 1 + 1 = (6 * t + 1) + 1 + 1 + 1 + 1 by lib_nat).symm.trans e))))
    | inr h => match h with | ⟨t, ht⟩ => subst ht; exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj ((show 2 * (3 * t + 2) + 1 + 1 + 1 = (6 * t + 3) + 1 + 1 + 1 + 1 by lib_nat).symm.trans e))))
  match mixed m hpr h3 L b with
  | ⟨G, ⟨hc, hz, ⟨N, hN⟩⟩, _⟩ =>
    exact ⟨G, N, hN, @ZetaAll3.zeta_all3 _ (instDecC m L b) m hpr hp3 G hc hz N hN⟩

end MixedZeta

#print axioms MixedZeta.MC
#print axioms MixedZeta.keyC
#print axioms MixedZeta.lt2
#print axioms MixedZeta.lt2g
#print axioms MixedZeta.keyC_lt
#print axioms MixedZeta.keyC_inj
#print axioms MixedZeta.mixed_zeta
#print axioms MixedZeta.mixed_zeta3
