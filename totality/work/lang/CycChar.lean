/-
  lang/CycChar — T49 (general ℓ, the E-side character): for w in any ring E and a generator g of 𝔽_p^×,
    ψ_w(x) = w^(dlog x) (x ≠ 0),  ψ_w(0) = 0.
    zero_add', succ_add', split   Nat facts by structural recursion
    g_cancel     g^(b + c) = g^b ⇒ g^c = 1 (no zero divisors in 𝔽_p)
    w_of_g       w^(p−1) = 1 and g^a = g^b ⇒ w^a = w^b
    psi_mul, psi_one, psi_zero    ψ_w is multiplicative
    psi_pow      ψ_w(x)^(c+1) = ψ_(w^(c+1))(x)
    gs, gs_add, gs_block          Σ_(i<n) w^i, additivity, Σ_(i<ℓt) w^i = 0 when w^ℓ = 1, Σ_(i<ℓ) w^i = 0
    sum_pows     Σ_(k<n) ψ_w(g^k) = Σ_(k<n) w^k
    sum_psi      Σ_x ψ_w(x) = 0 when p − 1 = ℓt
  These are the hypotheses of the n-th power residue criterion (NthRecipPow) for ψ_u, u an ℓ-th root of unity.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.PrimJC
import lang.NthEis
import lang.StickHom
import lib.RingTac

namespace CycChar

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius
open FiniteRecChain (ite_pos' ite_neg')

theorem zero_add' : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (zero_add' n)

theorem succ_add' (b : Nat) : ∀ c : Nat, (b + 1) + c = (b + c) + 1
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (succ_add' b c)

theorem split : ∀ a b : Nat, (∃ c, a = b + c) ∨ (∃ c, b = a + c)
  | 0, b => Or.inr ⟨b, (zero_add' b).symm⟩
  | a + 1, 0 => Or.inl ⟨a + 1, (zero_add' (a + 1)).symm⟩
  | a + 1, b + 1 =>
    match split a b with
    | Or.inl ⟨c, h⟩ => Or.inl ⟨c, (congrArg Nat.succ h).trans (succ_add' b c).symm⟩
    | Or.inr ⟨c, h⟩ => Or.inr ⟨c, (congrArg Nat.succ h).trans (succ_add' a c).symm⟩

variable (J : Nat) (g : Zp (J + 1))

/-- **cancellation**: g^(b + c) = g^b ⇒ g^c = 1 in 𝔽_p. -/
theorem g_cancel (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hg0 : g ≠ (ring (J + 1)).zero) (b c : Nat)
    (h : pw (ring (J + 1)) g (b + c) = pw (ring (J + 1)) g b) : pw (ring (J + 1)) g c = (ring (J + 1)).one := by
  rw [HasseCM.pw_add'] at h
  have hz : (ring (J + 1)).mul (pw (ring (J + 1)) g b) ((ring (J + 1)).add (pw (ring (J + 1)) g c) ((ring (J + 1)).neg (ring (J + 1)).one))
      = (ring (J + 1)).zero := by
    calc (ring (J + 1)).mul (pw (ring (J + 1)) g b) ((ring (J + 1)).add (pw (ring (J + 1)) g c) ((ring (J + 1)).neg (ring (J + 1)).one))
        = (ring (J + 1)).add ((ring (J + 1)).mul (pw (ring (J + 1)) g b) (pw (ring (J + 1)) g c)) ((ring (J + 1)).neg (pw (ring (J + 1)) g b)) := by lib_ring
      _ = (ring (J + 1)).add (pw (ring (J + 1)) g b) ((ring (J + 1)).neg (pw (ring (J + 1)) g b)) := by rw [h]
      _ = (ring (J + 1)).zero := by lib_ring
  cases ZMod.nozd J hpr _ _ hz with
  | inl h0 => exact absurd h0 (DLog.pw_ne_zero J hpr g hg0 b)
  | inr h1 =>
    calc pw (ring (J + 1)) g c
        = (ring (J + 1)).add ((ring (J + 1)).add (pw (ring (J + 1)) g c) ((ring (J + 1)).neg (ring (J + 1)).one)) (ring (J + 1)).one := by lib_ring
      _ = (ring (J + 1)).add (ring (J + 1)).zero (ring (J + 1)).one := by rw [h1]
      _ = (ring (J + 1)).one := by lib_ring

variable {S : Type} (E : CRing S)

theorem w_shift (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hg : OrdMul.Ord (ring (J + 1)) g (J + 1))
    (w : S) (hw : pw E w (J + 1) = E.one) (b c : Nat)
    (h : pw (ring (J + 1)) g (b + c) = pw (ring (J + 1)) g b) : pw E w (b + c) = pw E w b := by
  obtain ⟨s, hs⟩ := hg.2 c (g_cancel J g hpr (PrimJC.g_ne_zero J g hg) b c h)
  rw [HasseCM.pw_add', hs, ← TwoPower.pwpow, hw, NthEis.pw_one E s]
  lib_ring

/-- **w^(p−1) = 1 and g^a = g^b ⇒ w^a = w^b**. -/
theorem w_of_g (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hg : OrdMul.Ord (ring (J + 1)) g (J + 1))
    (w : S) (hw : pw E w (J + 1) = E.one) (a b : Nat) (h : pw (ring (J + 1)) g a = pw (ring (J + 1)) g b) :
    pw E w a = pw E w b := by
  cases split a b with
  | inl hc =>
    obtain ⟨c, e⟩ := hc
    rw [e] at h ⊢
    exact w_shift J g E hpr hg w hw b c h
  | inr hc =>
    obtain ⟨c, e⟩ := hc
    rw [e] at h ⊢
    exact (w_shift J g E hpr hg w hw a c h.symm).symm

/-- **the character ψ_w(x) = w^(dlog x)**. -/
def psi (w : S) (x : Zp (J + 1)) : S := if x = (ring (J + 1)).zero then E.zero else pw E w (DLogF.dlog J g x)

theorem psi_zero (w : S) : psi J g E w (ring (J + 1)).zero = E.zero := by
  unfold psi; rw [ite_pos' _ _ rfl]

theorem psi_one (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hg : OrdMul.Ord (ring (J + 1)) g (J + 1)) (w : S) :
    psi J g E w (ring (J + 1)).one = E.one := by
  have e : DLogF.dlog J g (ring (J + 1)).one = 0 := DLogF.dlog_pw J hpr g hg (PrimJC.g_ne_zero J g hg) 0 (Nat.zero_lt_succ J)
  unfold psi; rw [ite_neg' _ _ (PowerSum.one_ne_zero' J), e]; rfl

theorem psi_mul (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hg : OrdMul.Ord (ring (J + 1)) g (J + 1))
    (w : S) (hw : pw E w (J + 1) = E.one) (x y : Zp (J + 1)) :
    psi J g E w ((ring (J + 1)).mul x y) = E.mul (psi J g E w x) (psi J g E w y) := by
  by_cases hx : x = (ring (J + 1)).zero
  · have e : (ring (J + 1)).mul x y = (ring (J + 1)).zero := by rw [hx]; lib_ring
    rw [e, hx, psi_zero]; lib_ring
  · by_cases hy : y = (ring (J + 1)).zero
    · have e : (ring (J + 1)).mul x y = (ring (J + 1)).zero := by rw [hy]; lib_ring
      rw [e, hy, psi_zero]; lib_ring
    · have hxy : (ring (J + 1)).mul x y ≠ (ring (J + 1)).zero := fun h0 => by
        cases ZMod.nozd J hpr _ _ h0 with
        | inl h => exact hx h
        | inr h => exact hy h
      unfold psi
      rw [ite_neg' _ _ hxy, ite_neg' _ _ hx, ite_neg' _ _ hy, ← HasseCM.pw_add']
      apply w_of_g J g E hpr hg w hw
      rw [HasseCM.pw_add', (DLogF.dlog_spec J hpr g hg _ hxy).1, (DLogF.dlog_spec J hpr g hg _ hx).1,
        (DLogF.dlog_spec J hpr g hg _ hy).1]

theorem psi_pow (w : S) (x : Zp (J + 1)) (c : Nat) : pw E (psi J g E w x) (c + 1) = psi J g E (pw E w (c + 1)) x := by
  unfold psi
  by_cases hx : x = (ring (J + 1)).zero
  · rw [ite_pos' _ _ hx, ite_pos' _ _ hx]
    exact GroupRingFrob.pw_zero_succ' E c
  · rw [ite_neg' _ _ hx, ite_neg' _ _ hx]
    exact StickHom.pw_swap E w (DLogF.dlog J g x) (c + 1)

/-- Σ_(i<n) w^i (newest term first, like sumK over pows). -/
def gs (w : S) : Nat → S
  | 0 => E.zero
  | n + 1 => E.add (pw E w n) (gs w n)

theorem gs_add (w : S) (a : Nat) : ∀ b, gs E w (a + b) = E.add (gs E w a) (E.mul (pw E w a) (gs E w b))
  | 0 => by show gs E w a = E.add (gs E w a) (E.mul (pw E w a) E.zero); lib_ring
  | b + 1 => by
    show E.add (pw E w (a + b)) (gs E w (a + b)) = E.add (gs E w a) (E.mul (pw E w a) (E.add (pw E w b) (gs E w b)))
    rw [gs_add w a b, HasseCM.pw_add']
    lib_ring

/-- **Σ_(i<ℓt) w^i = 0** when w^ℓ = 1 and Σ_(i<ℓ) w^i = 0. -/
theorem gs_block (w : S) (L : Nat) (hz : gs E w L = E.zero) : ∀ t, gs E w (L * t) = E.zero
  | 0 => rfl
  | t + 1 => by
    show gs E w (L * t + L) = E.zero
    rw [gs_add, gs_block w L hz t, hz]
    lib_ring

theorem sum_pows (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hg : OrdMul.Ord (ring (J + 1)) g (J + 1)) (w : S) :
    ∀ k, k ≤ J + 1 → sumK E (psi J g E w) (DLog.pows J g k) = gs E w k
  | 0, _ => rfl
  | k + 1, hk => by
    have hne := DLog.pw_ne_zero J hpr g (PrimJC.g_ne_zero J g hg) k
    have hu : psi J g E w (pw (ring (J + 1)) g k) = pw E w k := by
      unfold psi
      rw [ite_neg' _ _ hne, DLogF.dlog_pw J hpr g hg (PrimJC.g_ne_zero J g hg) k hk]
    show E.add (psi J g E w (pw (ring (J + 1)) g k)) (sumK E (psi J g E w) (DLog.pows J g k)) = E.add (pw E w k) (gs E w k)
    rw [hu, sum_pows hpr hg w k (Nat.le_of_succ_le hk)]

/-- **Σ_x ψ_w(x) = 0** when p − 1 = ℓt and Σ_(i<ℓ) w^i = 0. -/
theorem sum_psi (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (hg : OrdMul.Ord (ring (J + 1)) g (J + 1)) (w : S)
    (L t : Nat) (hN : J + 1 = L * t) (hz : gs E w L = E.zero) :
    sumK E (psi J g E w) (CMInert.allZ (J + 1) (J + 1 + 1)) = E.zero := by
  rw [DLog.sum_split J E hpr g hg, sum_pows J g E hpr hg w (J + 1) (Nat.le_refl _), psi_zero, hN, gs_block E w L hz t]
  lib_ring

end CycChar

#print axioms CycChar.zero_add'
#print axioms CycChar.succ_add'
#print axioms CycChar.split
#print axioms CycChar.g_cancel
#print axioms CycChar.w_shift
#print axioms CycChar.w_of_g
#print axioms CycChar.psi_zero
#print axioms CycChar.psi_one
#print axioms CycChar.psi_mul
#print axioms CycChar.psi_pow
#print axioms CycChar.gs_add
#print axioms CycChar.gs_block
#print axioms CycChar.sum_pows
#print axioms CycChar.sum_psi
