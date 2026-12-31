/-
  lib/PockTest.lean — T46 shared library, cycle 682 (G523): Pocklington test (one prime power).

    pock_test  N = N' + 1, N' = q^{e+1}R, q prime, (q^{e+1})² > N, in ℤ/N a^{N'} = 1 and a^{q^eR} − 1 invertible
               ⇒ the only divisors of N are 1 and N
  Lean 4 core only, no axioms.
-/
import lib.PockCore

namespace LibPockTest
open DetChain LibRing LibMod LibLLMod LibProth

theorem one_ne_zero (p' : Nat) (hp : 1 ≤ p') : (znR p').one ≠ (znR p').zero := by
  intro e
  have v := congrArg Subtype.val e
  change md (p' + 1) 1 = md (p' + 1) 0 at v
  rw [md_of_lt (pos p') (Nat.succ_lt_succ (Nat.lt_of_lt_of_le Nat.zero_lt_one hp)), md_of_lt (pos p') (pos p')] at v
  exact Nat.noConfusion v

/-- **Pocklington test.** -/
theorem pock_test (N' a q e R0 : Nat) (hq : LibPrimePow.Prime q) (hN : N' = q ^ (e + 1) * R0)
    (hF : N' + 1 < q ^ (e + 1) * q ^ (e + 1))
    (h1 : pw (znR N') (mk N' a) N' = (znR N').one)
    (h2 : ∃ v, (znR N').mul (sub (znR N') (pw (znR N') (mk N' a) (q ^ e * R0)) (znR N').one) v = (znR N').one) :
    ∀ d, d ∣ N' + 1 → d = 1 ∨ d = N' + 1 := by
  intro d ⟨e', he⟩
  cases Nat.decEq d 1 with
  | isTrue h => exact Or.inl h
  | isFalse hd1 =>
  cases Nat.decEq d (N' + 1) with
  | isTrue h => exact Or.inr h
  | isFalse hdN =>
  exfalso
  obtain ⟨p, f, ⟨hp1, hpp⟩, hpf, hpp2⟩ := LibLLMain.small_factor (N' + 1) d e' he hd1 hdN (Nat.succ_pos N')
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by cases p with | zero => exact absurd hp1 (by decide) | succ p => rfl⟩
  have hp' : 1 ≤ p' := Nat.le_of_succ_le_succ hp1
  have hd' : ∃ c, N' + 1 = (p' + 1) * c := ⟨f, hpf⟩
  obtain ⟨v, hv⟩ := h2
  let y := phi N' p' (mk N' a)
  have hy1 : pw (znR p') y N' = (znR p').one := by
    show pw (znR p') (phi N' p' (mk N' a)) N' = _
    rw [← phi_pw N' p' hd', h1, phi_one N' p' hd']
  have hyv : (znR p').mul (sub (znR p') (pw (znR p') y (q ^ e * R0)) (znR p').one) (phi N' p' v) = (znR p').one := by
    show (znR p').mul ((znR p').add (pw (znR p') (phi N' p' (mk N' a)) (q ^ e * R0)) ((znR p').neg (znR p').one)) (phi N' p' v) = _
    rw [← phi_pw N' p' hd', ← phi_one N' p' hd', ← phi_neg N' p' hd', ← phi_add N' p' hd', ← phi_mul N' p' hd']
    show phi N' p' ((znR N').mul (sub (znR N') (pw (znR N') (mk N' a) (q ^ e * R0)) (znR N').one) v) = _
    rw [hv, phi_one N' p' hd']
  have hy2 : pw (znR p') y (q ^ e * R0) ≠ (znR p').one := by
    intro h
    rw [h] at hyv
    apply one_ne_zero p' hp'
    rw [← hyv]; generalize phi N' p' v = w; lib_ring
  cases R0 with
  | zero => exact hy2 (by rw [Nat.mul_zero]; rfl)
  | succ r =>
  have hqpos : ∀ n, 0 < q ^ n := fun n => by
    induction n with
    | zero => exact Nat.succ_pos 0
    | succ n ih => exact Nat.lt_of_lt_of_le ih (by show q ^ n ≤ q ^ n * q; exact Nat.le_mul_of_pos_right _ (Nat.lt_trans Nat.zero_lt_one hq.1))
  have hN0 : 0 < N' := by rw [hN]; exact Nat.lt_of_lt_of_le (hqpos (e + 1)) (Nat.le_mul_of_pos_right _ (Nat.succ_pos r))
  have hy0 : y ≠ (znR p').zero := by
    intro h0
    obtain ⟨t, ht⟩ := LibNatSub.le_ex hN0
    rw [h0, ht, Nat.add_comm] at hy1
    apply one_ne_zero p' hp'
    rw [← hy1]; show (znR p').mul (pw (znR p') (znR p').zero t) (znR p').zero = (znR p').zero; lib_ring
  have hfer := LibFermat.fermat_unit p' hpp y hy0
  have h1' : pw (znR p') y (q ^ (e + 1) * (r + 1)) = (znR p').one := by rw [← hN]; exact hy1
  obtain ⟨c, hc⟩ := LibPockCore.pock_core (znR p') q e (r + 1) p' hq y h1' hy2 hfer hp'
  have hFp : q ^ (e + 1) ≤ p' := LibLLMain.le_of_wit hc hp'
  have hle : q ^ (e + 1) * q ^ (e + 1) ≤ (p' + 1) * (p' + 1) :=
    Nat.mul_le_mul (Nat.le_trans hFp (Nat.le_succ p')) (Nat.le_trans hFp (Nat.le_succ p'))
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hpp2 hF) hle)

end LibPockTest

#print axioms LibPockTest.pock_test

#print axioms LibPockTest.one_ne_zero
