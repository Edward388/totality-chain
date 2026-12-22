import lib.acc.AccThr
/-
  lib/acc/AccSym.lean — T46 shared library, P vs NP cell 5' (round 365, walls W53/W58: symmetric targets).
  Symmetric targets f(|x|). From the cube pair (AccThr.pair_fix): if for any two different values u, v ≤ L + |K|
  some shift c with c + L + |K| ≤ n separates f(u + c) and f(v + c), then no output determined by s forms mod 6 on
  inputs agreeing with K computes f(|x|) (lin_sym). For circuits of S MOD_6 and AND/OR gates (any depth, any fan-in)
  with L' = 12 (2 S + 1) + S (ac_sym): a symmetric f computed on n bits has a period d ≤ L' on the middle window, i.e.
  some 0 < d ≤ L' with f(m) = f(m + d) for all m with L' ≤ m and m + d + L' ≤ n.
    lin_sym, sep_of_window, ac_sym
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccSym
open LibMod
open LibAccMod2Affine (sw)
open LibAccSignFix (memK cK)
open LibAccSpare (cntF free_ge)
open LibAccThr (pair_fix le_cl le_cr)
open LibAccACLin (AG vecA kl len_kl vecA_eq formG)
open LibAccSignLinN (key12 pw_le_exp)

/-- **Symmetric targets with a separating shift are not determined by s forms mod 6.** -/
theorem lin_sym (K : List (Prod Nat Bool)) (s : Nat) (A : Nat → Nat → Nat) (L n : Nat) (f : Nat → Bool)
    (hL : 6 ^ L * 6 ^ (K.length + s) < 7 ^ L) (hLn : L ≤ n)
    (hf : ∀ u v, u ≠ v → u ≤ L + K.length → v ≤ L + K.length → ∃ c, c + (L + K.length) ≤ n ∧ f (u + c) ≠ f (v + c))
    (Out : (Nat → Bool) → Bool) (hcomp : ∀ x, Out x = f (sw (fun _ => 1) x n))
    (hinv : ∀ x y, (∀ j, memK K j = true → x j = cK K j) → (∀ j, memK K j = true → y j = cK K j) →
      (∀ i, i < s → md 6 (sw (A i) x n) = md 6 (sw (A i) y n)) → Out x = Out y) : False := by
  match pair_fix K s A L n hL hLn, Nat.le.dest hLn with
  | ⟨P, N, B0, PN, pL, nL, bK, hpair⟩, ⟨e, he⟩ =>
    match hf (P + B0) (N + B0) (fun h => PN (LibAccKillJunta.add_cancel P N B0 h))
      (Nat.add_le_add pL bK) (Nat.add_le_add nL bK) with
    | ⟨c, hcn, hne⟩ =>
      have cap : c ≤ cntF K L n := by
        have f' := free_ge K L e
        have ke : c + K.length ≤ e := by
          apply le_cl L
          rw [he, show L + (c + K.length) = c + (L + K.length) by lib_nat]; exact hcn
        rw [← he]
        exact le_cr _ _ K.length (Nat.le_trans ke f')
      match hpair c cap with
      | ⟨x0, x1, a0, a1, hfm, s0, s1⟩ =>
        have h01 := hinv x0 x1 a0 a1 hfm
        rw [hcomp, hcomp, s0, s1, ← Nat.add_assoc, ← Nat.add_assoc] at h01
        exact hne h01

/-- a period-free window gives separating shifts. -/
theorem sep_of_window (f : Nat → Bool) (W n : Nat)
    (hw : ∀ d, 0 < d → d ≤ W → ∃ m, W ≤ m ∧ m + d + W ≤ n ∧ f m ≠ f (m + d)) :
    ∀ u v, u ≠ v → u ≤ W → v ≤ W → ∃ c, c + W ≤ n ∧ f (u + c) ≠ f (v + c) := by
  have one : ∀ u v, u < v → v ≤ W → ∃ c, c + W ≤ n ∧ f (u + c) ≠ f (v + c) := by
    intro u v huv hv
    match Nat.le.dest (Nat.le_of_lt huv) with
    | ⟨d, hd⟩ =>
      have dpos : 0 < d := by
        cases d with
        | zero => rw [Nat.add_zero] at hd; exact absurd (hd ▸ huv) (Nat.lt_irrefl u)
        | succ k => exact Nat.succ_pos k
      have dW : d ≤ W := Nat.le_trans (Nat.le_trans (Nat.le_add_left d u) (Nat.le_of_eq hd)) hv
      match hw d dpos dW with
      | ⟨m, hm, hmn, hne⟩ =>
        match Nat.le.dest (Nat.le_trans (Nat.le_trans (Nat.le_of_lt huv) hv) hm) with
        | ⟨c, hc⟩ =>
          refine ⟨c, Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left c u) (Nat.le_of_eq hc)) W)
            (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right m d) W) hmn), ?_⟩
          rw [hc, ← hd, show u + d + c = u + c + d by lib_nat, hc]
          exact hne
  intro u v huv hu hv
  match Nat.lt_or_ge u v with
  | .inl l => exact one u v l hv
  | .inr g =>
    match one v u (Nat.lt_of_le_of_ne g (fun e => huv e.symm)) hu with
    | ⟨c, h1, h2⟩ => exact ⟨c, h1, fun e => h2 e.symm⟩

/-- f(|x|) computed by a circuit of MOD_6 and AND/OR gates. -/
def ComputesSym (f : Nat → Bool) (n : Nat) (C : Nat → AG) (S o : Nat) : Prop :=
  ∀ x : Nat → Bool, vecA n x C S o = cond (f (sw (fun _ => 1) x n)) 1 0

/-- **A circuit of S MOD_6 and AND/OR gates (any depth, any fan-in) computing a symmetric f(|x|) on n bits forces a
  period d ≤ L' = 12 (2 S + 1) + S of f on the middle window: the window condition below is impossible.** -/
theorem ac_sym (f : Nat → Bool) (n : Nat) (C : Nat → AG) (S o : Nat)
    (hw : ∀ d, 0 < d → d ≤ 12 * (2 * S + 1) + S → ∃ m, 12 * (2 * S + 1) + S ≤ m ∧
      m + d + (12 * (2 * S + 1) + S) ≤ n ∧ f m ≠ f (m + d))
    (hc : ComputesSym f n C S o) : False := by
  have hle : (kl C S).length + S ≤ 2 * S := by
    rw [show 2 * S = S + S by lib_nat]; exact Nat.add_le_add_right (len_kl C S) S
  have hp : 6 ^ ((kl C S).length + S) ≤ 6 ^ (2 * S) := by
    match Nat.le.dest hle with
    | ⟨c, hc'⟩ => rw [← hc']; exact pw_le_exp _ c
  have hK : 12 * (2 * S + 1) + (kl C S).length ≤ 12 * (2 * S + 1) + S := Nat.add_le_add_left (len_kl C S) _
  have sep := sep_of_window f (12 * (2 * S + 1) + S) n hw
  have hLn : 12 * (2 * S + 1) ≤ n := by
    have one_le : 1 ≤ 12 * (2 * S + 1) + S := by
      rw [show 12 * (2 * S + 1) + S = (24 * S + 11 + S) + 1 by lib_nat]; exact Nat.le_add_left 1 _
    match hw 1 (Nat.succ_pos 0) one_le with
    | ⟨m, _, hmn, _⟩ => exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ S) (Nat.le_add_left _ (m + 1))) hmn
  apply lin_sym (kl C S) S (fun i => formG (C i)) (12 * (2 * S + 1)) n f
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hp) (key12 (2 * S))) hLn
    (fun u v huv hu hv => match sep u v huv (Nat.le_trans hu hK) (Nat.le_trans hv hK) with
      | ⟨c, h1, h2⟩ => ⟨c, Nat.le_trans (Nat.add_le_add_left hK c) h1, h2⟩)
    (fun x => Nat.beq (vecA n x C S o) 1)
  · intro x
    show Nat.beq (vecA n x C S o) 1 = _
    rw [hc x]
    cases f (sw (fun _ => 1) x n) <;> rfl
  · intro x y hx hy hz
    show Nat.beq (vecA n x C S o) 1 = Nat.beq (vecA n y C S o) 1
    rw [vecA_eq n x y C S hx hy hz S (Nat.le_refl S) o]

end LibAccSym

#print axioms LibAccSym.lin_sym
#print axioms LibAccSym.sep_of_window
#print axioms LibAccSym.ac_sym
