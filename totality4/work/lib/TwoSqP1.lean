/-
  lib/TwoSqP1.lean — T46 shared library (G1514c, Jacobi's two-square formula): Q(p) = 2 for primes p ≡ 1 (mod 4).

    S1_ind_ge, S1_ind_lt   Σ_{b<B} [b = t] = 0 (B ≤ t), = 1 (t < B)
    S1_add                 Σ (g + h) = Σ g + Σ h
    inner_one, inner_zero  #{b : a² + b² = n} = [a = u] counts for a fixed a
    Q_p1                   p = 4j + 5 prime ⇒ Q(p) = 2   (the two ordered representations (u, v), (v, u), u ≠ v)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FermatTwoSq
import lib.TwoSqP3

namespace LibTwoSqP1
open LibMod LibSumScale LibTwoSqCount LibTwoSqP3

theorem S1_ind_ge (t : Nat) : ∀ B, B ≤ t → S1 (fun b => cond (Nat.beq b t) 1 0) B = 0
  | 0, _ => rfl
  | B + 1, h => by
    show S1 _ B + cond (Nat.beq B t) 1 0 = 0
    rw [S1_ind_ge t B (Nat.le_of_succ_le h), LibTwoSqP3.beq_false_of_ne (Nat.ne_of_lt h)]
    rfl

theorem S1_ind_lt (t : Nat) : ∀ B, t < B → S1 (fun b => cond (Nat.beq b t) 1 0) B = 1
  | 0, h => absurd h (Nat.not_lt_zero t)
  | B + 1, h => by
    show S1 _ B + cond (Nat.beq B t) 1 0 = 1
    cases Nat.lt_or_ge t B with
    | inl hl => rw [S1_ind_lt t B hl, LibTwoSqP3.beq_false_of_ne (Nat.ne_of_gt hl)]; rfl
    | inr hg =>
      have e : t = B := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      subst e
      rw [S1_ind_ge t t (Nat.le_refl t), LibMod.beq_self]
      rfl

theorem S1_add (g h : Nat → Nat) : ∀ B, S1 (fun a => g a + h a) B = S1 g B + S1 h B
  | 0 => rfl
  | B + 1 => by
    show S1 _ B + (g B + h B) = (S1 g B + g B) + (S1 h B + h B)
    rw [S1_add g h B]; lib_nat

/-- for fixed a, if a² + b² = n holds exactly for b = t, the inner count is 1 (t < B) -/
theorem inner_one {n a t B : Nat} (h : ∀ b, a * a + b * b = n → b = t) (ht : a * a + t * t = n) (htB : t < B) :
    inner n a B = 1 := by
  unfold inner
  rw [S1_ext _ (fun b => cond (Nat.beq b t) 1 0) B (fun b _ => by
    show cond (Nat.beq (a * a + b * b) n) 1 0 = cond (Nat.beq b t) 1 0
    cases e : Nat.beq (a * a + b * b) n
    · cases e2 : Nat.beq b t
      · rfl
      · rw [Nat.eq_of_beq_eq_true e2, ht, LibMod.beq_self] at e; exact Bool.noConfusion e
    · rw [h b (Nat.eq_of_beq_eq_true e), LibMod.beq_self])]
  exact S1_ind_lt t B htB

theorem Q_p1 (j : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k (2 * j + 1))) : Q (LibEulerCrit.k (2 * j + 1) + 1) = 2 := by
  generalize hPdef : LibEulerCrit.k (2 * j + 1) + 1 = P
  have hpr : LibPrimePow.Prime P := by rw [← hPdef]; exact ⟨Nat.succ_lt_succ (Nat.zero_lt_succ _), hp⟩
  obtain ⟨u, v, huv⟩ := LibFermatTwoSq.fermat_two_sq j hp
  rw [hPdef] at huv
  have u0 := LibTwoSqUniq.pos_of_prime_sq hpr huv
  have v0 := LibTwoSqUniq.pos_of_prime_sq hpr (show v * v + u * u = P by rw [← huv]; lib_nat)
  have hodd : ∀ w, P ≠ w + w := fun w e => by
    rw [← hPdef] at e
    have h2 : md 2 (LibEulerCrit.k (2 * j + 1) + 1) = 1 :=
      (md_unique (n := 2) (a := LibEulerCrit.k (2 * j + 1) + 1) (q := 2 * j + 1 + 1) (r := 1) (by decide) rfl).1
    rw [e, show w + w = 2 * w + 0 by lib_nat, (md_unique (n := 2) (a := 2 * w + 0) (q := w) (r := 0) (by decide) rfl).1] at h2
    exact Nat.noConfusion h2
  have huv_ne : u ≠ v := fun e => by subst e; exact hodd (u * u) huv.symm
  have hle : ∀ x, x * x ≤ P → x < P + 1 := fun x hx => Nat.lt_succ_of_le (Nat.le_trans
    (by cases x with | zero => exact Nat.zero_le _ | succ x' => exact Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ x')) hx)
  have hvP : v < P + 1 := hle v (by rw [← huv]; exact Nat.le_add_left _ _)
  have huP : u < P + 1 := hle u (by rw [← huv]; exact Nat.le_add_right _ _)
  -- the summand of Q is [a = u] + [a = v]
  rw [Q_Qb]
  unfold Qb
  rw [S1_ext _ (fun a => cond (Nat.beq a u) 1 0 + cond (Nat.beq a v) 1 0) (P + 1) (fun a _ => by
    show cond (Nat.beq a 0) 0 (inner P a (P + 1)) = cond (Nat.beq a u) 1 0 + cond (Nat.beq a v) 1 0
    cases ea : Nat.beq a u
    · cases eb : Nat.beq a v
      · -- a is neither u nor v: no b works (a = 0 is excluded by the cond)
        cases e0 : Nat.beq a 0
        · rw [inner_zero_of (fun b e => by
            cases LibTwoSqUniq.two_sq_uniq hpr e huv with
            | inl h => exact absurd h.1 (Nat.ne_of_beq_eq_false ea)
            | inr h => exact absurd h.1 (Nat.ne_of_beq_eq_false eb))]
          rfl
        · rfl
      · have av : a = v := Nat.eq_of_beq_eq_true eb
        subst av
        rw [LibTwoSqP3.beq_false_of_ne (Nat.ne_of_gt v0), inner_one (t := u) (fun b e => by
            cases LibTwoSqUniq.two_sq_uniq hpr e huv with
            | inl h => exact absurd h.1.symm huv_ne
            | inr h => exact h.2) (by rw [← huv]; lib_nat) huP]
        rfl
    · have au : a = u := Nat.eq_of_beq_eq_true ea
      subst au
      rw [LibTwoSqP3.beq_false_of_ne huv_ne, LibTwoSqP3.beq_false_of_ne (Nat.ne_of_gt u0), inner_one (t := v) (fun b e => by
          cases LibTwoSqUniq.two_sq_uniq hpr e huv with
          | inl h => exact h.2
          | inr h => exact absurd h.1 huv_ne) huv hvP]
      rfl)]
  rw [S1_add, S1_ext _ (fun a => cond (Nat.beq a u) 1 0) _ (fun _ _ => rfl), S1_ind_lt u _ huP, S1_ind_lt v _ hvP]

end LibTwoSqP1

#print axioms LibTwoSqP1.S1_ind_ge
#print axioms LibTwoSqP1.S1_ind_lt
#print axioms LibTwoSqP1.S1_add
#print axioms LibTwoSqP1.inner_one
#print axioms LibTwoSqP1.Q_p1
