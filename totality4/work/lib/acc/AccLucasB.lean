/-
  lib/acc/AccLucasB.lean — T46 shared library, ACC0 groundwork (P vs NP step 3, MOD p^e gates): binomial
  coefficients of p·m and of prime powers modulo p (from lib/acc/AccLucasA).
    spr p m i        C(m, i/p) when p ∣ i, else 0   ((1 + x^p)^m)
    lucas_mul        C(p·m, i) ≡ spr p m i (mod p)
    pp p j           p^j (own recursion)
    C_pp_md          C(p^j, i) ≡ [i = 0] + [i = p^j] (mod p)      ((1 + x)^(p^j) ≡ 1 + x^(p^j))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLucasA

namespace LibAccLucasB
open LibMod LibBinom LibVandermonde LibZp LibAccLucasA

/-- C(m, i/p) when p ∣ i, else 0. -/
def spr (p m i : Nat) : Nat :=
  match md p i with
  | 0 => C m (dv p i)
  | _ + 1 => 0

theorem md_p_add {p : Nat} (hn : 0 < p) (t : Nat) : md p (p + t) = md p t := by
  rw [show p + t = t + p * 1 by lib_nat]; exact md_add_mul hn t 1

theorem dv_p_add {p : Nat} (hn : 0 < p) (t : Nat) : dv p (p + t) = dv p t + 1 := by
  have h := spec p t
  refine (md_unique (md_lt hn t) (show p + t = p * (dv p t + 1) + md p t from ?_)).2
  generalize dv p t = a at h; generalize md p t = b at h; rw [h]; lib_nat

/-- spr for m + 1 is spr for m plus spr for m moved by p. -/
theorem spr_succ {p : Nat} (hn : 0 < p) (m i : Nat) : spr p (m + 1) i = spr p m i + shiftBy p (spr p m) i := by
  match Nat.lt_or_ge i p with
  | Or.inl hl =>
    rw [shiftBy_lt _ p i hl]
    unfold spr; rw [md_of_lt hn hl]
    match i with
    | 0 => rw [(md_unique hn (show 0 = p * 0 + 0 by lib_nat)).2, C_zero_right, C_zero_right]
    | _ + 1 => rfl
  | Or.inr hg =>
    match Nat.le.dest hg with
    | ⟨t, e⟩ =>
      rw [← e, shiftBy_add]
      unfold spr; rw [md_p_add hn, dv_p_add hn]
      match md p t with
      | 0 => show C (m + 1) (dv p t + 1) = C m (dv p t + 1) + C m (dv p t); rw [pascal]; lib_nat
      | _ + 1 => rfl

theorem shiftBy_md {n : Nat} (f f' : Nat → Nat) (h : ∀ i, md n (f i) = md n (f' i)) :
    ∀ q i, md n (shiftBy q f i) = md n (shiftBy q f' i)
  | 0, i => h i
  | _ + 1, 0 => rfl
  | q + 1, i + 1 => shiftBy_md f f' h q i

theorem C0_pos : ∀ x, 0 < x → C 0 x = 0
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | _ + 1, _ => rfl

theorem spr_zero {p : Nat} (hn : 0 < p) (i : Nat) : spr p 0 i = C 0 i := by
  have hs := spec p i
  unfold spr
  match hm : md p i, hd : dv p i with
  | 0, 0 => rw [hm, hd] at hs; rw [hs]; rfl
  | 0, d + 1 =>
    rw [hm, hd] at hs; rw [hs]
    exact (C0_pos _ (Nat.mul_pos hn (Nat.succ_pos d))).symm
  | e + 1, _ =>
    rw [hm] at hs; rw [hs]
    exact (C0_pos _ (Nat.lt_of_lt_of_le (Nat.succ_pos e) (Nat.le_add_left _ _))).symm

variable {k : Nat} (hp : Prime1 k)

include hp in
/-- **C(p·m, i) ≡ C(m, i/p) [p ∣ i] (mod p).** -/
theorem lucas_mul : ∀ m i, md (k + 1) (C ((k + 1) * m) i) = md (k + 1) (spr (k + 1) m i)
  | 0, i => by rw [Nat.mul_zero, spr_zero (Nat.succ_pos k)]
  | m + 1, i => by
    have hn : 0 < k + 1 := Nat.succ_pos k
    rw [show (k + 1) * (m + 1) = k + 1 + (k + 1) * m by lib_nat, lucas_step hp, spr_succ hn, md_add hn,
      lucas_mul m i, shiftBy_md _ _ (lucas_mul m) (k + 1) i, ← md_add hn]

/-- p^j. -/
def pp (p : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => p * pp p j

include hp in
/-- **0 < i < p^j ⇒ p ∣ C(p^j, i)** (as a residue). -/
theorem C_pp_mid : ∀ j i, 0 < i → i < pp (k + 1) j → md (k + 1) (C (pp (k + 1) j) i) = 0
  | 0, i, h0, h1 => absurd (Nat.lt_of_lt_of_le h0 (Nat.le_of_lt_succ h1)) (Nat.lt_irrefl 0)
  | j + 1, i, h0, h1 => by
    have hn : 0 < k + 1 := Nat.succ_pos k
    show md (k + 1) (C ((k + 1) * pp (k + 1) j) i) = 0
    rw [lucas_mul hp]
    have hs := spec (k + 1) i
    unfold spr
    match hm : md (k + 1) i with
    | _ + 1 => exact md_of_lt hn hn
    | 0 =>
      rw [hm] at hs
      have hd0 : 0 < dv (k + 1) i := by
        match hd : dv (k + 1) i with
        | 0 => rw [hd] at hs; rw [hs] at h0; exact absurd h0 (Nat.lt_irrefl 0)
        | d + 1 => exact Nat.succ_pos d
      have hd1 : dv (k + 1) i < pp (k + 1) j := by
        match Nat.lt_or_ge (dv (k + 1) i) (pp (k + 1) j) with
        | Or.inl h => exact h
        | Or.inr h =>
          have := Nat.mul_le_mul_left (k + 1) h
          have h2 : (k + 1) * pp (k + 1) j ≤ i := hs ▸ (Nat.le_trans this (Nat.le_add_right _ 0))
          exact absurd (Nat.lt_of_lt_of_le h1 h2) (Nat.lt_irrefl i)
      exact C_pp_mid j _ hd0 hd1

theorem shiftBy_d0_lt : ∀ q i, i < q → shiftBy q d0 i = 0 := shiftBy_lt d0

theorem shiftBy_d0_self (q : Nat) : shiftBy q d0 q = 1 := shiftBy_add d0 q 0

theorem shiftBy_d0_gt (q t : Nat) : shiftBy q d0 (q + (t + 1)) = 0 := shiftBy_add d0 q (t + 1)

theorem pp_pos {p : Nat} (hn : 0 < p) : ∀ j, 0 < pp p j
  | 0 => Nat.succ_pos 0
  | j + 1 => Nat.mul_pos hn (pp_pos hn j)

include hp in
/-- **(1 + x)^(p^j) ≡ 1 + x^(p^j) (mod p)**, coefficientwise. -/
theorem C_pp_md (j i : Nat) :
    md (k + 1) (C (pp (k + 1) j) i) = md (k + 1) (d0 i + shiftBy (pp (k + 1) j) d0 i) := by
  have hq := pp_pos (Nat.succ_pos k) j
  match Nat.lt_or_ge i (pp (k + 1) j) with
  | Or.inl hl =>
    rw [shiftBy_d0_lt _ i hl]
    match i with
    | 0 => rw [C_zero_right]; rfl
    | i + 1 => rw [C_pp_mid hp j (i + 1) (Nat.succ_pos i) hl]; rfl
  | Or.inr hg =>
    match Nat.le.dest hg with
    | ⟨0, e⟩ =>
      rw [← e]
      show md (k + 1) (C (pp (k + 1) j) (pp (k + 1) j)) = md (k + 1) (d0 (pp (k + 1) j) + shiftBy (pp (k + 1) j) d0 (pp (k + 1) j))
      rw [LibFermat.C_self, shiftBy_d0_self]
      match pp (k + 1) j, hq with
      | q + 1, _ => rfl
    | ⟨t + 1, e⟩ =>
      rw [← e, shiftBy_d0_gt]
      have hc : C (pp (k + 1) j) (pp (k + 1) j + (t + 1)) = 0 := by
        rw [show pp (k + 1) j + (t + 1) = pp (k + 1) j + 1 + t by lib_nat]; exact C_gt _ t
      rw [hc]
      match pp (k + 1) j, hq with
      | q + 1, _ => rfl

end LibAccLucasB


#print axioms LibAccLucasB.spr
#print axioms LibAccLucasB.md_p_add
#print axioms LibAccLucasB.dv_p_add
#print axioms LibAccLucasB.spr_succ
#print axioms LibAccLucasB.shiftBy_md
#print axioms LibAccLucasB.C0_pos
#print axioms LibAccLucasB.spr_zero
#print axioms LibAccLucasB.lucas_mul
#print axioms LibAccLucasB.pp
#print axioms LibAccLucasB.C_pp_mid
#print axioms LibAccLucasB.shiftBy_d0_lt
#print axioms LibAccLucasB.shiftBy_d0_self
#print axioms LibAccLucasB.shiftBy_d0_gt
#print axioms LibAccLucasB.pp_pos
#print axioms LibAccLucasB.C_pp_md
