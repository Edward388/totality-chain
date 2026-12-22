/-
  lib/acc/AccMod6Kummer.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 153: the general
  degree bound for one symmetric MOD_6 gate. If p^a divides N and 0 < i < p^a then p divides C(N, i) (dvd_ch), for
  p = 2, 3 (Euclid by residues: eu2, eu3); the proof uses the absorption identity (k+1)·C(n+1, k+1) = (n+1)·C(n, k)
  (absorb), the split i = p^v·u with p ∤ u (split) and cancellation of p^v. Hence for N = 2^a·3^b with
  d < 2^a and d < 3^b, every symmetric MOD_6 gate of degree d computing AND_n has n < N (sym_gen) — with
  2^a ≤ 2d and 3^b ≤ 3d this is n < 6d², so one gate's Barrington–Beigel–Rudich gain is at most quadratic in its
  degree (AccMod6Sym: degree 3 already reaches 27).
    key, absorb, Eu, res2, res3, eu2, eu3, pw_pos, pw_mono, pw_add, split, dvd_ch, sym_gen
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMod6SymUB

namespace LibAccMod6Kummer
open LibMod LibAccModOr LibAccMod6Cheap LibAccMod6Sym LibAccMod6SymUB

theorem key (m : Nat) (IH : ∀ k, (k + 1) * ch (m + 1) (k + 1) = (m + 1) * ch m k) :
    ∀ k, (k + 1) * ch (m + 1 + 1) (k + 1) = (m + 1 + 1) * ch (m + 1) k
  | 0 => by
    show (0 + 1) * (ch (m + 1) 0 + ch (m + 1) (0 + 1)) = (m + 1 + 1) * ch (m + 1) 0
    have e : (0 + 1) * (ch (m + 1) 0 + ch (m + 1) (0 + 1)) = ch (m + 1) 0 + (0 + 1) * ch (m + 1) (0 + 1) := by
      generalize ch (m + 1) 0 = A
      generalize ch (m + 1) (0 + 1) = B
      lib_nat
    rw [e, IH 0]
    have e1 : ch (m + 1) 0 = 1 := rfl
    have e0 : ch m 0 = 1 := by cases m <;> rfl
    rw [e1, e0]
    lib_nat
  | j + 1 => by
    show (j + 1 + 1) * (ch (m + 1) (j + 1) + ch (m + 1) (j + 1 + 1)) = (m + 1 + 1) * ch (m + 1) (j + 1)
    have h1 := IH (j + 1)
    have h0 := IH j
    have e1 : (j + 1 + 1) * (ch (m + 1) (j + 1) + ch (m + 1) (j + 1 + 1)) =
        ch (m + 1) (j + 1) + (j + 1) * ch (m + 1) (j + 1) + (j + 1 + 1) * ch (m + 1) (j + 1 + 1) := by
      generalize ch (m + 1) (j + 1) = A
      generalize ch (m + 1) (j + 1 + 1) = B
      lib_nat
    rw [e1, h0, h1]
    show ch m j + ch m (j + 1) + (m + 1) * ch m j + (m + 1) * ch m (j + 1) = (m + 1 + 1) * (ch m j + ch m (j + 1))
    generalize ch m j = a
    generalize ch m (j + 1) = b
    lib_nat

/-- **Absorption:** (k+1)·C(n+1, k+1) = (n+1)·C(n, k). -/
theorem absorb : ∀ n k, (k + 1) * ch (n + 1) (k + 1) = (n + 1) * ch n k
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | m + 1, k => key m (absorb m) k

def Eu (p : Nat) : Prop := ∀ u C, md p u ≠ 0 → md p (u * C) = 0 → md p C = 0

theorem res2 : ∀ a c, a < 2 → c < 2 → a ≠ 0 → md 2 (a * c) = 0 → c = 0
  | 0, _, _, _, h, _ => absurd rfl h
  | 1, 0, _, _, _, _ => rfl
  | 1, 1, _, _, _, h => absurd h (by decide)
  | 1, c + 2, _, h, _, _ => absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)) (Nat.not_succ_le_zero c)
  | a + 2, _, h, _, _, _ => absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)) (Nat.not_succ_le_zero a)

theorem res3 : ∀ a c, a < 3 → c < 3 → a ≠ 0 → md 3 (a * c) = 0 → c = 0
  | 0, _, _, _, h, _ => absurd rfl h
  | 1, 0, _, _, _, _ => rfl
  | 2, 0, _, _, _, _ => rfl
  | 1, 1, _, _, _, h => absurd h (by decide)
  | 1, 2, _, _, _, h => absurd h (by decide)
  | 2, 1, _, _, _, h => absurd h (by decide)
  | 2, 2, _, _, _, h => absurd h (by decide)
  | 1, c + 3, _, h, _, _ =>
    absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))) (Nat.not_succ_le_zero c)
  | 2, c + 3, _, h, _, _ =>
    absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))) (Nat.not_succ_le_zero c)
  | a + 3, _, h, _, _, _ =>
    absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))) (Nat.not_succ_le_zero a)

theorem eu2 : Eu 2 := fun u C hu hz => by
  rw [md_mul (by decide : 0 < 2)] at hz
  exact res2 (md 2 u) (md 2 C) (md_lt (by decide) u) (md_lt (by decide) C) hu hz

theorem eu3 : Eu 3 := fun u C hu hz => by
  rw [md_mul (by decide : 0 < 3)] at hz
  exact res3 (md 3 u) (md 3 C) (md_lt (by decide) u) (md_lt (by decide) C) hu hz

theorem pw_pos (p : Nat) (hp : 0 < p) : ∀ a, 0 < p ^ a
  | 0 => Nat.lt_succ_self 0
  | a + 1 => Nat.mul_le_mul (pw_pos p hp a) hp

theorem pw_mono (p : Nat) (hp : 0 < p) (a : Nat) : ∀ w, p ^ a ≤ p ^ (a + w)
  | 0 => Nat.le_refl _
  | w + 1 => Nat.le_trans (pw_mono p hp a w) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hp))

theorem pw_add (p v : Nat) : ∀ w, p ^ (v + w) = p ^ v * p ^ w
  | 0 => (Nat.mul_one _).symm
  | w + 1 => by
    show p ^ (v + w) * p = p ^ v * (p ^ w * p)
    rw [pw_add p v w]
    generalize p ^ v = a
    generalize p ^ w = b
    lib_nat

theorem split (p : Nat) (hp : 2 ≤ p) : ∀ fuel i, i ≤ fuel → 0 < i → ∃ v u, i = p ^ v * u ∧ md p u ≠ 0
  | 0, i, hf, hi => absurd (Nat.lt_of_lt_of_le hi hf) (Nat.lt_irrefl 0)
  | fuel + 1, i, hf, hi => by
    have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
    match hm : md p i with
    | r + 1 => exact ⟨0, i, (Nat.one_mul i).symm, by rw [hm]; exact Nat.noConfusion⟩
    | 0 =>
      obtain ⟨i', hi'⟩ := dvd_of_md_zero hm
      have hpos : 0 < i' := match i', hi' with
        | 0, h => absurd (h.trans (Nat.mul_zero p)) (Nat.ne_of_gt hi)
        | _ + 1, _ => Nat.succ_pos _
      have hlt : i' < i := by
        rw [hi']
        have : 1 * i' < p * i' := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le (by decide) hp) hpos
        rw [Nat.one_mul] at this
        exact this
      obtain ⟨v, u, he, hu⟩ := split p hp fuel i' (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hf)) hpos
      refine ⟨v + 1, u, ?_, hu⟩
      rw [hi', he]
      show p * (p ^ v * u) = p ^ v * p * u
      generalize p ^ v = a
      lib_nat

/-- **p^a | N and 0 < i < p^a give p | C(N, i)** (p with Euclid's property). -/
theorem dvd_ch (p a t i : Nat) (hp : 2 ≤ p) (eu : Eu p) (h0 : 0 < i) (hi : i < p ^ a) :
    md p (ch (p ^ a * t) i) = 0 := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
  match hN : p ^ a * t, i, h0 with
  | 0, k + 1, _ => exact rfl
  | n + 1, k + 1, hk =>
    have ab := absorb n k
    obtain ⟨v, u, he, hu⟩ := split p hp (k + 1) (k + 1) (Nat.le_refl _) hk
    have hv : v < a := match Nat.lt_or_ge v a with
      | Or.inl h => h
      | Or.inr hg => by
        obtain ⟨w, hw⟩ := Nat.le.dest hg
        have h1 : p ^ a ≤ p ^ v := by rw [← hw]; exact pw_mono p hp0 a w
        have hu1 : 1 ≤ u := match u, hu with
          | 0, h => absurd (md_of_lt hp0 hp0) h
          | _ + 1, _ => Nat.succ_pos _
        have h2 : p ^ v ≤ k + 1 := by
          rw [he]
          exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hu1)
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) hi) (Nat.lt_irrefl _)
    obtain ⟨w, hw⟩ := Nat.le.dest hv
    have hpa : p ^ a = p ^ v * p ^ (w + 1) := by
      rw [← hw]
      have e : v + 1 + w = v + (w + 1) := by lib_nat
      rw [e]
      exact pw_add p v (w + 1)
    have hN' : n + 1 = p ^ a * t := hN.symm
    revert ab
    generalize ch (n + 1) (k + 1) = CC
    generalize ch n k = DD
    intro ab
    rw [he, hN', hpa] at ab
    have ab2 : p ^ v * (u * CC) = p ^ v * (p * (p ^ w * t * DD)) := by
      have e1 : p ^ v * (u * CC) = p ^ v * u * CC := by
        generalize p ^ v = A
        lib_nat
      have e2 : p ^ v * (p * (p ^ w * t * DD)) = p ^ v * (p ^ w * p) * t * DD := by
        generalize p ^ v = A
        generalize p ^ w = B
        lib_nat
      rw [e1, e2]
      exact ab
    have ab3 := Nat.eq_of_mul_eq_mul_left (pw_pos p hp0 v) ab2
    exact eu u _ hu (by rw [ab3]; exact md_zero_of_dvd hp0 ⟨_, rfl⟩)

/-- **Every symmetric MOD_6 gate of degree d < 2^a, 3^b computing AND_n has n < 2^a·3^b.** -/
theorem sym_gen (cs : List Nat) (a b n : Nat) (h2 : cs.length < 2 ^ a) (h3 : cs.length < 3 ^ b)
    (H : ∀ x, md 6 (pS cs (cnt0 x n)) = 0 ↔ andN x n = true) : n < 2 ^ a * 3 ^ b :=
  sym_ub cs (2 ^ a * 3 ^ b) n (Nat.mul_le_mul (pw_pos 2 (by decide) a) (pw_pos 3 (by decide) b))
    (fun i hi => md_zero_of_dvd (by decide)
      (LibAccAndMod6.six _ (dvd_ch 2 a (3 ^ b) (i + 1) (by decide) eu2 (Nat.succ_pos i) (Nat.lt_of_le_of_lt hi h2))
        (by
          rw [Nat.mul_comm]
          exact dvd_ch 3 b (2 ^ a) (i + 1) (by decide) eu3 (Nat.succ_pos i) (Nat.lt_of_le_of_lt hi h3))))
    H

end LibAccMod6Kummer

#print axioms LibAccMod6Kummer.key
#print axioms LibAccMod6Kummer.absorb
#print axioms LibAccMod6Kummer.res2
#print axioms LibAccMod6Kummer.res3
#print axioms LibAccMod6Kummer.eu2
#print axioms LibAccMod6Kummer.eu3
#print axioms LibAccMod6Kummer.pw_pos
#print axioms LibAccMod6Kummer.pw_mono
#print axioms LibAccMod6Kummer.pw_add
#print axioms LibAccMod6Kummer.split
#print axioms LibAccMod6Kummer.dvd_ch
#print axioms LibAccMod6Kummer.sym_gen
