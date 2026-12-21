/-
  lib/acc/AccEwMulti.lean — T46 shared library, P vs NP cell 4 (A3-EW), attack A5d4: one short shift list for a whole
  family. For error tests Es (one per circuit) and k shifts taken together, the tuples on which some E ∈ Es has all k
  shifts bad number at most |Es| · B^k when every E has at most B bad shifts (independent rounds multiply,
  AccFqRounds.cnt_tup). So |Es| · B^k < (2^ell)^k gives, by search over the k-tuples, a list R of k shifts with a good
  shift for every E: with AccEwTwo.two_hit one hitting set of size k · |lw ell D| for the whole family.
    AllQ, all_tup               every k-tuple over the cube is a list of k ell-bit shifts
    famB, fam_cnt               #{τ : some E has all of τ bad} ≤ |Es| · B^k
    ex_of_lt                    fewer marked than all ⇒ an unmarked element (search)
    multi_good                  |Es| · B^k < (2^ell)^k ⇒ ∃ R, k shifts, every E ∈ Es has a good shift in R
    multi_arith                 4·B ≤ 2^ell and |Es| < 4^k ⇒ |Es| · B^k < (2^ell)^k
  So k = log_4 |Es| + 1 shifts suffice; the remaining block is finding R faster than the 2^(k·ell) search.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwTwo
import lib.acc.AccFqRounds

namespace LibAccEwMulti
open LibAccSmallBias LibAccFqRounds LibAccUnionL LibAccEwSplit LibAccEwHit LibAccEwUnion LibAccEwParam

/-- every element satisfies Q. -/
def AllQ {X : Type} (Q : X → Prop) : List X → Prop
  | [] => True
  | x :: l => Q x ∧ AllQ Q l

theorem allQ_app {X : Type} (Q : X → Prop) : ∀ l m : List X, AllQ Q l → AllQ Q m → AllQ Q (l ++ m)
  | [], _, _, hm => hm
  | _ :: l, m, ⟨hx, hl⟩, hm => ⟨hx, allQ_app Q l m hl hm⟩

theorem allQ_map {X Y : Type} (P : X → Prop) (Q : Y → Prop) (g : X → Y) (h : ∀ x, P x → Q (g x)) :
    ∀ l : List X, AllQ P l → AllQ Q (mapL g l)
  | [], _ => trivial
  | x :: l, ⟨hx, hl⟩ => ⟨h x hx, allQ_map P Q g h l hl⟩

/-- **Tuples over the cube are lists of k shifts of ell bits.** -/
theorem all_tup (ell : Nat) (L : List (List Bool)) (hL : AllLen ell L) :
    ∀ k, AllQ (fun τ : List (List Bool) => AllLen ell τ ∧ τ.length = k) (tupL L k)
  | 0 => ⟨⟨trivial, rfl⟩, trivial⟩
  | k + 1 => by
    show AllQ _ (bindL (fun a => mapL (fun τ => a :: τ) (tupL L k)) L)
    have ih := all_tup ell L hL k
    have go : ∀ L' : List (List Bool), AllLen ell L' →
        AllQ (fun τ : List (List Bool) => AllLen ell τ ∧ τ.length = k + 1) (bindL (fun a => mapL (fun τ => a :: τ) (tupL L k)) L') := by
      intro L' hL'
      induction L' with
      | nil => trivial
      | cons a L' iha =>
        exact allQ_app _ _ _
          (allQ_map _ _ _ (fun τ hτ => ⟨⟨hL'.1, hτ.1⟩, congrArg (· + 1) hτ.2⟩) _ ih) (iha hL'.2)
    exact go L hL

/-- some E has every shift of τ bad. -/
def famB (W : List (List Bool)) : List (List Bool → Bool) → List (List Bool) → Bool
  | [], _ => false
  | E :: Es, τ => allB (badR E W) τ || famB W Es τ

theorem bv_or (a b : Bool) : LibAccMultilin.bv (a || b) ≤ LibAccMultilin.bv a + LibAccMultilin.bv b := by
  cases a <;> cases b <;> decide

theorem pow_mono_base {a b : Nat} (h : a ≤ b) : ∀ k, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.mul_le_mul (pow_mono_base h k) h

/-- **Union over the family.** -/
theorem fam_cnt (ell k B : Nat) (W : List (List Bool)) : ∀ Es : List (List Bool → Bool),
    AllQ (fun E => sumS (fun r => LibAccMultilin.bv (badR E W r)) (cube ell) ≤ B) Es →
    sumS (fun τ => LibAccMultilin.bv (famB W Es τ)) (tupL (cube ell) k) ≤ Es.length * B ^ k
  | [], _ => by
    show sumS (fun τ => LibAccMultilin.bv false) (tupL (cube ell) k) ≤ 0 * B ^ k
    rw [Nat.zero_mul]
    exact Nat.le_of_eq (Nat.le_antisymm (Nat.le_trans (sumS_le (fun _ => Nat.le_refl 0) _)
      (Nat.le_of_eq (by
        have e : ∀ l : List (List (List Bool)), sumS (fun _ => (0 : Nat)) l = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons _ l ih => show 0 + _ = 0; rw [ih]
        exact e _))) (Nat.zero_le _))
  | E :: Es, ⟨hE, hEs⟩ => by
    show sumS (fun τ => LibAccMultilin.bv (allB (badR E W) τ || famB W Es τ)) (tupL (cube ell) k) ≤ (Es.length + 1) * B ^ k
    refine Nat.le_trans (sumS_le_add _ _ _ (fun τ => bv_or _ _) _) ?_
    rw [cnt_tup]
    have h1 := pow_mono_base hE k
    have h2 := fam_cnt ell k B W Es hEs
    refine Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_eq ?_)
    rw [Nat.succ_mul, Nat.add_comm]

theorem len_sum {X : Type} : ∀ l : List X, sumS (fun _ => 1) l = l.length
  | [] => rfl
  | _ :: l => by show 1 + sumS (fun _ => 1) l = l.length + 1; rw [len_sum l, Nat.add_comm]

/-- **Search finds an unmarked element.** -/
theorem ex_of_lt {X : Type} (p : X → Bool) (Q : X → Prop) : ∀ l : List X, AllQ Q l →
    sumS (fun x => LibAccMultilin.bv (p x)) l < sumS (fun _ => 1) l → ∃ x, Q x ∧ p x = false
  | [], _, h => absurd h (Nat.lt_irrefl 0)
  | x :: l, ⟨hx, hl⟩, h => by
    cases hp : p x with
    | false => exact ⟨x, hx, hp⟩
    | true =>
      have h' : LibAccMultilin.bv (p x) + sumS (fun x => LibAccMultilin.bv (p x)) l < 1 + sumS (fun _ => 1) l := h
      rw [hp] at h'
      have h'' : sumS (fun x => LibAccMultilin.bv (p x)) l + 1 < sumS (fun _ => 1) l + 1 := by
        rw [Nat.add_comm _ 1, Nat.add_comm _ 1]; exact h'
      exact ex_of_lt p Q l hl (Nat.lt_of_succ_lt_succ h'')

theorem good_of_not_all (E : List Bool → Bool) (W : List (List Bool)) : ∀ τ : List (List Bool),
    allB (badR E W) τ = false → anyB (fun r => !badR E W r) τ = true
  | [], h => Bool.noConfusion h
  | r :: τ, h => by
    show ((!badR E W r) || anyB (fun r => !badR E W r) τ) = true
    have h' : (badR E W r && allB (badR E W) τ) = false := h
    cases hb : badR E W r with
    | false => rfl
    | true =>
      rw [hb] at h'
      show (false || _) = true
      exact good_of_not_all E W τ h'

theorem fam_false (W : List (List Bool)) (τ : List (List Bool)) : ∀ Es : List (List Bool → Bool),
    famB W Es τ = false → AllQ (fun E => anyB (fun r => !badR E W r) τ = true) Es
  | [], _ => trivial
  | E :: Es, h => by
    have h' : (allB (badR E W) τ || famB W Es τ) = false := h
    cases ha : allB (badR E W) τ with
    | true => rw [ha] at h'; exact Bool.noConfusion h'
    | false =>
      rw [ha] at h'
      exact ⟨good_of_not_all E W τ ha, fam_false W τ Es h'⟩

/-- **One list of k shifts serves the whole family.** -/
theorem multi_good (ell k B : Nat) (W : List (List Bool)) (Es : List (List Bool → Bool))
    (hB : AllQ (fun E => sumS (fun r => LibAccMultilin.bv (badR E W r)) (cube ell) ≤ B) Es)
    (h : Es.length * B ^ k < (2 ^ ell) ^ k) :
    ∃ R : List (List Bool), (AllLen ell R ∧ R.length = k) ∧ AllQ (fun E => anyB (fun r => !badR E W r) R = true) Es := by
  have hT : sumS (fun _ => 1) (tupL (cube ell) k) = (2 ^ ell) ^ k := by
    rw [len_tup, len_sum, LibAccEwAvg.len_cube]
  have hc := fam_cnt ell k B W Es hB
  have ⟨R, hR, hf⟩ := ex_of_lt (famB W Es) _ _ (all_tup ell (cube ell) (LibAccEwAvg.all_cube ell) k)
    (Nat.lt_of_le_of_lt hc (hT ▸ h))
  exact ⟨R, hR, fam_false W R Es hf⟩

/-- **Arithmetic: log_4 |Es| + 1 shifts.** -/
theorem multi_arith (ell k B N : Nat) (hB : 4 * B ≤ 2 ^ ell) (hN : N < 4 ^ k) : N * B ^ k < (2 ^ ell) ^ k := by
  have h1 : (4 * B) ^ k ≤ (2 ^ ell) ^ k := pow_mono_base hB k
  have h2 : 4 ^ k * B ^ k = (4 * B) ^ k := (mul_pow' 4 B k).symm
  cases hb : B ^ k with
  | zero =>
    rw [Nat.mul_zero]
    exact Nat.lt_of_lt_of_le (Nat.zero_lt_one) (one_le_pow _ (one_le_pow 2 (Nat.le_succ 1) ell) k)
  | succ c =>
    rw [hb] at h2
    refine Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hN (Nat.zero_lt_succ c)) ?_
    rw [h2]; exact h1

end LibAccEwMulti

#print axioms LibAccEwMulti.allQ_app
#print axioms LibAccEwMulti.allQ_map
#print axioms LibAccEwMulti.all_tup
#print axioms LibAccEwMulti.bv_or
#print axioms LibAccEwMulti.pow_mono_base
#print axioms LibAccEwMulti.fam_cnt
#print axioms LibAccEwMulti.len_sum
#print axioms LibAccEwMulti.ex_of_lt
#print axioms LibAccEwMulti.good_of_not_all
#print axioms LibAccEwMulti.fam_false
#print axioms LibAccEwMulti.multi_good
#print axioms LibAccEwMulti.multi_arith
