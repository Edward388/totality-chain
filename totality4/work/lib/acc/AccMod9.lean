/-
  lib/acc/AccMod9.lean — T46 shared library, P vs NP cell 5' (round 240, route (ii) for moduli 3^j): a MOD 9 gate of
  window 5's AF formulas equals an OR of two MOD 3 gates, one over the children and one over the AND-triples of the
  children (ev_mod9). The residue counter of a MOD m gate is the number of true children modulo m (cntM_md); the
  number of true AND-pairs (AND-triples) is C(n, 2) (C(n, 3)) for n true children (cnt_pairs, cnt_trip); and by
  C(3q + r, 3) ≡ q (mod 3) (AccLucas3) n ≢ 0 (mod 9) iff n ≢ 0 or C(n, 3) ≢ 0 (mod 3) (nz9).
    cntN, nzN, cntM_md, appL, andP, mapA, pairs, trip, cnt_app, ev_andP, cnt_mapT, cnt_mapF, cnt_pairs, cnt_trip,
    nz9, ev_mod9
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLucas3
import lib.acc.AccF3Lower

namespace LibAccMod9
open Found.Pnp815 LibMod LibAccBinom LibAccLucas3

/-- the number of true children. -/
def cntN (x : Nat → Bool) : AFL → Nat
  | .nil => 0
  | .cons f l => match evA x f with
    | true => cntN x l + 1
    | false => cntN x l

def nzN : Nat → Bool
  | 0 => false
  | _ + 1 => true

theorem cntM_md (x : Nat → Bool) (m : Nat) (hm : 0 < m) : ∀ l : AFL, cntM x m l = md m (cntN x l)
  | .nil => (md_of_lt hm hm).symm
  | .cons f l => by
    have ih := cntM_md x m hm l
    show (match evA x f with | true => wrapM m (cntM x m l + 1) | false => cntM x m l) =
      md m (match evA x f with | true => cntN x l + 1 | false => cntN x l)
    generalize evA x f = b
    match b with
    | false => exact ih
    | true =>
      show wrapM m (cntM x m l + 1) = md m (cntN x l + 1)
      rw [ih, ← md_add_l hm (cntN x l) 1]
      have hr := md_lt hm (cntN x l)
      generalize md m (cntN x l) = r at hr ⊢
      match Nat.decEq (r + 1) m with
      | isTrue he =>
        subst he
        show (match Nat.beq (r + 1) (r + 1) with | true => 0 | false => r + 1) = md (r + 1) (r + 1)
        rw [beq_self]
        exact ((md_unique hm (show r + 1 = (r + 1) * 1 + 0 by lib_nat)).1).symm
      | isFalse hne =>
        have hlt : r + 1 < m := Nat.lt_of_le_of_ne hr hne
        have hb : Nat.beq (r + 1) m = false := by
          cases h : Nat.beq (r + 1) m with
          | false => rfl
          | true => exact absurd (beq_true h) hne
        show (match Nat.beq (r + 1) m with | true => 0 | false => r + 1) = md m (r + 1)
        rw [hb, md_of_lt hm hlt]

def appL : AFL → AFL → AFL
  | .nil, b => b
  | .cons f a, b => .cons f (appL a b)

def andP (f g : AF) : AF := .andG (.cons f (.cons g .nil))

def mapA (f : AF) : AFL → AFL
  | .nil => .nil
  | .cons g l => .cons (andP f g) (mapA f l)

def pairs : AFL → AFL
  | .nil => .nil
  | .cons f l => appL (mapA f l) (pairs l)

def trip : AFL → AFL
  | .nil => .nil
  | .cons f l => appL (mapA f (pairs l)) (trip l)

theorem cnt_app (x : Nat → Bool) : ∀ a b : AFL, cntN x (appL a b) = cntN x a + cntN x b
  | .nil, b => (Nat.zero_add _).symm
  | .cons f a, b => by
    show (match evA x f with | true => cntN x (appL a b) + 1 | false => cntN x (appL a b)) =
      (match evA x f with | true => cntN x a + 1 | false => cntN x a) + cntN x b
    rw [cnt_app x a b]
    generalize evA x f = c
    cases c
    · rfl
    · show cntN x a + cntN x b + 1 = cntN x a + 1 + cntN x b
      generalize cntN x a = A; generalize cntN x b = B; lib_nat

theorem ev_andP (x : Nat → Bool) (f g : AF) : evA x (andP f g) = (evA x f && evA x g) := by
  show (evA x f && (evA x g && true)) = (evA x f && evA x g)
  cases evA x g <;> cases evA x f <;> rfl

theorem cnt_mapT (x : Nat → Bool) (f : AF) (hf : evA x f = true) : ∀ l, cntN x (mapA f l) = cntN x l
  | .nil => rfl
  | .cons g l => by
    show (match evA x (andP f g) with | true => cntN x (mapA f l) + 1 | false => cntN x (mapA f l)) =
      (match evA x g with | true => cntN x l + 1 | false => cntN x l)
    rw [ev_andP, hf, cnt_mapT x f hf l]
    cases evA x g <;> rfl

theorem cnt_mapF (x : Nat → Bool) (f : AF) (hf : evA x f = false) : ∀ l, cntN x (mapA f l) = 0
  | .nil => rfl
  | .cons g l => by
    show (match evA x (andP f g) with | true => cntN x (mapA f l) + 1 | false => cntN x (mapA f l)) = 0
    rw [ev_andP, hf, cnt_mapF x f hf l]; rfl

theorem cnt_pairs (x : Nat → Bool) : ∀ l, cntN x (pairs l) = ch (cntN x l) 2
  | .nil => rfl
  | .cons f l => by
    show cntN x (appL (mapA f l) (pairs l)) = ch (match evA x f with | true => cntN x l + 1 | false => cntN x l) 2
    rw [cnt_app, cnt_pairs x l]
    cases hf : evA x f with
    | true =>
      rw [cnt_mapT x f hf]
      show cntN x l + ch (cntN x l) 2 = ch (cntN x l + 1) 2
      rw [ch_two_step, Nat.add_comm]
    | false =>
      rw [cnt_mapF x f hf]
      exact Nat.zero_add _

theorem cnt_trip (x : Nat → Bool) : ∀ l, cntN x (trip l) = ch (cntN x l) 3
  | .nil => rfl
  | .cons f l => by
    show cntN x (appL (mapA f (pairs l)) (trip l)) = ch (match evA x f with | true => cntN x l + 1 | false => cntN x l) 3
    rw [cnt_app, cnt_trip x l]
    cases hf : evA x f with
    | true =>
      rw [cnt_mapT x f hf, cnt_pairs]
      rfl
    | false =>
      rw [cnt_mapF x f hf]
      exact Nat.zero_add _

theorem h3 : 0 < 3 := Nat.zero_lt_succ 2
theorem h9 : 0 < 9 := Nat.zero_lt_succ 8

/-- **n ≢ 0 (mod 9) iff n ≢ 0 or C(n,3) ≢ 0 (mod 3).** -/
theorem nz9 (n : Nat) : nzN (md 9 n) = (nzN (md 3 n) || (nzN (md 3 (ch n 3)) || false)) := by
  have sn := spec 3 n
  have hr := md_lt h3 n
  generalize dv 3 n = q at sn
  generalize md 3 n = r at sn hr
  have sq := spec 3 q
  have hs := md_lt h3 q
  generalize dv 3 q = a at sq
  generalize md 3 q = s at sq hs
  obtain ⟨w, hw⟩ := ch3_quot r hr q
  rw [sn, hw]
  have e2 : md 3 (3 * w + q) = s := (md_unique hs (show 3 * w + q = 3 * (w + a) + s by rw [sq]; lib_nat)).1
  have hrs : 3 * s + r < 9 := by
    match s, r, hs, hr with
    | 0, 0, _, _ => decide
    | 0, 1, _, _ => decide
    | 0, 2, _, _ => decide
    | 1, 0, _, _ => decide
    | 1, 1, _, _ => decide
    | 1, 2, _, _ => decide
    | 2, 0, _, _ => decide
    | 2, 1, _, _ => decide
    | 2, 2, _, _ => decide
    | s + 3, _, h, _ => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 s))
    | _, r + 3, _, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 r))
  have e3 : md 9 (3 * q + r) = 3 * s + r := (md_unique hrs (show 3 * q + r = 9 * a + (3 * s + r) by rw [sq]; lib_nat)).1
  rw [e2, e3]
  match s, r, hs, hr with
  | 0, 0, _, _ => rfl
  | 0, 1, _, _ => rfl
  | 0, 2, _, _ => rfl
  | 1, 0, _, _ => rfl
  | 1, 1, _, _ => rfl
  | 1, 2, _, _ => rfl
  | 2, 0, _, _ => rfl
  | 2, 1, _, _ => rfl
  | 2, 2, _, _ => rfl
  | s + 3, _, h, _ => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 s))
  | _, r + 3, _, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 r))

/-- **A MOD 9 gate is an OR of two MOD 3 gates.** -/
theorem ev_mod9 (x : Nat → Bool) (l : AFL) :
    evA x (.modG 9 l) = evA x (.orG (.cons (.modG 3 l) (.cons (.modG 3 (trip l)) .nil))) := by
  show nzN (cntM x 9 l) = (nzN (cntM x 3 l) || (nzN (cntM x 3 (trip l)) || false))
  rw [cntM_md x 9 h9, cntM_md x 3 h3, cntM_md x 3 h3, cnt_trip]
  exact nz9 _

end LibAccMod9

#print axioms LibAccMod9.cntM_md
#print axioms LibAccMod9.cnt_app
#print axioms LibAccMod9.ev_andP
#print axioms LibAccMod9.cnt_mapT
#print axioms LibAccMod9.cnt_mapF
#print axioms LibAccMod9.cnt_pairs
#print axioms LibAccMod9.cnt_trip
#print axioms LibAccMod9.h3
#print axioms LibAccMod9.h9
#print axioms LibAccMod9.nz9
#print axioms LibAccMod9.ev_mod9
