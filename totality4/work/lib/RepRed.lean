/-
  lib/RepRed.lean — T46 shared library (G2332, for agent1 T48–T51 and agent2): Gauss reduction that keeps track of a
  represented number.  If the positive definite form f = a x² + b xy + c y² (a ≥ 1, 4ac − b² = D ≥ 1) represents n,
  then some reduced form (a′, b′, c′) — |b′| ≤ a′ ≤ c′, 4a′c′ − b′² = D — represents n too.
  (Shift x ↦ x + t y brings b into [−a, a]; if c′ < a swap (a, b, c) ↦ (c, −b, a); fuel = a.)
    divZ        z = r + (e + 1) q with 0 ≤ r ≤ e   (from lib/ModN spec, md_lt)
    Rep, Red    Rep a b c n := ∃ x y, f(x, y) = n;  Red a b c := ∃ β, b² = β², β ≤ a, a ≤ c
    step, red   the reduction (fuel N ≥ a)
    rep_red     Rep (a0 + 1) b c n, 4(a0+1)c = b² + (D+1)  ⇒  ∃ a′ b′ c′, Red ∧ 4a′c′ = b′² + (D+1) ∧ Rep a′ b′ c′ n
  Adapted from agent1 lang/BinRed (Lagrange reduction, small value) with the conclusion replaced by representation.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ModN
import lib.NatLe

namespace LibRepRed
open LibInt LibMod

def f (a : Nat) (b : Int) (c : Nat) (x y : Int) : Int := (a : Int) * x * x + b * x * y + (c : Int) * y * y

def Rep (a : Nat) (b : Int) (c : Nat) (n : Int) : Prop := ∃ x y : Int, f a b c x y = n

def Red (a : Nat) (b : Int) (c : Nat) : Prop := ∃ β : Nat, b * b = ((β * β : Nat) : Int) ∧ β ≤ a ∧ a ≤ c

def Out (D : Nat) (n : Int) : Prop :=
  ∃ a : Nat, ∃ b : Int, ∃ c : Nat, Red a b c ∧ 4 * (a : Int) * (c : Int) = b * b + ((D + 1 : Nat) : Int) ∧ Rep a b c n

theorem divZ (e : Nat) : ∀ z : Int, ∃ r : Nat, ∃ q : Int, r ≤ e ∧ z = (r : Int) + ((e + 1 : Nat) : Int) * q
  | Int.ofNat n => by
    have hs := spec (e + 1) n
    have hm := Nat.le_of_lt_succ (md_lt (Nat.succ_pos e) n)
    generalize md (e + 1) n = m at hs hm
    generalize dv (e + 1) n = d at hs
    refine ⟨m, (d : Int), hm, ?_⟩
    have c : (((e + 1) * d + m : Nat) : Int) = ((e + 1 : Nat) : Int) * (d : Int) + (m : Int) := rfl
    show ((n : Nat) : Int) = _
    rw [hs, c]; lib_int
  | Int.negSucc n => by
    have hs := spec (e + 1) n
    have hm := Nat.le_of_lt_succ (md_lt (Nat.succ_pos e) n)
    generalize md (e + 1) n = m at hs hm
    generalize dv (e + 1) n = d at hs
    obtain ⟨k, hk⟩ := Nat.le.dest hm
    have hk' : k + m = e := (Nat.add_comm _ _).trans hk
    refine ⟨k, -((d : Int) + 1), Nat.le.intro hk', ?_⟩
    have hn : Int.negSucc n = -(((n : Nat) : Int) + 1) := rfl
    rw [hn, hs, ← hk]
    have c : (((m + k + 1) * d + m : Nat) : Int) = (((m : Nat) : Int) + (k : Int) + 1) * (d : Int) + (m : Int) := rfl
    have c2 : ((m + k + 1 : Nat) : Int) = ((m : Nat) : Int) + (k : Int) + 1 := rfl
    rw [c, c2]; lib_int

/-- representation transfers along the shift x ↦ x + t y (b = b′ + 2 a t, c′ = a t² − b t + c). -/
theorem rep_shift (a : Nat) (b b' t : Int) (c : Nat) (c' : Int) (hb : b = b' + 2 * (a : Int) * t)
    (hc : (a : Int) * t * t - b * t + (c : Int) = c') (x y : Int) :
    (a : Int) * (x + t * y) * (x + t * y) + b' * (x + t * y) * y + c' * y * y = f a b c x y := by
  rw [← hc]; unfold f; rw [hb]; lib_int

theorem neg_ne (m k z : Nat) : ((m + 1 : Nat) : Int) * Int.negSucc k ≠ (z : Int) := by
  have e : (m + 1) * (k + 1) = (m * k + m + k) + 1 := by lib_nat
  show Int.negOfNat ((m + 1) * (k + 1)) ≠ Int.ofNat z
  rw [e]
  exact fun h => Int.noConfusion h

theorem step (a0 c : Nat) (b b' t : Int) (β D : Nat) (n : Int) (hb : b = b' + 2 * ((a0 + 1 : Nat) : Int) * t)
    (hβ : b' * b' = ((β * β : Nat) : Int)) (hβa : β ≤ a0 + 1)
    (hE : 4 * ((a0 + 1 : Nat) : Int) * (c : Int) = b * b + ((D + 1 : Nat) : Int))
    (hR : Rep (a0 + 1) b c n)
    (IH : ∀ c0 : Nat, c0 + 1 ≤ a0 → ∀ b'' : Int,
      4 * ((c0 + 1 : Nat) : Int) * ((a0 + 1 : Nat) : Int) = b'' * b'' + ((D + 1 : Nat) : Int) →
      Rep (c0 + 1) b'' (a0 + 1) n → Out D n) :
    Out D n := by
  have hD : ((D + 1 : Nat) : Int) = 4 * ((a0 + 1 : Nat) : Int) * (c : Int) - b * b := by rw [hE]; lib_int
  have key : 4 * ((a0 + 1 : Nat) : Int) * (((a0 + 1 : Nat) : Int) * t * t - b * t + (c : Int))
      = b' * b' + ((D + 1 : Nat) : Int) := by
    rw [hD, hb]; lib_int
  have e1 : ((4 * a0 + 3 + 1 : Nat) : Int) = 4 * ((a0 + 1 : Nat) : Int) :=
    (congrArg (fun n : Nat => (n : Int)) (show 4 * a0 + 3 + 1 = 4 * (a0 + 1) by lib_nat)).trans rfl
  have e2 : (((β * β + (D + 1)) : Nat) : Int) = ((β * β : Nat) : Int) + ((D + 1 : Nat) : Int) := rfl
  obtain ⟨x, y, hxy⟩ := hR
  have hsh := rep_shift (a0 + 1) b b' t c (((a0 + 1 : Nat) : Int) * t * t - b * t + (c : Int)) hb rfl x y
  generalize hc : ((a0 + 1 : Nat) : Int) * t * t - b * t + (c : Int) = c' at key hsh
  rw [hβ, ← e2, ← e1] at key
  match c', key, hc, hsh with
  | Int.negSucc k, key, _, _ => exact (neg_ne (4 * a0 + 3) k (β * β + (D + 1)) key).elim
  | Int.ofNat c2, key, _, hsh =>
    have keyN : (4 * a0 + 3 + 1) * c2 = β * β + (D + 1) :=
      Int.ofNat.inj (show Int.ofNat ((4 * a0 + 3 + 1) * c2) = Int.ofNat (β * β + (D + 1)) from key)
    match Nat.decLe (a0 + 1) c2 with
    | isTrue hac =>
      refine ⟨a0 + 1, b', c2, ⟨β, hβ, hβa, hac⟩, ?_, ⟨x + t * y, y, ?_⟩⟩
      · have kI := congrArg (fun m : Nat => (m : Int)) keyN
        have l1 : (((4 * a0 + 3 + 1) * c2 : Nat) : Int) = 4 * ((a0 + 1 : Nat) : Int) * ((c2 : Nat) : Int) := by
          show ((4 * a0 + 3 + 1 : Nat) : Int) * ((c2 : Nat) : Int) = _
          rw [e1]
        rw [← l1]; exact kI.trans (by rw [e2, ← hβ])
      · unfold f; exact hsh.trans hxy
    | isFalse hnot =>
      have hlt : c2 ≤ a0 := Nat.le_of_lt_succ (Nat.gt_of_not_le hnot)
      match c2, hlt, keyN, hsh with
      | 0, _, keyN, _ => exact absurd keyN (fun h => Nat.noConfusion (show 0 = (β * β + D) + 1 from h))
      | c0 + 1, hle, keyN, hsh =>
        have hI : 4 * ((c0 + 1 : Nat) : Int) * ((a0 + 1 : Nat) : Int) = (-b') * (-b') + ((D + 1 : Nat) : Int) := by
          have kI : (((4 * a0 + 3 + 1) * (c0 + 1) : Nat) : Int) = (((β * β + (D + 1)) : Nat) : Int) := congrArg _ keyN
          have l1 : (((4 * a0 + 3 + 1) * (c0 + 1) : Nat) : Int) = 4 * ((c0 + 1 : Nat) : Int) * ((a0 + 1 : Nat) : Int) := by
            show ((4 * a0 + 3 + 1 : Nat) : Int) * ((c0 + 1 : Nat) : Int) = _
            rw [e1]; lib_int
          rw [← l1, kI, e2, ← hβ]; lib_int
        refine IH c0 hle (-b') hI ⟨y, -(x + t * y), ?_⟩
        have hs : ((a0 + 1 : Nat) : Int) * (x + t * y) * (x + t * y) + b' * (x + t * y) * y
            + Int.ofNat (c0 + 1) * y * y = n := hsh.trans hxy
        rw [← hs]; unfold f; show _ = _ + _ + ((c0 + 1 : Nat) : Int) * y * y; lib_int

/-- **Reduction keeping a represented number** (fuel N ≥ a). -/
theorem red : ∀ N a0 c : Nat, ∀ b : Int, ∀ D : Nat, ∀ n : Int, a0 + 1 ≤ N →
    4 * ((a0 + 1 : Nat) : Int) * (c : Int) = b * b + ((D + 1 : Nat) : Int) → Rep (a0 + 1) b c n → Out D n
  | 0, a0, _, _, _, _, hN, _, _ => (Nat.not_succ_le_zero a0 hN).elim
  | N + 1, a0, c, b, D, n, hN, hE, hR => by
    have IH : ∀ c0 : Nat, c0 + 1 ≤ a0 → ∀ b'' : Int,
        4 * ((c0 + 1 : Nat) : Int) * ((a0 + 1 : Nat) : Int) = b'' * b'' + ((D + 1 : Nat) : Int) →
        Rep (c0 + 1) b'' (a0 + 1) n → Out D n :=
      fun c0 hc0 b'' h hr => red N c0 (a0 + 1) b'' D n (Nat.le_trans hc0 (Nat.le_of_succ_le_succ hN)) h hr
    obtain ⟨r, q, hr, hs⟩ := divZ (2 * a0 + 1) b
    have e2a : (((2 * a0 + 1 + 1 : Nat) : Int)) = 2 * ((a0 + 1 : Nat) : Int) :=
      (congrArg (fun n : Nat => (n : Int)) (show 2 * a0 + 1 + 1 = 2 * (a0 + 1) by lib_nat)).trans rfl
    rw [e2a] at hs
    match Nat.decLe r (a0 + 1) with
    | isTrue hra =>
      exact step a0 c b (r : Int) q r D n hs rfl hra hE hR IH
    | isFalse hra =>
      match Nat.le.dest (Nat.gt_of_not_le hra), Nat.le.dest hr with
      | ⟨s, hs1⟩, ⟨k, hk⟩ =>
        have hs1' : a0 + 1 + 1 + s = r := hs1
        have hrk : (r : Int) + ((k + 1 : Nat) : Int) = 2 * ((a0 + 1 : Nat) : Int) := by
          have : r + (k + 1) = 2 * (a0 + 1) := by
            show r + k + 1 = 2 * (a0 + 1)
            rw [hk]; lib_nat
          exact (congrArg (fun n : Nat => (n : Int)) this).trans rfl
        have hka : k + 1 ≤ a0 + 1 := by
          -- r + k = 2 a0 + 1 and r ≥ a0 + 2 give k ≤ a0 − 1
          have h2 : (k + 1) + (a0 + 1 + s) = (a0 + 1) + a0 := by
            calc (k + 1) + (a0 + 1 + s) = (a0 + 1 + 1 + s) + k := by lib_nat
              _ = r + k := by rw [hs1']
              _ = 2 * a0 + 1 := hk
              _ = (a0 + 1) + a0 := by lib_nat
          match Nat.decLe (k + 1) (a0 + 1) with
          | isTrue h => exact h
          | isFalse hn =>
            obtain ⟨j, hj⟩ := Nat.le.dest (Nat.gt_of_not_le hn)
            have big : (a0 + 1) + a0 + 1 ≤ (k + 1) + (a0 + 1 + s) := by
              rw [← hj]; lib_nat_le
            exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans big (Nat.le_of_eq h2)))
              (Nat.lt_irrefl _)
        refine step a0 c b (Int.negSucc k) (q + 1) (k + 1) D n ?_ rfl hka hE hR IH
        rw [hs]
        have hn : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
        rw [hn]
        have hr' : (r : Int) = 2 * ((a0 + 1 : Nat) : Int) - ((k + 1 : Nat) : Int) := by rw [← hrk]; lib_int
        rw [hr']
        lib_int

/-- **A number represented by a positive definite form is represented by a reduced form of the same
discriminant.** -/
theorem rep_red (a0 c : Nat) (b : Int) (D : Nat) (n : Int)
    (hE : 4 * ((a0 + 1 : Nat) : Int) * (c : Int) = b * b + ((D + 1 : Nat) : Int)) (hR : Rep (a0 + 1) b c n) : Out D n :=
  red (a0 + 1) a0 c b D n (Nat.le_refl _) hE hR

end LibRepRed

#print axioms LibRepRed.divZ
#print axioms LibRepRed.step
#print axioms LibRepRed.red
#print axioms LibRepRed.rep_red

#print axioms LibRepRed.rep_shift
#print axioms LibRepRed.neg_ne
