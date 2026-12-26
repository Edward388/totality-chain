/-
  lib/acc/AccM6Lf.lean — T46 shared library, P vs NP cell 5' (round 929b, W65 route (f), part 2). **The product
  functional on MOD_6 gates.** G6 J h a m s = Lf J m of y -> h (md 6 (s + sum a_i y_i)). Its values at even and odd
  residues (Ev, Od, ordered by residue mod 3) move under one more input of weight w < 6 by
  Ev' = w^(J m) Ev + shift_w (Ev or Od) (EO_succ), so with A = four Ev + four Od and B = four Ev:
  A' = lam A, B' = lam B + mu A, lam = w^(J m) + w^(2 j w), mu = w^(2 j w) for w odd and 0 for w even (AB_succ). The
  state st counts kills (lam = 0): 0, 1 (one kill, at an odd weight) or 2 (dead); st = 2 forces A = B = 0 (inv).
  gate6_zero: if st = 2 for j = 0, 1, 2 then Lf of the gate is 0. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZ6Four
namespace LibAccM6Lf
set_option autoImplicit false
open LibAccF4
open LibAccZ6Four
open LibAccM3Lf (Lf Lf_congr sw_upd)
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXor (upd)

def gate6F (h : Nat → Bool) (a : Nat → Nat) (m s : Nat) : (Nat → Bool) → Bool := fun y => h (md 6 (s + sw a y m))

def G6 (J : Nat → Nat) (h : Nat → Bool) (a : Nat → Nat) (m s : Nat) : F4 := Lf J m (gate6F h a m s)

theorem six_pos : 0 < 6 := Nat.succ_pos 5

theorem G6_md (J : Nat → Nat) (h : Nat → Bool) (a : Nat → Nat) (m s : Nat) : G6 J h a m s = G6 J h a m (md 6 s) :=
  Lf_congr J m _ _ (fun y => by
    show h (md 6 (s + sw a y m)) = h (md 6 (md 6 s + sw a y m))
    rw [LibMod.md_add_l six_pos])

theorem G6_succ (J : Nat → Nat) (h : Nat → Bool) (a : Nat → Nat) (m s : Nat) :
    G6 J h a (m + 1) s = add (mul (pw (J m)) (G6 J h a m s)) (G6 J h a m (s + a m)) := by
  show add (mul (pw (J m)) (Lf J m (fun y => gate6F h a (m + 1) s (upd y m false))))
    (Lf J m (fun y => gate6F h a (m + 1) s (upd y m true))) = _
  rw [Lf_congr J m (fun y => gate6F h a (m + 1) s (upd y m false)) (gate6F h a m s) (fun y => by
      show h (md 6 (s + sw a (upd y m false) (m + 1))) = h (md 6 (s + sw a y m))
      rw [sw_upd]; rfl),
    Lf_congr J m (fun y => gate6F h a (m + 1) s (upd y m true)) (gate6F h a m (s + a m)) (fun y => by
      show h (md 6 (s + sw a (upd y m true) (m + 1))) = h (md 6 (s + a m + sw a y m))
      rw [sw_upd, Nat.add_right_comm s (a m) (sw a y m)]
      exact congrArg (fun t => h (md 6 t)) (Nat.add_assoc s (sw a y m) (a m)).symm)]
  rfl

def Ev (J : Nat → Nat) (h : Nat → Bool) (a : Nat → Nat) (m : Nat) : V3 := ⟨G6 J h a m 0, G6 J h a m 4, G6 J h a m 2⟩
def Od (J : Nat → Nat) (h : Nat → Bool) (a : Nat → Nat) (m : Nat) : V3 := ⟨G6 J h a m 3, G6 J h a m 1, G6 J h a m 5⟩

def oddN : Nat → Bool
  | 0 => false
  | 1 => true
  | k + 2 => oddN k

def parV (w : Nat) (u v : V3) : V3 := cond (oddN w) v u

theorem EO_w (J : Nat → Nat) (h : Nat → Bool) (a : Nat → Nat) (m : Nat) : ∀ w : Nat, a m = w → w < 6 →
    (Ev J h a (m + 1) = addV (smulV (pw (J m)) (Ev J h a m)) (shiftV (a m) (parV (a m) (Ev J h a m) (Od J h a m))) ∧
    Od J h a (m + 1) = addV (smulV (pw (J m)) (Od J h a m)) (shiftV (a m) (parV (a m) (Od J h a m) (Ev J h a m))))
  | 0, hw, _ => by
    rw [hw]
    refine ⟨V3.ext _ _ ?_ ?_ ?_, V3.ext _ _ ?_ ?_ ?_⟩
    · show G6 J h a (m + 1) 0 = add (mul (pw (J m)) (G6 J h a m 0)) (G6 J h a m 0)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 0))) ((G6_md J h a m (0 + 0)).trans (G6_md J h a m 0).symm)
    · show G6 J h a (m + 1) 4 = add (mul (pw (J m)) (G6 J h a m 4)) (G6 J h a m 4)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 4))) ((G6_md J h a m (4 + 0)).trans (G6_md J h a m 4).symm)
    · show G6 J h a (m + 1) 2 = add (mul (pw (J m)) (G6 J h a m 2)) (G6 J h a m 2)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 2))) ((G6_md J h a m (2 + 0)).trans (G6_md J h a m 2).symm)
    · show G6 J h a (m + 1) 3 = add (mul (pw (J m)) (G6 J h a m 3)) (G6 J h a m 3)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 3))) ((G6_md J h a m (3 + 0)).trans (G6_md J h a m 3).symm)
    · show G6 J h a (m + 1) 1 = add (mul (pw (J m)) (G6 J h a m 1)) (G6 J h a m 1)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 1))) ((G6_md J h a m (1 + 0)).trans (G6_md J h a m 1).symm)
    · show G6 J h a (m + 1) 5 = add (mul (pw (J m)) (G6 J h a m 5)) (G6 J h a m 5)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 5))) ((G6_md J h a m (5 + 0)).trans (G6_md J h a m 5).symm)
  | 1, hw, _ => by
    rw [hw]
    refine ⟨V3.ext _ _ ?_ ?_ ?_, V3.ext _ _ ?_ ?_ ?_⟩
    · show G6 J h a (m + 1) 0 = add (mul (pw (J m)) (G6 J h a m 0)) (G6 J h a m 1)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 0))) ((G6_md J h a m (0 + 1)).trans (G6_md J h a m 1).symm)
    · show G6 J h a (m + 1) 4 = add (mul (pw (J m)) (G6 J h a m 4)) (G6 J h a m 5)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 4))) ((G6_md J h a m (4 + 1)).trans (G6_md J h a m 5).symm)
    · show G6 J h a (m + 1) 2 = add (mul (pw (J m)) (G6 J h a m 2)) (G6 J h a m 3)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 2))) ((G6_md J h a m (2 + 1)).trans (G6_md J h a m 3).symm)
    · show G6 J h a (m + 1) 3 = add (mul (pw (J m)) (G6 J h a m 3)) (G6 J h a m 4)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 3))) ((G6_md J h a m (3 + 1)).trans (G6_md J h a m 4).symm)
    · show G6 J h a (m + 1) 1 = add (mul (pw (J m)) (G6 J h a m 1)) (G6 J h a m 2)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 1))) ((G6_md J h a m (1 + 1)).trans (G6_md J h a m 2).symm)
    · show G6 J h a (m + 1) 5 = add (mul (pw (J m)) (G6 J h a m 5)) (G6 J h a m 0)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 5))) ((G6_md J h a m (5 + 1)).trans (G6_md J h a m 0).symm)
  | 2, hw, _ => by
    rw [hw]
    refine ⟨V3.ext _ _ ?_ ?_ ?_, V3.ext _ _ ?_ ?_ ?_⟩
    · show G6 J h a (m + 1) 0 = add (mul (pw (J m)) (G6 J h a m 0)) (G6 J h a m 2)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 0))) ((G6_md J h a m (0 + 2)).trans (G6_md J h a m 2).symm)
    · show G6 J h a (m + 1) 4 = add (mul (pw (J m)) (G6 J h a m 4)) (G6 J h a m 0)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 4))) ((G6_md J h a m (4 + 2)).trans (G6_md J h a m 0).symm)
    · show G6 J h a (m + 1) 2 = add (mul (pw (J m)) (G6 J h a m 2)) (G6 J h a m 4)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 2))) ((G6_md J h a m (2 + 2)).trans (G6_md J h a m 4).symm)
    · show G6 J h a (m + 1) 3 = add (mul (pw (J m)) (G6 J h a m 3)) (G6 J h a m 5)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 3))) ((G6_md J h a m (3 + 2)).trans (G6_md J h a m 5).symm)
    · show G6 J h a (m + 1) 1 = add (mul (pw (J m)) (G6 J h a m 1)) (G6 J h a m 3)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 1))) ((G6_md J h a m (1 + 2)).trans (G6_md J h a m 3).symm)
    · show G6 J h a (m + 1) 5 = add (mul (pw (J m)) (G6 J h a m 5)) (G6 J h a m 1)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 5))) ((G6_md J h a m (5 + 2)).trans (G6_md J h a m 1).symm)
  | 3, hw, _ => by
    rw [hw]
    refine ⟨V3.ext _ _ ?_ ?_ ?_, V3.ext _ _ ?_ ?_ ?_⟩
    · show G6 J h a (m + 1) 0 = add (mul (pw (J m)) (G6 J h a m 0)) (G6 J h a m 3)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 0))) ((G6_md J h a m (0 + 3)).trans (G6_md J h a m 3).symm)
    · show G6 J h a (m + 1) 4 = add (mul (pw (J m)) (G6 J h a m 4)) (G6 J h a m 1)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 4))) ((G6_md J h a m (4 + 3)).trans (G6_md J h a m 1).symm)
    · show G6 J h a (m + 1) 2 = add (mul (pw (J m)) (G6 J h a m 2)) (G6 J h a m 5)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 2))) ((G6_md J h a m (2 + 3)).trans (G6_md J h a m 5).symm)
    · show G6 J h a (m + 1) 3 = add (mul (pw (J m)) (G6 J h a m 3)) (G6 J h a m 0)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 3))) ((G6_md J h a m (3 + 3)).trans (G6_md J h a m 0).symm)
    · show G6 J h a (m + 1) 1 = add (mul (pw (J m)) (G6 J h a m 1)) (G6 J h a m 4)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 1))) ((G6_md J h a m (1 + 3)).trans (G6_md J h a m 4).symm)
    · show G6 J h a (m + 1) 5 = add (mul (pw (J m)) (G6 J h a m 5)) (G6 J h a m 2)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 5))) ((G6_md J h a m (5 + 3)).trans (G6_md J h a m 2).symm)
  | 4, hw, _ => by
    rw [hw]
    refine ⟨V3.ext _ _ ?_ ?_ ?_, V3.ext _ _ ?_ ?_ ?_⟩
    · show G6 J h a (m + 1) 0 = add (mul (pw (J m)) (G6 J h a m 0)) (G6 J h a m 4)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 0))) ((G6_md J h a m (0 + 4)).trans (G6_md J h a m 4).symm)
    · show G6 J h a (m + 1) 4 = add (mul (pw (J m)) (G6 J h a m 4)) (G6 J h a m 2)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 4))) ((G6_md J h a m (4 + 4)).trans (G6_md J h a m 2).symm)
    · show G6 J h a (m + 1) 2 = add (mul (pw (J m)) (G6 J h a m 2)) (G6 J h a m 0)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 2))) ((G6_md J h a m (2 + 4)).trans (G6_md J h a m 0).symm)
    · show G6 J h a (m + 1) 3 = add (mul (pw (J m)) (G6 J h a m 3)) (G6 J h a m 1)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 3))) ((G6_md J h a m (3 + 4)).trans (G6_md J h a m 1).symm)
    · show G6 J h a (m + 1) 1 = add (mul (pw (J m)) (G6 J h a m 1)) (G6 J h a m 5)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 1))) ((G6_md J h a m (1 + 4)).trans (G6_md J h a m 5).symm)
    · show G6 J h a (m + 1) 5 = add (mul (pw (J m)) (G6 J h a m 5)) (G6 J h a m 3)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 5))) ((G6_md J h a m (5 + 4)).trans (G6_md J h a m 3).symm)
  | 5, hw, _ => by
    rw [hw]
    refine ⟨V3.ext _ _ ?_ ?_ ?_, V3.ext _ _ ?_ ?_ ?_⟩
    · show G6 J h a (m + 1) 0 = add (mul (pw (J m)) (G6 J h a m 0)) (G6 J h a m 5)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 0))) ((G6_md J h a m (0 + 5)).trans (G6_md J h a m 5).symm)
    · show G6 J h a (m + 1) 4 = add (mul (pw (J m)) (G6 J h a m 4)) (G6 J h a m 3)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 4))) ((G6_md J h a m (4 + 5)).trans (G6_md J h a m 3).symm)
    · show G6 J h a (m + 1) 2 = add (mul (pw (J m)) (G6 J h a m 2)) (G6 J h a m 1)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 2))) ((G6_md J h a m (2 + 5)).trans (G6_md J h a m 1).symm)
    · show G6 J h a (m + 1) 3 = add (mul (pw (J m)) (G6 J h a m 3)) (G6 J h a m 2)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 3))) ((G6_md J h a m (3 + 5)).trans (G6_md J h a m 2).symm)
    · show G6 J h a (m + 1) 1 = add (mul (pw (J m)) (G6 J h a m 1)) (G6 J h a m 0)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 1))) ((G6_md J h a m (1 + 5)).trans (G6_md J h a m 0).symm)
    · show G6 J h a (m + 1) 5 = add (mul (pw (J m)) (G6 J h a m 5)) (G6 J h a m 4)
      rw [G6_succ, hw] <;> exact congrArg (add (mul (pw (J m)) (G6 J h a m 5))) ((G6_md J h a m (5 + 5)).trans (G6_md J h a m 4).symm)
  | w + 6, _, h6 => absurd h6 (Nat.not_lt_of_ge (Nat.le_add_left 6 w))

theorem EO_succ (J : Nat → Nat) (h : Nat → Bool) (a : Nat → Nat) (m : Nat) (h6 : a m < 6) :
    Ev J h a (m + 1) = addV (smulV (pw (J m)) (Ev J h a m)) (shiftV (a m) (parV (a m) (Ev J h a m) (Od J h a m))) ∧
    Od J h a (m + 1) = addV (smulV (pw (J m)) (Od J h a m)) (shiftV (a m) (parV (a m) (Od J h a m) (Ev J h a m))) :=
  EO_w J h a m (a m) rfl h6

def A (J : Nat → Nat) (h : Nat → Bool) (a : Nat → Nat) (m j : Nat) : F4 := add (four (Ev J h a m) j) (four (Od J h a m) j)
def B (J : Nat → Nat) (h : Nat → Bool) (a : Nat → Nat) (m j : Nat) : F4 := four (Ev J h a m) j
def lam (J : Nat → Nat) (a : Nat → Nat) (m j : Nat) : F4 := add (pw (J m)) (pw (2 * j * a m))
def mu (a : Nat → Nat) (m j : Nat) : F4 := cond (oddN (a m)) (pw (2 * j * a m)) .z

theorem four_par (w : Nat) (u v : V3) (j : Nat) : four (parV w u v) j = cond (oddN w) (four v j) (four u j) := by
  unfold parV; cases oddN w <;> rfl

theorem idE (c s e v : F4) : add (add (mul c e) (mul s e)) (add (mul c v) (mul s v)) = mul (add c s) (add e v) ∧
    add (mul c e) (mul s e) = add (mul (add c s) e) (mul .z (add e v)) := by
  cases c <;> cases s <;> cases e <;> cases v <;> exact ⟨rfl, rfl⟩

theorem idO (c s e v : F4) : add (add (mul c e) (mul s v)) (add (mul c v) (mul s e)) = mul (add c s) (add e v) ∧
    add (mul c e) (mul s v) = add (mul (add c s) e) (mul s (add e v)) := by
  cases c <;> cases s <;> cases e <;> cases v <;> exact ⟨rfl, rfl⟩

theorem AB_succ (J : Nat → Nat) (h : Nat → Bool) (a : Nat → Nat) (m j : Nat) (h6 : a m < 6) (hj : j < 3) :
    A J h a (m + 1) j = mul (lam J a m j) (A J h a m j) ∧
    B J h a (m + 1) j = add (mul (lam J a m j) (B J h a m j)) (mul (mu a m j) (A J h a m j)) := by
  have hE := (EO_succ J h a m h6).1
  have hO := (EO_succ J h a m h6).2
  unfold A B lam mu
  rw [hE, hO, four_add, four_add, four_smul _ _ j hj, four_smul _ _ j hj, four_shift_all j hj, four_shift_all j hj,
    four_par, four_par]
  generalize pw (J m) = c
  generalize pw (2 * j * a m) = s
  generalize four (Ev J h a m) j = e
  generalize four (Od J h a m) j = v
  cases oddN (a m)
  · exact idE c s e v
  · exact idO c s e v

def stp (st : Nat) (k od : Bool) : Nat := cond k (cond od (cond (Nat.beq st 0) 1 2) 2) st

def St (J : Nat → Nat) (a : Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => stp (St J a j m) (beqF (pw (J m)) (pw (2 * j * a m))) (oddN (a m))

theorem lam_kill (J : Nat → Nat) (a : Nat → Nat) (m j : Nat) (hk : beqF (pw (J m)) (pw (2 * j * a m)) = true) :
    lam J a m j = .z := by
  unfold lam; rw [beqF_eq _ _ hk]; exact add_self _

theorem mu_even (a : Nat → Nat) (m j : Nat) (he : oddN (a m) = false) : mu a m j = .z := by
  unfold mu; rw [he]; rfl

theorem inv (J : Nat → Nat) (h : Nat → Bool) (a : Nat → Nat) (j : Nat) (hj : j < 3) :
    ∀ m : Nat, (∀ i, i < m → a i < 6) →
      (Nat.beq (St J a j m) 0 = false → A J h a m j = .z) ∧ (St J a j m = 2 → B J h a m j = .z)
  | 0, _ => ⟨fun h0 => Bool.noConfusion h0, fun h0 => Nat.noConfusion h0⟩
  | m + 1, hw => by
    have ih := inv J h a j hj m (fun i hi => hw i (Nat.lt_succ_of_lt hi))
    have hab := AB_succ J h a m j (hw m (Nat.lt_succ_self m)) hj
    rw [hab.1, hab.2]
    show (Nat.beq (stp (St J a j m) (beqF (pw (J m)) (pw (2 * j * a m))) (oddN (a m))) 0 = false → _) ∧
      (stp (St J a j m) (beqF (pw (J m)) (pw (2 * j * a m))) (oddN (a m)) = 2 → _)
    cases hk : beqF (pw (J m)) (pw (2 * j * a m))
    · show (Nat.beq (St J a j m) 0 = false → _) ∧ (St J a j m = 2 → _)
      refine ⟨fun h1 => by rw [ih.1 h1, mul_z], fun h2 => ?_⟩
      have h1 : Nat.beq (St J a j m) 0 = false := by rw [h2]; rfl
      rw [ih.1 h1, ih.2 h2, mul_z, mul_z]; rfl
    · rw [lam_kill J a m j hk]
      cases ho : oddN (a m)
      · refine ⟨fun _ => rfl, fun _ => ?_⟩
        rw [mu_even a m j ho]; rfl
      · cases hb : Nat.beq (St J a j m) 0
        · refine ⟨fun _ => rfl, fun _ => ?_⟩
          rw [ih.1 hb, mul_z]; rfl
        · refine ⟨fun _ => rfl, fun h2 => ?_⟩
          unfold stp at h2; rw [hb] at h2; exact Nat.noConfusion (Nat.succ.inj h2)

theorem gate6_zero (J : Nat → Nat) (h : Nat → Bool) (a : Nat → Nat) (n : Nat) (hw : ∀ i, i < n → a i < 6)
    (hS : ∀ j, j < 3 → St J a j n = 2) : Lf J n (fun y => h (md 6 (sw a y n))) = .z := by
  have b0 := (inv J h a 0 (by decide) n hw).2 (hS 0 (by decide))
  have b1 := (inv J h a 1 (by decide) n hw).2 (hS 1 (by decide))
  have b2 := (inv J h a 2 (by decide) n hw).2 (hS 2 (by decide))
  have e0 := (four_inj (Ev J h a n) b0 b1 b2).1
  have hc : Lf J n (fun y => h (md 6 (sw a y n))) = G6 J h a n 0 :=
    Lf_congr J n _ _ (fun y => congrArg (fun t => h (md 6 t)) (Nat.zero_add (sw a y n)).symm)
  rw [hc]; exact e0

end LibAccM6Lf

#print axioms LibAccM6Lf.gate6F
#print axioms LibAccM6Lf.G6
#print axioms LibAccM6Lf.six_pos
#print axioms LibAccM6Lf.G6_md
#print axioms LibAccM6Lf.G6_succ
#print axioms LibAccM6Lf.Ev
#print axioms LibAccM6Lf.Od
#print axioms LibAccM6Lf.oddN
#print axioms LibAccM6Lf.parV
#print axioms LibAccM6Lf.EO_w
#print axioms LibAccM6Lf.EO_succ
#print axioms LibAccM6Lf.A
#print axioms LibAccM6Lf.B
#print axioms LibAccM6Lf.lam
#print axioms LibAccM6Lf.mu
#print axioms LibAccM6Lf.four_par
#print axioms LibAccM6Lf.idE
#print axioms LibAccM6Lf.idO
#print axioms LibAccM6Lf.AB_succ
#print axioms LibAccM6Lf.stp
#print axioms LibAccM6Lf.St
#print axioms LibAccM6Lf.lam_kill
#print axioms LibAccM6Lf.mu_even
#print axioms LibAccM6Lf.inv
#print axioms LibAccM6Lf.gate6_zero
