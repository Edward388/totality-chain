/-
  lib/acc/AccNWThmDown.lean — T46 shared library, P vs NP cell 4 (A3-EW), PRG counting side: the Nisan–Wigderson
  reconstruction when the generator outputs are accepted LESS often than uniform words. The negated test .neg D
  turns this into the gap of AccNWThm.nw_recon (counts of g and of its negation add up to the cube size), at the
  cost of one gate.
    cnt_neg        #{x : ¬g x} + #{x : g x} = 2^M
    gap_flip       A + M·d < B, X + B = S = Y + A ⇒ X + M·d < Y
    nw_recon_down  2^M·#{s : D(G s)} + M·d < 2^N·#{L : D L} ⇒ ∃ F, szA F ≤ |D| + 1 + leaves(D)·5·2^(kk−1) + 1 ∧ (same agreement)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNWThm

namespace LibAccNWThmDown
open Found.Pnp815 LibAccEwAF2 LibAccPrgNextBit LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb
open LibAccAFSubst LibAccNWPiece LibAccNWThm LibEulerCrit LibFFInst LibZp

theorem bv_not (b : Bool) : bv (!b) + bv b = 1 := by cases b <;> rfl

theorem cnt_neg_l {A : Type} (g : A → Bool) : ∀ l : List A, sumS (fun x => bv (!g x)) l + sumS (fun x => bv (g x)) l = l.length
  | [] => rfl
  | a :: l => by
    show (bv (!g a) + sumS (fun x => bv (!g x)) l) + (bv (g a) + sumS (fun x => bv (g x)) l) = l.length + 1
    have ih := cnt_neg_l g l
    have hb := bv_not (g a)
    generalize sumS (fun x => bv (!g x)) l = P at ih ⊢
    generalize sumS (fun x => bv (g x)) l = Q at ih ⊢
    generalize bv (!g a) = u at hb ⊢
    generalize bv (g a) = v at hb ⊢
    rw [← ih, ← hb]; lib_nat

theorem cnt_neg (g : List Bool → Bool) (M : Nat) : cntT (fun x => !g x) (cube M) + cntT g (cube M) = 2 ^ M := by
  rw [cnt_bridge, cnt_bridge, cnt_neg_l, LibAccEwAvg.len_cube]

theorem gap_flip (A B X Y S e : Nat) (h : A + e < B) (hX : X + B = S) (hY : Y + A = S) : X + e < Y := by
  have h1 : X + e + A < X + B := by
    have h2 : X + (A + e) < X + B := Nat.add_lt_add_left h X
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by lib_nat)) h2
  rw [hX, ← hY] at h1
  exact Nat.lt_of_add_lt_add_right h1

variable (m : Nat)

/-- **The reconstruction when the generator is accepted less often.** -/
theorem nw_recon_down (hp : Prime1 (k m)) (kk d : Nat) (f : List Bool → Bool) (D : AF)
    (hgap : 2 ^ ((k m + 1) ^ kk) * cntT (fun s => evA (asgB (Gn (k m) f kk s)) D) (cube ((k m + 1) * (k m + 1))) +
      (k m + 1) ^ kk * d < 2 ^ ((k m + 1) * (k m + 1)) * cntT (fun L => evA (asgB L) D) (cube ((k m + 1) ^ kk))) :
    ∃ F : AF, szA F ≤ szA (.neg D) + lvA (.neg D) * (5 * 2 ^ (kk - 1)) + 1 ∧
      2 ^ (k m + 1) * (2 ^ ((k m + 1) * (k m + 1)) * 2 ^ ((k m + 1) ^ kk) + 2 * d) <
        2 ^ ((k m + 1) * (k m + 1)) * 2 ^ ((k m + 1) ^ kk) * 2 *
          cntT (fun y => beq' (evA (asgB y) F) (f y)) (cube (k m + 1)) := by
  refine nw_recon m hp kk d f (.neg D) ?_
  have e1 := cnt_neg (fun L => evA (asgB L) D) ((k m + 1) ^ kk)
  have e2 := cnt_neg (fun s => evA (asgB (Gn (k m) f kk s)) D) ((k m + 1) * (k m + 1))
  show 2 ^ ((k m + 1) * (k m + 1)) * cntT (fun L => !evA (asgB L) D) (cube ((k m + 1) ^ kk)) + (k m + 1) ^ kk * d <
      2 ^ ((k m + 1) ^ kk) * cntT (fun s => !evA (asgB (Gn (k m) f kk s)) D) (cube ((k m + 1) * (k m + 1)))
  generalize 2 ^ ((k m + 1) * (k m + 1)) = PN at e2 hgap ⊢
  generalize 2 ^ ((k m + 1) ^ kk) = PM at e1 hgap ⊢
  generalize cntT (fun L => !evA (asgB L) D) (cube ((k m + 1) ^ kk)) = a' at e1 ⊢
  generalize cntT (fun L => evA (asgB L) D) (cube ((k m + 1) ^ kk)) = a at e1 hgap
  generalize cntT (fun s => !evA (asgB (Gn (k m) f kk s)) D) (cube ((k m + 1) * (k m + 1))) = b' at e2 ⊢
  generalize cntT (fun s => evA (asgB (Gn (k m) f kk s)) D) (cube ((k m + 1) * (k m + 1))) = b at e2 hgap
  refine gap_flip (PM * b) (PN * a) (PN * a') (PM * b') (PN * PM) _ hgap ?_ ?_
  · rw [← Nat.left_distrib, e1]
  · rw [← Nat.left_distrib, e2, Nat.mul_comm]

end LibAccNWThmDown

#print axioms LibAccNWThmDown.bv_not
#print axioms LibAccNWThmDown.cnt_neg_l
#print axioms LibAccNWThmDown.cnt_neg
#print axioms LibAccNWThmDown.gap_flip
#print axioms LibAccNWThmDown.nw_recon_down
