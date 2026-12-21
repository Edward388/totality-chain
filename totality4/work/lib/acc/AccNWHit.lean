/-
  lib/acc/AccNWHit.lean — T46 shared library, P vs NP cell 4 (A3-EW), np_block attack (alpha): the Nisan–Wigderson
  generator as a hitting set. If f has no small AF formula agreeing with it on a counted majority (in the multiplied
  form of AccNWThm), then every AF test D with M·d < 2^N·#{L : D L} accepts some generator output G s; so GAP-UNSAT
  of D is decided by evaluating D on the 2^N generator outputs (N = q·q seed bits, M = q^kk output bits).
    cnt_pos_ex              #{x ∈ l : g x} > 0 ⇒ some x ∈ l with g x
    nw_hit                  the hitting-set theorem
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNWThmDown

namespace LibAccNWHit
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccPrgNextBit LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb
open LibAccNWAvg LibAccNWPiece LibAccNWThm LibAccNWThmDown LibEulerCrit LibFFInst LibZp

theorem cnt_pos_ex (g : List Bool → Bool) (l : List (List Bool)) (h : 0 < cntT g l) : ∃ x, x ∈ l ∧ g x = true := by
  rw [cnt_bridge] at h
  have h' : l.length * 0 < sumS (fun x => bv (g x)) l := (Nat.mul_zero _).symm ▸ h
  match avg_ex (fun x => bv (g x)) 0 l h' with
  | ⟨x, hx, hb⟩ =>
    refine ⟨x, hx, ?_⟩
    cases e : g x with
    | true => rfl
    | false => rw [e] at hb; exact absurd hb (Nat.lt_irrefl 0)

variable (m : Nat)

/-- **The generator hits every dense small test when f is hard.** -/
theorem nw_hit (hp : Prime1 (k m)) (kk d : Nat) (f : List Bool → Bool) (D : AF)
    (hd : (k m + 1) ^ kk * d < 2 ^ ((k m + 1) * (k m + 1)) * cntT (fun L => evA (asgB L) D) (cube ((k m + 1) ^ kk)))
    (hH : ∀ F : AF, szA F ≤ szA (.neg D) + lvA (.neg D) * (5 * 2 ^ (kk - 1)) + 1 →
      2 ^ ((k m + 1) * (k m + 1)) * 2 ^ ((k m + 1) ^ kk) * 2 *
          cntT (fun y => beq' (evA (asgB y) F) (f y)) (cube (k m + 1)) ≤
        2 ^ (k m + 1) * (2 ^ ((k m + 1) * (k m + 1)) * 2 ^ ((k m + 1) ^ kk) + 2 * d)) :
    ∃ s, s ∈ cube ((k m + 1) * (k m + 1)) ∧ evA (asgB (Gn (k m) f kk s)) D = true := by
  cases hc : Nat.decEq (cntT (fun s => evA (asgB (Gn (k m) f kk s)) D) (cube ((k m + 1) * (k m + 1)))) 0 with
  | isTrue h0 =>
    have hgap : 2 ^ ((k m + 1) ^ kk) * cntT (fun s => evA (asgB (Gn (k m) f kk s)) D) (cube ((k m + 1) * (k m + 1))) +
        (k m + 1) ^ kk * d < 2 ^ ((k m + 1) * (k m + 1)) * cntT (fun L => evA (asgB L) D) (cube ((k m + 1) ^ kk)) := by
      rw [h0, Nat.mul_zero, Nat.zero_add]; exact hd
    match nw_recon_down m hp kk d f D hgap with
    | ⟨F, hF, hA⟩ => exact absurd (hH F hF) (Nat.not_le_of_gt hA)
  | isFalse h0 =>
    exact cnt_pos_ex _ _ (Nat.pos_of_ne_zero h0)

end LibAccNWHit

#print axioms LibAccNWHit.cnt_pos_ex
#print axioms LibAccNWHit.nw_hit
