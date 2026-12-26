/-
  lib/acc/AccForcedPick.lean — T46 shared library, P vs NP cell 5' (round 1089, picking targets for dependent gates).
  Once a point meets the targets t of B, every combination of B-values equals the same combination of targets
  (lcT, nthF_cons, lcE_t). With forced (AccLinSpan) and yu_sol: if B is independent with Yu's condition and spans all
  gate forms u_g, and some target vector t puts every gate's forced combination in its allowed set A g, then a single
  0/1 point puts every gate at an allowed value (pick_sol). This handles dependent large gates (W63e3') whenever such
  a t exists; the existence of t is a finite search over F_3^(m+1).
    lcT (definition); nthF_cons, lcE_t, pick_sol
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLinSpan
namespace LibAccForcedPick
set_option autoImplicit false
open DetChain
open LibMod (ZN znR)
open LibAccALMSol (linEv)
open LibAccEch2 (Indep)
open LibAccMS (MS)
open LibAccTower (fld3)
open LibAccVecSp (InSp)
open LibAccYuSol (nthF yu_sol)
open LibAccLinSpan (lcE forced)

variable {R : Type} (K : CRing R)

/-- the combination sum_i a_i t_i of targets. -/
def lcT : List (Nat → R) → (Nat → R) → (Nat → R) → R
  | [], _, _ => K.zero
  | _ :: L, a, t => K.add (K.mul (a 0) (t 0)) (lcT L (fun i => a (i + 1)) (fun i => t (i + 1)))

theorem nthF_cons (v : Nat → R) (L : List (Nat → R)) (j : Nat) : nthF K (v :: L) (j + 1) = nthF K L j := rfl

/-- once p meets the targets of B, a combination of B-values is the same combination of targets. -/
theorem lcE_t (p : Nat → Bool) (N : Nat) : ∀ (B : List (Nat → R)) (a t : Nat → R),
    (∀ j, j < B.length → linEv K (nthF K B j) p N = t j) → lcE K p N B a = lcT K B a t
  | [], _, _, _ => rfl
  | v :: B, a, t, h => by
    show K.add (K.mul (a 0) (linEv K v p N)) (lcE K p N B (fun i => a (i + 1))) =
      K.add (K.mul (a 0) (t 0)) (lcT K B (fun i => a (i + 1)) (fun i => t (i + 1)))
    have h0 : linEv K v p N = t 0 := h 0 (Nat.succ_pos _)
    rw [h0, lcE_t p N B (fun i => a (i + 1)) (fun i => t (i + 1))
      (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))]

/-- **Picking targets for dependent gates.** Let B (independent, Yu's condition) span every gate form u_g. If some
    target vector t makes every gate's forced combination allowed (A g), then one 0/1 point puts B on t and every gate
    u_g at an allowed value. -/
theorem pick_sol (N m : Nat) (B : List (Nat → ZN 2)) (hl : B.length = m + 1) (hi : Indep (znR 2) N B)
    (hm : MS fld3 N (fun i => 4 * i - 2) B) (G : Nat) (u : Nat → Nat → ZN 2) (A : Nat → ZN 2 → Prop)
    (hu : ∀ g, g < G → InSp (znR 2) N B (u g))
    (hpick : ∃ t : Nat → ZN 2, ∀ g, g < G → ∀ a : Nat → ZN 2,
      (∀ p : Nat → Bool, linEv (znR 2) (u g) p N = lcE (znR 2) p N B a) → A g (lcT (znR 2) B a t)) :
    ∃ p : Nat → Bool, ∀ g, g < G → A g (linEv (znR 2) (u g) p N) :=
  match hpick with
  | ⟨t, ht⟩ =>
    match yu_sol N m B hl hi hm t with
    | ⟨p, hp⟩ => ⟨p, fun g hg =>
        match forced (znR 2) N B (u g) (hu g hg) with
        | ⟨a, ha⟩ => by
          rw [ha p, lcE_t (znR 2) p N B a t (fun j hj => hp j (by rw [← hl]; exact hj))]
          exact ht g hg a ha⟩

end LibAccForcedPick

#print axioms LibAccForcedPick.nthF_cons
#print axioms LibAccForcedPick.lcE_t
#print axioms LibAccForcedPick.pick_sol
