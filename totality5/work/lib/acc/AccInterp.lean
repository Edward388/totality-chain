/-
  lib/acc/AccInterp.lean — T46 shared library, P vs NP cell 5' (round 1006, W66small ladder TB4).
  **Bounded fan-in gives bounded degree.** A function of the cube point that depends only on the coordinates j < n
  with S j = true, at most s of them (cntS), is the evaluation of a cube element (AccCube1) of degree at most s
  (interp; induction on n, splitting f into its restrictions with p n = false and p n = true, the element
  (P0, P1 - P0)). A sum in any commutative ring of r such functions (the gate outputs of a circuit whose gates read at
  most s inputs) is the evaluation of one element of degree at most s (sum_interp). With AccWeakOr this turns a
  bounded fan-in circuit into a low-degree weak representation. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccWeakOr
namespace LibAccInterp
set_option autoImplicit false
open DetChain
open LibAccSqZero (Sq sqR)
open LibAccCube1 (sq1R ev)
open LibAccTopDeg (degLe)
variable {R : Type}

/-- Number of j < n with S j = true. -/
def cntS (S : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => cntS S n + cond (S n) 1 0

def setAt (p : Nat → Bool) (n : Nat) (b : Bool) : Nat → Bool := fun j => cond (Nat.beq j n) b (p j)

theorem setAt_lt (p : Nat → Bool) (n : Nat) (b : Bool) (j : Nat) (hj : j < n) : setAt p n b j = p j := by
  show cond (Nat.beq j n) b (p j) = p j
  rw [LibAccCube1.beq_lt j n hj]; rfl

theorem setAt_self (p : Nat → Bool) (n j : Nat) : p j = setAt p n (p n) j := by
  show p j = cond (Nat.beq j n) (p n) (p j)
  cases e : Nat.beq j n
  · rfl
  · rw [Nat.eq_of_beq_eq_true e]; rfl

/-- **Interpolation with a degree bound.** A function of the cube point that depends only on the coordinates j < n
    with S j = true, of which there are at most s, is the evaluation of a cube element of degree at most s. -/
theorem interp (K : CRing R) (S : Nat → Bool) : ∀ n s (f : (Nat → Bool) → R), cntS S n ≤ s →
    (∀ p q, (∀ j, j < n → S j = true → p j = q j) → f p = f q) →
    ∃ P : Sq R n, degLe K n P s ∧ ∀ p, ev K n P p = f p
  | 0, s, f, _, hf => ⟨f (fun _ => false), trivial, fun p => hf _ _ (fun j hj _ => absurd hj (Nat.not_lt_zero j))⟩
  | n + 1, s, f, hc, hf => by
    have hf0 : ∀ b, ∀ p q, (∀ j, j < n → S j = true → p j = q j) → f (setAt p n b) = f (setAt q n b) :=
      fun b p q h => hf _ _ (fun j hj hs => by
        show cond (Nat.beq j n) b (p j) = cond (Nat.beq j n) b (q j)
        cases e : Nat.beq j n
        · exact h j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) (fun q => by rw [q, LibMod.beq_self] at e; exact Bool.noConfusion e)) hs
        · rfl)
    have hsplit : ∀ p, f p = f (setAt p n (p n)) := fun p => hf _ _ (fun j _ _ => setAt_self p n j)
    cases hS : S n
    · have hc' : cntS S n ≤ s := by
        have e : cntS S (n + 1) = cntS S n + cond (S n) 1 0 := rfl
        rw [hS] at e; rw [e] at hc; exact hc
      obtain ⟨P, hP, hev⟩ := interp K S n s (fun p => f (setAt p n false)) hc' (hf0 false)
      refine ⟨(P, (sqR K n).zero), ⟨hP, ?_⟩, fun p => ?_⟩
      · cases s with
        | zero => rfl
        | succ s => exact LibAccTopDeg.degLe_zero K n s
      · show K.add (ev K n P p) (cond (p n) (ev K n (sqR K n).zero p) K.zero) = f p
        rw [← LibAccTopDeg.zero_eq, LibAccCube1.ev_zero, hev p]
        have e : f (setAt p n false) = f p := by
          rw [hsplit p]
          exact hf _ _ (fun j hj hs => by
            show cond (Nat.beq j n) false (p j) = cond (Nat.beq j n) (p n) (p j)
            cases e : Nat.beq j n
            · rfl
            · rw [Nat.eq_of_beq_eq_true e] at hs; rw [hS] at hs; exact Bool.noConfusion hs)
        rw [e]; cases p n <;> (show K.add (f p) K.zero = f p; lib_ring)
    · match s, hc with
      | 0, hc =>
        exfalso
        have e : cntS S (n + 1) = cntS S n + cond (S n) 1 0 := rfl
        rw [hS] at e; rw [e] at hc; exact Nat.not_succ_le_zero _ hc
      | s + 1, hc =>
        have hc' : cntS S n ≤ s := by
          have e : cntS S (n + 1) = cntS S n + cond (S n) 1 0 := rfl
          rw [hS] at e; rw [e] at hc; exact Nat.le_of_succ_le_succ hc
        obtain ⟨P0, hP0, hev0⟩ := interp K S n s (fun p => f (setAt p n false)) hc' (hf0 false)
        obtain ⟨P1, hP1, hev1⟩ := interp K S n s (fun p => f (setAt p n true)) hc' (hf0 true)
        refine ⟨(P0, (sqR K n).add P1 ((sqR K n).neg P0)),
          ⟨LibAccTopDeg.degLe_mono K n P0 s (s + 1) hP0 (Nat.le_succ s),
           LibAccTopDeg.degLe_add K n _ _ s hP1 (LibAccALMTop.degLe_neg K n P0 s hP0)⟩, fun p => ?_⟩
        show K.add (ev K n P0 p) (cond (p n) (ev K n ((sqR K n).add P1 ((sqR K n).neg P0)) p) K.zero) = f p
        rw [← LibAccTopDeg.add_eq, ← LibAccALMTop.neg_eq, LibAccCube1.ev_add, LibAccALMSol.ev_neg, hev0 p, hev1 p, hsplit p]
        cases p n
        · show K.add (f (setAt p n false)) K.zero = f (setAt p n false); lib_ring
        · show K.add (f (setAt p n false)) (K.add (f (setAt p n true)) (K.neg (f (setAt p n false)))) = f (setAt p n true)
          lib_ring

/-- Sum in the ring K of F 0 p, ..., F (r-1) p. -/
def ksum (K : CRing R) (F : Nat → (Nat → Bool) → R) (p : Nat → Bool) : Nat → R
  | 0 => K.zero
  | r + 1 => K.add (ksum K F p r) (F r p)

/-- **A sum of r functions, each depending on at most s coordinates (gates of fan-in at most s), is the evaluation of
    a cube element of degree at most s.** -/
theorem sum_interp (K : CRing R) (S : Nat → Nat → Bool) (F : Nat → (Nat → Bool) → R) (n s : Nat)
    (hc : ∀ i, cntS (S i) n ≤ s) (hf : ∀ i p q, (∀ j, j < n → S i j = true → p j = q j) → F i p = F i q) :
    ∀ r, ∃ P : Sq R n, degLe K n P s ∧ ∀ p, ev K n P p = ksum K F p r
  | 0 => ⟨(sqR K n).zero, LibAccTopDeg.degLe_zero K n s, fun p => by
      rw [← LibAccTopDeg.zero_eq, LibAccCube1.ev_zero]; rfl⟩
  | r + 1 => by
    obtain ⟨P, hP, hev⟩ := sum_interp K S F n s hc hf r
    obtain ⟨Q, hQ, hevQ⟩ := interp K (S r) n s (F r) (hc r) (hf r)
    refine ⟨(sqR K n).add P Q, LibAccTopDeg.degLe_add K n P Q s hP hQ, fun p => ?_⟩
    rw [← LibAccTopDeg.add_eq, LibAccCube1.ev_add, hev p, hevQ p]; rfl

end LibAccInterp

#print axioms LibAccInterp.cntS
#print axioms LibAccInterp.setAt
#print axioms LibAccInterp.setAt_lt
#print axioms LibAccInterp.setAt_self
#print axioms LibAccInterp.interp
#print axioms LibAccInterp.ksum
#print axioms LibAccInterp.sum_interp
