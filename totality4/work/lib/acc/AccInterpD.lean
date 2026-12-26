/-
  lib/acc/AccInterpD.lean — T46 shared library, P vs NP cell 5' (round 1009, W66small ladder TB5b-1).
  Two tools for the Tardos-Barrington ladder. (1) Sign patterns: Eps j e (e < 2^j) lists every pattern of j bits
  (Eps_onto; bits >= j are false, Eps_high). (2) Explicit interpolation interpD n f = (interpD f|_{p n = false},
  interpD f|_{p n = true} - interpD f|_{p n = false}): it evaluates to f (interpD_ev), respects pointwise equality
  (interpD_congr), and has degree <= s when f depends only on at most s coordinates (interpD_deg; when f ignores p n
  the second half is x - x = 0). Being a definition rather than an existence statement, it can be indexed by the
  sign pattern without any choice principle. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTBStep
namespace LibAccInterpD
set_option autoImplicit false
open DetChain
open LibAccSqZero (Sq sqR)
open LibAccCube1 (sq1R ev)
open LibAccTopDeg (degLe)

open LibAccInterp (setAt setAt_lt)
open LibAccFanin1 (blt_t blt_f)

/-- The e-th sign pattern on j bits: e < 2^j lists every pattern (bits >= j are false). -/
def Eps : Nat → Nat → Nat → Bool
  | 0, _ => fun _ => false
  | j + 1, e => cond (Nat.blt e (2 ^ j)) (Eps j e) (setAt (Eps j (e - 2 ^ j)) j true)

theorem Eps_high : ∀ j e i, j ≤ i → Eps j e i = false
  | 0, _, _, _ => rfl
  | j + 1, e, i, h => by
    show cond (Nat.blt e (2 ^ j)) (Eps j e) (setAt (Eps j (e - 2 ^ j)) j true) i = false
    cases Nat.blt e (2 ^ j)
    · show cond (Nat.beq i j) true (Eps j (e - 2 ^ j) i) = false
      rw [LibAccSig3NLogN.beq_false_of_ne _ _ (fun q => by rw [q] at h; exact Nat.not_succ_le_self j h)]
      exact Eps_high j _ i (Nat.le_of_succ_le h)
    · exact Eps_high j e i (Nat.le_of_succ_le h)

theorem pow_pos2 : ∀ j, 0 < 2 ^ j
  | 0 => Nat.zero_lt_one
  | j + 1 => Nat.mul_pos (pow_pos2 j) (Nat.succ_pos 1)

/-- **Every pattern on j bits is listed.** -/
theorem Eps_onto : ∀ j (ε : Nat → Bool), ∃ e, e < 2 ^ j ∧ ∀ i, i < j → Eps j e i = ε i
  | 0, _ => ⟨0, pow_pos2 0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | j + 1, ε => by
    obtain ⟨e, he, hq⟩ := Eps_onto j ε
    have hp : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by
      show 2 ^ j * 2 = 2 ^ j + 2 ^ j
      generalize 2 ^ j = u; lib_nat
    cases hε : ε j
    · refine ⟨e, ?_, fun i hi => ?_⟩
      · rw [hp]; exact Nat.lt_of_lt_of_le he (Nat.le_add_right _ _)
      · show cond (Nat.blt e (2 ^ j)) (Eps j e) (setAt (Eps j (e - 2 ^ j)) j true) i = ε i
        rw [blt_t he]
        match Nat.lt_or_ge i j with
        | .inl hl => exact hq i hl
        | .inr hg =>
          have e2 : i = j := Nat.le_antisymm (Nat.le_of_lt_succ hi) hg
          rw [e2, hε]; exact Eps_high j e j (Nat.le_refl j)
    · refine ⟨e + 2 ^ j, ?_, fun i hi => ?_⟩
      · rw [hp]; exact Nat.add_lt_add_right he _
      · show cond (Nat.blt (e + 2 ^ j) (2 ^ j)) (Eps j (e + 2 ^ j)) (setAt (Eps j (e + 2 ^ j - 2 ^ j)) j true) i = ε i
        rw [blt_f (Nat.le_add_left _ _), show e + 2 ^ j - 2 ^ j = e from by rw [Nat.add_comm]; exact LibAccW65Sum.add_sub_l _ _]
        show cond (Nat.beq i j) true (Eps j e i) = ε i
        match Nat.lt_or_ge i j with
        | .inl hl =>
          rw [LibAccSig3NLogN.beq_false_of_ne _ _ (fun q => by rw [q] at hl; exact Nat.lt_irrefl j hl)]
          exact hq i hl
        | .inr hg =>
          have e2 : i = j := Nat.le_antisymm (Nat.le_of_lt_succ hi) hg
          rw [e2, LibMod.beq_self, hε]; rfl

open LibAccInterp (cntS)

variable {R : Type}

/-- Explicit interpolation: interpD n f = (interpD (f with p n = false), interpD (f with p n = true) - that). -/
def interpD (K : CRing R) : (n : Nat) → ((Nat → Bool) → R) → Sq R n
  | 0, f => f (fun _ => false)
  | n + 1, f => (interpD K n (fun p => f (setAt p n false)),
      (sqR K n).add (interpD K n (fun p => f (setAt p n true))) ((sqR K n).neg (interpD K n (fun p => f (setAt p n false)))))

theorem interpD_congr (K : CRing R) : ∀ n (f g : (Nat → Bool) → R), (∀ p, f p = g p) → interpD K n f = interpD K n g
  | 0, f, g, h => h _
  | n + 1, f, g, h => by
    show (interpD K n (fun p => f (setAt p n false)), (sqR K n).add (interpD K n (fun p => f (setAt p n true)))
        ((sqR K n).neg (interpD K n (fun p => f (setAt p n false)))))
      = (interpD K n (fun p => g (setAt p n false)), (sqR K n).add (interpD K n (fun p => g (setAt p n true)))
        ((sqR K n).neg (interpD K n (fun p => g (setAt p n false)))))
    rw [interpD_congr K n (fun p => f (setAt p n false)) (fun p => g (setAt p n false)) (fun p => h _),
      interpD_congr K n (fun p => f (setAt p n true)) (fun p => g (setAt p n true)) (fun p => h _)]

theorem interpD_ev (K : CRing R) : ∀ n (f : (Nat → Bool) → R), (∀ p q, (∀ j, j < n → p j = q j) → f p = f q) →
    ∀ p, ev K n (interpD K n f) p = f p
  | 0, f, hf, p => hf _ _ (fun j hj => absurd hj (Nat.not_lt_zero j))
  | n + 1, f, hf, p => by
    have h0 : ∀ b, ∀ p q, (∀ j, j < n → p j = q j) → f (setAt p n b) = f (setAt q n b) := fun b p q h => hf _ _ (fun j hj => by
      show cond (Nat.beq j n) b (p j) = cond (Nat.beq j n) b (q j)
      cases e : Nat.beq j n
      · exact h j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) (fun q => by rw [q, LibMod.beq_self] at e; exact Bool.noConfusion e))
      · rfl)
    show K.add (ev K n (interpD K n (fun p => f (setAt p n false))) p)
      (cond (p n) (ev K n ((sqR K n).add (interpD K n (fun p => f (setAt p n true)))
        ((sqR K n).neg (interpD K n (fun p => f (setAt p n false))))) p) K.zero) = f p
    rw [← LibAccTopDeg.add_eq, ← LibAccALMTop.neg_eq, LibAccCube1.ev_add, LibAccALMSol.ev_neg,
      interpD_ev K n _ (h0 false) p, interpD_ev K n _ (h0 true) p]
    have hs : f p = f (setAt p n (p n)) := hf _ _ (fun j _ => LibAccInterp.setAt_self p n j)
    rw [hs]
    cases p n
    · show K.add (f (setAt p n false)) K.zero = f (setAt p n false); lib_ring
    · show K.add (f (setAt p n false)) (K.add (f (setAt p n true)) (K.neg (f (setAt p n false)))) = f (setAt p n true)
      lib_ring

theorem interpD_deg (K : CRing R) (S : Nat → Bool) : ∀ n s (f : (Nat → Bool) → R), cntS S n ≤ s →
    (∀ p q, (∀ j, j < n → S j = true → p j = q j) → f p = f q) → degLe K n (interpD K n f) s
  | 0, _, _, _, _ => trivial
  | n + 1, s, f, hc, hf => by
    have h0 : ∀ b, ∀ p q, (∀ j, j < n → S j = true → p j = q j) → f (setAt p n b) = f (setAt q n b) :=
      fun b p q h => hf _ _ (fun j hj hs => by
        show cond (Nat.beq j n) b (p j) = cond (Nat.beq j n) b (q j)
        cases e : Nat.beq j n
        · exact h j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) (fun q => by rw [q, LibMod.beq_self] at e; exact Bool.noConfusion e)) hs
        · rfl)
    have e : cntS S (n + 1) = cntS S n + cond (S n) 1 0 := rfl
    cases hS : S n
    · rw [hS] at e; rw [e] at hc
      have hc' : cntS S n ≤ s := hc
      have same : interpD K n (fun p => f (setAt p n true)) = interpD K n (fun p => f (setAt p n false)) :=
        interpD_congr K n _ _ (fun p => hf _ _ (fun j hj hs => by
          show cond (Nat.beq j n) true (p j) = cond (Nat.beq j n) false (p j)
          cases e2 : Nat.beq j n
          · rfl
          · rw [Nat.eq_of_beq_eq_true e2, hS] at hs; exact Bool.noConfusion hs))
      have z : (sqR K n).add (interpD K n (fun p => f (setAt p n true))) ((sqR K n).neg (interpD K n (fun p => f (setAt p n false))))
          = (sqR K n).zero := by rw [same]; exact (sqR K n).add_neg _
      refine ⟨interpD_deg K S n s _ hc' (h0 false), ?_⟩
      cases s with
      | zero => exact z
      | succ d =>
        show degLe K n ((sqR K n).add (interpD K n (fun p => f (setAt p n true))) ((sqR K n).neg (interpD K n (fun p => f (setAt p n false))))) d
        rw [z]; exact LibAccTopDeg.degLe_zero K n d
    · rw [hS] at e; rw [e] at hc
      match s, hc with
      | 0, hc => exact absurd hc (Nat.not_succ_le_zero _)
      | d + 1, hc =>
        have hc' : cntS S n ≤ d := Nat.le_of_succ_le_succ hc
        exact ⟨LibAccTopDeg.degLe_mono K n _ d (d + 1) (interpD_deg K S n d _ hc' (h0 false)) (Nat.le_succ d),
          LibAccTopDeg.degLe_add K n _ _ d (interpD_deg K S n d _ hc' (h0 true))
            (LibAccALMTop.degLe_neg K n _ d (interpD_deg K S n d _ hc' (h0 false)))⟩

end LibAccInterpD

#print axioms LibAccInterpD.Eps
#print axioms LibAccInterpD.Eps_high
#print axioms LibAccInterpD.pow_pos2
#print axioms LibAccInterpD.Eps_onto
#print axioms LibAccInterpD.interpD
#print axioms LibAccInterpD.interpD_congr
#print axioms LibAccInterpD.interpD_ev
#print axioms LibAccInterpD.interpD_deg
