/-
  lib/acc/AccLinSpan.lean — T46 shared library, P vs NP cell 5' (round 1083, forced values of spanned forms).
  Evaluating a form at a 0/1 point is linear in the form (lin_add, lin_smul, lin_zero, lin_congr'), so it commutes with
  linear combinations (lcE, lin_lc); hence a form in the span of B takes at every point the same combination of the
  values of B (forced). This is the exact form of the dependent-gate obstruction W63e3': once the B-equations are
  solved, the value of every spanned form is fixed by the B-targets.
    lcE (definition); lin_add, lin_smul, lin_zero, lin_congr', lin_lc, forced
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairOff
namespace LibAccLinSpan
set_option autoImplicit false
open DetChain
open LibAccALMSol (linEv)
open LibAccVecSp (lcF InSp inSp_lcF)
open LibAccPairOff (lin_agree)

variable {R : Type} (K : CRing R)

theorem lin_add (c d : Nat → R) (p : Nat → Bool) : ∀ n,
    linEv K (fun j => K.add (c j) (d j)) p n = K.add (linEv K c p n) (linEv K d p n)
  | 0 => by show K.zero = K.add K.zero K.zero; lib_ring
  | n + 1 => by
    show K.add (linEv K (fun j => K.add (c j) (d j)) p n) (cond (p n) (K.add (c n) (d n)) K.zero) =
      K.add (K.add (linEv K c p n) (cond (p n) (c n) K.zero)) (K.add (linEv K d p n) (cond (p n) (d n) K.zero))
    rw [lin_add c d p n]
    cases p n
    · show K.add (K.add (linEv K c p n) (linEv K d p n)) K.zero =
        K.add (K.add (linEv K c p n) K.zero) (K.add (linEv K d p n) K.zero)
      lib_ring
    · show K.add (K.add (linEv K c p n) (linEv K d p n)) (K.add (c n) (d n)) =
        K.add (K.add (linEv K c p n) (c n)) (K.add (linEv K d p n) (d n))
      lib_ring

theorem lin_smul (α : R) (c : Nat → R) (p : Nat → Bool) : ∀ n,
    linEv K (fun j => K.mul α (c j)) p n = K.mul α (linEv K c p n)
  | 0 => by show K.zero = K.mul α K.zero; lib_ring
  | n + 1 => by
    show K.add (linEv K (fun j => K.mul α (c j)) p n) (cond (p n) (K.mul α (c n)) K.zero) =
      K.mul α (K.add (linEv K c p n) (cond (p n) (c n) K.zero))
    rw [lin_smul α c p n]
    cases p n
    · show K.add (K.mul α (linEv K c p n)) K.zero = K.mul α (K.add (linEv K c p n) K.zero)
      lib_ring
    · show K.add (K.mul α (linEv K c p n)) (K.mul α (c n)) = K.mul α (K.add (linEv K c p n) (c n))
      lib_ring

theorem lin_zero (p : Nat → Bool) : ∀ n, linEv K (fun _ => K.zero) p n = K.zero
  | 0 => rfl
  | n + 1 => by
    show K.add (linEv K (fun _ => K.zero) p n) (cond (p n) K.zero K.zero) = K.zero
    rw [lin_zero p n]; cases p n <;> exact LibAccPairSol.add_zero_r K K.zero

theorem lin_congr' (c d : Nat → R) (p : Nat → Bool) : ∀ n, (∀ j, j < n → c j = d j) → linEv K c p n = linEv K d p n
  | 0, _ => rfl
  | n + 1, h => by
    show K.add (linEv K c p n) (cond (p n) (c n) K.zero) = K.add (linEv K d p n) (cond (p n) (d n) K.zero)
    rw [lin_congr' c d p n (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

/-- the same combination of the values of the forms. -/
def lcE (p : Nat → Bool) (n : Nat) : List (Nat → R) → (Nat → R) → R
  | [], _ => K.zero
  | v :: L, a => K.add (K.mul (a 0) (linEv K v p n)) (lcE p n L (fun i => a (i + 1)))

/-- **Evaluation commutes with linear combinations.** -/
theorem lin_lc (p : Nat → Bool) (n : Nat) : ∀ (L : List (Nat → R)) (a : Nat → R),
    linEv K (lcF K L a) p n = lcE K p n L a
  | [], _ => lin_zero K p n
  | v :: L, a => by
    show linEv K (fun j => K.add (K.mul (a 0) (v j)) (lcF K L (fun i => a (i + 1)) j)) p n = _
    rw [lin_add, lin_smul, lin_lc p n L (fun i => a (i + 1))]
    rfl

/-- **Forced values (the W63e3' obstruction, exact form).** A form in the span of B (on [0, N)) takes, at every
    point, the same combination of the values of B: so once p solves the B-equations, the value of every spanned form
    is fixed by the B-targets. -/
theorem forced (N : Nat) (B : List (Nat → R)) (u : Nat → R) (hu : InSp K N B u) :
    ∃ a : Nat → R, ∀ p : Nat → Bool, linEv K u p N = lcE K p N B a :=
  match inSp_lcF K N B u hu with
  | ⟨a, ha⟩ => ⟨a, fun p => by rw [lin_congr' K u (lcF K B a) p N ha, lin_lc]⟩

end LibAccLinSpan

#print axioms LibAccLinSpan.lin_add
#print axioms LibAccLinSpan.lin_smul
#print axioms LibAccLinSpan.lin_zero
#print axioms LibAccLinSpan.lin_congr'
#print axioms LibAccLinSpan.lin_lc
#print axioms LibAccLinSpan.forced
