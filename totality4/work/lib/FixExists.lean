/-
  lib/FixExists.lean — T46 shared library, cycle 629 (G401): if the fixed-point sum is nonzero, a fixed point exists.

  Any commutative ring, DecidableEq A:
    fix_or_none   (∀ x ∈ els, τx ≠ x) ∨ (∃ x ∈ els, τx = x)       (list induction, without the axiom of choice)
    fix_exists    Σ_x [τx = x] ≠ 0 ⇒ ∃ x ∈ els, τx = x
    odd_ne0       integer 2c + 1 ≠ 0
    fix_odd       over ℤ, Σ [τx = x] = 2c + 1 ⇒ a fixed point exists  (with InvParity: if another involution has an odd number of fixed points)
  Lean 4 core only, no axioms.
-/
import lib.InvParity

namespace LibFixExists
open DetChain LibRing LibSum LibSemi LibLegSum LibInvParity

variable {R : Type} (K : CRing R) {A : Type} (dec : DecidableEq A) (τ : A → A)

include dec in
theorem fix_or_none : ∀ els : List A, (∀ x, x ∈ els → τ x ≠ x) ∨ (∃ x, x ∈ els ∧ τ x = x)
  | [] => Or.inl (fun _ h => nomatch h)
  | a :: l => by
    cases dec (τ a) a with
    | isTrue h => exact Or.inr ⟨a, List.Mem.head _, h⟩
    | isFalse h =>
      cases fix_or_none l with
      | inl hn => exact Or.inl (fun x hx => by
          cases hx with
          | head => exact h
          | tail _ hx' => exact hn x hx')
      | inr he => obtain ⟨x, hx, e⟩ := he; exact Or.inr ⟨x, List.Mem.tail _ hx, e⟩

theorem fix_exists (els : List A) (h : sum (toSemi K) (fx K dec τ) els ≠ K.zero) : ∃ x, x ∈ els ∧ τ x = x := by
  cases fix_or_none dec τ els with
  | inr he => exact he
  | inl hn =>
    exfalso; apply h
    refine Eq.trans (sum_ext_mem (toSemi K) _ (fun _ => K.zero) _ (fun x hx => by
      unfold fx; rw [@decide_eq_false _ (dec _ _) (hn x hx)]; rfl)) ?_
    exact sum_zero (toSemi K) _

theorem odd_ne0 (c : Int) : 2 * c + 1 ≠ 0 := by
  cases c with
  | ofNat k => intro e; exact Nat.noConfusion (Int.ofNat.inj e)
  | negSucc k =>
    intro e
    have : 2 * Int.negSucc k + 1 = Int.negSucc (2 * k) := by
      show Int.subNatNat 1 (Nat.succ (2 * k + 1)) = Int.negSucc (2 * k)
      unfold Int.subNatNat
      show (match Nat.succ (2 * k + 1) - 1 with | 0 => Int.ofNat (1 - Nat.succ (2 * k + 1)) | Nat.succ k' => Int.negSucc k') = _
      rw [show Nat.succ (2 * k + 1) - 1 = Nat.succ (2 * k) from rfl]
    rw [this] at e; exact Int.noConfusion e

theorem fix_odd (els : List A) (c : Int) (h : sum (toSemi LibInt.intR) (fx LibInt.intR dec τ) els = 2 * c + 1) :
    ∃ x, x ∈ els ∧ τ x = x :=
  fix_exists LibInt.intR dec τ els (fun e => odd_ne0 c (h.symm.trans e))

end LibFixExists

#print axioms LibFixExists.fix_exists
#print axioms LibFixExists.odd_ne0
#print axioms LibFixExists.fix_odd

#print axioms LibFixExists.fix_or_none
