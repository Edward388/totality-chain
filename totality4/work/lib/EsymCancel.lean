/-
  lib/EsymCancel.lean — T46 shared library: a common block can be cancelled from root lists with the same
  elementary symmetric sums (the generating polynomial of a list has constant term 1, so it is invertible).
    cv_cancel        c 0 = 1 and f * c = g * c (Cauchy product, all degrees) ⇒ f = g in every degree
    ee_cancel_right  e_k(A ++ C) = e_k(B ++ C) for all k ⇒ e_k(A) = e_k(B) for all k
    ee_cancel_left   e_k(C ++ A) = e_k(C ++ B) for all k ⇒ e_k(A) = e_k(B) for all k
  This is the "subtraction" step for virtual decompositions such as Sym^m tensor Sym^n.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymProdAlg
import lib.EsymApp
import lib.CvAlg
import lib.TraceDet

namespace LibEsymCancel
open DetChain LibRing LibNewton LibEsymPieri LibEsymProdAlg

section
variable {V : Type} (K : CRing V)

theorem le_succ_cases {i k : Nat} (h : i ≤ k + 1) : i ≤ k ∨ i = k + 1 := by
  match Nat.le.dest h with
  | ⟨0, hn⟩ => exact Or.inr hn
  | ⟨n + 1, hn⟩ => exact Or.inl (Nat.le.intro (Nat.succ.inj hn : i + n = k))

theorem le_succ' {i k : Nat} (h : i ≤ k) : i ≤ k + 1 := Nat.le.step h

/-- **Cancellation of a factor with constant term 1.** -/
theorem cv_cancel (c f g : Nat → V) (hc : c 0 = K.one) (h : ∀ k, cv K f c k = cv K g c k) :
    ∀ k i, i ≤ k → f i = g i
  | 0, i, hi => by
    have hi0 : i = 0 := match Nat.le.dest hi with
      | ⟨0, hn⟩ => hn
      | ⟨n + 1, hn⟩ => Nat.noConfusion hn
    rw [hi0]
    have h0 : K.mul (f 0) (c 0) = K.mul (g 0) (c 0) := h 0
    rw [hc] at h0
    rw [show f 0 = K.mul (f 0) K.one from by lib_ring, h0]; lib_ring
  | k + 1, i, hi => by
    have ih := cv_cancel c f g hc h k
    cases le_succ_cases hi with
    | inl h' => exact ih i h'
    | inr h' =>
      rw [h']
      have e1 : cv K c f (k + 1) = cv K c g (k + 1) := by
        rw [← LibCvAlg.cv_comm K (k + 1) f c, ← LibCvAlg.cv_comm K (k + 1) g c]; exact h (k + 1)
      have e2 : K.add (K.mul (c 0) (f (k + 1))) (cv K (fun j => c (j + 1)) f k)
          = K.add (K.mul (c 0) (g (k + 1))) (cv K (fun j => c (j + 1)) g k) := e1
      have e3 : cv K (fun j => c (j + 1)) f k = cv K (fun j => c (j + 1)) g k :=
        LibTraceDet.cv_congr_le K k _ _ f g (fun _ _ => rfl) ih
      rw [e3, hc] at e2
      have e4 : f (k + 1) = K.add (K.add (K.mul K.one (f (k + 1))) (cv K (fun j => c (j + 1)) g k))
          (K.neg (cv K (fun j => c (j + 1)) g k)) := by lib_ring
      rw [e4, e2]; lib_ring

theorem esym_zero' : ∀ L : List V, esym K L 0 = K.one
  | [] => rfl
  | _ :: _ => rfl

/-- **Cancel a common block on the right.** -/
theorem ee_cancel_right (A B C : List V) (h : ee K (A ++ C) (B ++ C)) : ee K A B := by
  intro k
  refine cv_cancel K (esym K C) (esym K A) (esym K B) (esym_zero' K C) ?_ k k (Nat.le_refl k)
  intro j
  rw [← LibEsymApp.esym_app K C A j, ← LibEsymApp.esym_app K C B j]; exact h j

/-- **Cancel a common block on the left.** -/
theorem ee_cancel_left (A B C : List V) (h : ee K (C ++ A) (C ++ B)) : ee K A B :=
  ee_cancel_right K A B C (ee_trans K (ee_comm K A C) (ee_trans K h (ee_comm K C B)))
end

end LibEsymCancel

#print axioms LibEsymCancel.le_succ_cases
#print axioms LibEsymCancel.cv_cancel
#print axioms LibEsymCancel.esym_zero'
#print axioms LibEsymCancel.ee_cancel_right
#print axioms LibEsymCancel.ee_cancel_left

#print axioms LibEsymCancel.le_succ'
