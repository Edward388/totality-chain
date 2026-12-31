/-
  lib/ContRev.lean — T46 shared library, cycle 407 (G81): reversal symmetry of continuants.

    cont_rev    (b_i = a_j  whenever i + j + 1 = n),  (h_i = g_j  whenever i + j + 2 = n)
                ⇒ K_n(a, g) = K_n(b, h)
    det_rev     the tridiagonal determinant is also invariant under the same reversal (reverse the diagonal, reverse b_i c_i)
  (With additive conditions instead of subtraction; left definition vs ContRight.right_rec, two-step strong induction.)
  Lean 4 core only, no axioms.
-/
import lib.CircInvCirc

namespace LibContRev
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibTridiag LibContinuant

variable {R : Type} (K : CRing R)

def P (n : Nat) : Prop := ∀ a g b h : Nat → R,
  (∀ i j, i + j + 1 = n → b i = a j) → (∀ i j, i + j + 2 = n → h i = g j) → cont K a g n = cont K b h n

theorem rev_aux : ∀ n, P K n ∧ P K (n + 1)
  | 0 => ⟨fun _ _ _ _ _ _ => rfl, fun a g b h hb _ => by
      show a 0 = b 0; exact (hb 0 0 rfl).symm⟩
  | n + 1 => by
    have ⟨p0, p1⟩ := rev_aux n
    refine ⟨p1, fun a g b h hb hh => ?_⟩
    rw [LibContRight.right_rec K n b h]
    show K.add (K.mul (a 0) (cont K (fun i => a (i + 1)) (fun i => g (i + 1)) (n + 1)))
      (K.neg (K.mul (g 0) (cont K (fun i => a (i + 2)) (fun i => g (i + 2)) n))) = _
    have e1 : cont K (fun i => a (i + 1)) (fun i => g (i + 1)) (n + 1) = cont K b h (n + 1) :=
      p1 _ _ b h (fun i j e => hb i (j + 1) (by rw [show i + (j + 1) + 1 = (i + j + 1) + 1 by lib_nat, e]))
        (fun i j e => hh i (j + 1) (by rw [show i + (j + 1) + 2 = (i + j + 2) + 1 by lib_nat, e]))
    have e2 : cont K (fun i => a (i + 2)) (fun i => g (i + 2)) n = cont K b h n :=
      p0 _ _ b h (fun i j e => hb i (j + 2) (by rw [show i + (j + 2) + 1 = (i + j + 1) + 2 by lib_nat, e]))
        (fun i j e => hh i (j + 2) (by rw [show i + (j + 2) + 2 = (i + j + 2) + 2 by lib_nat, e]))
    have e3 : b (n + 1) = a 0 := hb (n + 1) 0 rfl
    have e4 : h n = g 0 := hh n 0 rfl
    rw [e1, e2, e3, e4]

/-- **Reversal symmetry of continuants.** -/
theorem cont_rev (n : Nat) (a g b h : Nat → R) (hb : ∀ i j, i + j + 1 = n → b i = a j)
    (hh : ∀ i j, i + j + 2 = n → h i = g j) : cont K a g n = cont K b h n :=
  (rev_aux K n).1 a g b h hb hh

/-- **Reversal symmetry of tridiagonal determinants.** -/
theorem det_rev (n : Nat) (a b c a' b' c' : Nat → R) (ha : ∀ i j, i + j + 1 = n → a' i = a j)
    (hbc : ∀ i j, i + j + 2 = n → K.mul (b' i) (c' i) = K.mul (b j) (c j)) :
    det K n (tri K a b c) = det K n (tri K a' b' c') := by
  rw [det_cont, det_cont]
  exact cont_rev K n _ _ _ _ ha hbc

end LibContRev

#print axioms LibContRev.cont_rev
#print axioms LibContRev.det_rev

#print axioms LibContRev.rev_aux
