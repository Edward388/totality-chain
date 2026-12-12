/-
  hodge/MailletLin2.lean — T41 cycle 2016 (goal G865d): the affine fix of a rank-(n−1) certificate. With
  MailletLin1.kernel_affine: if mv A g = smul e cl (e the negated last entry of a 0/1 indicator) and mv B cl = W,
  then smul d g = smul e W:
    dot_smul_right   dot b (smul c v) = c·dot b v
    mv_smul          mv B (smul c v) = smul c (mv B v)
    affine_fix       the indicator's first n − 1 entries are fixed by its last entry.
  Lean 4 core, hand proofs, no axioms.
-/
import hodge.MailletLin1

namespace MailletLin2
open LibInt MailletLin MailletLin1

theorem dot_smul_right (c : Int) : ∀ b v : List Int, dot b (smul c v) = c * dot b v
  | [], _ => by show (0 : Int) = c * 0; lib_int
  | _ :: _, [] => by show (0 : Int) = c * 0; lib_int
  | a :: as, x :: xs => by
    show a * (c * x) + dot as (smul c xs) = c * (a * x + dot as xs)
    rw [dot_smul_right c as xs]
    generalize dot as xs = P
    lib_int

theorem mv_smul (c : Int) (v : List Int) : ∀ B : List (List Int), mv B (smul c v) = smul c (mv B v)
  | [] => rfl
  | b :: bs => by
    show dot b (smul c v) :: mv bs (smul c v) = (c * dot b v) :: smul c (mv bs v)
    rw [dot_smul_right c b v, mv_smul c v bs]

theorem affine_fix (n : Nat) (d e : Int) (A B : List (List Int))
    (hA : allLen n A = true) (hc : lcs n B A = sid d n) (cl W : List Int) (hW : mv B cl = W)
    (g : List Int) (hg : g.length = n) (h : mv A g = smul e cl) : smul d g = smul e W := by
  rw [kernel_affine n d A B hA hc g hg (smul e cl) h, mv_smul e cl B, hW]

end MailletLin2

#print axioms MailletLin2.dot_smul_right
#print axioms MailletLin2.mv_smul
#print axioms MailletLin2.affine_fix
