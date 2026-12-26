/-
  hodge/OctLipB.lean — HODGE goal HC-T1d-2c-6c (Lipschitz bound along a coordinate from a C^1 remainder): on the
  standard simplex, a map f with derivative bound D (BdOn for every f'_b) and remainder bound L h^2 (RemOn) satisfies
      |f (t + h e_b) - f t| <= (D + L) |h|        (LipB with constant D + L)
  because f (t + h e_b) - f t = h f'_b t + rem and |h| <= 1 when both t and t + h e_b lie in the simplex
  (coordinates in [0, 1], hodge/UnifBd.coord_le_one). This is the hypothesis LipB of the product rule
  hodge/LipProd.rem_mul.
    h_sq_le       1 - h^2 >= 0 for t and t + h e_b in the simplex
    abs_le_one    1 - |h| >= 0
    split_g       f (t + h e_b) - f t = h f'_b t + rem
    lipb_of       the statement
  Lean 4 core plus hodge/LipProd, hodge/UnifBd, hodge/P1OctBump, ns/StretchSq (square-root step). Proofs by hand.
-/
import hodge.LipProd
import hodge.UnifBd
import hodge.P1OctBump
import ns.StretchSq

namespace OctLipB
open Open.HodgeF LibRat Open.RQ LibRing GridBd LipProd

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem len_bump (t : List Q) (b : Nat) (h : Q) : (bump t b h).length = t.length := by
  rw [P1OctBump.bump_eq]
  exact P1OctBump.len_set t b h

theorem nth_bump (t : List Q) (b : Nat) (h : Q) (hb : b < t.length) :
    nthD (bump t b h) b zeroQ = addQ (nthD t b zeroQ) h := by
  rw [P1OctBump.bump_eq, P1OctBump.nthD_set t b h b hb]
  exact ite_eq_left rfl

/-- **1 - h^2 >= 0 when t and t + h e_b lie in the simplex.** -/
theorem h_sq_le (d : Nat) (t : List Q) (b : Nat) (h : Q) (hb : b < d) (ht : InSimplex d t)
    (hbt : InSimplex d (bump t b h)) : ratPos.nn (A ratR.one (N (M h h))) := by
  have hbl : b < t.length := by rw [ht.1]; exact hb
  have hbl' : b < (bump t b h).length := by rw [len_bump]; exact hbl
  have cx := UnifBd.coord_le_one d t ht _ (nthD_mem zeroQ t b hbl)
  have cy := UnifBd.coord_le_one d _ hbt _ (nthD_mem zeroQ _ b hbl')
  rw [nth_bump t b h hbl] at cy
  revert cy
  revert cx
  generalize nthD t b zeroQ = x
  intro cx cy
  have e : A ratR.one (N (M h h)) = M (A (A ratR.one (N (addQ x h))) x) (A (A ratR.one (N x)) (addQ x h)) := by
    show A ratR.one (N (M h h)) = M (A (A ratR.one (N (A x h))) x) (A (A ratR.one (N x)) (A x h))
    lib_ring
  rw [e]
  exact ratPos.nn_mul _ _ (ratPos.nn_add _ _ cy.2 cx.1) (ratPos.nn_add _ _ cx.2 cy.1)

/-- **1 - |h| >= 0.** -/
theorem abs_le_one (h : Q) (h1 : ratPos.nn (A ratR.one (N (M h h)))) : ratPos.nn (A ratR.one (N (absQ h))) := by
  have sq : ratPos.nn (A (M ratR.one ratR.one) (N (M (absQ h) (absQ h)))) := by
    rw [LipProd.absq h]
    have e : A (M ratR.one ratR.one) (N (M h h)) = A ratR.one (N (M h h)) := by lib_ring
    rw [e]
    exact h1
  have one_nn : ratPos.nn ratR.one := by
    have e : ratR.one = M ratR.one ratR.one := by lib_ring
    rw [e]
    exact ratPos.nn_sq _
  exact StretchSq.nn_of_le _ _ (SqRoot.le_of_sq_le ratR RatModel.ratOrd (absQ h) ratR.one one_nn
    (CNEnergyStep.le_of _ _ sq))

/-- **f (t + h e_b) - f t = h f'_b t + rem.** -/
theorem split_g (f : List Q → GQ) (f' : Nat → List Q → GQ) (t : List Q) (b : Nat) (h : Q) :
    gsub (f (bump t b h)) (f t) = gadd (gmul (h, zeroQ) (f' b t)) (rem f f' t b h) := by
  unfold rem
  generalize f (bump t b h) = u
  generalize f t = v
  generalize f' b t = w
  exact GProd.g_ext _ _ (show A u.1 (N v.1) = A (A (M h w.1) (N (M zeroQ w.2)))
      (A (A u.1 (N v.1)) (N (A (M h w.1) (N (M zeroQ w.2))))) by lib_ring)
    (show A u.2 (N v.2) = A (A (M h w.2) (M zeroQ w.1))
      (A (A u.2 (N v.2)) (N (A (M h w.2) (M zeroQ w.1)))) by lib_ring)

/-- **Lipschitz along each coordinate with constant D + L.** -/
theorem lipb_of (d : Nat) (f : List Q → GQ) (f' : Nat → List Q → GQ) (D L : Q) (hD : ratPos.nn D)
    (hL : ratPos.nn L) (bd : ∀ b, b < d → BdOn d (f' b) D) (rm : RemOn d f f' L) : LipB d f (A D L) := by
  intro t b h hb ht hbt
  have ha := QAbs.abs_nn h
  have h1 := abs_le_one h (h_sq_le d t b h hb ht hbt)
  have bf := bd b hb t ht
  have rr := rm t b h hb ht hbt
  have hx : ratPos.nn (A (M (M (absQ h) D) (M (absQ h) D)) (N (gnorm2 (gmul (h, zeroQ) (f' b t))))) := by
    rw [GProd.gn_mul]
    have g0 : gnorm2 (h, zeroQ) = M h h := by
      show A (M h h) (M ratR.zero ratR.zero) = M h h
      lib_ring
    rw [g0]
    have gnn : ratPos.nn (gnorm2 (f' b t)) :=
      show ratPos.nn (A (M (f' b t).1 (f' b t).1) (M (f' b t).2 (f' b t).2)) from
        ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)
    revert gnn
    revert bf
    generalize gnorm2 (f' b t) = G
    intro bf gnn
    have e : A (M (M (absQ h) D) (M (absQ h) D)) (N (M (M h h) G))
        = A (M (M (absQ h) (absQ h)) (A (M D D) (N G))) (M (A (M (absQ h) (absQ h)) (N (M h h))) G) := by lib_ring
    rw [e, LipProd.absq h]
    have z : A (M h h) (N (M h h)) = M ratR.zero ratR.zero := by lib_ring
    rw [z]
    exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_sq h) bf) (ratPos.nn_mul _ _ (ratPos.nn_sq _) gnn)
  have tri := GTri.tri_sq _ _ (M (absQ h) D) (M L (M h h)) (ratPos.nn_mul _ _ ha hD)
    (ratPos.nn_mul _ _ hL (ratPos.nn_sq h)) hx rr
  rw [← split_g f f' t b h] at tri
  revert tri
  rw [← LipProd.absq h]
  generalize gnorm2 (gsub (f (bump t b h)) (f t)) = G
  revert ha
  revert h1
  generalize absQ h = a
  intro h1 ha tri
  have e : A (M (M (A D L) a) (M (A D L) a)) (N G)
      = A (A (M (A (M a D) (M L (M a a))) (A (M a D) (M L (M a a)))) (N G))
        (M (M (M a a) L) (M (A ratR.one (N a)) (A (A (A D D) L) (M L a)))) := by lib_ring
  rw [e]
  exact ratPos.nn_add _ _ tri (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_sq a) hL)
    (ratPos.nn_mul _ _ h1 (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ hD hD) hL)
      (ratPos.nn_mul _ _ hL ha))))

end OctLipB

#print axioms OctLipB.len_bump
#print axioms OctLipB.nth_bump
#print axioms OctLipB.h_sq_le
#print axioms OctLipB.abs_le_one
#print axioms OctLipB.split_g
#print axioms OctLipB.lipb_of
