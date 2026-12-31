/-
  lib/NewtonK2Zero.lean — T46 shared library (G1038): Newton's inequality at k = n − 2 when some x_i = 0.

  Lists (pr = e_n, ef = e_{n−1}, eg = e_{n−2}, eh = e_{n−3}):
    Same l r            pr, ef, eg, eh of l and r agree
    same_cons           Same l r ⇒ Same (x :: l) (x :: r)
    same_swap           Same (x :: y :: l) (y :: x :: l)
    zero_front          0 ∈ l ⇒ ∃ r, |r| + 1 = |l| ∧ Same l (0 :: r)      (no decidable equality needed)
  Ordered commutative ring (YMChain.ORing):
    newton_dual2_zero   for m + 2 numbers with 0 among them: 3(m+1) e_{n−1} e_{n−3} ≤ 2m e_{n−2}²
                        (LibNewtonLast.newton_last on the other m + 1 numbers, then a sign split)
  With LibNewtonK2Dual.newton_dual2 (e_n ≠ 0) this covers every list classically.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonK2Dual

namespace LibNewtonK2Zero
open DetChain LibRing YMChain LibNewtonLast LibNewtonK2Dual LibPascalLC LibLCHeat LibNewtonK2

variable {R : Type} (K : CRing R)

def Same (l r : List R) : Prop :=
  pr K l = pr K r ∧ ef K l = ef K r ∧ eg K l = eg K r ∧ eh K l = eh K r

theorem same_cons (x : R) {l r : List R} (h : Same K l r) : Same K (x :: l) (x :: r) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · show K.mul x (pr K l) = K.mul x (pr K r); rw [h1]
  · show K.add (K.mul x (ef K l)) (pr K l) = K.add (K.mul x (ef K r)) (pr K r); rw [h1, h2]
  · show K.add (K.mul x (eg K l)) (ef K l) = K.add (K.mul x (eg K r)) (ef K r); rw [h2, h3]
  · show K.add (K.mul x (eh K l)) (eg K l) = K.add (K.mul x (eh K r)) (eg K r); rw [h3, h4]

theorem same_swap (x y : R) (l : List R) : Same K (x :: y :: l) (y :: x :: l) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show K.mul x (K.mul y (pr K l)) = K.mul y (K.mul x (pr K l)); lib_ring
  · show K.add (K.mul x (K.add (K.mul y (ef K l)) (pr K l))) (K.mul y (pr K l))
      = K.add (K.mul y (K.add (K.mul x (ef K l)) (pr K l))) (K.mul x (pr K l)); lib_ring
  · show K.add (K.mul x (K.add (K.mul y (eg K l)) (ef K l))) (K.add (K.mul y (ef K l)) (pr K l))
      = K.add (K.mul y (K.add (K.mul x (eg K l)) (ef K l))) (K.add (K.mul x (ef K l)) (pr K l)); lib_ring
  · show K.add (K.mul x (K.add (K.mul y (eh K l)) (eg K l))) (K.add (K.mul y (eg K l)) (ef K l))
      = K.add (K.mul y (K.add (K.mul x (eh K l)) (eg K l))) (K.add (K.mul x (eg K l)) (ef K l)); lib_ring

theorem same_trans {l r s : List R} (h : Same K l r) (h' : Same K r s) : Same K l s :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩

theorem zero_front : ∀ {l : List R}, K.zero ∈ l → ∃ r : List R, r.length + 1 = l.length ∧ Same K l (K.zero :: r)
  | _ :: r, List.Mem.head _ => ⟨r, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
  | x :: l, List.Mem.tail _ h => by
    obtain ⟨r, hr, hs⟩ := zero_front h
    refine ⟨x :: r, ?_, same_trans K (same_cons K x hs) (same_swap K x K.zero r)⟩
    show r.length + 1 + 1 = l.length + 1
    rw [hr]

variable (O : ORing K)

/-- **Newton's inequality at k = n − 2 when one of the numbers is 0.** -/
theorem newton_dual2_zero (m : Nat) (l : List R) (hl : l.length = m + 2) (h0 : K.zero ∈ l) :
    O.le (K.mul (K.mul (castN K 3) (K.add (castN K m) K.one)) (K.mul (ef K l) (eh K l)))
      (K.mul (K.mul (castN K 2) (castN K m)) (K.mul (eg K l) (eg K l))) := by
  obtain ⟨r, hr, ⟨_, hf, hg, hh⟩⟩ := zero_front K h0
  have hrl : r.length = m + 1 := by
    rw [hl] at hr; exact Nat.succ.inj hr
  rw [hf, hg, hh]
  show O.le (K.mul (K.mul (castN K 3) (K.add (castN K m) K.one)) (K.mul (K.add (K.mul K.zero (ef K r)) (pr K r))
      (K.add (K.mul K.zero (eh K r)) (eg K r))))
    (K.mul (K.mul (castN K 2) (castN K m)) (K.mul (K.add (K.mul K.zero (eg K r)) (ef K r)) (K.add (K.mul K.zero (eg K r)) (ef K r))))
  rw [show K.add (K.mul K.zero (ef K r)) (pr K r) = pr K r by lib_ring,
    show K.add (K.mul K.zero (eh K r)) (eg K r) = eg K r by lib_ring,
    show K.add (K.mul K.zero (eg K r)) (ef K r) = ef K r by lib_ring]
  have nl := newton_last K O m r hrl
  have c1 : O.le K.zero (K.add (castN K m) K.one) :=
    congr_le K O (show K.add K.zero K.zero = K.zero by lib_ring) rfl (O.add_le_add _ _ _ _ (castN_nonneg K O m) (zero_le_one K O))
  have rhs_nn : O.le K.zero (K.mul (K.mul (castN K 2) (castN K m)) (K.mul (ef K r) (ef K r))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (castN_nonneg K O 2) (castN_nonneg K O m)) (sq_nn K O _)
  cases O.le_total K.zero (K.mul (pr K r) (eg K r)) with
  | inl hX =>
    -- 3(m+1)X ≤ 4(m+1)X = 2·(m+1)(X+X) ≤ 2·m·ef²
    have a := O.mul_le_mul_right _ _ _ (O.mul_nonneg _ _ c1 hX) (zero_le_one K O)
    have step1 : O.le (K.mul (K.mul (castN K 3) (K.add (castN K m) K.one)) (K.mul (pr K r) (eg K r)))
        (K.mul (castN K 2) (K.mul (K.add (castN K m) K.one) (K.add (K.mul (pr K r) (eg K r)) (K.mul (pr K r) (eg K r))))) :=
      congr_le K O (by lib_ring) (by lib_ring)
        (O.add_le_add _ _ _ _ (O.le_refl (K.mul (K.mul (castN K 3) (K.add (castN K m) K.one)) (K.mul (pr K r) (eg K r))))
          (congr_le K O (show K.mul K.zero K.one = K.zero by lib_ring) rfl a))
    have step2 := O.mul_le_mul_right _ _ _ (congr_le K O (show K.mul (castN K (m + 1)) (K.add (K.mul (pr K r) (eg K r)) (K.mul (pr K r) (eg K r)))
        = K.mul (K.add (castN K m) K.one) (K.add (K.mul (pr K r) (eg K r)) (K.mul (pr K r) (eg K r))) by
          show K.mul (K.add K.one (castN K m)) _ = _; lib_ring) rfl nl) (castN_nonneg K O 2)
    exact O.le_trans _ _ _ step1 (congr_le K O (by lib_ring) (by lib_ring) step2)
  | inr hX =>
    have a := O.mul_le_mul_right _ _ _ hX (O.mul_nonneg _ _ (castN_nonneg K O 3) c1)
    exact O.le_trans _ _ _ (congr_le K O (by lib_ring) (by lib_ring) a) rhs_nn

end LibNewtonK2Zero

#print axioms LibNewtonK2Zero.zero_front
#print axioms LibNewtonK2Zero.newton_dual2_zero

#print axioms LibNewtonK2Zero.same_cons
#print axioms LibNewtonK2Zero.same_swap
#print axioms LibNewtonK2Zero.same_trans
