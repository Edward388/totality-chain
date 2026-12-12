/-
  ym/TrCyc — T45C-g7d step 3a: algebra of rational complex matrices for the mirror plaquette: the product is
  associative, the conjugate transpose reverses products, Re tr is invariant under * and cyclic.
    qMul_assoc    (AB)C = A(BC)                     (entrywise)
    qStar_mul     (AB)* = B* A*
    qStar_star    A** = A
    rtr_star      Re tr A* = Re tr A
    rtr_comm      Re tr (AB) = Re tr (BA)
  Lean 4 core only, no axioms.
-/
import ym.PlaqAlg

namespace TrCyc

open LibRat LibRing LibSum Open.YangMills Open.YangMillsC Open.YangMillsC.Lem PlaqAlg

theorem pair_eq {a b c d : Q} (h1 : a = c) (h2 : b = d) : (a, b) = (c, d) := by rw [h1, h2]

theorem sQ_mulr (n : Nat) (f : Nat → Q) (c : Q) : ratR.mul (sQ n f) c = sQ n (fun k => ratR.mul (f k) c) :=
  sum_mul SQ c f (rng n)

/-- Σ_k (f_k c − g_k d) and Σ_k (f_k c + g_k d) as one sum -/
theorem lin_sub (n : Nat) (f g : Nat → Q) (c d : Q) :
    ratR.add (ratR.mul (sQ n f) c) (ratR.neg (ratR.mul (sQ n g) d)) =
      sQ n (fun k => ratR.add (ratR.mul (f k) c) (ratR.neg (ratR.mul (g k) d))) := by
  rw [sQ_mulr, sQ_mulr, ← sQ_neg n (fun k => ratR.mul (g k) d), ← sQ_add]

theorem lin_add (n : Nat) (f g : Nat → Q) (c d : Q) :
    ratR.add (ratR.mul (sQ n f) c) (ratR.mul (sQ n g) d) =
      sQ n (fun k => ratR.add (ratR.mul (f k) c) (ratR.mul (g k) d)) := by
  rw [sQ_mulr, sQ_mulr, ← sQ_add]

theorem lin_subL (n : Nat) (f g : Nat → Q) (c d : Q) :
    ratR.add (ratR.mul c (sQ n f)) (ratR.neg (ratR.mul d (sQ n g))) =
      sQ n (fun k => ratR.add (ratR.mul c (f k)) (ratR.neg (ratR.mul d (g k)))) := by
  rw [← sQ_mul, ← sQ_mul, ← sQ_neg n (fun k => ratR.mul d (g k)), ← sQ_add]

theorem lin_addL (n : Nat) (f g : Nat → Q) (c d : Q) :
    ratR.add (ratR.mul c (sQ n f)) (ratR.mul d (sQ n g)) =
      sQ n (fun k => ratR.add (ratR.mul c (f k)) (ratR.mul d (g k))) := by
  rw [← sQ_mul, ← sQ_mul, ← sQ_add]

/-- **associativity of the product** -/
theorem qMul_assoc (N : Nat) (A B C : CQ) (i j : Nat) :
    qMul N (qMul N A B) C i j = qMul N A (qMul N B C) i j := by
  refine pair_eq ?_ ?_
  · refine Eq.trans (sQ_ext N _ _ (fun l => lin_sub N (fun k => uT A B i l k) (fun k => wT A B i l k) (C l j).1 (C l j).2)) ?_
    refine Eq.trans (sQ_swap N N _) ?_
    refine Eq.trans ?_ (sQ_ext N _ _ (fun k => lin_subL N (fun l => uT B C k j l) (fun l => wT B C k j l) (A i k).1 (A i k).2)).symm
    refine sQ_ext N _ _ (fun k => sQ_ext N _ _ (fun l => ?_))
    show ratR.add (ratR.mul (ratR.add (ratR.mul (A i k).1 (B k l).1) (ratR.neg (ratR.mul (A i k).2 (B k l).2))) (C l j).1)
        (ratR.neg (ratR.mul (ratR.add (ratR.mul (A i k).1 (B k l).2) (ratR.mul (A i k).2 (B k l).1)) (C l j).2)) =
      ratR.add (ratR.mul (A i k).1 (ratR.add (ratR.mul (B k l).1 (C l j).1) (ratR.neg (ratR.mul (B k l).2 (C l j).2))))
        (ratR.neg (ratR.mul (A i k).2 (ratR.add (ratR.mul (B k l).1 (C l j).2) (ratR.mul (B k l).2 (C l j).1))))
    generalize (A i k).1 = a1; generalize (A i k).2 = a2; generalize (B k l).1 = b1; generalize (B k l).2 = b2
    generalize (C l j).1 = c1; generalize (C l j).2 = c2
    lib_ring
  · refine Eq.trans (sQ_ext N _ _ (fun l => lin_add N (fun k => uT A B i l k) (fun k => wT A B i l k) (C l j).2 (C l j).1)) ?_
    refine Eq.trans (sQ_swap N N _) ?_
    refine Eq.trans ?_ (sQ_ext N _ _ (fun k => lin_addL N (fun l => wT B C k j l) (fun l => uT B C k j l) (A i k).1 (A i k).2)).symm
    refine sQ_ext N _ _ (fun k => sQ_ext N _ _ (fun l => ?_))
    show ratR.add (ratR.mul (ratR.add (ratR.mul (A i k).1 (B k l).1) (ratR.neg (ratR.mul (A i k).2 (B k l).2))) (C l j).2)
        (ratR.mul (ratR.add (ratR.mul (A i k).1 (B k l).2) (ratR.mul (A i k).2 (B k l).1)) (C l j).1) =
      ratR.add (ratR.mul (A i k).1 (ratR.add (ratR.mul (B k l).1 (C l j).2) (ratR.mul (B k l).2 (C l j).1)))
        (ratR.mul (A i k).2 (ratR.add (ratR.mul (B k l).1 (C l j).1) (ratR.neg (ratR.mul (B k l).2 (C l j).2))))
    generalize (A i k).1 = a1; generalize (A i k).2 = a2; generalize (B k l).1 = b1; generalize (B k l).2 = b2
    generalize (C l j).1 = c1; generalize (C l j).2 = c2
    lib_ring

/-- **(AB)* = B* A*** -/
theorem qStar_mul (N : Nat) (A B : CQ) (i j : Nat) :
    qStar (qMul N A B) i j = qMul N (qStar B) (qStar A) i j := by
  refine pair_eq ?_ ?_
  · exact sQ_ext N _ _ (fun k => by
      show ratR.add (ratR.mul (A j k).1 (B k i).1) (ratR.neg (ratR.mul (A j k).2 (B k i).2)) =
        ratR.add (ratR.mul (B k i).1 (A j k).1) (ratR.neg (ratR.mul (ratR.neg (B k i).2) (ratR.neg (A j k).2)))
      generalize (A j k).1 = a1; generalize (A j k).2 = a2; generalize (B k i).1 = b1; generalize (B k i).2 = b2
      lib_ring)
  · show ratR.neg (sQ N (fun k => ratR.add (ratR.mul (A j k).1 (B k i).2) (ratR.mul (A j k).2 (B k i).1))) =
      sQ N (fun k => ratR.add (ratR.mul (B k i).1 (ratR.neg (A j k).2)) (ratR.mul (ratR.neg (B k i).2) (A j k).1))
    rw [← sQ_neg]
    exact sQ_ext N _ _ (fun k => by
      show ratR.neg (ratR.add (ratR.mul (A j k).1 (B k i).2) (ratR.mul (A j k).2 (B k i).1)) =
        ratR.add (ratR.mul (B k i).1 (ratR.neg (A j k).2)) (ratR.mul (ratR.neg (B k i).2) (A j k).1)
      generalize (A j k).1 = a1; generalize (A j k).2 = a2; generalize (B k i).1 = b1; generalize (B k i).2 = b2
      lib_ring)

theorem qStar_star (A : CQ) (i j : Nat) : qStar (qStar A) i j = A i j := by
  have e : ∀ p : Q × Q, ((p.1, ratR.neg (ratR.neg p.2)) : Q × Q) = p := fun p => by
    cases p with
    | mk a b =>
      show (a, ratR.neg (ratR.neg b)) = (a, b)
      rw [show ratR.neg (ratR.neg b) = b by lib_ring]
  exact e (A i j)

/-- **Re tr A* = Re tr A** -/
theorem rtr_star (N : Nat) (A : CQ) : rtr N (qStar A) = rtr N A := rfl

/-- **Re tr (AB) = Re tr (BA)** -/
theorem rtr_comm (N : Nat) (A B : CQ) : rtr N (qMul N A B) = rtr N (qMul N B A) := by
  show sQ N (fun i => sQ N (fun k => ratR.add (ratR.mul (A i k).1 (B k i).1) (ratR.neg (ratR.mul (A i k).2 (B k i).2)))) =
    sQ N (fun i => sQ N (fun k => ratR.add (ratR.mul (B i k).1 (A k i).1) (ratR.neg (ratR.mul (B i k).2 (A k i).2))))
  rw [sQ_swap N N (fun i k => ratR.add (ratR.mul (B i k).1 (A k i).1) (ratR.neg (ratR.mul (B i k).2 (A k i).2)))]
  refine sQ_ext N _ _ (fun i => sQ_ext N _ _ (fun k => ?_))
  show ratR.add (ratR.mul (A i k).1 (B k i).1) (ratR.neg (ratR.mul (A i k).2 (B k i).2)) =
    ratR.add (ratR.mul (B k i).1 (A i k).1) (ratR.neg (ratR.mul (B k i).2 (A i k).2))
  generalize (A i k).1 = a1; generalize (A i k).2 = a2; generalize (B k i).1 = b1; generalize (B k i).2 = b2
  lib_ring

end TrCyc

#print axioms TrCyc.pair_eq
#print axioms TrCyc.sQ_mulr
#print axioms TrCyc.lin_sub
#print axioms TrCyc.lin_add
#print axioms TrCyc.lin_subL
#print axioms TrCyc.lin_addL
#print axioms TrCyc.qMul_assoc
#print axioms TrCyc.qStar_mul
#print axioms TrCyc.qStar_star
#print axioms TrCyc.rtr_star
#print axioms TrCyc.rtr_comm
