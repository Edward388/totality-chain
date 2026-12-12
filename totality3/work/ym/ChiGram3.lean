/-
  ym/ChiGram3 — T45, G35 (n = 3): with the traceless symmetric 3-tensor T'_abc(x) = 6 x_a x_b x_c − |x|²(δ_ab x_c + δ_ac x_b + δ_bc x_a)
  in R⁴, 2 Σ T'(x)·T'(y) = 9 (8 (x·y)³ − 4 (x·y)|x|²|y|²) (= 9 U₃(x·y) = 9 χ₃(g h†) on S³): the χ₃ crossing kernel is a Gram
  kernel with coefficient 1 (each of the 64 functions listed twice), hence reflection positive. Lean 4 core only, no axioms.
-/
import ym.ChiGram

set_option maxRecDepth 200000

namespace ChiGram3

open YMChain LinkIntegral ChiGram

variable {R : Type} (K : DetChain.CRing R)

def L3a : List (Q4 R → R) :=
  [(fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c0 x) (K.mul (c0 x) (c0 x)))) (K.neg (K.mul (dot4 K x x) (K.add (K.add (c0 x) (c0 x)) (c0 x))))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c0 x) (K.mul (c0 x) (c1 x)))) (K.neg (K.mul (dot4 K x x) ((c1 x))))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c0 x) (K.mul (c0 x) (c2 x)))) (K.neg (K.mul (dot4 K x x) ((c2 x))))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c0 x) (K.mul (c0 x) (c3 x)))) (K.neg (K.mul (dot4 K x x) ((c3 x))))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c0 x) (K.mul (c1 x) (c0 x)))) (K.neg (K.mul (dot4 K x x) ((c1 x))))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c0 x) (K.mul (c1 x) (c1 x)))) (K.neg (K.mul (dot4 K x x) ((c0 x))))),
   (fun x => K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c0 x) (K.mul (c1 x) (c2 x)))),
   (fun x => K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c0 x) (K.mul (c1 x) (c3 x)))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c0 x) (K.mul (c2 x) (c0 x)))) (K.neg (K.mul (dot4 K x x) ((c2 x))))),
   (fun x => K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c0 x) (K.mul (c2 x) (c1 x)))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c0 x) (K.mul (c2 x) (c2 x)))) (K.neg (K.mul (dot4 K x x) ((c0 x))))),
   (fun x => K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c0 x) (K.mul (c2 x) (c3 x)))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c0 x) (K.mul (c3 x) (c0 x)))) (K.neg (K.mul (dot4 K x x) ((c3 x))))),
   (fun x => K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c0 x) (K.mul (c3 x) (c1 x)))),
   (fun x => K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c0 x) (K.mul (c3 x) (c2 x)))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c0 x) (K.mul (c3 x) (c3 x)))) (K.neg (K.mul (dot4 K x x) ((c0 x))))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c1 x) (K.mul (c0 x) (c0 x)))) (K.neg (K.mul (dot4 K x x) ((c1 x))))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c1 x) (K.mul (c0 x) (c1 x)))) (K.neg (K.mul (dot4 K x x) ((c0 x))))),
   (fun x => K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c1 x) (K.mul (c0 x) (c2 x)))),
   (fun x => K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c1 x) (K.mul (c0 x) (c3 x)))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c1 x) (K.mul (c1 x) (c0 x)))) (K.neg (K.mul (dot4 K x x) ((c0 x))))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c1 x) (K.mul (c1 x) (c1 x)))) (K.neg (K.mul (dot4 K x x) (K.add (K.add (c1 x) (c1 x)) (c1 x))))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c1 x) (K.mul (c1 x) (c2 x)))) (K.neg (K.mul (dot4 K x x) ((c2 x))))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c1 x) (K.mul (c1 x) (c3 x)))) (K.neg (K.mul (dot4 K x x) ((c3 x))))),
   (fun x => K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c1 x) (K.mul (c2 x) (c0 x)))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c1 x) (K.mul (c2 x) (c1 x)))) (K.neg (K.mul (dot4 K x x) ((c2 x))))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c1 x) (K.mul (c2 x) (c2 x)))) (K.neg (K.mul (dot4 K x x) ((c1 x))))),
   (fun x => K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c1 x) (K.mul (c2 x) (c3 x)))),
   (fun x => K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c1 x) (K.mul (c3 x) (c0 x)))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c1 x) (K.mul (c3 x) (c1 x)))) (K.neg (K.mul (dot4 K x x) ((c3 x))))),
   (fun x => K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c1 x) (K.mul (c3 x) (c2 x)))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c1 x) (K.mul (c3 x) (c3 x)))) (K.neg (K.mul (dot4 K x x) ((c1 x))))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c2 x) (K.mul (c0 x) (c0 x)))) (K.neg (K.mul (dot4 K x x) ((c2 x))))),
   (fun x => K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c2 x) (K.mul (c0 x) (c1 x)))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c2 x) (K.mul (c0 x) (c2 x)))) (K.neg (K.mul (dot4 K x x) ((c0 x))))),
   (fun x => K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c2 x) (K.mul (c0 x) (c3 x)))),
   (fun x => K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c2 x) (K.mul (c1 x) (c0 x)))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c2 x) (K.mul (c1 x) (c1 x)))) (K.neg (K.mul (dot4 K x x) ((c2 x))))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c2 x) (K.mul (c1 x) (c2 x)))) (K.neg (K.mul (dot4 K x x) ((c1 x))))),
   (fun x => K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c2 x) (K.mul (c1 x) (c3 x)))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c2 x) (K.mul (c2 x) (c0 x)))) (K.neg (K.mul (dot4 K x x) ((c0 x))))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c2 x) (K.mul (c2 x) (c1 x)))) (K.neg (K.mul (dot4 K x x) ((c1 x))))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c2 x) (K.mul (c2 x) (c2 x)))) (K.neg (K.mul (dot4 K x x) (K.add (K.add (c2 x) (c2 x)) (c2 x))))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c2 x) (K.mul (c2 x) (c3 x)))) (K.neg (K.mul (dot4 K x x) ((c3 x))))),
   (fun x => K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c2 x) (K.mul (c3 x) (c0 x)))),
   (fun x => K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c2 x) (K.mul (c3 x) (c1 x)))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c2 x) (K.mul (c3 x) (c2 x)))) (K.neg (K.mul (dot4 K x x) ((c3 x))))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c2 x) (K.mul (c3 x) (c3 x)))) (K.neg (K.mul (dot4 K x x) ((c2 x))))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c3 x) (K.mul (c0 x) (c0 x)))) (K.neg (K.mul (dot4 K x x) ((c3 x))))),
   (fun x => K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c3 x) (K.mul (c0 x) (c1 x)))),
   (fun x => K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c3 x) (K.mul (c0 x) (c2 x)))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c3 x) (K.mul (c0 x) (c3 x)))) (K.neg (K.mul (dot4 K x x) ((c0 x))))),
   (fun x => K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c3 x) (K.mul (c1 x) (c0 x)))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c3 x) (K.mul (c1 x) (c1 x)))) (K.neg (K.mul (dot4 K x x) ((c3 x))))),
   (fun x => K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c3 x) (K.mul (c1 x) (c2 x)))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c3 x) (K.mul (c1 x) (c3 x)))) (K.neg (K.mul (dot4 K x x) ((c1 x))))),
   (fun x => K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c3 x) (K.mul (c2 x) (c0 x)))),
   (fun x => K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c3 x) (K.mul (c2 x) (c1 x)))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c3 x) (K.mul (c2 x) (c2 x)))) (K.neg (K.mul (dot4 K x x) ((c3 x))))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c3 x) (K.mul (c2 x) (c3 x)))) (K.neg (K.mul (dot4 K x x) ((c2 x))))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c3 x) (K.mul (c3 x) (c0 x)))) (K.neg (K.mul (dot4 K x x) ((c0 x))))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c3 x) (K.mul (c3 x) (c1 x)))) (K.neg (K.mul (dot4 K x x) ((c1 x))))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c3 x) (K.mul (c3 x) (c2 x)))) (K.neg (K.mul (dot4 K x x) ((c2 x))))),
   (fun x => K.add (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add K.one K.one)) (K.mul (c3 x) (K.mul (c3 x) (c3 x)))) (K.neg (K.mul (dot4 K x x) (K.add (K.add (c3 x) (c3 x)) (c3 x)))))]

def L3 : List (Q4 R → R) := L3a K ++ L3a K

def nine : R := K.add (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one))) K.one

def U3h (x y : Q4 R) : R :=
  K.add (K.mul (K.add (four K) (four K)) (K.mul (dot4 K x y) (K.mul (dot4 K x y) (dot4 K x y))))
    (K.neg (K.mul (four K) (K.mul (dot4 K x y) (K.mul (dot4 K x x) (dot4 K y y)))))

theorem chi3_gram (x y : Q4 R) : ker K (gl K (L3 K)) x y = K.mul (nine K) (U3h K x y) := by
  rw [ker_gl]
  simp only [L3, L3a, List.cons_append, List.nil_append, sumK, U3h, nine, four, dot4, c0, c1, c2, c3]
  lib_ring

/-- **Reflection positivity of the χ₃ crossing kernel.** -/
theorem chi3_rp (P : Positivity K) (F : Q4 R → R) (xs : List (Q4 R)) :
    P.nn (sumK K (fun x => sumK K (fun y => K.mul (K.mul (F x) (F y)) (K.mul (nine K) (U3h K x y))) xs) xs) := by
  have h := rp_nonneg K P F xs _ (allNN_gl K P (L3 K))
  rw [sumK_ext K _ _ (fun x => sumK_ext K _ _ (fun y => by rw [chi3_gram K x y]) xs)] at h
  exact h

end ChiGram3

#print axioms ChiGram3.chi3_gram
#print axioms ChiGram3.chi3_rp
