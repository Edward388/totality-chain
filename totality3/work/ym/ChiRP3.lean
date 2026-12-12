/-
  ym/ChiRP3 — T45, G35: a crossing kernel a₀ + a₁·χ₁ + a₂·(4χ₂) + a₃·(9χ₃) (homogeneous quaternion forms of ChiGram,
  ChiGram3) with a₀, …, a₃ ≥ 0 is a Gram kernel with nonnegative coefficients, hence reflection positive: weights with
  nonnegative character coefficients up to n = 3 (Migdal-cone weights truncated at L = 3). Lean 4 core only, no axioms.
-/
import ym.ChiGram3

namespace ChiRP3

open YMChain LinkIntegral ChiGram ChiGram3 WilsonGram

variable {R : Type} (K : DetChain.CRing R)

def chi2h (x y : Q4 R) : R :=
  K.mul (four K) (K.add (K.mul (four K) (K.mul (dot4 K x y) (dot4 K x y))) (K.neg (K.mul (dot4 K x x) (dot4 K y y))))

def kern (a0 a1 a2 a3 : R) (x y : Q4 R) : R :=
  K.add (K.mul a0 K.one) (K.add (K.mul a1 (K.add (dot4 K x y) (dot4 K x y)))
    (K.add (K.mul a2 (chi2h K x y)) (K.mul a3 (K.mul (nine K) (U3h K x y)))))

def LL (a0 a1 a2 a3 : R) : List (R × (Q4 R → R)) :=
  scaleG K a0 (oneG K) ++ (scaleG K a1 (gl K (L1 (R := R))) ++ (scaleG K a2 (gl K (L2 K)) ++ scaleG K a3 (gl K (L3 K))))

theorem ker_LL (a0 a1 a2 a3 : R) (x y : Q4 R) : ker K (LL K a0 a1 a2 a3) x y = kern K a0 a1 a2 a3 x y := by
  unfold LL kern chi2h
  rw [ker_app, ker_app, ker_app, ker_scale, ker_scale, ker_scale, ker_scale, ker_one, chi1_gram, chi2_gram, chi3_gram]

/-- **Reflection positivity for nonnegative character coefficients up to n = 3.** -/
theorem rp3 (P : Positivity K) (a0 a1 a2 a3 : R) (h0 : P.nn a0) (h1 : P.nn a1) (h2 : P.nn a2) (h3 : P.nn a3)
    (F : Q4 R → R) (xs : List (Q4 R)) :
    P.nn (sumK K (fun x => sumK K (fun y => K.mul (K.mul (F x) (F y)) (kern K a0 a1 a2 a3 x y)) xs) xs) := by
  have hL : AllNN K P (LL K a0 a1 a2 a3) :=
    allNN_app K P _ _ (allNN_scale K P _ h0 _ (allNN_one K P))
      (allNN_app K P _ _ (allNN_scale K P _ h1 _ (allNN_gl K P _))
        (allNN_app K P _ _ (allNN_scale K P _ h2 _ (allNN_gl K P _)) (allNN_scale K P _ h3 _ (allNN_gl K P _))))
  have h := rp_nonneg K P F xs _ hL
  rw [sumK_ext K _ _ (fun x => sumK_ext K _ _ (fun y => by rw [ker_LL K a0 a1 a2 a3 x y]) xs)] at h
  exact h

end ChiRP3

#print axioms ChiRP3.ker_LL
#print axioms ChiRP3.rp3
