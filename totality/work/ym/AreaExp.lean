/-
  ym/AreaExp — T27, cycle 55: **the ℤ₂ area law as exponential decay in the minimal area**.
  With s = 2^(Dw)·t ≥ 0 and s + s ≤ 1 (strong coupling), under the hypotheses of wilson_area_law:
      N_W ≤ 2^(D|supp W|+1) · (s^(A_min) + s^(A_min)) · Z,   i.e.  ⟨W⟩ ≤ 2^(D|supp W|+2) (2^(Dw) t)^(A_min).
    nsm_mul, nsm_add, nsm_nmul, nsm_pow     the natural-number scalars
    pwR_mul, pwR_base                       exponent and base rules
    term_eq                                 2^(D(c+wA)+1)·[A ≥ m] t^A = 2^(Dc+1)·[A ≥ m] s^A
    wilson_exp                              the bound
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.AreaGeo

namespace AreaExp

open YMChain LinkIntegral GKS StrongZ2 S2cComp S2cSplit S2cFinal AnimalDeg AnimalSupp AnimalSum AnimalArea WilsonArea AreaGeo

section Main
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem nsm_mul (x : R) : ∀ k, nsm K k x = K.mul (nsm K k K.one) x
  | 0 => (DetChain.zero_mul' K x).symm
  | k + 1 => by
    show K.add x (nsm K k x) = K.mul (K.add K.one (nsm K k K.one)) x
    rw [nsm_mul x k, K.mul_comm (K.add _ _), K.distrib, K.mul_comm x K.one, K.one_mul, K.mul_comm x]

theorem nsm_add (x : R) (a : Nat) : ∀ b, nsm K (a + b) x = K.add (nsm K a x) (nsm K b x)
  | 0 => (DetChain.add_zero' K _).symm
  | b + 1 => by
    show K.add x (nsm K (a + b) x) = K.add (nsm K a x) (K.add x (nsm K b x))
    rw [nsm_add x a b, ← K.add_assoc, K.add_comm x, K.add_assoc]

theorem nsm_nmul (a : Nat) : ∀ b, nsm K (a * b) K.one = K.mul (nsm K a K.one) (nsm K b K.one)
  | 0 => (DetChain.mul_zero K _).symm
  | b + 1 => by
    show nsm K (a * b + a) K.one = K.mul (nsm K a K.one) (K.add K.one (nsm K b K.one))
    rw [nsm_add, nsm_nmul a b, K.distrib, K.mul_comm (nsm K a K.one) K.one, K.one_mul, K.add_comm]

theorem nsm_pow (a : Nat) : ∀ n, nsm K (a ^ n) K.one = pwR K (nsm K a K.one) n
  | 0 => DetChain.add_zero' K _
  | n + 1 => by
    show nsm K (a ^ n * a) K.one = K.mul (pwR K (nsm K a K.one) n) (nsm K a K.one)
    rw [nsm_nmul, nsm_pow a n]

theorem pwR_mul (x : R) (a : Nat) : ∀ b, pwR K x (a * b) = pwR K (pwR K x a) b
  | 0 => rfl
  | b + 1 => by
    show pwR K x (a * b + a) = K.mul (pwR K (pwR K x a) b) (pwR K x a)
    rw [pwR_add, pwR_mul x a b]

theorem pwR_base (x y : R) : ∀ n, pwR K (K.mul x y) n = K.mul (pwR K x n) (pwR K y n)
  | 0 => (K.one_mul K.one).symm
  | n + 1 => by
    show K.mul (pwR K (K.mul x y) n) (K.mul x y) = K.mul (K.mul (pwR K x n) x) (K.mul (pwR K y n) y)
    rw [pwR_base x y n]
    generalize pwR K x n = a; generalize pwR K y n = b
    rw [K.mul_assoc, ← K.mul_assoc b, K.mul_comm b x, K.mul_assoc x, ← K.mul_assoc a]

def tw : R := nsm K 2 K.one

theorem nsm_nn (h1 : O.le K.zero K.one) : ∀ k, O.le K.zero (nsm K k K.one)
  | 0 => O.le_refl _
  | k + 1 => by
    have := O.add_le_add _ _ _ _ h1 (nsm_nn h1 k)
    rw [K.zero_add] at this; exact this

theorem term_eq (t : R) (D c w m A : Nat) :
    nsm K (2 ^ (D * (c + w * A) + 1)) (gA K m t A) =
      K.mul (nsm K (2 ^ (D * c + 1)) K.one) (gA K m (K.mul (nsm K (2 ^ (D * w)) K.one) t) A) := by
  rw [nsm_mul]
  show K.mul (nsm K (2 ^ (D * (c + w * A) + 1)) K.one) (if m ≤ A then pwR K t A else K.zero) =
    K.mul (nsm K (2 ^ (D * c + 1)) K.one) (if m ≤ A then pwR K (K.mul (nsm K (2 ^ (D * w)) K.one) t) A else K.zero)
  by_cases h : m ≤ A
  · rw [FiniteRecChain.ite_pos' _ _ h, FiniteRecChain.ite_pos' _ _ h, pwR_base, nsm_pow, nsm_pow, nsm_pow, ← pwR_mul,
      ← K.mul_assoc, ← pwR_add]
    rw [show D * (c + w * A) + 1 = D * c + 1 + D * w * A by
      lib_nat]
  · rw [FiniteRecChain.ite_neg' _ _ h, FiniteRecChain.ite_neg' _ _ h, DetChain.mul_zero, DetChain.mul_zero]

theorem N_nn (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) (L : Nat) (P : List (List Nat))
    (hP : ∀ q, memL q P → q.length = L) : O.le K.zero (N K t L (zl L) P) := by
  have e0 := N_eq K t P (zl L) (fun q hq => (hP q hq).trans (len_zl L).symm)
  rw [len_zl] at e0
  rw [e0]
  exact O.mul_nonneg _ _ (two_pow_nn K O h1 L) (G_nn K O h1 t ht P (zl L))

/-- **ℤ₂ area law, exponential form: ⟨W⟩ ≤ 2^(D|supp W|+1) · 2 (2^(Dw) t)^(A_min) for 2·2^(Dw) t ≤ 1.** -/
theorem wilson_exp (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) (L : Nat) (nW : List Nat) (hW : nW.length = L)
    (P : List (List Nat)) (hP : ∀ q, memL q P → q.length = L) (D w Amin : Nat)
    (hD : allLe (degV P) D) (hw : allQ P w)
    (hmin : ∀ C : List Bool, P.length = C.length → evenAll (selS nW P C) = true → Amin ≤ cnt C)
    (hs : O.le (K.add (K.mul (nsm K (2 ^ (D * w)) K.one) t) (K.mul (nsm K (2 ^ (D * w)) K.one) t)) K.one) :
    O.le (N K t L nW P)
      (K.mul (K.mul (nsm K (2 ^ (D * nz nW + 1)) K.one)
        (K.add (pwR K (K.mul (nsm K (2 ^ (D * w)) K.one) t) Amin) (pwR K (K.mul (nsm K (2 ^ (D * w)) K.one) t) Amin)))
        (N K t L (zl L) P)) := by
  have hb := wilson_area_law K O h1 t ht L nW hW P hP D w Amin hD hw hmin
  have e : sumK K (fun A => nsm K (2 ^ (D * (nz nW + w * A) + 1)) (gA K Amin t A)) (rangeL P.length) =
      K.mul (nsm K (2 ^ (D * nz nW + 1)) K.one) (sumK K (gA K Amin (K.mul (nsm K (2 ^ (D * w)) K.one) t)) (rangeL P.length)) := by
    rw [mul_sumK]
    exact sumK_ext_mem K _ _ _ (fun A _ => term_eq K t D (nz nW) w Amin A)
  rw [e] at hb
  have s0 : O.le K.zero (K.mul (nsm K (2 ^ (D * w)) K.one) t) := O.mul_nonneg _ _ (nsm_nn K O h1 _) ht
  have g := geo_tail K O h1 _ s0 hs P.length Amin
  have g2 := O.mul_le_mul_right _ _ _ g (nsm_nn K O h1 (2 ^ (D * nz nW + 1)))
  rw [K.mul_comm (sumK K _ _), K.mul_comm (K.add _ _)] at g2
  exact O.le_trans _ _ _ hb (O.mul_le_mul_right _ _ _ g2 (N_nn K O h1 t ht L P hP))

end Main

end AreaExp

#print axioms AreaExp.nsm_mul
#print axioms AreaExp.nsm_add
#print axioms AreaExp.nsm_nmul
#print axioms AreaExp.nsm_pow
#print axioms AreaExp.pwR_mul
#print axioms AreaExp.pwR_base
#print axioms AreaExp.tw
#print axioms AreaExp.nsm_nn
#print axioms AreaExp.term_eq
#print axioms AreaExp.N_nn
#print axioms AreaExp.wilson_exp
