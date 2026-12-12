/-
  lang/SL2Comm — SC_MAP step S2 (Lefschetz sl₂ relations): in any (not necessarily commutative) semiring, if
      L Λ = Λ L + h        ([L, Λ] = h)
      h L = L h + L + L    ([h, L] = 2L)
  then for every k
      Λ L^(k+1) + (k+1) · L^k h + k(k+1) · L^k = L^(k+1) Λ                               (lam_pow)
  (written additively, k(k+1) = tri2 k). Applied to a primitive class x (Λ x = 0, h x = (i − d) x) this gives
  Λ L^(k+1) x = (k+1)(d − i − k) L^k x, the formula that defines Λ on the Lefschetz decomposition.
    NSemiring        add (commutative monoid), mul (associative, unital), both distributive laws, 0 · a = 0
    nsmul, pw, tri2  n · x, x^k, tri2 (k + 1) = (k + 1) + (k + 1) + tri2 k (= k(k + 1))
  Lean 4 core only; proofs by hand, no axioms.
-/

namespace SL2Comm

/-- a semiring whose multiplication need not commute. -/
structure NSemiring (R : Type) where
  add : R → R → R
  mul : R → R → R
  zero : R
  one : R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  ldistrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  rdistrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  zero_mul : ∀ a, mul zero a = zero

section
variable {R : Type} (S : NSemiring R)

/-- n · x. -/
def nsmul : Nat → R → R
  | 0, _ => S.zero
  | n + 1, x => S.add (nsmul n x) x

/-- x^k. -/
def pw (x : R) : Nat → R
  | 0 => S.one
  | k + 1 => S.mul (pw x k) x

/-- tri2 k = k(k + 1). -/
def tri2 : Nat → Nat
  | 0 => 0
  | k + 1 => (k + 1) + (k + 1) + tri2 k

theorem add_zero (a : R) : S.add a S.zero = a := (S.add_comm a S.zero).trans (S.zero_add a)

/-- (p + q) + (x + y) = (p + x) + (q + y). -/
theorem add_mid4 (p q x y : R) : S.add (S.add p q) (S.add x y) = S.add (S.add p x) (S.add q y) :=
  calc S.add (S.add p q) (S.add x y) = S.add p (S.add q (S.add x y)) := S.add_assoc p q _
    _ = S.add p (S.add (S.add q x) y) := by rw [S.add_assoc q x y]
    _ = S.add p (S.add (S.add x q) y) := by rw [S.add_comm q x]
    _ = S.add p (S.add x (S.add q y)) := by rw [S.add_assoc x q y]
    _ = S.add (S.add p x) (S.add q y) := (S.add_assoc p x _).symm

theorem nsmul_plus (a : Nat) (x : R) : ∀ b, nsmul S (a + b) x = S.add (nsmul S a x) (nsmul S b x)
  | 0 => (add_zero S _).symm
  | b + 1 => by
    show S.add (nsmul S (a + b) x) x = S.add (nsmul S a x) (S.add (nsmul S b x) x)
    rw [nsmul_plus a x b, S.add_assoc]

theorem nsmul_distrib (x y : R) : ∀ a, nsmul S a (S.add x y) = S.add (nsmul S a x) (nsmul S a y)
  | 0 => (S.zero_add S.zero).symm
  | a + 1 => by
    show S.add (nsmul S a (S.add x y)) (S.add x y) = S.add (S.add (nsmul S a x) x) (S.add (nsmul S a y) y)
    rw [nsmul_distrib x y a, add_mid4 S]

theorem nsmul_mul (x y : R) : ∀ a, S.mul (nsmul S a x) y = nsmul S a (S.mul x y)
  | 0 => S.zero_mul y
  | a + 1 => by
    show S.mul (S.add (nsmul S a x) x) y = S.add (nsmul S a (S.mul x y)) (S.mul x y)
    rw [S.rdistrib, nsmul_mul x y a]

/-- the additive bookkeeping of the induction step (atoms A, B, C; p = k + 1, q = tri2 k). -/
theorem step_ac (A B C : R) (p q : Nat) :
    S.add (S.add A (nsmul S (p + 1) B)) (nsmul S (p + p + q) C)
      = S.add (S.add (S.add A (nsmul S p (S.add (S.add B C) C))) (nsmul S q C)) B := by
  rw [nsmul_distrib S (S.add B C) C p, nsmul_distrib S B C p, nsmul_plus S (p + p) C q, nsmul_plus S p C p]
  show S.add (S.add A (S.add (nsmul S p B) B)) (S.add (S.add (nsmul S p C) (nsmul S p C)) (nsmul S q C))
      = S.add (S.add (S.add A (S.add (S.add (nsmul S p B) (nsmul S p C)) (nsmul S p C))) (nsmul S q C)) B
  -- name the atoms
  generalize nsmul S p B = pB
  generalize nsmul S p C = pC
  generalize nsmul S q C = qC
  calc S.add (S.add A (S.add pB B)) (S.add (S.add pC pC) qC)
      = S.add A (S.add (S.add pB B) (S.add (S.add pC pC) qC)) := S.add_assoc _ _ _
    _ = S.add A (S.add pB (S.add B (S.add (S.add pC pC) qC))) := by
          rw [S.add_assoc pB B (S.add (S.add pC pC) qC)]
    _ = S.add A (S.add pB (S.add (S.add (S.add pC pC) qC) B)) := by
          rw [S.add_comm B (S.add (S.add pC pC) qC)]
    _ = S.add A (S.add pB (S.add (S.add pC pC) (S.add qC B))) := by rw [S.add_assoc (S.add pC pC) qC B]
    _ = S.add A (S.add (S.add pB (S.add pC pC)) (S.add qC B)) := by
          rw [← S.add_assoc pB (S.add pC pC) (S.add qC B)]
    _ = S.add A (S.add (S.add (S.add pB pC) pC) (S.add qC B)) := by rw [← S.add_assoc pB pC pC]
    _ = S.add (S.add A (S.add (S.add pB pC) pC)) (S.add qC B) := (S.add_assoc _ _ _).symm
    _ = S.add (S.add (S.add A (S.add (S.add pB pC) pC)) qC) B := (S.add_assoc _ _ _).symm

/-- **Λ L^(k+1) + (k+1) L^k h + k(k+1) L^k = L^(k+1) Λ.** -/
theorem lam_pow (L Λ h : R) (hLΛ : S.mul L Λ = S.add (S.mul Λ L) h)
    (hhL : S.mul h L = S.add (S.add (S.mul L h) L) L) : ∀ k : Nat,
    S.add (S.add (S.mul Λ (pw S L (k + 1))) (nsmul S (k + 1) (S.mul (pw S L k) h))) (nsmul S (tri2 k) (pw S L k))
      = S.mul (pw S L (k + 1)) Λ
  | 0 => by
    show S.add (S.add (S.mul Λ (S.mul S.one L)) (S.add S.zero (S.mul S.one h))) S.zero = S.mul (S.mul S.one L) Λ
    rw [S.one_mul L, S.one_mul h, S.zero_add h, add_zero S, hLΛ]
  | k + 1 => by
    have ih := lam_pow L Λ h hLΛ hhL k
    -- multiply the k-th identity by L on the right
    have e1 : S.mul (S.add (S.add (S.mul Λ (pw S L (k + 1))) (nsmul S (k + 1) (S.mul (pw S L k) h)))
        (nsmul S (tri2 k) (pw S L k))) L = S.mul (S.mul (pw S L (k + 1)) Λ) L := by rw [ih]
    -- left side of e1, term by term
    have tA : S.mul (S.mul Λ (pw S L (k + 1))) L = S.mul Λ (pw S L (k + 2)) := S.mul_assoc _ _ _
    have tB : S.mul (nsmul S (k + 1) (S.mul (pw S L k) h)) L
        = nsmul S (k + 1) (S.add (S.add (S.mul (S.mul (pw S L k) L) h) (S.mul (pw S L k) L)) (S.mul (pw S L k) L)) := by
      rw [nsmul_mul S, S.mul_assoc (pw S L k) h L, hhL, S.ldistrib, S.ldistrib, ← S.mul_assoc (pw S L k) L h]
    have tC : S.mul (nsmul S (tri2 k) (pw S L k)) L = nsmul S (tri2 k) (pw S L (k + 1)) := nsmul_mul S _ _ _
    rw [S.rdistrib, S.rdistrib, tA, tB, tC] at e1
    -- right side: L^(k+2) Λ = L^(k+1) Λ L + L^(k+1) h
    have eR : S.mul (pw S L (k + 2)) Λ = S.add (S.mul (S.mul (pw S L (k + 1)) Λ) L) (S.mul (pw S L (k + 1)) h) := by
      show S.mul (S.mul (pw S L (k + 1)) L) Λ = _
      rw [S.mul_assoc (pw S L (k + 1)) L Λ, hLΛ, S.ldistrib, ← S.mul_assoc (pw S L (k + 1)) Λ L]
    rw [eR, ← e1]
    exact step_ac S _ _ _ (k + 1) (tri2 k)

end

end SL2Comm

#print axioms SL2Comm.nsmul
#print axioms SL2Comm.pw
#print axioms SL2Comm.tri2
#print axioms SL2Comm.add_zero
#print axioms SL2Comm.add_mid4
#print axioms SL2Comm.nsmul_plus
#print axioms SL2Comm.nsmul_distrib
#print axioms SL2Comm.nsmul_mul
#print axioms SL2Comm.step_ac
#print axioms SL2Comm.lam_pow
