/-
  lang/AbsPair — T49 (O3') (ii'), abstract step: **B·J(B) = Π (x_i y_i)^k for paired exponents**.
  In a commutative ring with a multiplicative J (J 1 = 1), entries (x_i, y_i, a_i, b_i) with J x_i = y_i, J y_i = x_i and
  a_i + b_i = k: for B = Π x_i^(a_i) y_i^(b_i),
    J_pw       J(x^n) = J(x)^n
    pair_one   x^a y^b · y^a x^b = (x y)^(a+b)
    pair_prod  B·J(B) = Π (x_i y_i)^k
  Use: x = σ_d(α), y = σ_(−d)(α) over d = 1, …, (ℓ−1)/2, J = σ_(−1), a = v_d, b = v_(ℓ−d), a + b = ℓ − 2:
  B·B̄ = N(α)^(ℓ−2) with no reindexing of products.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.SymProdW

namespace AbsPair

open Frobenius

variable {R : Type} (K : DetChain.CRing R) (J : R → R) (hJm : ∀ a b, J (K.mul a b) = K.mul (J a) (J b))
  (hJ1 : J K.one = K.one)

include hJm hJ1 in
theorem J_pw (x : R) : ∀ n, J (pw K x n) = pw K (J x) n
  | 0 => hJ1
  | n + 1 => by
    show J (K.mul (pw K x n) x) = K.mul (pw K (J x) n) (J x)
    rw [hJm, J_pw x n]

theorem pair_one (x y : R) (a b : Nat) :
    K.mul (K.mul (pw K x a) (pw K y b)) (K.mul (pw K y a) (pw K x b)) = pw K (K.mul x y) (a + b) := by
  rw [pw_mul, SymProdW.pw_add, SymProdW.pw_add]
  generalize pw K x a = xa
  generalize pw K x b = xb
  generalize pw K y a = ya
  generalize pw K y b = yb
  lib_ring

def Bp : List (R × R × Nat × Nat) → R
  | [] => K.one
  | e :: es => K.mul (K.mul (pw K e.1 e.2.2.1) (pw K e.2.1 e.2.2.2)) (Bp es)

def Np (k : Nat) : List (R × R × Nat × Nat) → R
  | [] => K.one
  | e :: es => K.mul (pw K (K.mul e.1 e.2.1) k) (Np k es)

def Good (k : Nat) : List (R × R × Nat × Nat) → Prop
  | [] => True
  | e :: es => (J e.1 = e.2.1 ∧ J e.2.1 = e.1 ∧ e.2.2.1 + e.2.2.2 = k) ∧ Good k es

include hJm hJ1 in
/-- **B·J(B) = Π (x_i y_i)^k**. -/
theorem pair_prod (k : Nat) : ∀ l, Good J k l → K.mul (Bp K l) (J (Bp K l)) = Np K k l
  | [], _ => by
    show K.mul K.one (J K.one) = K.one
    rw [hJ1]; lib_ring
  | e :: es, ⟨⟨h1, h2, h3⟩, hg⟩ => by
    show K.mul (K.mul (K.mul (pw K e.1 e.2.2.1) (pw K e.2.1 e.2.2.2)) (Bp K es))
        (J (K.mul (K.mul (pw K e.1 e.2.2.1) (pw K e.2.1 e.2.2.2)) (Bp K es)))
      = K.mul (pw K (K.mul e.1 e.2.1) k) (Np K k es)
    rw [hJm, hJm, J_pw K J hJm hJ1, J_pw K J hJm hJ1, h1, h2, ← pair_prod k es hg, ← h3, ← pair_one]
    generalize pw K e.1 e.2.2.1 = A
    generalize pw K e.2.1 e.2.2.2 = Bb
    generalize pw K e.2.1 e.2.2.1 = C
    generalize pw K e.1 e.2.2.2 = D
    generalize Bp K es = E
    generalize J E = F
    lib_ring

end AbsPair

#print axioms AbsPair.J_pw
#print axioms AbsPair.pair_one
#print axioms AbsPair.pair_prod
