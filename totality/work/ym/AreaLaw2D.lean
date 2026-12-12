/-
  ym/AreaLaw2D — T45, cycle 11 (exact 2D ℤ₂): the area law for independent plaquettes.

  In axial gauge the plaquette variables are free coordinates (Planar.plaq_links, links_unique); with the
  Wilson weight w(u) = E_u (E_true = e^β, E_false = e^−β) they are independent. For a plaquette set A
  (the inside of a Wilson loop) and the remaining plaquettes:
    wilson_num    Σ_u Π_{p∈A} w(u_p) s(u_p) Π_{rest} w(u_p) = (E₊ − E₋)^|A| · (E₊ + E₋)^|rest|
    wilson_den    Σ_u Π_all w(u_p)                       = (E₊ + E₋)^(|A| + |rest|)
    area_law      num · (E₊ + E₋)^|A| = den · (E₊ − E₋)^|A|, i.e. ⟨W⟩ = tanh(β)^|A|
  (s(u) = ±1). So the 2D ℤ₂ Wilson loop obeys an exact area law with string tension −ln tanh β > 0 at
  every β: confinement and a gap at all couplings in two dimensions.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.LinkIntegral

namespace AreaLaw2D

open YMChain LinkIntegral

variable {R : Type} (K : DetChain.CRing R)

def w (Ep Em : R) (b : Bool) : R := match b with
  | true => Ep
  | false => Em

def ws (Ep Em : R) (b : Bool) : R := K.mul (w Ep Em b) (sgn K b)

def pwR' (x : R) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul x (pwR' x n)

theorem prodSum_app : ∀ (fs gs : List (Bool → R)), prodSum K (fs ++ gs) = K.mul (prodSum K fs) (prodSum K gs)
  | [], gs => (K.one_mul _).symm
  | f :: fs, gs => by
    show K.mul _ (prodSum K (fs ++ gs)) = K.mul (K.mul _ (prodSum K fs)) (prodSum K gs)
    rw [prodSum_app fs gs, K.mul_assoc]

theorem prodSum_rep (f : Bool → R) : ∀ n, prodSum K (List.replicate n f) = pwR' K (K.add (f true) (f false)) n
  | 0 => rfl
  | n + 1 => by
    show K.mul (K.add (f true) (f false)) (prodSum K (List.replicate n f)) = _
    rw [prodSum_rep f n]
    rfl

theorem ws_sum (Ep Em : R) : K.add (ws K Ep Em true) (ws K Ep Em false) = K.add Ep (K.neg Em) := by
  show K.add (K.mul Ep K.one) (K.mul Em (K.neg K.one)) = K.add Ep (K.neg Em)
  rw [K.mul_comm Ep, K.one_mul, K.mul_comm Em, DetChain.neg_mul_left, K.one_mul]

theorem wilson_num (Ep Em : R) (a b : Nat) :
    sumK K (prodF K (List.replicate a (ws K Ep Em) ++ List.replicate b (w Ep Em)))
      (bools (List.replicate a (ws K Ep Em) ++ List.replicate b (w Ep Em)).length)
    = K.mul (pwR' K (K.add Ep (K.neg Em)) a) (pwR' K (K.add Ep Em) b) := by
  rw [sum_prod_factor, prodSum_app, prodSum_rep, prodSum_rep, ws_sum]
  rfl

theorem wilson_den (Ep Em : R) (n : Nat) :
    sumK K (prodF K (List.replicate n (w Ep Em))) (bools (List.replicate n (w Ep Em)).length)
    = pwR' K (K.add Ep Em) n := by
  rw [sum_prod_factor, prodSum_rep]
  rfl

theorem pw_add' (x : R) (a : Nat) : ∀ b, pwR' K x (a + b) = K.mul (pwR' K x a) (pwR' K x b)
  | 0 => by show pwR' K x a = K.mul (pwR' K x a) K.one; rw [K.mul_comm, K.one_mul]
  | b + 1 => by
    show K.mul x (pwR' K x (a + b)) = K.mul (pwR' K x a) (K.mul x (pwR' K x b))
    rw [pw_add' x a b, ← K.mul_assoc, K.mul_comm x, K.mul_assoc]

/-- **Area law** (cross-multiplied): `num · (E₊+E₋)^|A| = den · (E₊−E₋)^|A|`. -/
theorem area_law (Ep Em : R) (a b : Nat) :
    K.mul (K.mul (pwR' K (K.add Ep (K.neg Em)) a) (pwR' K (K.add Ep Em) b)) (pwR' K (K.add Ep Em) a)
      = K.mul (pwR' K (K.add Ep Em) (a + b)) (pwR' K (K.add Ep (K.neg Em)) a) := by
  rw [Nat.add_comm a b, pw_add', K.mul_assoc, K.mul_comm (K.mul (pwR' K (K.add Ep Em) b) (pwR' K (K.add Ep Em) a))]

end AreaLaw2D

#print axioms AreaLaw2D.prodSum_app
#print axioms AreaLaw2D.prodSum_rep
#print axioms AreaLaw2D.ws_sum
#print axioms AreaLaw2D.wilson_num
#print axioms AreaLaw2D.wilson_den
#print axioms AreaLaw2D.pw_add'
#print axioms AreaLaw2D.area_law
