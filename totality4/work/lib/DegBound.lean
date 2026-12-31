/-
  lib/DegBound.lean — T46 shared library (G1925–G1928): degrees, homogeneity and scaling, coefficient bounds on the unit
  cube, and natural-number identities from the n-variable normal form.

    sumL, degMax, homogP, homogF      total degree of monomials; all monomials of toPF e of degree d          (G1925)
    scEnv, evM_sc, evP_sc, homog_scale  homogeneous of degree d ⇒ e(t·x) = t^d·e(x)                       (G1926)
    hiC, loC, hiSum, loSum, unit_bounds  0 ≤ x_i ≤ 1 ⇒ Σ min(c, 0) ≤ e(x) ≤ Σ max(c, 0)                    (G1927)
    natEnv, evalNat, posFree, eval_nat, nat_ident  identities of ℕ-valued expressions                       (G1928)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyNFast
import lib.IntRing

namespace LibDegBound
open DetChain LibRing YMChain LibBernCheck LibBernSub LibHandelman LibPolyN LibPolyNFast

def sumL : List Nat → Nat
  | [] => 0
  | k :: ks => k + sumL ks

def degMax : List (Int × List Nat) → Nat
  | [] => 0
  | t :: p => Nat.max (sumL t.2) (degMax p)

def homogP (d : Nat) : List (Int × List Nat) → Bool
  | [] => true
  | t :: p => Nat.beq (sumL t.2) d && homogP d p

def homogF (d : Nat) (e : PEN) : Bool := homogP d (toPF e)

def hiC : Int → Int
  | .ofNat n => .ofNat n
  | .negSucc _ => 0

def loC : Int → Int
  | .ofNat _ => 0
  | .negSucc n => .negSucc n

def hiSum : List (Int × List Nat) → Int
  | [] => 0
  | t :: p => hiC t.1 + hiSum p

def loSum : List (Int × List Nat) → Int
  | [] => 0
  | t :: p => loC t.1 + loSum p

def posFree : PEN → Bool
  | .c (.ofNat _) => true
  | .c (.negSucc _) => false
  | .v _ => true
  | .add a b => posFree a && posFree b
  | .mul a b => posFree a && posFree b
  | .neg _ => false
  | .pow a _ => posFree a

def getN : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => getN xs i

def evalNat (env : List Nat) : PEN → Nat
  | .c n => n.toNat
  | .v i => getN env i
  | .add a b => evalNat env a + evalNat env b
  | .mul a b => evalNat env a * evalNat env b
  | .neg _ => 0
  | .pow a k => evalNat env a ^ k

def natEnv : List Nat → List Int
  | [] => []
  | x :: xs => .ofNat x :: natEnv xs

section
variable {R : Type} (K : CRing R)

def scEnv (t : R) : List R → List R
  | [] => []
  | x :: xs => K.mul t x :: scEnv t xs

theorem evM_sc (t : R) : ∀ (env : List R) (m : List Nat), evM K (scEnv K t env) m = K.mul (pw K t (sumL m)) (evM K env m)
  | _, [] => by show K.one = K.mul K.one K.one; lib_ring
  | [], 0 :: ks => by
    show K.mul (pw K K.zero 0) (evM K [] ks) = K.mul (pw K t (0 + sumL ks)) (K.mul (pw K K.zero 0) (evM K [] ks))
    rw [Nat.zero_add]
    show K.mul K.one (evM K [] ks) = K.mul (pw K t (sumL ks)) (K.mul K.one (evM K [] ks))
    rw [show K.mul K.one (evM K [] ks) = evM K [] ks by generalize evM K [] ks = E; lib_ring]
    exact evM_sc t [] ks
  | [], (j + 1) :: ks => by
    show K.mul (pw K K.zero (j + 1)) (evM K [] ks) = K.mul (pw K t (j + 1 + sumL ks)) (K.mul (pw K K.zero (j + 1)) (evM K [] ks))
    show K.mul (K.mul (pw K K.zero j) K.zero) (evM K [] ks)
      = K.mul (pw K t (j + 1 + sumL ks)) (K.mul (K.mul (pw K K.zero j) K.zero) (evM K [] ks))
    generalize pw K K.zero j = P; generalize evM K [] ks = Q; generalize pw K t (j + 1 + sumL ks) = T; lib_ring
  | x :: xs, k :: ks => by
    show K.mul (pw K (K.mul t x) k) (evM K (scEnv K t xs) ks) = K.mul (pw K t (k + sumL ks)) (K.mul (pw K x k) (evM K xs ks))
    rw [LibEuler.mul_pw_r, evM_sc t xs ks, LibChebPow.pw_add]
    generalize pw K t k = A; generalize pw K x k = B; generalize pw K t (sumL ks) = C; generalize evM K xs ks = D; lib_ring

theorem evP_sc (t : R) (env : List R) (d : Nat) : ∀ p, homogP d p = true →
    evP K (scEnv K t env) p = K.mul (pw K t d) (evP K env p)
  | [], _ => by show K.zero = K.mul _ K.zero; generalize pw K t d = T; lib_ring
  | u :: p, h => by
    obtain ⟨h1, h2⟩ := and_true' h
    have hd : sumL u.2 = d := Nat.eq_of_beq_eq_true h1
    show K.add (K.mul (castZ K u.1) (evM K (scEnv K t env) u.2)) (evP K (scEnv K t env) p)
      = K.mul (pw K t d) (K.add (K.mul (castZ K u.1) (evM K env u.2)) (evP K env p))
    rw [evM_sc, evP_sc t env d p h2, hd]
    generalize castZ K u.1 = A; generalize pw K t d = T; generalize evM K env u.2 = M; generalize evP K env p = Q; lib_ring

/-- **G1926: homogeneous of degree d ⇒ e(t·x) = t^d·e(x).** -/
theorem homog_scale (e : PEN) (d : Nat) (h : homogF d e = true) (t : R) (env : List R) :
    evalEN K (scEnv K t env) e = K.mul (pw K t d) (evalEN K env e) := by
  rw [eval_toPF, eval_toPF]; exact evP_sc K t env d _ h

variable (O : ORing K)

def EnvUnit : List R → Prop
  | [] => True
  | x :: xs => (O.le K.zero x ∧ O.le x K.one) ∧ EnvUnit xs

theorem mul_le1 (a b : R) (ha : O.le K.zero a) (ha1 : O.le a K.one) (hb : O.le K.zero b) (hb1 : O.le b K.one) :
    O.le K.zero (K.mul a b) ∧ O.le (K.mul a b) K.one := by
  refine ⟨O.mul_nonneg _ _ ha hb, ?_⟩
  have e := O.mul_le_mul_right _ _ _ ha1 hb
  rw [show K.mul K.one b = b by lib_ring] at e
  exact O.le_trans _ _ _ e hb1

theorem pw_le1 (x : R) (hx : O.le K.zero x) (hx1 : O.le x K.one) : ∀ k, O.le K.zero (pw K x k) ∧ O.le (pw K x k) K.one
  | 0 => ⟨LibLCHeat.zero_le_one K O, O.le_refl _⟩
  | k + 1 => let ih := pw_le1 x hx hx1 k; mul_le1 K O _ _ ih.1 ih.2 hx hx1

theorem evM_le1 : ∀ (env : List R) (m : List Nat), EnvUnit K O env → O.le K.zero (evM K env m) ∧ O.le (evM K env m) K.one
  | _, [], _ => ⟨LibLCHeat.zero_le_one K O, O.le_refl _⟩
  | [], k :: ks, h =>
    let a := pw_le1 K O K.zero (O.le_refl _) (LibLCHeat.zero_le_one K O) k
    let b := evM_le1 [] ks h
    mul_le1 K O _ _ a.1 a.2 b.1 b.2
  | x :: xs, k :: ks, ⟨⟨hx, hx1⟩, hxs⟩ =>
    let a := pw_le1 K O x hx hx1 k
    let b := evM_le1 xs ks hxs
    mul_le1 K O _ _ a.1 a.2 b.1 b.2

theorem term_bounds (c : Int) (M : R) (hM : O.le K.zero M) (hM1 : O.le M K.one) :
    O.le (castZ K (loC c)) (K.mul (castZ K c) M) ∧ O.le (K.mul (castZ K c) M) (castZ K (hiC c)) := by
  cases c with
  | ofNat n =>
    have hc := LibLCHeat.castN_nonneg K O n
    refine ⟨?_, ?_⟩
    · show O.le K.zero (K.mul (castN K n) M); exact O.mul_nonneg _ _ hc hM
    · show O.le (K.mul (castN K n) M) (castN K n)
      have e := O.mul_le_mul_right _ _ _ hM1 hc
      rw [show K.mul M (castN K n) = K.mul (castN K n) M by lib_ring, show K.mul K.one (castN K n) = castN K n by lib_ring] at e
      exact e
  | negSucc n =>
    have hc := LibLCHeat.castN_nonneg K O (n + 1)
    refine ⟨?_, ?_⟩
    · show O.le (K.neg (castN K (n + 1))) (K.mul (K.neg (castN K (n + 1))) M)
      have e := O.mul_le_mul_right _ _ _ hM1 hc
      have e2 := O.add_le_add _ _ _ _ e (O.le_refl (K.add (K.neg (castN K (n + 1))) (K.neg (K.mul M (castN K (n + 1))))))
      rw [show K.add (K.mul M (castN K (n + 1))) (K.add (K.neg (castN K (n + 1))) (K.neg (K.mul M (castN K (n + 1)))))
            = K.neg (castN K (n + 1)) by generalize castN K (n + 1) = C; lib_ring,
        show K.add (K.mul K.one (castN K (n + 1))) (K.add (K.neg (castN K (n + 1))) (K.neg (K.mul M (castN K (n + 1)))))
            = K.mul (K.neg (castN K (n + 1))) M by generalize castN K (n + 1) = C; lib_ring] at e2
      exact e2
    · show O.le (K.mul (K.neg (castN K (n + 1))) M) K.zero
      have e := O.mul_nonneg _ _ hc hM
      have e2 := O.add_le_add _ _ _ _ e (O.le_refl (K.neg (K.mul (castN K (n + 1)) M)))
      rw [show K.add K.zero (K.neg (K.mul (castN K (n + 1)) M)) = K.mul (K.neg (castN K (n + 1))) M by
            generalize castN K (n + 1) = C; lib_ring,
        show K.add (K.mul (castN K (n + 1)) M) (K.neg (K.mul (castN K (n + 1)) M)) = K.zero by
            generalize castN K (n + 1) = C; lib_ring] at e2
      exact e2

theorem evP_bounds (env : List R) (henv : EnvUnit K O env) : ∀ p,
    O.le (castZ K (loSum p)) (evP K env p) ∧ O.le (evP K env p) (castZ K (hiSum p))
  | [] => ⟨O.le_refl _, O.le_refl _⟩
  | t :: p => by
    have hm := evM_le1 K O env t.2 henv
    have ht := term_bounds K O t.1 _ hm.1 hm.2
    have ih := evP_bounds env henv p
    refine ⟨?_, ?_⟩
    · show O.le (castZ K (loC t.1 + loSum p)) (K.add (K.mul (castZ K t.1) (evM K env t.2)) (evP K env p))
      rw [LibCastZ.castZ_add]; exact O.add_le_add _ _ _ _ ht.1 ih.1
    · show O.le (K.add (K.mul (castZ K t.1) (evM K env t.2)) (evP K env p)) (castZ K (hiC t.1 + hiSum p))
      rw [LibCastZ.castZ_add]; exact O.add_le_add _ _ _ _ ht.2 ih.2

/-- **G1927: on the unit cube, Σ min(c, 0) ≤ e(x) ≤ Σ max(c, 0)** (coefficients of the normal form). -/
theorem unit_bounds (e : PEN) (env : List R) (henv : EnvUnit K O env) :
    O.le (castZ K (loSum (toPF e))) (evalEN K env e) ∧ O.le (evalEN K env e) (castZ K (hiSum (toPF e))) := by
  rw [eval_toPF]; exact evP_bounds K O env henv _

end

theorem castN_intR : ∀ n : Nat, castN LibInt.intR n = Int.ofNat n
  | 0 => rfl
  | n + 1 => by
    show Int.add 1 (castN LibInt.intR n) = Int.ofNat (n + 1)
    rw [castN_intR n]; show Int.ofNat (1 + n) = Int.ofNat (n + 1); rw [Nat.add_comm]

theorem pw_intR (a : Nat) : ∀ k, pw LibInt.intR (Int.ofNat a) k = Int.ofNat (a ^ k)
  | 0 => rfl
  | k + 1 => by
    show Int.mul (pw LibInt.intR (Int.ofNat a) k) (Int.ofNat a) = Int.ofNat (a ^ k * a)
    rw [pw_intR a k]; rfl

theorem getV_nat : ∀ (env : List Nat) (i : Nat), getV LibInt.intR (natEnv env) i = Int.ofNat (getN env i)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => getV_nat xs i

theorem and_l {a b : Bool} (h : (a && b) = true) : a = true := (and_true' h).1
theorem and_r {a b : Bool} (h : (a && b) = true) : b = true := (and_true' h).2

theorem eval_nat (env : List Nat) : ∀ e : PEN, posFree e = true → evalEN LibInt.intR (natEnv env) e = Int.ofNat (evalNat env e)
  | .c (.ofNat n), _ => castN_intR n
  | .c (.negSucc _), h => Bool.noConfusion h
  | .v i, _ => getV_nat env i
  | .add a b, h => by
    show Int.add (evalEN LibInt.intR (natEnv env) a) (evalEN LibInt.intR (natEnv env) b) = _
    rw [eval_nat env a (and_l h), eval_nat env b (and_r h)]; rfl
  | .mul a b, h => by
    show Int.mul (evalEN LibInt.intR (natEnv env) a) (evalEN LibInt.intR (natEnv env) b) = _
    rw [eval_nat env a (and_l h), eval_nat env b (and_r h)]; rfl
  | .neg _, h => Bool.noConfusion h
  | .pow a k, h => by
    show pw LibInt.intR (evalEN LibInt.intR (natEnv env) a) k = _
    rw [eval_nat env a h, pw_intR]; rfl

/-- **G1928: identities of ℕ-valued expressions** from the normal form. -/
theorem nat_ident (e1 e2 : PEN) (h : identF e1 e2 = true) (h1 : posFree e1 = true) (h2 : posFree e2 = true)
    (env : List Nat) : evalNat env e1 = evalNat env e2 := by
  have e := identF_sound LibInt.intR e1 e2 h (natEnv env)
  rw [eval_nat env e1 h1, eval_nat env e2 h2] at e
  exact Int.ofNat.inj e

/-- (x₀ + x₁)² = x₀² + 2x₀x₁ + x₁² over ℕ -/
theorem nat_demo (a b : Nat) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 :=
  nat_ident (.pow (.add (.v 0) (.v 1)) 2) (.add (.add (.pow (.v 0) 2) (.mul (.mul (.c 2) (.v 0)) (.v 1))) (.pow (.v 1) 2))
    (by decide +kernel) rfl rfl [a, b]

theorem homog_ok : homogF 2 (.add (.pow (.v 0) 2) (.neg (.mul (.v 0) (.v 1)))) = true := by decide +kernel

end LibDegBound

#print axioms LibDegBound.evM_sc
#print axioms LibDegBound.evP_sc
#print axioms LibDegBound.homog_scale
#print axioms LibDegBound.mul_le1
#print axioms LibDegBound.pw_le1
#print axioms LibDegBound.evM_le1
#print axioms LibDegBound.term_bounds
#print axioms LibDegBound.evP_bounds
#print axioms LibDegBound.unit_bounds
#print axioms LibDegBound.castN_intR
#print axioms LibDegBound.pw_intR
#print axioms LibDegBound.getV_nat
#print axioms LibDegBound.eval_nat
#print axioms LibDegBound.nat_ident
#print axioms LibDegBound.nat_demo

#print axioms LibDegBound.and_l
#print axioms LibDegBound.and_r
#print axioms LibDegBound.homog_ok
