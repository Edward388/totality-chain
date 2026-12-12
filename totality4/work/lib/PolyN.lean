/-
  lib/PolyN.lean — T46 shared library (G1915–G1917): sparse polynomials in any number of variables with a computable
  normal form, a reflection identity checker, and Handelman certificates in n variables.
  A polynomial is a list of terms (c, e): c ∈ ℤ, e = exponent list (variable i has exponent e_i; trailing zeros dropped).

    evM, evP           Π x_i^(e_i), Σ c·x^e  (env : List R, missing variables are 0)
    insT               insert a term, merging equal monomials and deleting zero coefficients
    addP, mulP, negP, powP, ev_insT, ev_addP, ev_mulP, ev_negP, ev_powP
    PEN, evalEN, toP, eval_toP      expressions with variables v i, evalEN e env = evP env (toP e)
    identN, ident_sound            toP (e1 − e2) = [] ⇒ evalEN e1 = evalEN e2                    (G1916)
    nnN, nn_sound                  all coefficients ≥ 0, all variables ≥ 0 ⇒ evalEN e ≥ 0
    handelN, handelN_sound         P − Σ λ ∏ g_i^(e_i) has coefficients ≥ 0, variables and g_i ≥ 0 ⇒ P ≥ 0   (G1917)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Handelman

namespace LibPolyN
open DetChain LibRing YMChain LibBernCheck LibBernSub LibHandelman

def addExp : List Nat → List Nat → List Nat
  | [], b => b
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: addExp as bs

def ltM : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => Nat.blt a b || (Nat.beq a b && ltM as bs)

def insT (t : Int × List Nat) : List (Int × List Nat) → List (Int × List Nat)
  | [] => match decide (t.1 = 0) with
    | true => []
    | false => [t]
  | u :: us => match decide (t.2 = u.2) with
    | true => match decide (t.1 + u.1 = 0) with
      | true => us
      | false => (t.1 + u.1, u.2) :: us
    | false => match ltM t.2 u.2 with
      | true => t :: u :: us
      | false => u :: insT t us

def addP : List (Int × List Nat) → List (Int × List Nat) → List (Int × List Nat)
  | [], q => q
  | t :: p, q => insT t (addP p q)

def mulT (t : Int × List Nat) : List (Int × List Nat) → List (Int × List Nat) → List (Int × List Nat)
  | [], acc => acc
  | u :: us, acc => insT (t.1 * u.1, addExp t.2 u.2) (mulT t us acc)

def mulP : List (Int × List Nat) → List (Int × List Nat) → List (Int × List Nat)
  | [], _ => []
  | t :: p, q => mulT t q (mulP p q)

def negP : List (Int × List Nat) → List (Int × List Nat)
  | [] => []
  | t :: p => (-t.1, t.2) :: negP p

def powP (p : List (Int × List Nat)) : Nat → List (Int × List Nat)
  | 0 => [(1, [])]
  | k + 1 => mulP (powP p k) p

def unitE : Nat → List Nat
  | 0 => [1]
  | i + 1 => 0 :: unitE i

inductive PEN where
  | c (n : Int)
  | v (i : Nat)
  | add (a b : PEN)
  | mul (a b : PEN)
  | neg (a : PEN)
  | pow (a : PEN) (k : Nat)

def toP : PEN → List (Int × List Nat)
  | .c n => insT (n, []) []
  | .v i => [(1, unitE i)]
  | .add a b => addP (toP a) (toP b)
  | .mul a b => mulP (toP a) (toP b)
  | .neg a => negP (toP a)
  | .pow a k => powP (toP a) k

def isNil : List (Int × List Nat) → Bool
  | [] => true
  | _ :: _ => false

def identN (e1 e2 : PEN) : Bool := isNil (toP (.add e1 (.neg e2)))

def nnCoef : List (Int × List Nat) → Bool
  | [] => true
  | t :: p => decide (0 ≤ t.1) && nnCoef p

def nnN (e : PEN) : Bool := nnCoef (toP e)

def prodN : List PEN → List Nat → PEN
  | [], _ => .c 1
  | _ :: _, [] => .c 1
  | g :: gs, k :: ks => .mul (.pow g k) (prodN gs ks)

def handelEN (gs : List PEN) : List (Nat × List Nat) → PEN
  | [] => .c 0
  | (l, e) :: ts => .add (.mul (.c (Int.ofNat l)) (prodN gs e)) (handelEN gs ts)

def handelN (P : PEN) (gs : List PEN) (ts : List (Nat × List Nat)) : Bool := nnN (.add P (.neg (handelEN gs ts)))

section
variable {R : Type} (K : CRing R)

def getV : List R → Nat → R
  | [], _ => K.zero
  | x :: _, 0 => x
  | _ :: xs, i + 1 => getV xs i

def evM : List R → List Nat → R
  | _, [] => K.one
  | [], k :: ks => K.mul (pw K K.zero k) (evM [] ks)
  | x :: xs, k :: ks => K.mul (pw K x k) (evM xs ks)

def evT (env : List R) (t : Int × List Nat) : R := K.mul (castZ K t.1) (evM K env t.2)

def evP (env : List R) : List (Int × List Nat) → R
  | [] => K.zero
  | t :: p => K.add (evT K env t) (evP env p)

def evalEN (env : List R) : PEN → R
  | .c n => castZ K n
  | .v i => getV K env i
  | .add a b => K.add (evalEN env a) (evalEN env b)
  | .mul a b => K.mul (evalEN env a) (evalEN env b)
  | .neg a => K.neg (evalEN env a)
  | .pow a k => pw K (evalEN env a) k

theorem evM_addExp : ∀ (env : List R) (a b : List Nat), evM K env (addExp a b) = K.mul (evM K env a) (evM K env b)
  | env, [], b => by
    show evM K env b = K.mul (evM K env []) (evM K env b)
    cases env <;> (show _ = K.mul K.one _; generalize evM K _ b = B; lib_ring)
  | [], a :: as, [] => by
    show evM K [] (a :: as) = K.mul (evM K [] (a :: as)) K.one; generalize evM K [] (a :: as) = B; lib_ring
  | x :: xs, a :: as, [] => by
    show evM K (x :: xs) (a :: as) = K.mul (evM K (x :: xs) (a :: as)) K.one
    generalize evM K (x :: xs) (a :: as) = B; lib_ring
  | [], a :: as, b :: bs => by
    show K.mul (pw K K.zero (a + b)) (evM K [] (addExp as bs))
      = K.mul (K.mul (pw K K.zero a) (evM K [] as)) (K.mul (pw K K.zero b) (evM K [] bs))
    rw [LibChebPow.pw_add, evM_addExp [] as bs]
    generalize pw K K.zero a = A; generalize pw K K.zero b = B; generalize evM K [] as = C; generalize evM K [] bs = D; lib_ring
  | x :: xs, a :: as, b :: bs => by
    show K.mul (pw K x (a + b)) (evM K xs (addExp as bs))
      = K.mul (K.mul (pw K x a) (evM K xs as)) (K.mul (pw K x b) (evM K xs bs))
    rw [LibChebPow.pw_add, evM_addExp xs as bs]
    generalize pw K x a = A; generalize pw K x b = B; generalize evM K xs as = C; generalize evM K xs bs = D; lib_ring

theorem ev_insT (env : List R) (t : Int × List Nat) : ∀ p, evP K env (insT t p) = K.add (evT K env t) (evP K env p)
  | [] => by
    cases h : decide (t.1 = 0) with
    | true =>
      have h0 : t.1 = 0 := of_decide_eq_true h
      show evP K env (match decide (t.1 = 0) with | true => [] | false => [t]) = _
      rw [h]
      show K.zero = K.add (K.mul (castZ K t.1) (evM K env t.2)) K.zero
      rw [h0]; show K.zero = K.add (K.mul K.zero _) K.zero; generalize evM K env t.2 = M; lib_ring
    | false =>
      show evP K env (match decide (t.1 = 0) with | true => [] | false => [t]) = _
      rw [h]; rfl
  | u :: us => by
    show evP K env (match decide (t.2 = u.2) with
      | true => match decide (t.1 + u.1 = 0) with
        | true => us
        | false => (t.1 + u.1, u.2) :: us
      | false => match ltM t.2 u.2 with
        | true => t :: u :: us
        | false => u :: insT t us) = _
    cases h : decide (t.2 = u.2) with
    | true =>
      have he : t.2 = u.2 := of_decide_eq_true h
      show evP K env (match decide (t.1 + u.1 = 0) with | true => us | false => (t.1 + u.1, u.2) :: us) =
        K.add (K.mul (castZ K t.1) (evM K env t.2)) (K.add (K.mul (castZ K u.1) (evM K env u.2)) (evP K env us))
      rw [he]
      have hs : K.add (K.mul (castZ K t.1) (evM K env u.2)) (K.add (K.mul (castZ K u.1) (evM K env u.2)) (evP K env us))
          = K.add (K.mul (castZ K (t.1 + u.1)) (evM K env u.2)) (evP K env us) := by
        rw [LibCastZ.castZ_add]; generalize castZ K t.1 = A; generalize castZ K u.1 = B; generalize evM K env u.2 = M
        generalize evP K env us = Q; lib_ring
      rw [hs]
      cases h2 : decide (t.1 + u.1 = 0) with
      | true =>
        have h0 : t.1 + u.1 = 0 := of_decide_eq_true h2
        show evP K env us = _
        rw [h0]; show _ = K.add (K.mul K.zero _) _; generalize evM K env u.2 = M; generalize evP K env us = Q; lib_ring
      | false => rfl
    | false =>
      cases h3 : ltM t.2 u.2 with
      | true => rfl
      | false =>
        show K.add (evT K env u) (evP K env (insT t us)) = K.add (evT K env t) (K.add (evT K env u) (evP K env us))
        rw [ev_insT env t us]
        generalize evT K env u = A; generalize evT K env t = B; generalize evP K env us = Q; lib_ring

theorem ev_addP (env : List R) : ∀ p q, evP K env (addP p q) = K.add (evP K env p) (evP K env q)
  | [], q => by show evP K env q = K.add K.zero _; generalize evP K env q = Q; lib_ring
  | t :: p, q => by
    show evP K env (insT t (addP p q)) = K.add (K.add (evT K env t) (evP K env p)) (evP K env q)
    rw [ev_insT, ev_addP env p q]
    generalize evT K env t = A; generalize evP K env p = B; generalize evP K env q = Q; lib_ring

theorem ev_mulT (env : List R) (t : Int × List Nat) : ∀ q acc,
    evP K env (mulT t q acc) = K.add (K.mul (evT K env t) (evP K env q)) (evP K env acc)
  | [], acc => by show evP K env acc = K.add (K.mul _ K.zero) _; generalize evP K env acc = Q; generalize evT K env t = T; lib_ring
  | u :: us, acc => by
    show evP K env (insT (t.1 * u.1, addExp t.2 u.2) (mulT t us acc)) = K.add (K.mul (evT K env t) (K.add (evT K env u) (evP K env us))) _
    rw [ev_insT, ev_mulT env t us acc]
    show K.add (K.mul (castZ K (t.1 * u.1)) (evM K env (addExp t.2 u.2))) _
      = K.add (K.mul (K.mul (castZ K t.1) (evM K env t.2)) (K.add (K.mul (castZ K u.1) (evM K env u.2)) _)) _
    show K.add _ (K.add (K.mul (K.mul (castZ K t.1) (evM K env t.2)) (evP K env us)) (evP K env acc)) = _
    rw [LibCastZ.castZ_mul, evM_addExp]
    generalize castZ K t.1 = A; generalize castZ K u.1 = B; generalize evM K env t.2 = M; generalize evM K env u.2 = N
    generalize evP K env us = Q; generalize evP K env acc = S; lib_ring

theorem ev_mulP (env : List R) : ∀ p q, evP K env (mulP p q) = K.mul (evP K env p) (evP K env q)
  | [], _ => by show K.zero = K.mul K.zero _; lib_ring
  | t :: p, q => by
    show evP K env (mulT t q (mulP p q)) = K.mul (K.add (evT K env t) (evP K env p)) (evP K env q)
    rw [ev_mulT, ev_mulP env p q]
    generalize evT K env t = A; generalize evP K env p = B; generalize evP K env q = Q; lib_ring

theorem ev_negP (env : List R) : ∀ p, evP K env (negP p) = K.neg (evP K env p)
  | [] => by show K.zero = K.neg K.zero; lib_ring
  | t :: p => by
    show K.add (K.mul (castZ K (-t.1)) (evM K env t.2)) (evP K env (negP p)) = K.neg (K.add (K.mul (castZ K t.1) (evM K env t.2)) _)
    rw [LibCastZ.castZ_neg, ev_negP env p]
    generalize castZ K t.1 = A; generalize evM K env t.2 = M; generalize evP K env p = Q; lib_ring

theorem ev_powP (env : List R) (p : List (Int × List Nat)) : ∀ k, evP K env (powP p k) = pw K (evP K env p) k
  | 0 => by
    show K.add (K.mul (castZ K 1) (evM K env [])) K.zero = K.one
    cases env <;> (show K.add (K.mul (K.add K.one K.zero) K.one) K.zero = K.one; lib_ring)
  | k + 1 => by
    show evP K env (mulP (powP p k) p) = K.mul (pw K (evP K env p) k) (evP K env p)
    rw [ev_mulP, ev_powP env p k]

theorem evM_unitE : ∀ (env : List R) (i : Nat), evM K env (unitE i) = getV K env i
  | [], 0 => by show K.mul (K.mul K.one K.zero) K.one = K.zero; lib_ring
  | x :: _, 0 => by show K.mul (K.mul K.one x) K.one = x; lib_ring
  | [], i + 1 => by
    show K.mul K.one (evM K [] (unitE i)) = K.zero
    rw [evM_unitE [] i]; show K.mul K.one K.zero = K.zero; lib_ring
  | _ :: xs, i + 1 => by
    show K.mul K.one (evM K xs (unitE i)) = getV K xs i
    rw [evM_unitE xs i]; generalize getV K xs i = V; lib_ring

/-- **The normal form is correct:** evalEN env e = evP env (toP e). -/
theorem eval_toP (env : List R) : ∀ e : PEN, evalEN K env e = evP K env (toP e)
  | .c n => by
    show castZ K n = evP K env (insT (n, []) [])
    rw [ev_insT]
    show castZ K n = K.add (K.mul (castZ K n) (evM K env [])) K.zero
    cases env <;> (show castZ K n = K.add (K.mul (castZ K n) K.one) K.zero; generalize castZ K n = C; lib_ring)
  | .v i => by
    show getV K env i = K.add (K.mul (castZ K 1) (evM K env (unitE i))) K.zero
    rw [evM_unitE]; show _ = K.add (K.mul (K.add K.one K.zero) _) K.zero; generalize getV K env i = V; lib_ring
  | .add a b => by
    show K.add (evalEN K env a) (evalEN K env b) = evP K env (addP (toP a) (toP b))
    rw [ev_addP, eval_toP env a, eval_toP env b]
  | .mul a b => by
    show K.mul (evalEN K env a) (evalEN K env b) = evP K env (mulP (toP a) (toP b))
    rw [ev_mulP, eval_toP env a, eval_toP env b]
  | .neg a => by
    show K.neg (evalEN K env a) = evP K env (negP (toP a))
    rw [ev_negP, eval_toP env a]
  | .pow a k => by
    show pw K (evalEN K env a) k = evP K env (powP (toP a) k)
    rw [ev_powP, eval_toP env a]

/-- **G1916: reflection identity check.** -/
theorem ident_sound (e1 e2 : PEN) (h : identN e1 e2 = true) (env : List R) : evalEN K env e1 = evalEN K env e2 := by
  have h0 : evalEN K env (.add e1 (.neg e2)) = K.zero := by
    rw [eval_toP]
    cases hp : toP (.add e1 (.neg e2)) with
    | nil => rfl
    | cons t p =>
      have h' : isNil (toP (.add e1 (.neg e2))) = true := h
      rw [hp] at h'; exact Bool.noConfusion h'
  have h1 : K.add (evalEN K env e1) (K.neg (evalEN K env e2)) = K.zero := h0
  have h2 : evalEN K env e1 = K.add (K.add (evalEN K env e1) (K.neg (evalEN K env e2))) (evalEN K env e2) := by
    generalize evalEN K env e1 = A; generalize evalEN K env e2 = B; lib_ring
  rw [h2, h1]; generalize evalEN K env e2 = B; lib_ring

variable (O : ORing K)

def EnvNN : List R → Prop
  | [] => True
  | x :: xs => O.le K.zero x ∧ EnvNN xs

theorem evM_nn : ∀ (env : List R) (e : List Nat), EnvNN K O env → O.le K.zero (evM K env e)
  | _, [], _ => LibLCHeat.zero_le_one K O
  | [], k :: ks, h => O.mul_nonneg _ _ (LibChebPow.pw_nonneg K O _ (O.le_refl _) k) (evM_nn [] ks h)
  | _ :: xs, k :: ks, ⟨hx, hxs⟩ => O.mul_nonneg _ _ (LibChebPow.pw_nonneg K O _ hx k) (evM_nn xs ks hxs)

theorem evP_nn (env : List R) (henv : EnvNN K O env) : ∀ p, nnCoef p = true → O.le K.zero (evP K env p)
  | [], _ => O.le_refl _
  | t :: p, h => by
    obtain ⟨h1, h2⟩ := and_true' h
    exact nn_add K O _ _ (O.mul_nonneg _ _ (castZ_nn K O _ (of_decide_eq_true h1)) (evM_nn K O env t.2 henv))
      (evP_nn env henv p h2)

/-- **Nonnegative coefficients ⇒ nonnegative value** on the positive orthant. -/
theorem nn_sound (e : PEN) (h : nnN e = true) (env : List R) (henv : EnvNN K O env) : O.le K.zero (evalEN K env e) := by
  rw [eval_toP]; exact evP_nn K O env henv _ h

def GensNNN (env : List R) : List PEN → Prop
  | [] => True
  | g :: gs => O.le K.zero (evalEN K env g) ∧ GensNNN env gs

theorem prodN_nn (env : List R) : ∀ (gs : List PEN) (e : List Nat), GensNNN K O env gs → O.le K.zero (evalEN K env (prodN gs e))
  | [], _, _ => by
    show O.le K.zero (K.add K.one K.zero); rw [show K.add K.one K.zero = K.one by lib_ring]; exact LibLCHeat.zero_le_one K O
  | _ :: _, [], _ => by
    show O.le K.zero (K.add K.one K.zero); rw [show K.add K.one K.zero = K.one by lib_ring]; exact LibLCHeat.zero_le_one K O
  | g :: gs, k :: ks, ⟨hg, hgs⟩ => O.mul_nonneg _ _ (LibChebPow.pw_nonneg K O _ hg k) (prodN_nn env gs ks hgs)

theorem handelEN_nn (env : List R) (gs : List PEN) (hg : GensNNN K O env gs) :
    ∀ ts : List (Nat × List Nat), O.le K.zero (evalEN K env (handelEN gs ts))
  | [] => O.le_refl _
  | (l, e) :: ts =>
    nn_add K O _ _ (O.mul_nonneg _ _ (LibLCHeat.castN_nonneg K O l) (prodN_nn K O env gs e hg)) (handelEN_nn env gs hg ts)

/-- **G1917: Handelman certificate in n variables.** -/
theorem handelN_sound (P : PEN) (gs : List PEN) (ts : List (Nat × List Nat)) (h : handelN P gs ts = true) (env : List R)
    (henv : EnvNN K O env) (hg : GensNNN K O env gs) : O.le K.zero (evalEN K env P) :=
  split_nn K O _ _ (nn_sound K O _ h env henv) (handelEN_nn K O env gs hg ts)

end

end LibPolyN

#print axioms LibPolyN.evM_addExp
#print axioms LibPolyN.ev_insT
#print axioms LibPolyN.ev_addP
#print axioms LibPolyN.ev_mulT
#print axioms LibPolyN.ev_mulP
#print axioms LibPolyN.ev_negP
#print axioms LibPolyN.ev_powP
#print axioms LibPolyN.evM_unitE
#print axioms LibPolyN.eval_toP
#print axioms LibPolyN.ident_sound
#print axioms LibPolyN.evM_nn
#print axioms LibPolyN.evP_nn
#print axioms LibPolyN.nn_sound
#print axioms LibPolyN.prodN_nn
#print axioms LibPolyN.handelEN_nn
#print axioms LibPolyN.handelN_sound
