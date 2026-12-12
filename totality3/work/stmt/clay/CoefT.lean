/-
  stmt/clay/CoefT — T45C-b2/b3 toolkit: the t-coefficients coefT of polynomials in the single variable t
  (stmt/clay/GaugeGrp) are additive, a monomial factor of length L shifts them by L, and the coefficients of a
  product are the convolution cv of the coefficients of the factors (written without subtraction:
  cv f g i j = sum_{a ≤ i} f a * g (i + j - a), by the recursion cv f g (i+1) j = f (i+1) g j + cv f g i (j+1)).
  Lean 4 core only, no axioms.
-/
import stmt.clay.GaugeGrpLem

namespace Open.YangMillsC.CoefT

open LibRat Open.YangMills Open.YangMillsC LibRing

theorem coefT_add (k : Nat) (p q : MP) : coefT k (mpAdd p q) = addQ (coefT k p) (coefT k q) := by
  induction p with
  | nil => show coefT k q = ratR.add ratR.zero (coefT k q); lib_ring
  | cons t r ih =>
    cases t with
    | mk c m =>
      show ratR.add (cond (Nat.beq m.length k) c zeroQ) (coefT k (mpAdd r q)) =
        ratR.add (ratR.add (cond (Nat.beq m.length k) c zeroQ) (coefT k r)) (coefT k q)
      rw [ih]; show ratR.add _ (ratR.add (coefT k r) (coefT k q)) = _; lib_ring

theorem len_app : ∀ (m n : List Nat), (m ++ n).length = m.length + n.length
  | [], n => (Nat.zero_add n.length).symm
  | _ :: m, n => by
    show (m ++ n).length + 1 = (m.length + 1) + n.length
    rw [len_app m n, Nat.add_right_comm]

theorem beq_add (L : Nat) : ∀ a b, Nat.beq (L + a) (L + b) = Nat.beq a b := by
  induction L with
  | zero => intro a b; rw [Nat.zero_add, Nat.zero_add]
  | succ L ih => intro a b; rw [Nat.succ_add, Nat.succ_add]; exact ih a b

theorem beq_lt : ∀ (L a k : Nat), k < L → Nat.beq (L + a) k = false
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | L + 1, a, 0, _ => by rw [Nat.succ_add]; rfl
  | L + 1, a, k + 1, h => by
    rw [Nat.succ_add]; exact beq_lt L a k (Nat.lt_of_succ_lt_succ h)

/-- a monomial factor m of length L shifts the coefficients by L -/
theorem coefT_scale (c : Q) (m : List Nat) (j : Nat) (q : MP) :
    coefT (m.length + j) (mpScale c m q) = mulQ c (coefT j q) := by
  induction q with
  | nil => show ratR.zero = ratR.mul c ratR.zero; lib_ring
  | cons t r ih =>
    cases t with
    | mk d n =>
      show ratR.add (cond (Nat.beq (m ++ n).length (m.length + j)) (mulQ c d) zeroQ)
          (coefT (m.length + j) (mpScale c m r)) =
        ratR.mul c (ratR.add (cond (Nat.beq n.length j) d zeroQ) (coefT j r))
      rw [ih, len_app, beq_add]
      cases Nat.beq n.length j with
      | true => show ratR.add (ratR.mul c d) (ratR.mul c (coefT j r)) = ratR.mul c (ratR.add d (coefT j r)); lib_ring
      | false => show ratR.add ratR.zero (ratR.mul c (coefT j r)) = ratR.mul c (ratR.add ratR.zero (coefT j r)); lib_ring

theorem coefT_scale_lt (c : Q) (m : List Nat) (k : Nat) (q : MP) (h : k < m.length) :
    coefT k (mpScale c m q) = zeroQ := by
  induction q with
  | nil => rfl
  | cons t r ih =>
    cases t with
    | mk d n =>
      show ratR.add (cond (Nat.beq (m ++ n).length k) (mulQ c d) zeroQ) (coefT k (mpScale c m r)) = ratR.zero
      rw [ih, len_app, beq_lt _ _ _ h]
      show ratR.add ratR.zero ratR.zero = ratR.zero; lib_ring

/-- the convolution: cv f g i j = sum_{a ≤ i} f a * g (i + j - a) -/
def cv (f g : Nat → Q) : Nat → Nat → Q
  | 0, j => mulQ (f 0) (g j)
  | i + 1, j => addQ (mulQ (f (i + 1)) (g j)) (cv f g i (j + 1))

theorem cv_add (f1 f2 g : Nat → Q) : ∀ i j,
    cv (fun a => addQ (f1 a) (f2 a)) g i j = addQ (cv f1 g i j) (cv f2 g i j)
  | 0, j => by show ratR.mul (ratR.add (f1 0) (f2 0)) (g j) = ratR.add (ratR.mul (f1 0) (g j)) (ratR.mul (f2 0) (g j)); lib_ring
  | i + 1, j => by
    show ratR.add (ratR.mul (ratR.add (f1 (i + 1)) (f2 (i + 1))) (g j)) (cv (fun a => addQ (f1 a) (f2 a)) g i (j + 1)) =
      ratR.add (ratR.add (ratR.mul (f1 (i + 1)) (g j)) (cv f1 g i (j + 1)))
        (ratR.add (ratR.mul (f2 (i + 1)) (g j)) (cv f2 g i (j + 1)))
    rw [cv_add f1 f2 g i (j + 1)]
    show ratR.add _ (ratR.add (cv f1 g i (j + 1)) (cv f2 g i (j + 1))) = _
    lib_ring

/-- the coefficient function of a single term c t^L -/
def dlt (c : Q) (L : Nat) : Nat → Q := fun a => cond (Nat.beq L a) c zeroQ

theorem beq_self (L : Nat) : Nat.beq L L = true := beq_add L 0 0

theorem beq_big (L a : Nat) : Nat.beq L (L + a + 1) = false := by
  rw [Nat.add_assoc]; exact beq_add L 0 (a + 1)

theorem cv_zero (c : Q) (L : Nat) (g : Nat → Q) : ∀ i j, i < L → cv (dlt c L) g i j = zeroQ
  | 0, j, h => by
    show ratR.mul (cond (Nat.beq L 0) c zeroQ) (g j) = ratR.zero
    have e : Nat.beq L 0 = false := beq_lt L 0 0 h
    rw [e]
    show ratR.mul ratR.zero (g j) = ratR.zero; lib_ring
  | i + 1, j, h => by
    show ratR.add (ratR.mul (cond (Nat.beq L (i + 1)) c zeroQ) (g j)) (cv (dlt c L) g i (j + 1)) = ratR.zero
    have e : Nat.beq L (i + 1) = false := beq_lt L 0 (i + 1) h
    rw [cv_zero c L g i (j + 1) (Nat.lt_of_succ_lt h), e]
    show ratR.add (ratR.mul ratR.zero (g j)) ratR.zero = ratR.zero; lib_ring

/-- cv of a single term c t^L: cv (dlt c L) g (L + a) j = c * g (a + j) -/
theorem cv_dlt (c : Q) (L : Nat) (g : Nat → Q) : ∀ a j,
    cv (dlt c L) g (L + a) j = mulQ c (g (a + j))
  | 0, j => by
    cases L with
    | zero =>
      show ratR.mul (cond (Nat.beq 0 0) c zeroQ) (g j) = ratR.mul c (g (0 + j))
      rw [Nat.zero_add]; rfl
    | succ L =>
      show ratR.add (ratR.mul (cond (Nat.beq (L + 1) (L + 1)) c zeroQ) (g j)) (cv (dlt c (L + 1)) g L (j + 1)) = _
      rw [cv_zero c (L + 1) g L (j + 1) (Nat.lt_succ_self L), beq_self]
      show ratR.add (ratR.mul c (g j)) ratR.zero = ratR.mul c (g (0 + j)); rw [Nat.zero_add]; lib_ring
  | a + 1, j => by
    show ratR.add (ratR.mul (cond (Nat.beq L (L + a + 1)) c zeroQ) (g j)) (cv (dlt c L) g (L + a) (j + 1)) = _
    rw [cv_dlt c L g a (j + 1), beq_big L a]
    show ratR.add (ratR.mul ratR.zero (g j)) (ratR.mul c (g (a + (j + 1)))) = ratR.mul c (g (a + 1 + j))
    rw [Nat.add_assoc, Nat.add_comm 1 j]; lib_ring

theorem cv_zeroF (g : Nat → Q) : ∀ i j, cv (fun _ => zeroQ) g i j = zeroQ
  | 0, j => by show ratR.mul ratR.zero (g j) = ratR.zero; lib_ring
  | i + 1, j => by
    show ratR.add (ratR.mul ratR.zero (g j)) (cv (fun _ => zeroQ) g i (j + 1)) = ratR.zero
    rw [cv_zeroF g i (j + 1)]; show ratR.add (ratR.mul ratR.zero (g j)) ratR.zero = ratR.zero; lib_ring

/-- the coefficient of t^k of c * m * q is the convolution with the single term (k = L + a or k < L) -/
theorem coefT_term (c : Q) (m : List Nat) (q : MP) (k : Nat) :
    coefT k (mpScale c m q) = cv (dlt c m.length) (fun j => coefT j q) k 0 := by
  cases Nat.lt_or_ge k m.length with
  | inl h => rw [coefT_scale_lt c m k q h, cv_zero c m.length _ k 0 h]
  | inr h =>
    cases Nat.le.dest h with
    | intro a ha =>
      subst ha
      rw [coefT_scale c m a q, cv_dlt c m.length _ a 0]; rfl

/-- **coefficients of a product**: the convolution of the coefficients -/
theorem coefT_mul (p q : MP) (k : Nat) :
    coefT k (mpMul p q) = cv (fun i => coefT i p) (fun j => coefT j q) k 0 := by
  induction p generalizing k with
  | nil => exact (cv_zeroF _ k 0).symm
  | cons t r ih =>
    cases t with
    | mk c m =>
      show coefT k (mpAdd (mpScale c m q) (mpMul r q)) =
        cv (fun i => addQ (dlt c m.length i) (coefT i r)) (fun j => coefT j q) k 0
      rw [coefT_add, cv_add, coefT_term, ih]

/-! ## t^0 and t^1 coefficients of a substitution: value and derivative -/

def c0 (s : Nat → MP) (v : Nat) : Q := coefT 0 (s v)
def c1 (s : Nat → MP) (v : Nat) : Q := coefT 1 (s v)

/-- the derivative of a monomial along the t^1 parts -/
def dMono (s : Nat → MP) : List Nat → Q
  | [] => zeroQ
  | v :: m => addQ (mulQ (c1 s v) (evMono (c0 s) m)) (mulQ (c0 s v) (dMono s m))

def dP (s : Nat → MP) : MP → Q
  | [] => zeroQ
  | (c, m) :: r => addQ (mulQ c (dMono s m)) (dP s r)

theorem coefT_C0 (c : Q) : coefT 0 (mpC c) = c := by
  show ratR.add (cond (Nat.beq 0 0) c zeroQ) ratR.zero = c; show ratR.add c ratR.zero = c; lib_ring

theorem coefT_C1 (c : Q) : coefT 1 (mpC c) = zeroQ := by
  show ratR.add (cond (Nat.beq 0 1) c zeroQ) ratR.zero = ratR.zero; show ratR.add ratR.zero ratR.zero = ratR.zero; lib_ring

theorem c0_substMono (s : Nat → MP) : ∀ m, coefT 0 (substMono s m) = evMono (c0 s) m
  | [] => coefT_C0 oneQ
  | v :: m => by
    show coefT 0 (mpMul (s v) (substMono s m)) = ratR.mul (c0 s v) (evMono (c0 s) m)
    rw [coefT_mul, ← c0_substMono s m]; rfl

theorem c1_substMono (s : Nat → MP) : ∀ m, coefT 1 (substMono s m) = dMono s m
  | [] => coefT_C1 oneQ
  | v :: m => by
    show coefT 1 (mpMul (s v) (substMono s m)) = _
    rw [coefT_mul]
    show ratR.add (ratR.mul (c1 s v) (coefT 0 (substMono s m))) (ratR.mul (c0 s v) (coefT 1 (substMono s m))) = _
    rw [c0_substMono s m, c1_substMono s m]; rfl

/-- the t^0 coefficient of f(A(t)) is f at the t^0 coefficients -/
theorem c0_subst (s : Nat → MP) : ∀ p, coefT 0 (subst s p) = evP (c0 s) p
  | [] => rfl
  | (c, m) :: r => by
    show coefT 0 (mpAdd (mpScale c [] (substMono s m)) (subst s r)) = _
    have e : coefT 0 (mpScale c [] (substMono s m)) = mulQ c (coefT 0 (substMono s m)) := coefT_scale c [] 0 _
    rw [coefT_add, e, c0_substMono, c0_subst s r]
    rfl

/-- the t^1 coefficient of f(A(t)) is the derivative of f along the t^1 coefficients -/
theorem c1_subst (s : Nat → MP) : ∀ p, coefT 1 (subst s p) = dP s p
  | [] => rfl
  | (c, m) :: r => by
    show coefT 1 (mpAdd (mpScale c [] (substMono s m)) (subst s r)) = _
    have e : coefT 1 (mpScale c [] (substMono s m)) = mulQ c (coefT 1 (substMono s m)) := coefT_scale c [] 1 _
    rw [coefT_add, e, c1_substMono, c1_subst s r]
    rfl

/-! ## the syntactic derivative: dP s f = f'(value; direction) as a polynomial in 2B variables -/

/-- derivative of a monomial: the direction of variable v is the variable B + v -/
def derMono (B : Nat) : List Nat → MP
  | [] => []
  | v :: m => mpAdd [(oneQ, (B + v) :: m)] (mpScale oneQ [v] (derMono B m))

def deriv (B : Nat) : MP → MP
  | [] => []
  | (c, m) :: r => mpAdd (mpScale c [] (derMono B m)) (deriv B r)

/-- the valuation: v ↦ value, B + v ↦ direction (for v < B; the rest is not used) -/
def dualV (B : Nat) (s : Nat → MP) (v : Nat) : Q := cond (Nat.blt v B) (c0 s v) (c1 s (v - B))

/-- all variables below B -/
def Below (B : Nat) (m : List Nat) : Prop := ∀ v, v ∈ m → Nat.blt v B = true

theorem dualV_lo (B : Nat) (s : Nat → MP) (v : Nat) (h : Nat.blt v B = true) : dualV B s v = c0 s v := by
  show cond (Nat.blt v B) _ _ = _; rw [h]; rfl

theorem blt_add (B v : Nat) : Nat.blt (B + v) B = false := by
  induction B with
  | zero => cases v <;> rfl
  | succ B ih => rw [Nat.succ_add]; exact ih

theorem succ_sub_succ' (n : Nat) : ∀ m, (n + 1) - (m + 1) = n - m
  | 0 => rfl
  | m + 1 => by
    show Nat.pred ((n + 1) - (m + 1)) = Nat.pred (n - m)
    rw [succ_sub_succ' n m]

theorem add_sub_left' : ∀ B v : Nat, B + v - B = v
  | 0, v => Nat.zero_add v
  | B + 1, v => by rw [Nat.succ_add, succ_sub_succ']; exact add_sub_left' B v

theorem dualV_hi (B : Nat) (s : Nat → MP) (v : Nat) : dualV B s (B + v) = c1 s v := by
  show cond (Nat.blt (B + v) B) _ _ = _; rw [blt_add]
  show c1 s (B + v - B) = c1 s v; rw [add_sub_left']

theorem evMono_lo (B : Nat) (s : Nat → MP) : ∀ m, Below B m → evMono (dualV B s) m = evMono (c0 s) m
  | [], _ => rfl
  | v :: m, h => by
    show ratR.mul (dualV B s v) (evMono (dualV B s) m) = ratR.mul (c0 s v) (evMono (c0 s) m)
    rw [dualV_lo B s v (h v (List.Mem.head _)), evMono_lo B s m (fun w hw => h w (List.Mem.tail _ hw))]

theorem derMono_ok (B : Nat) (s : Nat → MP) : ∀ m, Below B m → evP (dualV B s) (derMono B m) = dMono s m
  | [], _ => rfl
  | v :: m, h => by
    have hm : Below B m := fun w hw => h w (List.Mem.tail _ hw)
    show evP (dualV B s) (mpAdd [(oneQ, (B + v) :: m)] (mpScale oneQ [v] (derMono B m))) = _
    rw [Lem.evP_add, Lem.evP_scale, derMono_ok B s m hm]
    show ratR.add (ratR.add (ratR.mul ratR.one (ratR.mul (dualV B s (B + v)) (evMono (dualV B s) m))) ratR.zero)
        (ratR.mul (ratR.mul ratR.one (ratR.mul (dualV B s v) ratR.one)) (dMono s m)) =
      ratR.add (ratR.mul (c1 s v) (evMono (c0 s) m)) (ratR.mul (c0 s v) (dMono s m))
    rw [dualV_hi, evMono_lo B s m hm, dualV_lo B s v (h v (List.Mem.head _))]
    lib_ring

/-- every monomial of p has its variables below B -/
def AllBelow (B : Nat) (p : MP) : Prop := ∀ t, t ∈ p → Below B t.2

/-- **the t^1 coefficient as an evaluation of the syntactic derivative** -/
theorem deriv_ok (B : Nat) (s : Nat → MP) : ∀ p, AllBelow B p → evP (dualV B s) (deriv B p) = dP s p
  | [], _ => rfl
  | (c, m) :: r, h => by
    show evP (dualV B s) (mpAdd (mpScale c [] (derMono B m)) (deriv B r)) = _
    rw [Lem.evP_add, Lem.evP_scale, derMono_ok B s m (h (c, m) (List.Mem.head _)),
      deriv_ok B s r (fun t ht => h t (List.Mem.tail _ ht))]
    show ratR.add (ratR.mul (ratR.mul c ratR.one) (dMono s m)) (dP s r) = ratR.add (ratR.mul c (dMono s m)) (dP s r)
    lib_ring

end Open.YangMillsC.CoefT

#print axioms Open.YangMillsC.CoefT.coefT_add
#print axioms Open.YangMillsC.CoefT.len_app
#print axioms Open.YangMillsC.CoefT.beq_add
#print axioms Open.YangMillsC.CoefT.beq_lt
#print axioms Open.YangMillsC.CoefT.coefT_scale
#print axioms Open.YangMillsC.CoefT.coefT_scale_lt
#print axioms Open.YangMillsC.CoefT.cv_add
#print axioms Open.YangMillsC.CoefT.beq_self
#print axioms Open.YangMillsC.CoefT.beq_big
#print axioms Open.YangMillsC.CoefT.cv_zero
#print axioms Open.YangMillsC.CoefT.cv_dlt
#print axioms Open.YangMillsC.CoefT.cv_zeroF
#print axioms Open.YangMillsC.CoefT.coefT_term
#print axioms Open.YangMillsC.CoefT.coefT_mul
#print axioms Open.YangMillsC.CoefT.coefT_C0
#print axioms Open.YangMillsC.CoefT.coefT_C1
#print axioms Open.YangMillsC.CoefT.c0_substMono
#print axioms Open.YangMillsC.CoefT.c1_substMono
#print axioms Open.YangMillsC.CoefT.c0_subst
#print axioms Open.YangMillsC.CoefT.c1_subst
#print axioms Open.YangMillsC.CoefT.dualV_lo
#print axioms Open.YangMillsC.CoefT.blt_add
#print axioms Open.YangMillsC.CoefT.dualV_hi
#print axioms Open.YangMillsC.CoefT.evMono_lo
#print axioms Open.YangMillsC.CoefT.derMono_ok
#print axioms Open.YangMillsC.CoefT.deriv_ok
#print axioms Open.YangMillsC.CoefT.succ_sub_succ'
#print axioms Open.YangMillsC.CoefT.add_sub_left'
