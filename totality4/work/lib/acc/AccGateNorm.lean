/-
  lib/acc/AccGateNorm.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, step B1 (C4) and B2): the exact
  coefficient norm of every layer gate polynomial, so that the folding step can take its depth from these numbers
  (AccAmpDepth.fold_auto needs norm r of the gate-variable polynomial above the layer).
    norm_linI     norm (Σ a_i y_i) = sA ys a                (sum of the coefficients read)
    norm_orRS     norm (probabilistic OR)  = 1 + Π_s (1 + (sA ys a^s)^k)
    norm_linN     norm (Σ a_i (1 - y_i))  = 2 sA ys a
    norm_andRS    norm (probabilistic AND) = Π_s (1 + (2 sA ys a^s)^k)
    norm_esymI    norm (e_k ys) = cE ys k                   (the binomial coefficient C(|ys|, k))
    norm_modPeI   norm (MOD p^e gate) = 1 + Π_{i<e} (1 + C(|ys|, p^i)^k)
    norm_notI     norm (NOT r) = 1 + norm r
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAndRS
import lib.acc.AccNormI

namespace LibAccGateNorm
open LibInt LibAccEvalI LibAccGateI LibAccRSCount LibAccOrRS LibAccAndRS LibAccNormI LibAccLucasB

/-- the sum of the coefficients read for ys (head, then tail). -/
def sA : List Nat → List Nat → Nat
  | [], _ => 0
  | _ :: ys, a => hd a + sA ys (tl a)

theorem norm_linI : ∀ ys a, norm (linI ys a) = sA ys a
  | [], _ => rfl
  | y :: ys, a => by
    show norm (scI (Int.ofNat (hd a)) (varI y) ++ linI ys (tl a)) = hd a + sA ys (tl a)
    rw [norm_app, norm_scI, norm_varI, norm_linI ys (tl a)]
    show hd a * 1 + sA ys (tl a) = hd a + sA ys (tl a)
    rw [Nat.mul_one]

theorem norm_roundI (k : Nat) (ys a : List Nat) : norm (roundI k ys a) = sA ys a ^ k := by
  show norm (powI (linI ys a) k) = sA ys a ^ k
  rw [norm_powI, norm_linI]

def pR (k : Nat) (ys : List Nat) : List (List Nat) → Nat
  | [] => 1
  | a :: as => (1 + sA ys a ^ k) * pR k ys as

theorem norm_prodR (k : Nat) (ys : List Nat) : ∀ as, norm (prodR k ys as) = pR k ys as
  | [] => rfl
  | a :: as => by
    show norm (mulI (constI 1 ++ scI (-1) (roundI k ys a)) (prodR k ys as)) = (1 + sA ys a ^ k) * pR k ys as
    rw [norm_mulI, norm_app, norm_constI, norm_scI, norm_roundI, norm_prodR k ys as]
    show (1 + 1 * sA ys a ^ k) * pR k ys as = (1 + sA ys a ^ k) * pR k ys as
    rw [Nat.one_mul]

/-- **Norm of the probabilistic OR polynomial.** -/
theorem norm_orRS (k : Nat) (ys : List Nat) (as : List (List Nat)) : norm (orRS k ys as) = 1 + pR k ys as := by
  show norm (constI 1 ++ scI (-1) (prodR k ys as)) = 1 + pR k ys as
  rw [norm_app, norm_constI, norm_scI, norm_prodR]
  show 1 + 1 * pR k ys as = 1 + pR k ys as
  rw [Nat.one_mul]

theorem norm_linN : ∀ ys a, norm (linN ys a) = 2 * sA ys a
  | [], _ => rfl
  | y :: ys, a => by
    show norm (scI (Int.ofNat (hd a)) (constI 1 ++ scI (-1) (varI y)) ++ linN ys (tl a)) = 2 * (hd a + sA ys (tl a))
    rw [norm_app, norm_scI, norm_app, norm_constI, norm_scI, norm_varI, norm_linN ys (tl a)]
    show hd a * (1 + 1 * 1) + 2 * sA ys (tl a) = 2 * (hd a + sA ys (tl a))
    generalize hd a = A; generalize sA ys (tl a) = S; lib_nat

def pN (k : Nat) (ys : List Nat) : List (List Nat) → Nat
  | [] => 1
  | a :: as => (1 + (2 * sA ys a) ^ k) * pN k ys as

/-- **Norm of the probabilistic AND polynomial.** -/
theorem norm_andRS (k : Nat) (ys : List Nat) : ∀ as, norm (andRS k ys as) = pN k ys as
  | [] => rfl
  | a :: as => by
    show norm (mulI (constI 1 ++ scI (-1) (powI (linN ys a) k)) (andRS k ys as)) = (1 + (2 * sA ys a) ^ k) * pN k ys as
    rw [norm_mulI, norm_app, norm_constI, norm_scI, norm_powI, norm_linN, norm_andRS k ys as]
    show (1 + 1 * (2 * sA ys a) ^ k) * pN k ys as = (1 + (2 * sA ys a) ^ k) * pN k ys as
    rw [Nat.one_mul]

/-- C(|ys|, k), by the recursion of esymI. -/
def cE : List Nat → Nat → Nat
  | [], k => match k with
    | 0 => 1
    | _ + 1 => 0
  | _ :: ys, k => match k with
    | 0 => 1
    | k + 1 => cE ys (k + 1) + cE ys k

theorem norm_esymI : ∀ (ys : List Nat) (k : Nat), norm (esymI ys k) = cE ys k
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | y :: ys, k + 1 => by
    show norm (esymI ys (k + 1) ++ mulI (varI y) (esymI ys k)) = cE ys (k + 1) + cE ys k
    rw [norm_app, norm_mulI, norm_varI, norm_esymI ys (k + 1), norm_esymI ys k, Nat.one_mul]

theorem norm_factI (k : Nat) (ys : List Nat) (i : Nat) :
    norm (factI k ys i) = 1 + cE ys (pp (k + 1) i) ^ k := by
  show norm (constI 1 ++ scI (-1) (powI (esymI ys (pp (k + 1) i)) k)) = 1 + cE ys (pp (k + 1) i) ^ k
  rw [norm_app, norm_constI, norm_scI, norm_powI, norm_esymI]
  show 1 + 1 * cE ys (pp (k + 1) i) ^ k = 1 + cE ys (pp (k + 1) i) ^ k
  rw [Nat.one_mul]

def pE (k : Nat) (ys : List Nat) : Nat → Nat
  | 0 => 1
  | i + 1 => pE k ys i * (1 + cE ys (pp (k + 1) i) ^ k)

theorem norm_prodE (k : Nat) (ys : List Nat) : ∀ e, norm (prodE k ys e) = pE k ys e
  | 0 => rfl
  | i + 1 => by
    show norm (mulI (prodE k ys i) (factI k ys i)) = pE k ys i * (1 + cE ys (pp (k + 1) i) ^ k)
    rw [norm_mulI, norm_prodE k ys i, norm_factI]

/-- **Norm of the MOD p^e gate polynomial.** -/
theorem norm_modPeI (k e : Nat) (ys : List Nat) : norm (modPeI k e ys) = 1 + pE k ys e := by
  show norm (constI 1 ++ scI (-1) (prodE k ys e)) = 1 + pE k ys e
  rw [norm_app, norm_constI, norm_scI, norm_prodE]
  show 1 + 1 * pE k ys e = 1 + pE k ys e
  rw [Nat.one_mul]

theorem norm_notI (r : List (Int × List Nat)) : norm (notI r) = 1 + norm r := by
  show norm (constI 1 ++ scI (-1) r) = 1 + norm r
  rw [norm_app, norm_constI, norm_scI]
  show 1 + 1 * norm r = 1 + norm r
  rw [Nat.one_mul]

end LibAccGateNorm

#print axioms LibAccGateNorm.norm_linI
#print axioms LibAccGateNorm.norm_prodR
#print axioms LibAccGateNorm.norm_orRS
#print axioms LibAccGateNorm.norm_linN
#print axioms LibAccGateNorm.norm_andRS
#print axioms LibAccGateNorm.norm_esymI
#print axioms LibAccGateNorm.norm_prodE
#print axioms LibAccGateNorm.norm_modPeI
#print axioms LibAccGateNorm.norm_notI

#print axioms LibAccGateNorm.norm_roundI
#print axioms LibAccGateNorm.norm_factI
