/-
  lib/PolWMul.lean — T46 shared library: evaluation of normalised integer polynomial lists (window 1's lang/WittPoly)
  respects products, scalar multiples, powers and variables: second step of the open step L-WITTPOLY (lib/PolWEval).
    addM, mulW, scW, powW, varW                as in lang/WittPoly
    powK_add, monK_addM, intK_mul              exponents add, coefficients multiply
    eval_mulW, eval_scW, eval_powW, eval_varW  evalW (mulW f g) = evalW f · evalW g, …, evalW (varW k) = x k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolWEval

namespace LibPolWMul
open DetChain LibRing LibCastZ LibPolWEval

def addM : MonW → MonW → MonW
  | [], b => b
  | a :: s, [] => a :: s
  | a :: s, b :: t => (a + b) :: addM s t

def mulW (p q : PolW) : PolW := normW (p.flatMap (fun s => q.map (fun t => (addM s.1 t.1, s.2 * t.2))))

def scW (c : Int) (p : PolW) : PolW := normW (p.map (fun t => (t.1, c * t.2)))

def powW (p : PolW) : Nat → PolW
  | 0 => [([], 1)]
  | e + 1 => mulW (powW p e) p

def varW (k : Nat) : PolW := [(List.replicate k 0 ++ [1], 1)]

section
variable {R : Type} (K : CRing R)

theorem powK_add (a : R) (e : Nat) : ∀ f, powK K a (e + f) = K.mul (powK K a e) (powK K a f)
  | 0 => by show powK K a e = K.mul (powK K a e) K.one; generalize powK K a e = u; lib_ring
  | f + 1 => by
    show K.mul (powK K a (e + f)) a = K.mul (powK K a e) (K.mul (powK K a f) a)
    rw [powK_add a e f]; generalize powK K a e = u; generalize powK K a f = v; lib_ring

theorem monK_addM (x : Nat → R) : ∀ (s t : MonW) k, monK K x (addM s t) k = K.mul (monK K x s k) (monK K x t k)
  | [], t, k => by show monK K x t k = K.mul K.one _; generalize monK K x t k = u; lib_ring
  | a :: s, [], k => by show monK K x (a :: s) k = K.mul _ K.one; generalize monK K x (a :: s) k = u; lib_ring
  | a :: s, b :: t, k => by
    show K.mul (powK K (x k) (a + b)) (monK K x (addM s t) (k + 1)) =
      K.mul (K.mul (powK K (x k) a) (monK K x s (k + 1))) (K.mul (powK K (x k) b) (monK K x t (k + 1)))
    rw [powK_add, monK_addM x s t (k + 1)]
    generalize powK K (x k) a = u; generalize powK K (x k) b = v
    generalize monK K x s (k + 1) = w; generalize monK K x t (k + 1) = z; lib_ring

theorem intK_mul (a b : Int) : intK K (a * b) = K.mul (intK K a) (intK K b) := by
  rw [intK_castZ, intK_castZ, intK_castZ]; exact castZ_mul K a b

theorem eval_map_mul (x : Nat → R) (s : MonW × Int) : ∀ q : PolW,
    evalW K x (q.map (fun t => (addM s.1 t.1, s.2 * t.2))) = K.mul (termK K x s) (evalW K x q)
  | [] => by show K.zero = K.mul _ K.zero; generalize termK K x s = u; lib_ring
  | t :: q => by
    show K.add (K.mul (intK K (s.2 * t.2)) (monK K x (addM s.1 t.1) 0)) (evalW K x (q.map _)) =
      K.mul (K.mul (intK K s.2) (monK K x s.1 0)) (K.add (K.mul (intK K t.2) (monK K x t.1 0)) (evalW K x q))
    rw [eval_map_mul x s q, intK_mul, monK_addM]
    show _ = K.mul (K.mul (intK K s.2) (monK K x s.1 0)) (K.add (K.mul (intK K t.2) (monK K x t.1 0)) (evalW K x q))
    show K.add _ (K.mul (K.mul (intK K s.2) (monK K x s.1 0)) (evalW K x q)) = _
    generalize intK K s.2 = a; generalize intK K t.2 = b; generalize monK K x s.1 0 = u; generalize monK K x t.1 0 = v
    generalize evalW K x q = w; lib_ring

theorem eval_flat (x : Nat → R) (q : PolW) : ∀ p : PolW,
    evalW K x (p.flatMap (fun s => q.map (fun t => (addM s.1 t.1, s.2 * t.2)))) = K.mul (evalW K x p) (evalW K x q)
  | [] => by show K.zero = K.mul K.zero _; generalize evalW K x q = u; lib_ring
  | s :: p => by
    show evalW K x (q.map (fun t => (addM s.1 t.1, s.2 * t.2)) ++ p.flatMap _) = K.mul (K.add (termK K x s) (evalW K x p)) _
    rw [eval_append, eval_map_mul, eval_flat x q p]
    generalize termK K x s = a; generalize evalW K x p = b; generalize evalW K x q = c; lib_ring

/-- **evalW (mulW f g) = evalW f · evalW g.** -/
theorem eval_mulW (x : Nat → R) (p q : PolW) : evalW K x (mulW p q) = K.mul (evalW K x p) (evalW K x q) := by
  show evalW K x (normW _) = _
  rw [eval_normW, eval_flat]

theorem eval_map_sc (x : Nat → R) (c : Int) : ∀ p : PolW,
    evalW K x (p.map (fun t => (t.1, c * t.2))) = K.mul (intK K c) (evalW K x p)
  | [] => by show K.zero = K.mul _ K.zero; generalize intK K c = u; lib_ring
  | t :: p => by
    show K.add (K.mul (intK K (c * t.2)) (monK K x t.1 0)) (evalW K x (p.map _)) =
      K.mul (intK K c) (K.add (K.mul (intK K t.2) (monK K x t.1 0)) (evalW K x p))
    rw [eval_map_sc x c p, intK_mul]
    generalize intK K c = a; generalize intK K t.2 = b; generalize monK K x t.1 0 = u; generalize evalW K x p = w; lib_ring

/-- **evalW (scW c f) = c · evalW f.** -/
theorem eval_scW (x : Nat → R) (c : Int) (p : PolW) : evalW K x (scW c p) = K.mul (intK K c) (evalW K x p) := by
  show evalW K x (normW _) = _
  rw [eval_normW, eval_map_sc]

/-- **evalW (powW f e) = (evalW f)^e.** -/
theorem eval_powW (x : Nat → R) (p : PolW) : ∀ e, evalW K x (powW p e) = powK K (evalW K x p) e
  | 0 => by show K.add (K.mul (K.add K.zero K.one) K.one) K.zero = K.one; lib_ring
  | e + 1 => by
    show evalW K x (mulW (powW p e) p) = K.mul (powK K (evalW K x p) e) (evalW K x p)
    rw [eval_mulW, eval_powW x p e]

theorem monK_rep (x : Nat → R) (m : MonW) : ∀ j k, monK K x (List.replicate j 0 ++ m) k = monK K x m (k + j)
  | 0, k => rfl
  | j + 1, k => by
    show K.mul (K.one) (monK K x (List.replicate j 0 ++ m) (k + 1)) = _
    rw [monK_rep x m j (k + 1), show k + 1 + j = k + (j + 1) by lib_nat]
    generalize monK K x m (k + (j + 1)) = u; lib_ring

/-- **evalW (varW k) = x k.** -/
theorem eval_varW (x : Nat → R) (k : Nat) : evalW K x (varW k) = x k := by
  show K.add (K.mul (K.add K.zero K.one) (monK K x (List.replicate k 0 ++ [1]) 0)) K.zero = x k
  rw [monK_rep, Nat.zero_add]
  show K.add (K.mul (K.add K.zero K.one) (K.mul (K.mul K.one (x k)) K.one)) K.zero = x k
  generalize x k = u; lib_ring

end
end LibPolWMul

#print axioms LibPolWMul.addM
#print axioms LibPolWMul.mulW
#print axioms LibPolWMul.scW
#print axioms LibPolWMul.powW
#print axioms LibPolWMul.varW
#print axioms LibPolWMul.powK_add
#print axioms LibPolWMul.monK_addM
#print axioms LibPolWMul.intK_mul
#print axioms LibPolWMul.eval_map_mul
#print axioms LibPolWMul.eval_flat
#print axioms LibPolWMul.eval_mulW
#print axioms LibPolWMul.eval_map_sc
#print axioms LibPolWMul.eval_scW
#print axioms LibPolWMul.eval_powW
#print axioms LibPolWMul.monK_rep
#print axioms LibPolWMul.eval_varW
