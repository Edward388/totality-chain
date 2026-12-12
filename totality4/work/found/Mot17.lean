/-
  T333 piece Mot17. found/Mot17 -- moving a point to the origin (definition ladder toward
  intersection numbers, the standard conjectures and motives).

  For a list c of constants, shP c p is p with every variable x_i replaced by x_i + c_i (missing
  constants are 0): a monomial x^m becomes the product of the powers (x_i + c_i)^(m_i), built one
  variable at a time with the remaining variables lifted by one place. The shifted polynomial at a
  point y has the value of p at y + c (evalP_shP); in particular shP pt p at the origin has the value
  of p at pt (eval_origin). Shifting every generator of an affine variety moves its points:
  y lies on the shifted variety exactly when y + c lies on the variety (onA_shift), and pt lies on V
  exactly when the origin lies on the variety shifted by pt (onA_origin).
    * hd0, tl, addPt, linX, liftP, powP, shM, shP, shV;
    * mul_one', evalM_ht, hd_add, tl_add, eval_lin, eval_lift, eval_pow, eval_const, evalP_shM,
      evalP_shP, eval_origin, onA_shift, onA_origin.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot16

namespace Found.Mot17

open DetChain (CRing)
open Found.Mot1 (Mon Pol addP mulP)
open Found.Mot8 (AffVar)
open Found.Mot9 (powR evalM evalP evalP_add OnA)
open Found.Mot10 (evalP_mulP)
open Found.Mot13 (onePol eval_one)

section
variable {R : Type} (K : CRing R)

/-- The first coordinate (0 when missing). -/
def hd0 : List R -> R
  | [] => K.zero
  | c :: _ => c

def tl : List R -> List R
  | [] => []
  | _ :: l => l

/-- The point y + c, coordinatewise. -/
def addPt : List R -> List R -> List R
  | [], cs => cs
  | y :: pt, cs => K.add y (hd0 K cs) :: addPt pt (tl cs)

/-- The polynomial x_0 + c. -/
def linX (c : R) : Pol R := [(K.one, [1]), (c, [])]

/-- Every variable moved up by one place. -/
def liftP (S : Pol R) : Pol R := S.map (fun t => (t.1, 0 :: t.2))

def powP (L : Pol R) : Nat -> Pol R
  | 0 => onePol K
  | a + 1 => mulP K L (powP L a)

/-- The monomial x^m with x_i replaced by x_i + c_i. -/
def shM : Mon -> List R -> Pol R
  | [], _ => onePol K
  | a :: v, cs => mulP K (powP K (linX K (hd0 K cs)) a) (liftP (shM v (tl cs)))

/-- The polynomial p with x_i replaced by x_i + c_i. -/
def shP (cs : List R) : Pol R -> Pol R
  | [] => []
  | t :: p => addP (mulP K [(t.1, [])] (shM K t.2 cs)) (shP cs p)

theorem mul_one' (a : R) : K.mul a K.one = a := (K.mul_comm a K.one).trans (K.one_mul a)

theorem evalM_ht (a : Nat) (v : Mon) : forall pt : List R,
    evalM K (a :: v) pt = K.mul (powR K (hd0 K pt) a) (evalM K v (tl pt))
  | [] => rfl
  | _ :: _ => rfl

theorem hd_add (cs : List R) : forall pt : List R, hd0 K (addPt K pt cs) = K.add (hd0 K pt) (hd0 K cs)
  | [] => (K.zero_add _).symm
  | _ :: _ => rfl

theorem tl_add (cs : List R) : forall pt : List R, tl (addPt K pt cs) = addPt K (tl pt) (tl cs)
  | [] => rfl
  | _ :: _ => rfl

theorem eval_lin (c : R) (pt : List R) : evalP K (linX K c) pt = K.add (hd0 K pt) c := by
  show K.add (K.mul K.one (evalM K [1] pt)) (K.add (K.mul c (evalM K [] pt)) K.zero) = _
  rw [evalM_ht]
  show K.add (K.mul K.one (K.mul (K.mul (hd0 K pt) K.one) K.one)) (K.add (K.mul c K.one) K.zero) = _
  rw [K.one_mul, mul_one', mul_one', mul_one', DetChain.add_zero' K]

theorem eval_lift (pt : List R) : forall S : Pol R, evalP K (liftP S) pt = evalP K S (tl pt)
  | [] => rfl
  | t :: S => by
    show K.add (K.mul t.1 (evalM K (0 :: t.2) pt)) (evalP K (liftP S) pt) = K.add (K.mul t.1 (evalM K t.2 (tl pt))) (evalP K S (tl pt))
    have e : K.mul (powR K (hd0 K pt) 0) (evalM K t.2 (tl pt)) = evalM K t.2 (tl pt) := K.one_mul _
    rw [evalM_ht, e, eval_lift pt S]

theorem eval_pow (L : Pol R) (pt : List R) : forall a : Nat, evalP K (powP K L a) pt = powR K (evalP K L pt) a
  | 0 => eval_one K pt
  | a + 1 => by
    show evalP K (mulP K L (powP K L a)) pt = K.mul (evalP K L pt) (powR K (evalP K L pt) a)
    rw [evalP_mulP, eval_pow L pt a]

theorem eval_const (c : R) (pt : List R) : evalP K [(c, [])] pt = c := by
  show K.add (K.mul c K.one) K.zero = c
  rw [DetChain.add_zero' K, mul_one']

theorem evalP_shM : forall (m : Mon) (cs pt : List R), evalP K (shM K m cs) pt = evalM K m (addPt K pt cs)
  | [], _, pt => eval_one K pt
  | a :: v, cs, pt => by
    show evalP K (mulP K (powP K (linX K (hd0 K cs)) a) (liftP (shM K v (tl cs)))) pt = _
    rw [evalP_mulP, eval_pow, eval_lin, eval_lift, evalP_shM v (tl cs) (tl pt), evalM_ht, hd_add, tl_add]

/-- The shifted polynomial at y has the value of p at y + c. -/
theorem evalP_shP (cs pt : List R) : forall p : Pol R, evalP K (shP K cs p) pt = evalP K p (addPt K pt cs)
  | [] => rfl
  | t :: p => by
    show evalP K (addP (mulP K [(t.1, [])] (shM K t.2 cs)) (shP K cs p)) pt =
      K.add (K.mul t.1 (evalM K t.2 (addPt K pt cs))) (evalP K p (addPt K pt cs))
    rw [evalP_add, evalP_mulP, eval_const, evalP_shM, evalP_shP cs pt p]

theorem eval_origin (pt : List R) (p : Pol R) : evalP K (shP K pt p) [] = evalP K p pt :=
  evalP_shP K pt [] p

/-- The variety with every generator shifted by c. -/
def shV (V : AffVar (R := R)) (cs : List R) : AffVar (R := R) where
  n := V.n
  gens := V.gens.map (shP K cs)

theorem mem_map_of {A B : Type} (f : A -> B) (x : A) : forall l : List A, x ∈ l -> f x ∈ l.map f
  | [], h => nomatch h
  | _ :: l, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_map_of f x l h')

theorem of_mem_map {A B : Type} (f : A -> B) (y : B) : forall l : List A, y ∈ l.map f ->
    Exists fun x => x ∈ l /\ f x = y
  | [], h => nomatch h
  | a :: l, h => by
    cases h with
    | head => exact Exists.intro a (And.intro (List.Mem.head _) rfl)
    | tail _ h' =>
      have ⟨x, hx, e⟩ := of_mem_map f y l h'
      exact Exists.intro x (And.intro (List.Mem.tail _ hx) e)

/-- y lies on the shifted variety exactly when y + c lies on the variety. -/
theorem onA_shift (V : AffVar (R := R)) (cs pt : List R) : OnA K (shV K V cs) pt <-> OnA K V (addPt K pt cs) := by
  apply Iff.intro
  · intro h g hg
    have e := h (shP K cs g) (mem_map_of (shP K cs) g V.gens hg)
    rw [evalP_shP] at e
    exact e
  · intro h g hg
    have ⟨g0, hg0, e⟩ := of_mem_map (shP K cs) g V.gens hg
    rw [<- e, evalP_shP]
    exact h g0 hg0

theorem onA_origin (V : AffVar (R := R)) (pt : List R) : OnA K (shV K V pt) [] <-> OnA K V pt :=
  onA_shift K V pt []

end

end Found.Mot17

#print axioms Found.Mot17.mul_one'
#print axioms Found.Mot17.evalM_ht
#print axioms Found.Mot17.hd_add
#print axioms Found.Mot17.tl_add
#print axioms Found.Mot17.eval_lin
#print axioms Found.Mot17.eval_lift
#print axioms Found.Mot17.eval_pow
#print axioms Found.Mot17.eval_const
#print axioms Found.Mot17.evalP_shM
#print axioms Found.Mot17.evalP_shP
#print axioms Found.Mot17.eval_origin
#print axioms Found.Mot17.mem_map_of
#print axioms Found.Mot17.of_mem_map
#print axioms Found.Mot17.onA_shift
#print axioms Found.Mot17.onA_origin
