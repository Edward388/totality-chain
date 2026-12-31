/-
  T184, the ZX-calculus (phases 0 and π). found/ZX — linear maps on qubits
  as integer matrices indexed by bit lists; spiders and the Hadamard map:
  * Z(n,m,a) = |0…0⟩⟨0…0| + (−1)^a |1…1⟩⟨1…1|;
  * X(n,m,a) (unnormalised) = 1 exactly when the parity of all legs is a;
  * H^{⊗k}(x, y) = (−1)^{x·y}.
  Rules proved for all arities: spider fusion along one wire for Z and for
  X (phases add), the general colour change H^{⊗m} ∘ Z(n,m,a) ∘ H^{⊗n} =
  2 X(n,m,a); and the circuit line: CNOT is the Z-copy followed by the X-xor
  (single-qubit Z, X and H are spiders and the Hadamard box).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import lib.IntRing

namespace Found

namespace ZX

/-- all bit lists of length k -/
def bits : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (bits k).map (List.cons false) ++ (bits k).map (List.cons true)

def sumL {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: l => f x + sumL f l

def ind (b : Bool) : Int := cond b 1 0
def sgn (b : Bool) : Int := cond b (-1) 1

def allF : List Bool → Bool
  | [] => true
  | b :: l => !b && allF l

def allT : List Bool → Bool
  | [] => true
  | b :: l => b && allT l

def par : List Bool → Bool
  | [] => false
  | b :: l => xor b (par l)

/-- the Z spider -/
def Zs (a : Bool) (i o : List Bool) : Int := ind (allF i && allF o) + sgn a * ind (allT i && allT o)

/-- the (unnormalised) X spider -/
def Xs (a : Bool) (i o : List Bool) : Int := ind (xor (par i) (par o) == a)

/-- composition through one wire -/
def comp1 (B A : List Bool → List Bool → Int) (i o : List Bool) : Int := A i [false] * B [false] o + A i [true] * B [true] o

theorem allF_one (b : Bool) : allF [b] = !b := by cases b <;> rfl
theorem allT_one (b : Bool) : allT [b] = b := by cases b <;> rfl
theorem par_one (b : Bool) : par [b] = b := by cases b <;> rfl

theorem sgn_mul (a b : Bool) : sgn a * sgn b = sgn (xor a b) := by cases a <;> cases b <;> rfl

/-- Z spider fusion along one wire: Z(1,m,b) ∘ Z(n,1,a) = Z(n,m,a ⊕ b) -/
theorem z_fusion (a b : Bool) (i o : List Bool) : comp1 (Zs b) (Zs a) i o = Zs (xor a b) i o := by
  unfold comp1 Zs
  rw [allF_one, allF_one, allT_one, allT_one]
  cases hF : allF i <;> cases hT : allT i <;> cases hF' : allF o <;> cases hT' : allT o <;> cases a <;> cases b <;> rfl

/-- X spider fusion along one wire: X(1,m,b) ∘ X(n,1,a) = X(n,m,a ⊕ b) -/
theorem x_fusion (a b : Bool) (i o : List Bool) : comp1 (Xs b) (Xs a) i o = Xs (xor a b) i o := by
  unfold comp1 Xs
  rw [par_one, par_one]
  cases par i <;> cases par o <;> cases a <;> cases b <;> rfl

/-- the identity rule: Z(1,1,0) is the identity on one qubit -/
theorem z_id (x y : Bool) : Zs false [x] [y] = ind (x == y) := by cases x <;> cases y <;> rfl

/-- single-qubit gates: Z(1,1,π) is Pauli Z, X(1,1,π) is Pauli X (bit flip), X(1,1,0) the identity -/
theorem z_pauli (x y : Bool) : Zs true [x] [y] = ind (x == y) * sgn x := by cases x <;> cases y <;> rfl
theorem x_pauli (x y : Bool) : Xs true [x] [y] = ind (y == !x) := by cases x <;> cases y <;> rfl
theorem x_id (x y : Bool) : Xs false [x] [y] = ind (x == y) := by cases x <;> cases y <;> rfl

/-- CNOT = X-xor after Z-copy: Σ_w Z(1,2,0)(c; c', w) X(2,1,0)(w, t; t') -/
theorem cnot (c t c' t' : Bool) :
    Zs false [c] [c', false] * Xs false [false, t] [t'] + Zs false [c] [c', true] * Xs false [true, t] [t'] =
      ind (c == c' && t' == xor t c) := by
  cases c <;> cases t <;> cases c' <;> cases t' <;> rfl

/-! ## colour change for all arities -/

def dot : List Bool → List Bool → Bool
  | [], _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys => xor (x && y) (dot xs ys)

/-- the Hadamard map on k qubits (unnormalised): (−1)^{x·y} -/
def Hk (x y : List Bool) : Int := sgn (dot x y)

def Xs' (a p q : Bool) : Int := ind (xor p q == a)

def zeros : Nat → List Bool
  | 0 => []
  | k + 1 => false :: zeros k

def ones : Nat → List Bool
  | 0 => []
  | k + 1 => true :: ones k

theorem sum_append {α : Type} (f : α → Int) : (l m : List α) → sumL f (l ++ m) = sumL f l + sumL f m
  | [], m => by show sumL f m = 0 + sumL f m; lib_int
  | x :: l, m => by
    show f x + sumL f (l ++ m) = f x + sumL f l + sumL f m
    rw [sum_append f l m]; lib_int

theorem sum_map {α β : Type} (f : β → Int) (g : α → β) : (l : List α) → sumL f (l.map g) = sumL (fun x => f (g x)) l
  | [] => rfl
  | x :: l => congrArg (f (g x) + ·) (sum_map f g l)

theorem sum_zero {α : Type} : (l : List α) → sumL (fun _ => (0 : Int)) l = 0
  | [] => rfl
  | _ :: l => by show 0 + sumL _ l = 0; rw [sum_zero l]; lib_int

theorem sum_ext {α : Type} {f g : α → Int} (h : ∀ x, f x = g x) : (l : List α) → sumL f l = sumL g l
  | [] => rfl
  | x :: l => by show f x + sumL f l = g x + sumL g l; rw [h x, sum_ext h l]

theorem sum_allF (g : List Bool → Int) : (k : Nat) → sumL (fun l => ind (allF l) * g l) (bits k) = g (zeros k)
  | 0 => by show ind true * g [] + 0 = g []; show 1 * g [] + 0 = g []; lib_int
  | k + 1 => by
    show sumL _ ((bits k).map (List.cons false) ++ (bits k).map (List.cons true)) = g (false :: zeros k)
    rw [sum_append, sum_map, sum_map]
    have h2 : sumL (fun l => ind (allF (true :: l)) * g (true :: l)) (bits k) = 0 :=
      (sum_ext (fun l => by show (0 : Int) * g (true :: l) = 0; lib_int) (bits k)).trans (sum_zero _)
    rw [h2]
    show sumL (fun l => ind (allF l) * g (false :: l)) (bits k) + 0 = _
    rw [sum_allF (fun l => g (false :: l)) k]
    lib_int

theorem sum_allT (g : List Bool → Int) : (k : Nat) → sumL (fun l => ind (allT l) * g l) (bits k) = g (ones k)
  | 0 => by show ind true * g [] + 0 = g []; show 1 * g [] + 0 = g []; lib_int
  | k + 1 => by
    show sumL _ ((bits k).map (List.cons false) ++ (bits k).map (List.cons true)) = g (true :: ones k)
    rw [sum_append, sum_map, sum_map]
    have h1 : sumL (fun l => ind (allT (false :: l)) * g (false :: l)) (bits k) = 0 :=
      (sum_ext (fun l => by show (0 : Int) * g (false :: l) = 0; lib_int) (bits k)).trans (sum_zero _)
    rw [h1]
    show 0 + sumL (fun l => ind (allT l) * g (true :: l)) (bits k) = _
    rw [sum_allT (fun l => g (true :: l)) k]
    lib_int

theorem dot_zeros_l : (k : Nat) → (y : List Bool) → dot (zeros k) y = false
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: ys => by show xor false (dot (zeros k) ys) = false; rw [dot_zeros_l k ys]; rfl

theorem xor_false_r (b : Bool) : xor b false = b := by cases b <;> rfl
theorem and_false_r (b : Bool) : (b && false) = false := by cases b <;> rfl
theorem and_true_r (b : Bool) : (b && true) = b := by cases b <;> rfl

theorem dot_zeros_r : (k : Nat) → (x : List Bool) → dot x (zeros k) = false
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | k + 1, x :: xs => (congrArg (xor (x && false)) (dot_zeros_r k xs)).trans
      ((xor_false_r _).trans (and_false_r x))

theorem dot_ones_l : (y : List Bool) → dot (ones y.length) y = par y
  | [] => rfl
  | y :: ys => congrArg (xor y) (dot_ones_l ys)

theorem dot_ones_r : (x : List Bool) → dot x (ones x.length) = par x
  | [] => rfl
  | x :: xs => (congrArg (xor (x && true)) (dot_ones_r xs)).trans (congrArg (fun b => xor b (par xs)) (and_true_r x))

theorem ind_and (p q : Bool) : ind (p && q) = ind p * ind q := by cases p <;> cases q <;> rfl

theorem sum_two {α : Type} (f g : α → Int) (p q s0 : Int) : (l : List α) →
    sumL (fun x => f x * p + s0 * (g x * q)) l = sumL f l * p + s0 * (sumL g l * q)
  | [] => by show (0 : Int) = 0 * p + s0 * (0 * q); lib_int
  | x :: l => by
    show f x * p + s0 * (g x * q) + sumL (fun x => f x * p + s0 * (g x * q)) l = (f x + sumL f l) * p + s0 * ((g x + sumL g l) * q)
    rw [sum_two f g p q s0 l]
    lib_int

theorem sum_two' {α : Type} (f g : α → Int) (p q s0 : Int) : (l : List α) →
    sumL (fun x => p * f x + s0 * (q * g x)) l = p * sumL f l + s0 * (q * sumL g l)
  | [] => by show (0 : Int) = p * 0 + s0 * (q * 0); lib_int
  | x :: l => by
    show p * f x + s0 * (q * g x) + sumL (fun x => p * f x + s0 * (q * g x)) l = p * (f x + sumL f l) + s0 * (q * (g x + sumL g l))
    rw [sum_two' f g p q s0 l]
    lib_int

theorem fin (a p q : Bool) : (1 : Int) * 1 + sgn a * (sgn p * sgn q) = 2 * Xs' a p q := by
  cases a <;> cases p <;> cases q <;> rfl

/-- colour change: H^{⊗m} ∘ Z(n,m,a) ∘ H^{⊗n} = 2 X(n,m,a) -/
theorem colour_change (a : Bool) (i o : List Bool) :
    sumL (fun l => sumL (fun l' => Hk o l' * Zs a l l' * Hk l i) (bits o.length)) (bits i.length) = 2 * Xs a i o := by
  have inner : ∀ l, sumL (fun l' => Hk o l' * Zs a l l' * Hk l i) (bits o.length) =
      (ind (allF l) * Hk l i) * Hk o (zeros o.length) + sgn a * ((ind (allT l) * Hk l i) * Hk o (ones o.length)) := by
    intro l
    have e := sum_two' (fun l' => ind (allF l') * Hk o l') (fun l' => ind (allT l') * Hk o l')
      (ind (allF l) * Hk l i) (ind (allT l) * Hk l i) (sgn a) (bits o.length)
    rw [sum_allF, sum_allT] at e
    refine (sum_ext (fun l' => ?_) _).trans e
    show Hk o l' * (ind (allF l && allF l') + sgn a * ind (allT l && allT l')) * Hk l i = _
    rw [ind_and, ind_and]
    lib_int
  rw [sum_ext inner]
  have e2 := sum_two (fun l => ind (allF l) * Hk l i) (fun l => ind (allT l) * Hk l i)
    (Hk o (zeros o.length)) (Hk o (ones o.length)) (sgn a) (bits i.length)
  rw [sum_allF, sum_allT] at e2
  rw [e2]
  have h1 : Hk (zeros i.length) i = 1 := congrArg sgn (dot_zeros_l _ i)
  have h2 : Hk o (zeros o.length) = 1 := congrArg sgn (dot_zeros_r _ o)
  have h3 : Hk (ones i.length) i = sgn (par i) := congrArg sgn (dot_ones_l i)
  have h4 : Hk o (ones o.length) = sgn (par o) := congrArg sgn (dot_ones_r o)
  rw [h1, h2, h3, h4]
  exact fin a (par i) (par o)

end ZX

end Found

#print axioms Found.ZX.z_fusion
#print axioms Found.ZX.x_fusion
#print axioms Found.ZX.z_id
#print axioms Found.ZX.cnot
#print axioms Found.ZX.sum_allF
#print axioms Found.ZX.colour_change
#print axioms Found.ZX.allF_one
#print axioms Found.ZX.allT_one
#print axioms Found.ZX.par_one
#print axioms Found.ZX.sgn_mul
#print axioms Found.ZX.z_pauli
#print axioms Found.ZX.x_pauli
#print axioms Found.ZX.x_id
#print axioms Found.ZX.sum_append
#print axioms Found.ZX.sum_map
#print axioms Found.ZX.sum_zero
#print axioms Found.ZX.sum_ext
#print axioms Found.ZX.sum_allT
#print axioms Found.ZX.dot_zeros_l
#print axioms Found.ZX.xor_false_r
#print axioms Found.ZX.and_false_r
#print axioms Found.ZX.and_true_r
#print axioms Found.ZX.dot_zeros_r
#print axioms Found.ZX.dot_ones_l
#print axioms Found.ZX.dot_ones_r
#print axioms Found.ZX.ind_and
#print axioms Found.ZX.sum_two
#print axioms Found.ZX.sum_two'
#print axioms Found.ZX.fin
