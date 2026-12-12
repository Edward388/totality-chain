/-
  T333 piece Mot111. found/Mot111 -- uniqueness of the dimension, uniqueness and additivity of the
  codimension of closed subvarieties, and smooth subvarieties (definition ladder toward the
  statement of the standard conjectures; material for window 1).

  If X has dimension r and dimension r' (Mot4.Dim: H_X(d) and (d + 1)^r bound each other up to a
  constant for large d), then r = r' (dim_unique): if r' < r, take d past both thresholds and past
  Q = c c'; then (d + 1)^(r' + 1) <= (d + 1)^r <= c H_X(d) <= Q (d + 1)^(r'), while
  (d + 1)^(r' + 1) >= (Q + 1)(d + 1)^(r'), a contradiction. Hence the codimension of a closed
  subvariety is unique (codim_unique). A closed subvariety Z of a closed subvariety W of X is a
  closed subvariety of X (liftSub), and codimensions add along Z in W in X (codim_trans). A smooth
  subvariety (SmoothSub) is one that is smooth as a projective variety (Mot108.Smooth); a smooth
  subvariety of dimension e of a smooth X of dimension d = e + c has codimension c (smooth_codim).
    * liftSub, SmoothSub;
    * mul_one', le_mul_self, pow_le_exp, pow_pos1, add_mul_one, mul_add', mul_assoc', add_rcancel,
      no_gap, dim_le, dim_unique, codim_unique, codim_trans, smooth_codim, smooth_dim.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot108
import found.Mot33

namespace Found.Mot111

open DetChain (CRing)
open Found.Mot1 (Fld)
open Found.Mot2 (PVar)
open Found.Mot3 (Sub IdSub)
open Found.Mot4 (Dim hilb)
open Found.Mot108 (subPV Codim Smooth)
open Found.Mot33 (idSub_trans)

theorem mul_one' (n : Nat) : n * 1 = n := Nat.zero_add n

theorem le_mul_self {p a : Nat} (ha : 1 <= a) : p <= p * a :=
  Nat.le_trans (Nat.le_of_eq (mul_one' p).symm) (Nat.mul_le_mul_left p ha)

/-- For a >= 1 the powers of a grow with the exponent. -/
theorem pow_le_exp {a : Nat} (ha : 1 <= a) {m k : Nat} (h : m <= k) : a ^ m <= a ^ k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (le_mul_self ha)

theorem pow_pos1 {a : Nat} (ha : 1 <= a) : forall k : Nat, 1 <= a ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.le_trans (pow_pos1 ha k) (le_mul_self ha)

theorem add_mul_one (p q : Nat) : p * (q + 1) = p * q + p := rfl

theorem mul_add' (a b : Nat) : forall c : Nat, a * (b + c) = a * b + a * c
  | 0 => rfl
  | c + 1 => by
    show a * (b + c) + a = a * b + (a * c + a)
    rw [mul_add' a b c, Nat.add_assoc]

theorem mul_assoc' (a b : Nat) : forall c : Nat, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    show a * b * c + a * b = a * (b * c + b)
    rw [mul_assoc' a b c, mul_add']

theorem add_rcancel {a b : Nat} : forall s : Nat, a + s = b + s -> a = b
  | 0, h => h
  | s + 1, h => add_rcancel s (Nat.succ.inj h)

/-- The core inequality: P (Q + 1) <= Q P is impossible for P >= 1. -/
theorem no_gap {P Q : Nat} (hP : 1 <= P) (h : P * (Q + 1) <= Q * P) : False := by
  have e : Q * P = P * Q := Nat.mul_comm Q P
  have h1 : P * Q + P <= P * Q := Nat.le_trans h (Nat.le_of_eq e)
  have h2 : P * Q + 1 <= P * Q := Nat.le_trans (Nat.add_le_add_left hP (P * Q)) h1
  exact Nat.lt_irrefl (P * Q) h2

section
variable {R : Type} (F : Fld R)

/-- A dimension of X is at most any other dimension of X. -/
theorem dim_le (X : PVar F.toCRing) (r r' : Nat) (hr : Dim F X r) (hr' : Dim F X r') : r <= r' := by
  cases Nat.lt_or_ge r' r with
  | inr g => exact g
  | inl l =>
    have ⟨c, d0, H⟩ := hr
    have ⟨c', d1, H'⟩ := hr'
    let Q := c * c'
    let d := d0 + d1 + Q
    have hd0 : d0 <= d := Nat.le_trans (Nat.le_add_right d0 d1) (Nat.le_add_right _ Q)
    have hd1 : d1 <= d := Nat.le_trans (Nat.le_add_left d1 d0) (Nat.le_add_right _ Q)
    have hQ : Q + 1 <= d + 1 := Nat.succ_le_succ (Nat.le_add_left Q (d0 + d1))
    have ha : 1 <= d + 1 := Nat.succ_le_succ (Nat.zero_le d)
    let P := (d + 1) ^ r'
    have hP : 1 <= P := pow_pos1 ha r'
    have s1 : P * (Q + 1) <= P * (d + 1) := Nat.mul_le_mul_left P hQ
    have s2 : P * (d + 1) <= (d + 1) ^ r := pow_le_exp ha l
    have s3 : (d + 1) ^ r <= c * hilb F X d := (H d hd0).2
    have s4 : c * hilb F X d <= c * (c' * P) := Nat.mul_le_mul_left c (H' d hd1).1
    have s5 : c * (c' * P) = Q * P := (mul_assoc' c c' P).symm
    exact (no_gap hP (Nat.le_trans s1 (Nat.le_trans s2 (Nat.le_trans s3
      (Nat.le_trans s4 (Nat.le_of_eq s5)))))).elim

/-- The dimension of a projective variety is unique. -/
theorem dim_unique (X : PVar F.toCRing) (r r' : Nat) (hr : Dim F X r) (hr' : Dim F X r') : r = r' :=
  Nat.le_antisymm (dim_le F X r r' hr hr') (dim_le F X r' r hr' hr)

/-- The codimension of a closed subvariety is unique. -/
theorem codim_unique (X : PVar F.toCRing) (Z : Sub F.toCRing X) (c c' : Nat)
    (h : Codim F X Z c) (h' : Codim F X Z c') : c = c' := by
  have ⟨r, s, hX, hZ, e⟩ := h
  have ⟨r2, s2, hX2, hZ2, e2⟩ := h'
  have er : r = r2 := dim_unique F X r r2 hX hX2
  have es : s = s2 := dim_unique F _ s s2 hZ hZ2
  have e3 : c + s = c' + s :=
    calc c + s = s + c := Nat.add_comm c s
      _ = r := e
      _ = r2 := er
      _ = s2 + c' := e2.symm
      _ = s + c' := by rw [es]
      _ = c' + s := Nat.add_comm s c'
  exact add_rcancel s e3

/-- A closed subvariety Z of a closed subvariety W of X, seen as a closed subvariety of X. -/
def liftSub (X : PVar F.toCRing) (W : Sub F.toCRing X) (Z : Sub F.toCRing (subPV F.toCRing X W)) :
    Sub F.toCRing X :=
  { gens := Z.gens, homog := Z.homog,
    contains := idSub_trans F.toCRing X.gens W.gens Z.gens W.contains Z.contains }

/-- Codimensions add along Z in W in X. -/
theorem codim_trans (X : PVar F.toCRing) (W : Sub F.toCRing X) (Z : Sub F.toCRing (subPV F.toCRing X W))
    (a b : Nat) (hW : Codim F X W a) (hZ : Codim F (subPV F.toCRing X W) Z b) :
    Codim F X (liftSub F X W Z) (a + b) := by
  have ⟨r, s, hX, hW1, e⟩ := hW
  have ⟨r2, s2, hW2, hZ2, e2⟩ := hZ
  have es : r2 = s := dim_unique F _ r2 s hW2 hW1
  refine Exists.intro r (Exists.intro s2 (And.intro hX (And.intro hZ2 ?_)))
  calc s2 + (a + b) = s2 + (b + a) := by rw [Nat.add_comm a b]
    _ = s2 + b + a := (Nat.add_assoc s2 b a).symm
    _ = r2 + a := by rw [e2]
    _ = s + a := by rw [es]
    _ = r := e

/-- Z is a smooth subvariety of X of dimension e. -/
def SmoothSub (X : PVar F.toCRing) (Z : Sub F.toCRing X) (e : Nat) : Prop :=
  Smooth F (subPV F.toCRing X Z) e

/-- A smooth subvariety of dimension e of a smooth X of dimension e + c has codimension c. -/
theorem smooth_codim (X : PVar F.toCRing) (Z : Sub F.toCRing X) (d e c : Nat) (hX : Smooth F X d)
    (hZ : SmoothSub F X Z e) (h : e + c = d) : Codim F X Z c :=
  Exists.intro d (Exists.intro e (And.intro hX.1 (And.intro hZ.1 h)))

/-- The dimension in the smoothness condition is the dimension of X. -/
theorem smooth_dim (X : PVar F.toCRing) (d r : Nat) (hX : Smooth F X d) (hr : Dim F X r) : d = r :=
  dim_unique F X d r hX.1 hr

end

end Found.Mot111

#print axioms Found.Mot111.mul_one'
#print axioms Found.Mot111.le_mul_self
#print axioms Found.Mot111.pow_le_exp
#print axioms Found.Mot111.pow_pos1
#print axioms Found.Mot111.add_mul_one
#print axioms Found.Mot111.mul_add'
#print axioms Found.Mot111.mul_assoc'
#print axioms Found.Mot111.add_rcancel
#print axioms Found.Mot111.no_gap
#print axioms Found.Mot111.dim_le
#print axioms Found.Mot111.dim_unique
#print axioms Found.Mot111.codim_unique
#print axioms Found.Mot111.liftSub
#print axioms Found.Mot111.codim_trans
#print axioms Found.Mot111.SmoothSub
#print axioms Found.Mot111.smooth_codim
#print axioms Found.Mot111.smooth_dim
