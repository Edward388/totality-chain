/-
  lang/WeilLin — linear algebra over a coefficient field, the ground of the Weil cohomology definitions (SC statement).
  A finite-dimensional K-vector space of dimension b is K^b (a list of b coordinates); linear maps are matrices
  (lists of rows); bilinear maps are given by structure constants.
    IsField, castK, Char0      field and characteristic 0, as propositions on a commutative ring (DetChain.CRing)
    dot, mv, tr, mm, idM, zeroM, kron, sumM, smul
                               dot product, matrix times vector, transpose, matrix product, identity, zero matrix,
                               Kronecker product, sum and scalar multiple of matrices
    Dims, IsInv                a matrix has r rows of length c; a square matrix has a two-sided inverse
    bil                        the bilinear map with structure constants C: bil C x y = sum_(a,b) x_a y_b C_(a,b)
    Perfect                    the pairing matrix (x, y) -> sum_(a,b) x_a y_b P_(a,b) is invertible
    sgn                        (-1)^n in K
  Lean 4 core only; definitions, no axioms.
-/
import DetChain

namespace WeilLin

open DetChain (CRing)

section
variable {S : Type} (K : CRing S)

/-- K is a field: 1 ≠ 0 and every nonzero element has an inverse. -/
def IsField : Prop := (K.one = K.zero → False) ∧ ∀ a, (a = K.zero → False) → Exists fun b => K.mul a b = K.one

/-- the image of n in K. -/
def castK : Nat → S
  | 0 => K.zero
  | n + 1 => K.add (castK n) K.one

/-- characteristic 0: n · 1 ≠ 0 for n ≥ 1. -/
def Char0 : Prop := ∀ n, castK K (n + 1) = K.zero → False

/-- (-1)^n. -/
def sgn : Nat → S
  | 0 => K.one
  | n + 1 => K.neg (sgn n)

/-- the dot product (extra entries of the longer list are ignored). -/
def dot : List S → List S → S
  | x :: xs, y :: ys => K.add (K.mul x y) (dot xs ys)
  | [], _ => K.zero
  | _ :: _, [] => K.zero

/-- matrix times vector. -/
def mv (A : List (List S)) (v : List S) : List S := A.map (fun r => dot K r v)

/-- the entry j of a list (0 past the end). -/
def nthD : List S → Nat → S
  | [], _ => K.zero
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthD xs n

/-- the column j of A. -/
def col (j : Nat) (A : List (List S)) : List S := A.map (fun r => nthD K r j)

/-- the transpose of a matrix with c columns. -/
def tr (c : Nat) (A : List (List S)) : List (List S) := (List.range c).map (fun j => col K j A)

/-- the matrix product A · B, B with c columns. -/
def mm (c : Nat) (A B : List (List S)) : List (List S) := A.map (fun r => (tr K c B).map (fun cl => dot K r cl))

/-- the identity matrix of size n. -/
def idM (n : Nat) : List (List S) := (List.range n).map (fun i => (List.range n).map (fun j => if i == j then K.one else K.zero))

/-- the zero matrix with r rows and c columns. -/
def zeroM (r c : Nat) : List (List S) := (List.range r).map (fun _ => (List.range c).map (fun _ => K.zero))

/-- the entrywise sum of two matrices. -/
def sumM (A B : List (List S)) : List (List S) := (A.zip B).map (fun rs => (rs.1.zip rs.2).map (fun xy => K.add xy.1 xy.2))

/-- the scalar multiple. -/
def smul (c : S) (A : List (List S)) : List (List S) := A.map (fun r => r.map (fun x => K.mul c x))

/-- the Kronecker product: row (i, k) of A ⊗ B is the list of a_ij b_kl, (j, l) in lexicographic order. -/
def kron (A B : List (List S)) : List (List S) :=
  A.flatMap (fun ra => B.map (fun rb => ra.flatMap (fun x => rb.map (fun y => K.mul x y))))

/-- the Kronecker product of two vectors. -/
def kronV (x y : List S) : List S := x.flatMap (fun a => y.map (fun b => K.mul a b))

/-- A has r rows, each of length c. -/
def Dims (r c : Nat) (A : List (List S)) : Prop := A.length = r ∧ ∀ row, row ∈ A → row.length = c

/-- A (n × n) has a two-sided inverse. -/
def IsInv (n : Nat) (A : List (List S)) : Prop :=
  Dims n n A ∧ Exists fun B => Dims n n B ∧ mm K n A B = idM K n ∧ mm K n B A = idM K n

/-- the bilinear map with structure constants: C is the list over a of the lists over b of the vectors C_(a,b). -/
def bil (C : List (List (List S))) (x y : List S) (m : Nat) : List S :=
  (List.range m).map (fun k =>
    dot K x (C.map (fun Ca => dot K y (Ca.map (fun v => nthD K v k)))))

/-- the pairing matrix P (b × b') is perfect: square and invertible. -/
def Perfect (b b' : Nat) (P : List (List S)) : Prop := b = b' ∧ IsInv K b P

end

end WeilLin

#print axioms WeilLin.IsField
#print axioms WeilLin.castK
#print axioms WeilLin.Char0
#print axioms WeilLin.sgn
#print axioms WeilLin.dot
#print axioms WeilLin.mv
#print axioms WeilLin.nthD
#print axioms WeilLin.col
#print axioms WeilLin.tr
#print axioms WeilLin.mm
#print axioms WeilLin.idM
#print axioms WeilLin.zeroM
#print axioms WeilLin.sumM
#print axioms WeilLin.smul
#print axioms WeilLin.kron
#print axioms WeilLin.kronV
#print axioms WeilLin.Dims
#print axioms WeilLin.IsInv
#print axioms WeilLin.bil
#print axioms WeilLin.Perfect
