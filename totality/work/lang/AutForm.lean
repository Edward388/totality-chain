/-
  lang/AutForm — functions on GL_n(A_F): well-definedness, left GL_n(F)-invariance, smoothness and K_∞-finiteness
  at the real places (first part of rung L4e of the LGL statement; on lang/AdeleQ, lang/LevelK, lib/CxReal).
  Values are complex numbers C = pairs of Cauchy reals over ℚ (LibCxReal.Cx); equality is ≈ (LibCxReal.cxR.eqv).
    Cq, CqEq, cAdd, cNeg, cScale     complex values, equality, sum, negation, multiplication by a rational
    RealTo a b                       the reals a m converge to b: for every e > 0, from some m on, |a m − b| ≤ e
                                     (eventually in the Cauchy representatives)
    CTo z w                          the same for complex numbers (both parts)
    ratF, embF, embMat               F = ℚ[x]/(f) inside A_F (rational coordinates, diagonally)
    WellDef φ                        φ respects equality in GL_n(A_F) (MatAEq)
    LeftInv φ                        φ(γ g) ≈ φ(g) for γ ∈ GL_n(F)
    onePlus t X                      the matrix 1 + t X, X ∈ M_n(F ⊗ ℝ) (real coordinates only), t a real number
    SeqLe, realSq, cAbsSq, cMulR     x ≤ y for real sequences, x², |z|², t · z
    IsRealX X, SmallX X δ            all coordinates of X are Cauchy sequences; all are at most δ in absolute value
    HasDeriv ψ X g d                 d is the derivative of ψ at g along X: |ψ(g(1 + tX)) − ψ(g) − t d| ≤ e|t|
                                     for all real |t| ≤ δ (ε–δ, real increments)
    ContAt ψ g                       |ψ(g(1 + Y)) − ψ(g)| ≤ e for all real Y with coordinates at most δ
    DerivFam φ D                     D [] = φ, D (X :: Xs) is the derivative of D Xs along X, every D Xs continuous
                                     (real directions only): all iterated directional derivatives exist and are
                                     continuous, the usual C^∞ condition at the real places
    Smooth φ                         some derivative family exists
    realMat, gram, Orth, cSumN       a real matrix in M_n(A_F), Yᵀ Y, Y ∈ O(n), finite sums
    KFiniteQ φ                       F = ℚ and the right O(n)-translates of φ lie in the span of finitely many functions
  Lean 4 core plus lang/LevelK and lib/CxReal; definitions, no axioms.
-/
import lang.LevelK
import lib.CxReal

namespace AutForm

open DetChain LibRing LibCS LibCauchy LibCReal LibCxReal NumField AdeleQ LevelK

/-! ### complex values -/

/-- complex numbers over the Cauchy reals of ℚ. -/
abbrev Cq := Cx LibRat.ratR LibRat.ratPos

def CqEq (z w : Cq) : Prop := LibCxReal.complexQ.eqv z w

def cAdd (z w : Cq) : Cq := LibCxReal.complexQ.add z w

def cNeg (z : Cq) : Cq := LibCxReal.complexQ.neg z

/-- the rational q as a real number. -/
def rq (q : LibRat.Q) : CR LibRat.ratR LibRat.ratPos := ofR LibRat.ratR LibRat.ratPos q

/-- q · z for a rational q. -/
def cScale (q : LibRat.Q) (z : Cq) : Cq := LibCxReal.complexQ.mul (rq q, LibCReal.realQ.zero) z

/-- the reals a m converge to b. -/
def RealTo (a : Nat → CR LibRat.ratR LibRat.ratPos) (b : CR LibRat.ratR LibRat.ratPos) : Prop :=
  ∀ e, PosE LibRat.ratR LibRat.ratPos e → Exists fun M : Nat => ∀ m, M ≤ m →
    Exists fun K0 : Nat => ∀ k, K0 ≤ k → Close LibRat.ratR LibRat.ratPos e ((a m).1 k) (b.1 k)

/-- the complex numbers z m converge to w. -/
def CTo (z : Nat → Cq) (w : Cq) : Prop := RealTo (fun m => (z m).1) w.1 ∧ RealTo (fun m => (z m).2) w.2

/-! ### F inside A_F -/

/-- an element of F: rational coordinates (c, d) meaning c / (d + 1), in the basis 1, x, …. -/
abbrev ElF := List (Int × Nat)

/-- the rational c / (d + 1). -/
def ratF (c : Int) (d : Nat) : LibRat.Q := LibRat.normQ c (d + 1) (Nat.succ_pos d)

/-- the element of A_F given by an element of F (diagonally: the same rational at every place). -/
def embF (x : ElF) : AdF := x.map (fun cd => (LibCauchy.constS (ratF cd.1 cd.2), afQ cd.1 cd.2))

/-- a matrix over F as a matrix over A_F. -/
def embMat (γ : List (List ElF)) : MatA := γ.map (fun r => r.map embF)

/-! ### invariance -/

/-- φ is a function on GL_n(A_F): equal matrices have equal values. -/
def WellDef (F : NF) (n : Nat) (φ : MatA → Cq) : Prop :=
  ∀ g h : MatA, InGL F n g → MatAEq F n g h → CqEq (φ g) (φ h)

/-- **left GL_n(F)-invariance**: φ(γ g) ≈ φ(g) for every γ ∈ GL_n(F) (an F-matrix invertible over F). -/
def LeftInv (F : NF) (n : Nat) (φ : MatA → Cq) : Prop :=
  ∀ γ : List (List ElF), ∀ g : MatA, InGL F n (embMat γ) →
    (Exists fun γ' : List (List ElF) => MatAEq F n (mmA F n (embMat γ) (embMat γ')) (idA F n)) →
    InGL F n g → CqEq (φ (mmA F n (embMat γ) g)) (φ g)

/-! ### smoothness at the real places -/

/-- a real direction: an n × n matrix whose entries are lists of real coordinates (finite parts 0). -/
abbrev MatX := List (List (List (Nat → LibRat.Q)))

/-- 0 < 2^m. -/
theorem pow2_pos : ∀ m : Nat, 0 < 2 ^ m
  | 0 => Nat.succ_pos 0
  | m + 1 => Nat.mul_pos (pow2_pos m) (Nat.succ_pos 1)

/-- the entry i of a list, d past the end. -/
def nthD {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: l, i + 1 => nthD d l i

/-- the zero real sequence. -/
def zeroS : Nat → LibRat.Q := fun _ => LibRat.ratR.zero

/-- the real coordinate s of the entry (i, j) of a real direction. -/
def entX (X : MatX) (i j s : Nat) : Nat → LibRat.Q := nthD zeroS (nthD [] (nthD [] X i) j) s

/-- 1 + t X as a matrix over A_F for a real number t (a Cauchy sequence of rationals): entry (i, j), coordinate s,
  has real part δ + t X_ijs and finite part δ. -/
def onePlus (F : NF) (n : Nat) (t : Nat → LibRat.Q) (X : MatX) : MatA :=
  (List.range n).map (fun i => (List.range n).map (fun j =>
    (List.range (degZ F.f)).map (fun s =>
      let δ : Int := if i == j && s == 0 then 1 else 0
      ((fun k => LibRat.ratR.add (intR LibRat.ratR δ) (LibRat.ratR.mul (t k) (entX X i j s k)) : Nat → LibRat.Q),
        afQ δ 0))))

/-- x ≤ y for real sequences: for every e > 0, eventually x_k ≤ y_k + e. -/
def SeqLe (x y : Nat → LibRat.Q) : Prop :=
  ∀ e, PosE LibRat.ratR LibRat.ratPos e → Exists fun K0 : Nat => ∀ k, K0 ≤ k →
    LibGron.le LibRat.ratR LibRat.ratPos (x k) (LibRat.ratR.add (y k) e)

/-- x² for a real sequence. -/
def realSq (x : Nat → LibRat.Q) : Nat → LibRat.Q := fun k => LibRat.ratR.mul (x k) (x k)

/-- |z|² for a complex number, as a real sequence. -/
def cAbsSq (z : Cq) : Nat → LibRat.Q := fun k =>
  LibRat.ratR.add (LibRat.ratR.mul (z.1.1 k) (z.1.1 k)) (LibRat.ratR.mul (z.2.1 k) (z.2.1 k))

/-- t · z for a real t. -/
def cMulR (t : CR LibRat.ratR LibRat.ratPos) (z : Cq) : Cq := LibCxReal.complexQ.mul (t, LibCReal.realQ.zero) z

/-- every coordinate of the direction X is a real number (a Cauchy sequence). -/
def IsRealX (X : MatX) : Prop :=
  ∀ row, row ∈ X → ∀ x, x ∈ row → ∀ s, s ∈ x → IsReal s

/-- every coordinate of X has absolute value at most δ (X_ijs² ≤ δ²). -/
def SmallX (X : MatX) (δ : LibRat.Q) : Prop :=
  ∀ row, row ∈ X → ∀ x, x ∈ row → ∀ s, s ∈ x → SeqLe (realSq s) (LibCauchy.constS (LibRat.ratR.mul δ δ))

/-- **d is the derivative of ψ at g along X** (the usual ε–δ definition with real increments):
  for every e > 0 there is δ > 0 with |ψ(g (1 + t X)) − ψ(g) − t d| ≤ e |t| for every real t with |t| ≤ δ
  (written with squares, so no absolute value or division is needed). -/
def HasDeriv (F : NF) (n : Nat) (ψ : MatA → Cq) (X : MatX) (g : MatA) (d : Cq) : Prop :=
  ∀ e, PosE LibRat.ratR LibRat.ratPos e → Exists fun δ : LibRat.Q => PosE LibRat.ratR LibRat.ratPos δ ∧
    ∀ t : CR LibRat.ratR LibRat.ratPos, SeqLe (realSq t.1) (LibCauchy.constS (LibRat.ratR.mul δ δ)) →
      SeqLe (cAbsSq (cAdd (cAdd (ψ (mmA F n g (onePlus F n t.1 X))) (cNeg (ψ g))) (cNeg (cMulR t d))))
        (fun k => LibRat.ratR.mul (LibRat.ratR.mul e e) (realSq t.1 k))

/-- **ψ is continuous at g along the real places**: for every e > 0 there is δ > 0 with |ψ(g (1 + Y)) − ψ(g)| ≤ e
  for every real Y with all coordinates at most δ. -/
def ContAt (F : NF) (n : Nat) (ψ : MatA → Cq) (g : MatA) : Prop :=
  ∀ e, PosE LibRat.ratR LibRat.ratPos e → Exists fun δ : LibRat.Q => PosE LibRat.ratR LibRat.ratPos δ ∧
    ∀ Y : MatX, IsRealX Y → SmallX Y δ →
      SeqLe (cAbsSq (cAdd (ψ (mmA F n g (onePlus F n (LibCauchy.constS LibRat.ratR.one) Y))) (cNeg (ψ g))))
        (LibCauchy.constS (LibRat.ratR.mul e e))

/-- **a family of iterated derivatives of φ**: D [] = φ, D (X :: Xs) is the derivative of D Xs along X (real
  increments, ε–δ), and every D Xs is continuous; directions range over real matrices only. All iterated
  directional derivatives existing and continuous is the usual C^∞ condition at the real places. -/
def DerivFam (F : NF) (n : Nat) (φ : MatA → Cq) (D : List MatX → MatA → Cq) : Prop :=
  (∀ g, InGL F n g → CqEq (D [] g) (φ g)) ∧
    (∀ Xs : List MatX, (∀ Y, Y ∈ Xs → IsRealX Y) → ∀ X : MatX, IsRealX X → ∀ g, InGL F n g →
      HasDeriv F n (D Xs) X g (D (X :: Xs) g)) ∧
    ∀ Xs : List MatX, (∀ Y, Y ∈ Xs → IsRealX Y) → ∀ g, InGL F n g → ContAt F n (D Xs) g

/-- **φ is smooth along the real places**. -/
def Smooth (F : NF) (n : Nat) (φ : MatA → Cq) : Prop :=
  Exists fun D : List MatX → MatA → Cq => DerivFam F n φ D

/-! ### K_∞-finiteness (F = ℚ, K_∞ = O(n)) -/

/-- the real matrix Y (coordinate 0) with finite part the identity, as an element of M_n(A_F). -/
def realMat (F : NF) (n : Nat) (Y : MatX) : MatA :=
  (List.range n).map (fun i => (List.range n).map (fun j =>
    (List.range (degZ F.f)).map (fun s =>
      (if s == 0 then entX Y i j 0 else zeroS, afQ (if i == j && s == 0 then 1 else 0) 0))))

/-- (Yᵀ Y)_ij = Σ_a Y_ai Y_aj as a real sequence. -/
def gram (n : Nat) (Y : MatX) (i j : Nat) : Nat → LibRat.Q := fun k =>
  (List.range n).foldl (fun acc a => LibRat.ratR.add acc (LibRat.ratR.mul (entX Y a i 0 k) (entX Y a j 0 k)))
    LibRat.ratR.zero

/-- Y ∈ O(n): real entries and Yᵀ Y = 1. -/
def Orth (n : Nat) (Y : MatX) : Prop :=
  IsRealX Y ∧ ∀ i j : Nat, i < n → j < n →
    RealEq (gram n Y i j) (LibCauchy.constS (if i == j then LibRat.ratR.one else LibRat.ratR.zero))

/-- Σ_(i<r) z i. -/
def cSumN (z : Nat → Cq) : Nat → Cq
  | 0 => LibCxReal.complexQ.zero
  | r + 1 => cAdd (cSumN z r) (z r)

/-- **φ is K_∞-finite** (F = ℚ): the right O(n)-translates of φ lie in the span of finitely many functions. -/
def KFiniteQ (F : NF) (n : Nat) (φ : MatA → Cq) : Prop :=
  degZ F.f = 1 ∧ Exists fun r : Nat => Exists fun ψ : Nat → MatA → Cq => ∀ Y : MatX, Orth n Y →
    Exists fun c : Nat → Cq => ∀ g, InGL F n g →
      CqEq (φ (mmA F n g (realMat F n Y))) (cSumN (fun i => LibCxReal.complexQ.mul (c i) (ψ i g)) r)

end AutForm

#print axioms AutForm.CqEq
#print axioms AutForm.cAdd
#print axioms AutForm.cNeg
#print axioms AutForm.rq
#print axioms AutForm.cScale
#print axioms AutForm.RealTo
#print axioms AutForm.CTo
#print axioms AutForm.ratF
#print axioms AutForm.embF
#print axioms AutForm.embMat
#print axioms AutForm.WellDef
#print axioms AutForm.LeftInv
#print axioms AutForm.pow2_pos
#print axioms AutForm.nthD
#print axioms AutForm.zeroS
#print axioms AutForm.entX
#print axioms AutForm.onePlus
#print axioms AutForm.SeqLe
#print axioms AutForm.realSq
#print axioms AutForm.cAbsSq
#print axioms AutForm.cMulR
#print axioms AutForm.IsRealX
#print axioms AutForm.SmallX
#print axioms AutForm.HasDeriv
#print axioms AutForm.ContAt
#print axioms AutForm.DerivFam
#print axioms AutForm.Smooth
#print axioms AutForm.realMat
#print axioms AutForm.gram
#print axioms AutForm.Orth
#print axioms AutForm.cSumN
#print axioms AutForm.KFiniteQ
