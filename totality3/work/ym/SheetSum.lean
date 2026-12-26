/-
  ym/SheetSum — T45, CL1-b: the defect of a product of unit quaternions against the defects of its factors.
  Read for a rectangle of plaquettes: the holonomy round the rectangle is a product of conjugated plaquettes, one for each of the n
  plaquettes, so its defect is at most n times the sum of the plaquette defects.
    qn_mul      the norm is multiplicative
    df          the defect |q − 1|²; df_unit: it is 2 (1 − re q) for unit q
    df_conj     the defect of g q g* is the defect of q for unit g
    prd         the product of a list
    sheet       **df (product) ≤ n · Σ df** for n unit quaternions, over every ordered commutative ring, no division
  Lean 4 core only, no axioms.
-/
import ym.TwistGap
import ym.SU2CharExp

namespace SheetSum

open YMChain QBinom UVRec TwistGap
open SU2Char (cN cN_add)

variable {R : Type} (K : DetChain.CRing R)

def qo : H4 R := ⟨K.one, ⟨K.zero, K.zero, K.zero⟩⟩
def qa (a b : H4 R) : H4 R := ⟨K.add a.w b.w, ad K a.v b.v⟩
def qg (a : H4 R) : H4 R := ⟨K.neg a.w, ng K a.v⟩
def qd (a b : H4 R) : R := K.add (K.mul a.w b.w) (dot K a.v b.v)
/-- the difference to 1 -/
def dl (q : H4 R) : H4 R := qa K q (qg K (qo K))
/-- **the defect** -/
def df (q : H4 R) : R := qn K (dl K q)

theorem h4_ext (a b : H4 R) (h0 : a.w = b.w) (h1 : a.v.x = b.v.x) (h2 : a.v.y = b.v.y) (h3 : a.v.z = b.v.z) : a = b := by
  cases a with | mk a0 av =>
  cases av
  cases b with | mk b0 bv =>
  cases bv
  dsimp only at h0 h1 h2 h3
  rw [h0, h1, h2, h3]

theorem qn_mul (a b : H4 R) : qn K (qm K a b) = K.mul (qn K a) (qn K b) := by
  cases a with | mk a0 av =>
  cases av
  cases b with | mk b0 bv =>
  cases bv
  dsimp only [qm, qn, nr, dot, cr, ad, sc]
  lib_ring

theorem df_unit (q : H4 R) (h : qn K q = K.one) : df K q = K.add (K.add K.one (K.neg q.w)) (K.add K.one (K.neg q.w)) := by
  have e : df K q = K.add (qn K q) (K.add K.one (K.neg (K.add q.w q.w))) := by
    cases q with | mk a0 av =>
    cases av
    dsimp only [df, dl, qa, qg, qo, qn, nr, dot, ad, ng]
    lib_ring
  rw [e, h]
  lib_ring

/-- g q g* − 1 has the norm of g (q − 1) g*, for unit g -/
theorem df_conj (g q : H4 R) (hg : qn K g = K.one) : df K (qm K (qm K g q) (qc K g)) = df K q := by
  have c : qn K (qc K g) = K.one := by
    rw [← hg]
    cases g with | mk a0 av =>
    cases av
    dsimp only [qc, qn, nr, dot, ng]
    lib_ring
  have g1 : ∀ p : H4 R, df K p = K.add (qn K p) (K.add K.one (K.neg (K.add p.w p.w))) := fun p => by
    cases p with | mk a0 av =>
    cases av
    dsimp only [df, dl, qa, qg, qo, qn, nr, dot, ad, ng]
    lib_ring
  have w : (qm K (qm K g q) (qc K g)).w = K.mul (qn K g) q.w := by
    cases g with | mk a0 av =>
    cases av
    cases q with | mk b0 bv =>
    cases bv
    dsimp only [qm, qc, qn, nr, dot, cr, ad, ng, sc]
    lib_ring
  rw [g1, g1, w, qn_mul, qn_mul, hg, c]
  generalize qn K q = n
  generalize q.w = x
  lib_ring

/-- the product of a list, last factor first in the list -/
def prd : List (H4 R) → H4 R
  | [] => qo K
  | y :: l => qm K (prd l) y

/-- the sum of the defects -/
def sdf : List (H4 R) → R
  | [] => K.zero
  | y :: l => K.add (sdf l) (df K y)

theorem dl_mul (x y : H4 R) : dl K (qm K x y) = qa K (dl K x) (qm K x (dl K y)) := by
  apply h4_ext <;>
  · cases x with | mk a0 av =>
    cases av
    cases y with | mk b0 bv =>
    cases bv
    dsimp only [dl, qa, qg, qo, qm, dot, cr, ad, ng, sc]
    lib_ring

theorem prd_unit : ∀ l : List (H4 R), (∀ q, q ∈ l → qn K q = K.one) → qn K (prd K l) = K.one
  | [], _ => by
    show K.add (K.mul K.one K.one) (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.zero)) = K.one
    lib_ring
  | y :: l, h => by
    show qn K (qm K (prd K l) y) = K.one
    rw [qn_mul, prd_unit l (fun q hq => h q (List.Mem.tail _ hq)), h y (List.Mem.head _)]
    lib_ring

theorem qn_exp (s w v : H4 R) (A n : R) :
    K.add (K.add (K.add A (qn K w)) (K.neg (K.add (qd K (qa K s w) v) (qd K (qa K s w) v)))) (K.mul (K.add n K.one) (qn K v)) =
      K.add (K.add (K.add A (K.neg (K.add (qd K s v) (qd K s v)))) (K.mul n (qn K v))) (qn K (qa K w (qg K v))) := by
  cases s with | mk a0 av =>
  cases av
  cases w with | mk b0 bv =>
  cases bv
  cases v with | mk c0 cv =>
  cases cv
  dsimp only [qa, qg, qd, qn, nr, dot, ad, ng]
  lib_ring

theorem qn_add2 (s w : H4 R) : qn K (qa K s w) = K.add (K.add (qn K s) (qn K w)) (K.add (qd K s w) (qd K s w)) := by
  cases s with | mk a0 av =>
  cases av
  cases w with | mk b0 bv =>
  cases bv
  dsimp only [qa, qd, qn, nr, dot, ad]
  lib_ring

variable (O : ORing K)

theorem qn0 (a : H4 R) : O.le K.zero (qn K a) := nn_add K O _ _ (sq0 K O _) (nr0 K O _)

/-- Σ |wᵢ − v|² ≥ 0 for the steps wᵢ of the product -/
theorem var_nn : ∀ (l : List (H4 R)), (∀ q, q ∈ l → qn K q = K.one) → ∀ v : H4 R,
    O.le K.zero (K.add (K.add (sdf K l) (K.neg (K.add (qd K (dl K (prd K l)) v) (qd K (dl K (prd K l)) v)))) (K.mul (cN K l.length) (qn K v)))
  | [], _, v => by
    show O.le K.zero (K.add (K.add K.zero (K.neg (K.add (qd K (dl K (qo K)) v) (qd K (dl K (qo K)) v)))) (K.mul K.zero (qn K v)))
    refine of_cert K O _ _ _ (O.le_refl K.zero) ?_
    cases v with | mk c0 cv =>
    cases cv
    dsimp only [dl, qa, qg, qo, qd, qn, nr, dot, ad, ng]
    lib_ring
  | y :: l, h, v => by
    have hl : ∀ q, q ∈ l → qn K q = K.one := fun q hq => h q (List.Mem.tail _ hq)
    have i := var_nn l hl v
    have w : qn K (qm K (prd K l) (dl K y)) = df K y := by
      rw [qn_mul, prd_unit K l hl]
      exact K.one_mul _
    have e := qn_exp K (dl K (prd K l)) (qm K (prd K l) (dl K y)) v (sdf K l) (cN K l.length)
    rw [w, ← dl_mul] at e
    show O.le K.zero (K.add (K.add (K.add (sdf K l) (df K y)) (K.neg (K.add (qd K (dl K (qm K (prd K l) y)) v) (qd K (dl K (qm K (prd K l) y)) v))))
      (K.mul (cN K (l.length + 1)) (qn K v)))
    rw [cN_add K l.length 1, show cN K 1 = K.one from SU2CharExp.cN_one K, e]
    exact nn_add K O _ _ i (qn0 K O _)

/-- **the defect of a product of n unit quaternions is at most n times the sum of the defects** -/
theorem sheet : ∀ (l : List (H4 R)), (∀ q, q ∈ l → qn K q = K.one) → O.le (df K (prd K l)) (K.mul (cN K l.length) (sdf K l))
  | [], _ => by
    show O.le (df K (qo K)) (K.mul K.zero K.zero)
    refine of_cert K O _ _ _ (O.le_refl K.zero) ?_
    dsimp only [df, dl, qa, qg, qo, qn, nr, dot, ad, ng]
    lib_ring
  | y :: l, h => by
    have hl : ∀ q, q ∈ l → qn K q = K.one := fun q hq => h q (List.Mem.tail _ hq)
    have i := to_sub K O _ _ (sheet l hl)
    have w : qn K (qm K (prd K l) (dl K y)) = df K y := by
      rw [qn_mul, prd_unit K l hl]
      exact K.one_mul _
    have j := var_nn K O l hl (qm K (prd K l) (dl K y))
    rw [w] at j
    show O.le (qn K (dl K (qm K (prd K l) y))) (K.mul (cN K (l.length + 1)) (K.add (sdf K l) (df K y)))
    rw [cN_add K l.length 1, show cN K 1 = K.one from SU2CharExp.cN_one K, dl_mul, qn_add2, w]
    refine of_cert K O _ _ _ (nn_add K O _ _ i j) ?_
    unfold df
    generalize qd K (dl K (prd K l)) (qm K (prd K l) (dl K y)) = a
    generalize qn K (dl K (prd K l)) = b
    generalize qn K (dl K y) = c
    generalize sdf K l = s
    generalize cN K l.length = n
    lib_ring

end SheetSum

#print axioms SheetSum.qn_mul
#print axioms SheetSum.df_conj
#print axioms SheetSum.var_nn
#print axioms SheetSum.sheet
