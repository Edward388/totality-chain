/-
  ym/CombGauge — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 1): the comb gauge of four-dimensional link variables.
  U z μ are unit quaternions on the links of the lattice points z = (i, j, k, l) with coordinates in the naturals; g(z) is the product of
  the links along the path from 0 to z which goes first in the direction 0, then 1, then 2, then 3, and V z μ = g(z) U z μ g(z+μ)* is the
  link in this gauge.
    step     moving a link by one plaquette multiplies it by a conjugate of the plaquette
    grow     the same along a strip of plaquettes
    link3    V z 3 = 1
    link2, link1, link0   **V z μ is a product of at most j + k + l conjugates of plaquettes, those of the strips from the coordinate
             planes to the link**
    link_df  **if every plaquette has defect at most s, the defect |V z μ − 1|² is at most (j + k + l)² s**
  So a configuration on a box of side L with small plaquettes is within L times their size of the trivial one after a change of gauge.
  Open box only: on a torus the wrapping links are left over, and the comb gauge does not treat them.
  Over every ordered commutative ring, no division.  Lean 4 core only, no axioms.
-/
import ym.RectStokes

namespace CombGauge

open YMChain QBinom UVRec TwistGap SheetSum RectStokes
open SU2Char (cN cN_add)

variable {R : Type} (K : DetChain.CRing R)

/-- the loop a c (b d)* -/
def pl (a b c d : H4 R) : H4 R := qm K (qm K a c) (qc K (qm K b d))

theorem pl_un (a b c d : H4 R) (ha : qn K a = K.one) (hb : qn K b = K.one) (hc : qn K c = K.one) (hd : qn K d = K.one) : qn K (pl K a b c d) = K.one :=
  un_mul K _ _ (un_mul K _ _ ha hc) (by rw [qn_qc, un_mul K _ _ hb hd])

/-- **one plaquette** -/
theorem step (g h a b c d : H4 R) (hg : qn K g = K.one) (hb : qn K b = K.one) :
    qm K (qm K (qm K g a) c) (qc K (qm K h d)) = qm K (cj K g (pl K a b c d)) (qm K (qm K g b) (qc K h)) := by
  unfold cj pl
  rw [qc_qm, qc_qm]
  repeat rw [qm_assoc]
  rw [can K g _ hg, can K b _ hb]

/-- a sum of n terms -/
def su (f : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (f n) (su f n)

/-- **a strip of plaquettes**: P and Q are the paths on the two sides, b the links across -/
theorem grow (P Q a b d : Nat → H4 R) (hP : ∀ l, P (l + 1) = qm K (P l) (a l)) (hQ : ∀ l, Q (l + 1) = qm K (Q l) (d l))
    (uP : ∀ l, qn K (P l) = K.one) (ua : ∀ l, qn K (a l) = K.one) (ub : ∀ l, qn K (b l) = K.one) (ud : ∀ l, qn K (d l) = K.one)
    (n : Nat) (t : R) (h : Fa K (qm K (qm K (P 0) (b 0)) (qc K (Q 0))) n t) :
    ∀ l, Fa K (qm K (qm K (P l) (b l)) (qc K (Q l))) (l + n) (K.add (su K (fun i => df K (pl K (a i) (b i) (b (i + 1)) (d i))) l) t)
  | 0 => by
    rw [Nat.zero_add, show K.add (su K (fun i => df K (pl K (a i) (b i) (b (i + 1)) (d i))) 0) t = t from K.zero_add t]
    exact h
  | l + 1 => by
    have i := grow P Q a b d hP hQ uP ua ub ud n t h l
    have o := fa_conj K (P l) _ _ _ (uP l) (fa_one K _ (pl_un K (a l) (b l) (b (l + 1)) (d l) (ua l) (ub l) (ub (l + 1)) (ud l)))
    have m := fa_mul K _ _ _ _ _ _ o i
    rw [← step K (P l) (Q l) (a l) (b l) (b (l + 1)) (d l) (uP l) (ub l), ← hP, ← hQ] at m
    rw [show l + 1 + n = 1 + (l + n) by lib_nat, show K.add (su K (fun i => df K (pl K (a i) (b i) (b (i + 1)) (d i))) (l + 1)) t =
      K.add (df K (pl K (a l) (b l) (b (l + 1)) (d l))) (K.add (su K (fun i => df K (pl K (a i) (b i) (b (i + 1)) (d i))) l) t) from K.add_assoc _ _ _]
    exact m

section
variable (U : Nat → Nat → Nat → Nat → Nat → H4 R)

/-! ## the comb -/

def p0 : Nat → H4 R
  | 0 => qo K
  | i + 1 => qm K (p0 i) (U i 0 0 0 0)
def p1 (i : Nat) : Nat → H4 R
  | 0 => p0 K U i
  | j + 1 => qm K (p1 i j) (U i j 0 0 1)
def p2 (i j : Nat) : Nat → H4 R
  | 0 => p1 K U i j
  | k + 1 => qm K (p2 i j k) (U i j k 0 2)
/-- **the path from 0 to (i, j, k, l)** -/
def p3 (i j k : Nat) : Nat → H4 R
  | 0 => p2 K U i j k
  | l + 1 => qm K (p3 i j k l) (U i j k l 3)

variable (hU : ∀ i j k l μ, qn K (U i j k l μ) = K.one)
include hU

theorem u0 : ∀ i, qn K (p0 K U i) = K.one
  | 0 => qo_un K
  | i + 1 => un_mul K _ _ (u0 i) (hU _ _ _ _ _)
theorem u1 (i : Nat) : ∀ j, qn K (p1 K U i j) = K.one
  | 0 => u0 K U hU i
  | j + 1 => un_mul K _ _ (u1 i j) (hU _ _ _ _ _)
theorem u2 (i j : Nat) : ∀ k, qn K (p2 K U i j k) = K.one
  | 0 => u1 K U hU i j
  | k + 1 => un_mul K _ _ (u2 i j k) (hU _ _ _ _ _)
theorem u3 (i j k : Nat) : ∀ l, qn K (p3 K U i j k l) = K.one
  | 0 => u2 K U hU i j k
  | l + 1 => un_mul K _ _ (u3 i j k l) (hU _ _ _ _ _)

omit hU in
theorem nil (q a : H4 R) (hq : qn K (qm K q a) = K.one) : Fa K (qm K (qm K q a) (qc K (qm K q a))) 0 K.zero := by
  rw [inv_r K _ hq]
  exact fa_nil K

/-- **the links of the direction 3 are 1** -/
theorem link3 (i j k l : Nat) : qm K (qm K (p3 K U i j k l) (U i j k l 3)) (qc K (p3 K U i j k (l + 1))) = qo K := inv_r K _ (u3 K U hU i j k (l + 1))

/-- the defects of the plaquettes (3, 2), (3, 1), (3, 0), (2, 1), (2, 0), (1, 0) on the strips -/
def d32 (i j k l : Nat) : R := df K (pl K (U i j k l 3) (U i j k l 2) (U i j k (l + 1) 2) (U i j (k + 1) l 3))
def d31 (i j k l : Nat) : R := df K (pl K (U i j k l 3) (U i j k l 1) (U i j k (l + 1) 1) (U i (j + 1) k l 3))
def d30 (i j k l : Nat) : R := df K (pl K (U i j k l 3) (U i j k l 0) (U i j k (l + 1) 0) (U (i + 1) j k l 3))
def d21 (i j k : Nat) : R := df K (pl K (U i j k 0 2) (U i j k 0 1) (U i j (k + 1) 0 1) (U i (j + 1) k 0 2))
def d20 (i j k : Nat) : R := df K (pl K (U i j k 0 2) (U i j k 0 0) (U i j (k + 1) 0 0) (U (i + 1) j k 0 2))
def d10 (i j : Nat) : R := df K (pl K (U i j 0 0 1) (U i j 0 0 0) (U i (j + 1) 0 0 0) (U (i + 1) j 0 0 1))

theorem link2 (i j k l : Nat) : Fa K (qm K (qm K (p3 K U i j k l) (U i j k l 2)) (qc K (p3 K U i j (k + 1) l))) (l + 0) (K.add (su K (d32 K U i j k) l) K.zero) :=
  grow K (p3 K U i j k) (p3 K U i j (k + 1)) (fun l => U i j k l 3) (fun l => U i j k l 2) (fun l => U i j (k + 1) l 3) (fun _ => rfl) (fun _ => rfl)
    (u3 K U hU i j k) (fun _ => hU _ _ _ _ _) (fun _ => hU _ _ _ _ _) (fun _ => hU _ _ _ _ _) 0 K.zero (nil K _ _ (u2 K U hU i j (k + 1))) l

theorem link1 (i j k l : Nat) : Fa K (qm K (qm K (p3 K U i j k l) (U i j k l 1)) (qc K (p3 K U i (j + 1) k l))) (l + (k + 0))
    (K.add (su K (d31 K U i j k) l) (K.add (su K (d21 K U i j) k) K.zero)) :=
  grow K (p3 K U i j k) (p3 K U i (j + 1) k) (fun l => U i j k l 3) (fun l => U i j k l 1) (fun l => U i (j + 1) k l 3) (fun _ => rfl) (fun _ => rfl)
    (u3 K U hU i j k) (fun _ => hU _ _ _ _ _) (fun _ => hU _ _ _ _ _) (fun _ => hU _ _ _ _ _) _ _
    (grow K (p2 K U i j) (p2 K U i (j + 1)) (fun k => U i j k 0 2) (fun k => U i j k 0 1) (fun k => U i (j + 1) k 0 2) (fun _ => rfl) (fun _ => rfl)
      (u2 K U hU i j) (fun _ => hU _ _ _ _ _) (fun _ => hU _ _ _ _ _) (fun _ => hU _ _ _ _ _) 0 K.zero (nil K _ _ (u1 K U hU i (j + 1))) k) l

theorem link0 (i j k l : Nat) : Fa K (qm K (qm K (p3 K U i j k l) (U i j k l 0)) (qc K (p3 K U (i + 1) j k l))) (l + (k + (j + 0)))
    (K.add (su K (d30 K U i j k) l) (K.add (su K (d20 K U i j) k) (K.add (su K (d10 K U i) j) K.zero))) :=
  grow K (p3 K U i j k) (p3 K U (i + 1) j k) (fun l => U i j k l 3) (fun l => U i j k l 0) (fun l => U (i + 1) j k l 3) (fun _ => rfl) (fun _ => rfl)
    (u3 K U hU i j k) (fun _ => hU _ _ _ _ _) (fun _ => hU _ _ _ _ _) (fun _ => hU _ _ _ _ _) _ _
    (grow K (p2 K U i j) (p2 K U (i + 1) j) (fun k => U i j k 0 2) (fun k => U i j k 0 0) (fun k => U (i + 1) j k 0 2) (fun _ => rfl) (fun _ => rfl)
      (u2 K U hU i j) (fun _ => hU _ _ _ _ _) (fun _ => hU _ _ _ _ _) (fun _ => hU _ _ _ _ _) _ _
      (grow K (p1 K U i) (p1 K U (i + 1)) (fun j => U i j 0 0 1) (fun j => U i j 0 0 0) (fun j => U (i + 1) j 0 0 1) (fun _ => rfl) (fun _ => rfl)
        (u1 K U hU i) (fun _ => hU _ _ _ _ _) (fun _ => hU _ _ _ _ _) (fun _ => hU _ _ _ _ _) 0 K.zero (nil K _ _ (u0 K U hU (i + 1))) j) k) l

/-! ## the bound -/

variable (O : ORing K)

omit hU in
theorem su_le (f : Nat → R) (s : R) (h : ∀ i, O.le (f i) s) : ∀ n, O.le (su K f n) (K.mul (cN K n) s)
  | 0 => of_cert K O _ _ _ (O.le_refl K.zero) (by
    show K.add (K.mul K.zero s) (K.neg K.zero) = K.zero
    lib_ring)
  | n + 1 => by
    have a := nn_add K O _ _ (to_sub K O _ _ (h n)) (to_sub K O _ _ (su_le f s h n))
    rw [cN_add K n 1, show cN K 1 = K.one from SU2CharExp.cN_one K]
    refine of_cert K O _ _ _ a ?_
    show K.add (K.mul (K.add (cN K n) K.one) s) (K.neg (K.add (f n) (su K f n))) = _
    lib_ring

omit hU in
theorem fa_le (q : H4 R) (n : Nat) (t s : R) (h : Fa K q n t) (ht : O.le t (K.mul (cN K n) s)) (h1 : O.le K.zero K.one) : O.le (df K q) (K.mul (cN K (n * n)) s) := by
  obtain ⟨l, hu, hn, hp, hs⟩ := h
  have a := sheet K O l hu
  rw [hn, hp, hs] at a
  refine O.le_trans _ _ _ a (of_cert K O _ _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 n) (to_sub K O _ _ ht)) ?_)
  rw [SU2CharExp.cN_mul]
  lib_ring

/-- **small plaquettes give small links in the comb gauge** -/
theorem link_df (h1 : O.le K.zero K.one) (s : R) (e32 : ∀ i j k l, O.le (d32 K U i j k l) s) (e31 : ∀ i j k l, O.le (d31 K U i j k l) s) (e30 : ∀ i j k l, O.le (d30 K U i j k l) s)
    (e21 : ∀ i j k, O.le (d21 K U i j k) s) (e20 : ∀ i j k, O.le (d20 K U i j k) s) (e10 : ∀ i j, O.le (d10 K U i j) s) (i j k l : Nat) :
    O.le (df K (qm K (qm K (p3 K U i j k l) (U i j k l 0)) (qc K (p3 K U (i + 1) j k l)))) (K.mul (cN K ((l + (k + j)) * (l + (k + j)))) s) ∧
    O.le (df K (qm K (qm K (p3 K U i j k l) (U i j k l 1)) (qc K (p3 K U i (j + 1) k l)))) (K.mul (cN K ((l + k) * (l + k))) s) ∧
    O.le (df K (qm K (qm K (p3 K U i j k l) (U i j k l 2)) (qc K (p3 K U i j (k + 1) l)))) (K.mul (cN K (l * l)) s) := by
  have z : ∀ (x y : R) (n m : Nat), O.le x (K.mul (cN K n) s) → O.le y (K.mul (cN K m) s) → O.le (K.add x y) (K.mul (cN K (n + m)) s) := fun x y n m hx hy => by
    rw [cN_add K n m]
    exact of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ hx) (to_sub K O _ _ hy)) (by lib_ring)
  have o : O.le K.zero (K.mul (cN K 0) s) := of_cert K O _ _ _ (O.le_refl K.zero) (by
    show K.add (K.mul K.zero s) (K.neg K.zero) = K.zero
    lib_ring)
  exact ⟨fa_le K O _ _ _ s (link0 K U hU i j k l) (z _ _ _ _ (su_le K O _ s (e30 i j k) l) (z _ _ _ _ (su_le K O _ s (e20 i j) k) (z _ _ _ _ (su_le K O _ s (e10 i) j) o))) h1,
    fa_le K O _ _ _ s (link1 K U hU i j k l) (z _ _ _ _ (su_le K O _ s (e31 i j k) l) (z _ _ _ _ (su_le K O _ s (e21 i j) k) o)) h1,
    fa_le K O _ _ _ s (link2 K U hU i j k l) (z _ _ _ _ (su_le K O _ s (e32 i j k) l) o) h1⟩

end

end CombGauge

#print axioms CombGauge.step
#print axioms CombGauge.grow
#print axioms CombGauge.link3
#print axioms CombGauge.link0
#print axioms CombGauge.link_df
