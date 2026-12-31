/-
  ym/GridBump — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 11): the bump (1 − a² − b² − c²)^M over two grids.
    sq_ch    t² ≤ s² + 2 D δ when |t − s| ≤ δ and |s|, |t| ≤ D
    bp_ch    so the bump at s is at most the bump at t plus M · 6 D δ
    Bl       two sequences of points s (q for each block) and t (p for each block) whose points in one block have distance at most δ
    bp_3     **p³ Σ bump(s) ≤ q³ Σ bump(t) + (p q N)³ M 6 D δ**
    bl_sc    s n = μ (n h − x) and t m = m h − x' with μ q = p and |x' − μ x| ≤ d are such sequences, δ = p h + d
  So changing the width of the bump by the factor μ = p/q changes the sum by q³/p³, and moving the centre by less than a step does not change it,
  both up to an error which goes to 0 with the step h when M, p, q and the size of the grid are fixed.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridCmp
import ym.TrunProd
import ym.LimLe

namespace GridBump

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open BlockSum GridCmp
open RadMom (ab)

/-- 1 − a² − b² − c² -/
def ga (a b c : Q) : Q := ratR.add ratR.one (ratR.neg (ratR.add (ratR.add (ratR.mul a a) (ratR.mul b b)) (ratR.mul c c)))
/-- the bump -/
def bp (M : Nat) (a b c : Q) : Q := PolyCut.pw ratR (ga a b c) M

theorem sq_ch (s t δ D : Q) (h : ab ratR ratO (ratR.add t (ratR.neg s)) δ) (hs : ab ratR ratO s D) (ht : ab ratR ratO t D) :
    ratO.le (ratR.mul t t) (ratR.add (ratR.mul s s) (ratR.mul δ (ratR.add D D))) := by
  have a := (TrunProd.ab_mul2 _ _ _ _ h (RadMom.ab_add ratR ratO _ _ _ _ ht hs)).1
  exact of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ a) (by lib_ring)

/-- the error of one point -/
def er (D δ : Q) : Q := ratR.add (ratR.add (ratR.mul δ (ratR.add D D)) (ratR.mul δ (ratR.add D D))) (ratR.mul δ (ratR.add D D))

theorem ga_01 (a b c D : Q) (ha : ab ratR ratO a D) (hb : ab ratR ratO b D) (hc : ab ratR ratO c D)
    (h3 : ratO.le (ratR.add (ratR.add (ratR.mul D D) (ratR.mul D D)) (ratR.mul D D)) ratR.one) : ratO.le ratR.zero (ga a b c) ∧ ratO.le (ga a b c) ratR.one := by
  have k := fun x (hx : ab ratR ratO x D) => to_sub ratR ratO _ _ (TrunProd.ab_mul2 _ _ _ _ hx hx).1
  have n := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (SphPos.sq0 a) (SphPos.sq0 b)) (SphPos.sq0 c)
  unfold ga
  constructor
  · exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (k a ha) (k b hb)) (k c hc)) (to_sub ratR ratO _ _ h3)) (by lib_ring)
  · exact of_cert ratR ratO _ _ _ n (by lib_ring)

theorem er_nn (D δ : Q) (D0 : ratO.le ratR.zero D) (d0 : ratO.le ratR.zero δ) : ratO.le ratR.zero (er D δ) :=
  have a := ratO.mul_nonneg _ _ d0 (nn_add ratR ratO _ _ D0 D0)
  nn_add ratR ratO _ _ (nn_add ratR ratO _ _ a a) a

/-- **the change of the bump** -/
theorem bp_ch (M : Nat) (s1 s2 s3 t1 t2 t3 δ D : Q) (d0 : ratO.le ratR.zero δ)
    (h3 : ratO.le (ratR.add (ratR.add (ratR.mul D D) (ratR.mul D D)) (ratR.mul D D)) ratR.one)
    (h1 : ab ratR ratO (ratR.add t1 (ratR.neg s1)) δ) (a1 : ab ratR ratO s1 D) (b1 : ab ratR ratO t1 D)
    (h2 : ab ratR ratO (ratR.add t2 (ratR.neg s2)) δ) (a2 : ab ratR ratO s2 D) (b2 : ab ratR ratO t2 D)
    (h4 : ab ratR ratO (ratR.add t3 (ratR.neg s3)) δ) (a3 : ab ratR ratO s3 D) (b3 : ab ratR ratO t3 D) :
    ratO.le (bp M s1 s2 s3) (ratR.add (bp M t1 t2 t3) (ratR.mul (cN ratR M) (er D δ))) := by
  have p := ga_01 s1 s2 s3 D a1 a2 a3 h3
  have q := ga_01 t1 t2 t3 D b1 b2 b3 h3
  refine pw_li ratR ratO LimLe.one_pos.1 _ _ _ p.1 p.2 q.1 q.2 (er_nn D δ (RadMom.ab_nn ratR ratO _ _ a1) d0) ?_ M
  have c1 := to_sub ratR ratO _ _ (sq_ch s1 t1 δ D h1 a1 b1)
  have c2 := to_sub ratR ratO _ _ (sq_ch s2 t2 δ D h2 a2 b2)
  have c3 := to_sub ratR ratO _ _ (sq_ch s3 t3 δ D h4 a3 b3)
  unfold ga er
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ c1 c2) c3) (by lib_ring)

/-- two sequences of points which are close in each block -/
structure Bl (s t : Nat → Q) (δ D : Q) (p q N : Nat) : Prop where
  cl : ∀ j, j < N → ∀ i, i < q → ∀ k, k < p → ab ratR ratO (ratR.add (t (p * j + k)) (ratR.neg (s (q * j + i)))) δ
  sb : ∀ j, j < N → ∀ i, i < q → ab ratR ratO (s (q * j + i)) D
  tb : ∀ j, j < N → ∀ k, k < p → ab ratR ratO (t (p * j + k)) D

/-- p q N -/
def vo (p q N : Nat) : Q := ratR.mul (cN ratR p) (ratR.mul (cN ratR q) (cN ratR N))

/-- **the bump over two grids** -/
theorem bp_3 (M : Nat) (s1 s2 s3 t1 t2 t3 : Nat → Q) (δ D : Q) (p q N : Nat) (d0 : ratO.le ratR.zero δ)
    (h3 : ratO.le (ratR.add (ratR.add (ratR.mul D D) (ratR.mul D D)) (ratR.mul D D)) ratR.one)
    (h1 : Bl s1 t1 δ D p q N) (h2 : Bl s2 t2 δ D p q N) (h4 : Bl s3 t3 δ D p q N) :
    ratO.le (ratR.mul (cN ratR p) (ratR.mul (cN ratR p) (ratR.mul (cN ratR p) (GridCmp.s3 ratR (fun a b c => bp M (s1 a) (s2 b) (s3 c)) (q * N)))))
      (ratR.add (ratR.mul (cN ratR q) (ratR.mul (cN ratR q) (ratR.mul (cN ratR q) (GridCmp.s3 ratR (fun a b c => bp M (t1 a) (t2 b) (t3 c)) (p * N)))))
        (ratR.mul (vo p q N) (ratR.mul (vo p q N) (ratR.mul (vo p q N) (ratR.mul (cN ratR M) (er D δ)))))) :=
  bl_3 ratR ratO _ _ _ p q N (fun j1 a1 i1 b1 k1 c1 j2 a2 i2 b2 k2 c2 j3 a3 i3 b3 k3 c3 =>
    bp_ch M _ _ _ _ _ _ δ D d0 h3 (h1.cl j1 a1 i1 b1 k1 c1) (h1.sb j1 a1 i1 b1) (h1.tb j1 a1 k1 c1)
      (h2.cl j2 a2 i2 b2 k2 c2) (h2.sb j2 a2 i2 b2) (h2.tb j2 a2 k2 c2) (h4.cl j3 a3 i3 b3 k3 c3) (h4.sb j3 a3 i3 b3) (h4.tb j3 a3 k3 c3))

/-! ## the grids -/

theorem cn_nn (n : Nat) : ratO.le ratR.zero (cN ratR n) := SU2CharExp.cN_nn ratR ratO LimLe.one_pos.1 n
theorem cn_le {a b : Nat} (h : a ≤ b) : ratO.le (cN ratR a) (cN ratR b) := by
  induction h with
  | refl => exact ratO.le_refl _
  | step _ ih => exact ratO.le_trans _ _ _ ih (of_cert ratR ratO _ _ _ LimLe.one_pos.1 (by
      show ratR.add (ratR.add ratR.one (cN ratR _)) (ratR.neg (cN ratR _)) = ratR.one
      lib_ring))

/-- **a change of the width and of the centre** -/
theorem bl_sc (h x x' μ d : Q) (p q N : Nat) (h0 : ratO.le ratR.zero h) (m0 : ratO.le ratR.zero μ) (e : ratR.mul μ (cN ratR q) = cN ratR p)
    (hd : ab ratR ratO (ratR.add x' (ratR.neg (ratR.mul μ x))) d) :
    ∀ j, j < N → ∀ i, i < q → ∀ k, k < p →
      ab ratR ratO (ratR.add (ratR.add (ratR.mul (cN ratR (p * j + k)) h) (ratR.neg x')) (ratR.neg (ratR.mul μ (ratR.add (ratR.mul (cN ratR (q * j + i)) h) (ratR.neg x)))))
        (ratR.add (ratR.mul (cN ratR p) h) d) := by
  intro j _ i hi k hk
  have e1 : ratR.add (ratR.add (ratR.mul (cN ratR (p * j + k)) h) (ratR.neg x')) (ratR.neg (ratR.mul μ (ratR.add (ratR.mul (cN ratR (q * j + i)) h) (ratR.neg x)))) =
      ratR.add (ratR.mul (ratR.add (cN ratR k) (ratR.neg (ratR.mul μ (cN ratR i)))) h) (ratR.neg (ratR.add x' (ratR.neg (ratR.mul μ x)))) := by
    rw [SU2Char.cN_add, SU2Char.cN_add, SU2CharExp.cN_mul, SU2CharExp.cN_mul, ← e]
    lib_ring
  rw [e1]
  have k1 := cn_le (Nat.le_of_lt hk)
  have i1 : ratO.le (ratR.mul μ (cN ratR i)) (cN ratR p) := by
    rw [← e]
    exact of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ m0 (to_sub ratR ratO _ _ (cn_le (Nat.le_of_lt hi)))) (by lib_ring)
  have k0 := cn_nn k
  have i0 := ratO.mul_nonneg _ _ m0 (cn_nn i)
  generalize ratR.mul μ (cN ratR i) = u at i1 i0 ⊢
  generalize cN ratR k = v at k1 k0 ⊢
  generalize cN ratR p = P at k1 i1 ⊢
  refine RadMom.ab_add ratR ratO _ _ _ _ ⟨?_, ?_⟩ ⟨hd.2, ?_⟩
  · exact of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ k1) i0) h0) (by lib_ring)
  · exact of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ i1) k0) h0) (by lib_ring)
  · exact of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ hd.1) (by lib_ring)

end GridBump
#print axioms GridBump.sq_ch
#print axioms GridBump.ga_01
#print axioms GridBump.er_nn
#print axioms GridBump.bp_ch
#print axioms GridBump.bp_3
#print axioms GridBump.cn_nn
#print axioms GridBump.cn_le
#print axioms GridBump.bl_sc
