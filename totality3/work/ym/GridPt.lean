/-
  ym/GridPt — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 18): the count of the grid points at a point of SU(2).
  The grid points are the unit quaternions with the coordinates of Cayley b h − 4 η, b < 8 a in each direction (a h = η, 192 η² ≤ 1).  For a unit
  quaternion q with 1 + re q > 0 whose coordinates of Cayley are at most 2 η, the sum over the grid points g of the bump ((1 + re(g q*))/2)^M is
  close to a number which does not depend on q.
    nr_le, gv_ab, df_ab   sizes of the vectors
    cy_iv    the inverse of 1 + |v|² for the coordinates of a unit quaternion
    pt_lo    the bump of the coordinates is below the bump of the group
    pt_up    and with the factor μ, μ (1 + 48 η²) ≤ 1, above it
    pt_cnt   **for a good degree M there is s > 0 such that for all such grids with p h ≤ s and all such points
               (1 − δ) Rf ≤ Σ_g bump(g, q),   p³ Σ_g bump(g, q) ≤ q³ (1 + 3 δ) Rf**
  The points of the group outside this small set are not treated here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridCnt

namespace GridPt

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open GridCmp GridBump CayLink BumpIn GridCount GridBe GridCnt
open TwistGap (V3 H4 nr)
open RadMom (ab)
open YMChain (Pos)

/-- 4 η -/
def D4 (η : Q) : Q := ratR.add (ratR.add η η) (ratR.add η η)
/-- 48 η² -/
def rr (η : Q) : Q := ratR.add (ratR.add (ratR.mul (D4 η) (D4 η)) (ratR.mul (D4 η) (D4 η))) (ratR.mul (D4 η) (D4 η))

theorem nr_le (v : V3 Q) (D : Q) (h1 : ab ratR ratO v.x D) (h2 : ab ratR ratO v.y D) (h3 : ab ratR ratO v.z D) :
    ratO.le (nr ratR v) (ratR.add (ratR.add (ratR.mul D D) (ratR.mul D D)) (ratR.mul D D)) := by
  rw [nr_e]
  exact ratO.add_le_add _ _ _ _ (ratO.add_le_add _ _ _ _ (TrunProd.ab_mul2 _ _ _ _ h1 h1).1 (TrunProd.ab_mul2 _ _ _ _ h2 h2).1) (TrunProd.ab_mul2 _ _ _ _ h3 h3).1

/-- the coordinates of a grid point -/
def gv (η h : Q) (a b c : Nat) : V3 Q := ⟨pt h (D4 η) a, pt h (D4 η) b, pt h (D4 η) c⟩
/-- the grid point -/
def gp (η h : Q) (a b c : Nat) : H4 Q := cy ratR (gv η h a b c) (invQ (sv ratR (gv η h a b c)))

theorem sv_pos (v : V3 Q) : Pos ratR ratO (sv ratR v) :=
  BallMass.pos_up _ _ LimLe.one_pos (of_cert ratR ratO _ _ _ (nr_nn ratR ratO v) (by
    unfold sv
    generalize nr ratR v = n
    lib_ring))

theorem ed (η h x : Q) (k : Nat) : ratR.add (pt h (D4 η) k) (ratR.neg x) = pt h (Xc η x) k := by
  unfold pt Xc D4
  lib_ring

/-- the inverse for the coordinates of a unit quaternion -/
theorem cy_iv (q : H4 Q) (u : TwistGap.qn ratR q = ratR.one) (j l : Q) (hj : ratR.mul j (ratR.add ratR.one q.w) = ratR.one) (hl : ratR.add l l = ratR.one) :
    ratR.mul (sv ratR ⟨ratR.mul j q.v.x, ratR.mul j q.v.y, ratR.mul j q.v.z⟩) (ratR.mul l (ratR.add ratR.one q.w)) = ratR.one := by
  obtain ⟨w, ⟨x, y, z⟩⟩ := q
  have hj' : ratR.mul j (ratR.add ratR.one w) = ratR.one := hj
  have u1 : ratR.add (ratR.mul w w) (nr ratR (⟨x, y, z⟩ : V3 Q)) = ratR.one := u
  rw [nr_e] at u1
  have u2 : ratR.add (ratR.mul w w) (ratR.add (ratR.add (ratR.mul x x) (ratR.mul y y)) (ratR.mul z z)) = ratR.one := u1
  have m : ratR.add (ratR.add (ratR.mul x x) (ratR.mul y y)) (ratR.mul z z) = ratR.mul (ratR.add ratR.one w) (ratR.add ratR.one (ratR.neg w)) := by
    have e : ratR.add (ratR.add (ratR.mul x x) (ratR.mul y y)) (ratR.mul z z) =
        ratR.add (ratR.add (ratR.mul w w) (ratR.add (ratR.add (ratR.mul x x) (ratR.mul y y)) (ratR.mul z z))) (ratR.neg (ratR.mul w w)) := by lib_ring
    rw [e, u2]
    lib_ring
  unfold sv
  rw [nr_e]
  show ratR.mul (ratR.add ratR.one (ratR.add (ratR.add (ratR.mul (ratR.mul j x) (ratR.mul j x)) (ratR.mul (ratR.mul j y) (ratR.mul j y))) (ratR.mul (ratR.mul j z) (ratR.mul j z))))
    (ratR.mul l (ratR.add ratR.one w)) = ratR.one
  have e1 : ratR.mul (ratR.add ratR.one (ratR.add (ratR.add (ratR.mul (ratR.mul j x) (ratR.mul j x)) (ratR.mul (ratR.mul j y) (ratR.mul j y))) (ratR.mul (ratR.mul j z) (ratR.mul j z))))
      (ratR.mul l (ratR.add ratR.one w)) =
      ratR.add (ratR.mul l (ratR.add ratR.one w)) (ratR.mul (ratR.mul (ratR.mul j j) (ratR.add (ratR.add (ratR.mul x x) (ratR.mul y y)) (ratR.mul z z))) (ratR.mul l (ratR.add ratR.one w))) := by lib_ring
  rw [e1, m]
  have e2 : ratR.mul (ratR.mul (ratR.mul j j) (ratR.mul (ratR.add ratR.one w) (ratR.add ratR.one (ratR.neg w)))) (ratR.mul l (ratR.add ratR.one w)) =
      ratR.mul (ratR.mul (ratR.mul j (ratR.add ratR.one w)) (ratR.mul j (ratR.add ratR.one w))) (ratR.mul l (ratR.add ratR.one (ratR.neg w))) := by lib_ring
  rw [e2, hj', ← hl]
  have e3 : ratR.mul (ratR.mul ratR.one ratR.one) (ratR.mul l (ratR.add ratR.one (ratR.neg w))) = ratR.mul l (ratR.add ratR.one (ratR.neg w)) := by lib_ring
  have e4 : ratR.add (ratR.mul l (ratR.add ratR.one w)) (ratR.mul l (ratR.add ratR.one (ratR.neg w))) = ratR.mul (ratR.add l l) ratR.one := by lib_ring
  rw [hl, e3, e4, hl, ratR.one_mul]

section
variable (η h : Q) (a : Nat) (h0 : ratO.le ratR.zero h) (g : Ah η h a) (e0 : Pos ratR ratO η)

include h0 g in
theorem gv_ab (i : Nat) (hi : i < a * 8) : ab ratR ratO (pt h (D4 η) i) (D4 η) := by
  have b := ih h h0 i _ (Nat.le_of_lt hi)
  rw [c8 η h a g] at b
  unfold pt
  constructor
  · refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ b.2) ?_
    unfold D4
    lib_ring
  · exact of_cert ratR ratO _ _ _ b.1 (by lib_ring)

include h0 g e0 in
theorem df_ab (x : Q) (hx : ab ratR ratO x (ratR.add η η)) (i : Nat) (hi : i < a * 8) : ab ratR ratO (ratR.add (pt h (D4 η) i) (ratR.neg x)) (D8 η) := by
  have n2 := nn_add ratR ratO _ _ e0.1 e0.1
  have v := gv_ab η h a h0 g i hi
  have v1 := to_sub ratR ratO _ _ v.1
  have v2 := to_sub ratR ratO _ _ v.2
  have u1 := to_sub ratR ratO _ _ hx.1
  have u2 := to_sub ratR ratO _ _ hx.2
  generalize pt h (D4 η) i = y at v1 v2 ⊢
  constructor
  · refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ v1 u2) n2) ?_
    unfold D4 D8
    lib_ring
  · refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ v2 u1) n2) ?_
    unfold D4 D8
    lib_ring

theorem le_24 (e0 : ratO.le ratR.zero η) : ratO.le (ratR.add η η) (D4 η) := by
  unfold D4
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ e0 e0) (by lib_ring)

variable (h3 : ratO.le (ratR.add (ratR.add (ratR.mul (D8 η) (D8 η)) (ratR.mul (D8 η) (D8 η))) (ratR.mul (D8 η) (D8 η))) ratR.one)
variable (l : Q) (hl : ratR.add l l = ratR.one) (v : V3 Q) (i' : Q) (i0' : ratO.le ratR.zero i') (e' : ratR.mul (sv ratR v) i' = ratR.one)
  (k1 : ab ratR ratO v.x (ratR.add η η)) (k2 : ab ratR ratO v.y (ratR.add η η)) (k3 : ab ratR ratO v.z (ratR.add η η))

include h0 g e0 h3 k1 k2 k3 in
theorem df_1 (i j k : Nat) (hi : i < a * 8) (hj : j < a * 8) (hk : k < a * 8) : ratO.le (nr ratR (df ratR (gv η h i j k) v)) ratR.one :=
  ratO.le_trans _ _ _ (nr_le _ (D8 η) (df_ab η h a h0 g e0 _ k1 i hi) (df_ab η h a h0 g e0 _ k2 j hj) (df_ab η h a h0 g e0 _ k3 k hk)) h3

include h0 g e0 h3 hl i0' e' k1 k2 k3 in
/-- **from below** -/
theorem pt_lo (M : Nat) : ratO.le (sg M h (Xc η v.x) (Xc η v.y) (Xc η v.z) (a * 8))
    (GridCmp.s3 ratR (fun i j k => PolyCut.pw ratR (ha l (gp η h i j k) (cy ratR v i')) M) (a * 8)) := by
  refine s3_mo ratR ratO _ _ _ (fun i j k hi hj hk => ?_)
  have p := sv_pos (gv η h i j k)
  have t : ratO.le (bp M (ratR.add (pt h (D4 η) i) (ratR.neg v.x)) (ratR.add (pt h (D4 η) j) (ratR.neg v.y)) (ratR.add (pt h (D4 η) k) (ratR.neg v.z))) _ :=
    in_lo l hl (gv η h i j k) v _ i' (SphPos.inv_pos _ p).1 i0' (LibRat.mul_invQ _ p.2) e' (df_1 η h a h0 g e0 h3 v k1 k2 k3 i j k hi hj hk) M
  rw [ed, ed, ed] at t
  exact t

include h0 g e0 h3 hl i0' e' k1 k2 k3 in
/-- **from above** -/
theorem pt_up (M : Nat) (μ : Q) (m0 : ratO.le ratR.zero μ) (m1 : ratO.le (ratR.mul μ (ratR.add ratR.one (rr η))) ratR.one) :
    ratO.le (GridCmp.s3 ratR (fun i j k => PolyCut.pw ratR (ha l (gp η h i j k) (cy ratR v i')) M) (a * 8))
      (GridCmp.s3 ratR (fun i j k => bp M (ratR.mul μ (pt h (Xc η v.x) i)) (ratR.mul μ (pt h (Xc η v.y) j)) (ratR.mul μ (pt h (Xc η v.z) k))) (a * 8)) := by
  refine s3_mo ratR ratO _ _ _ (fun i j k hi hj hk => ?_)
  have p := sv_pos (gv η h i j k)
  have w := gv_ab η h a h0 g
  have q := fun x (hx : ab ratR ratO x (ratR.add η η)) => RadMom.ab_le ratR ratO _ _ _ hx (le_24 η e0.1)
  have t : ratO.le _ (bp M (ratR.mul μ (ratR.add (pt h (D4 η) i) (ratR.neg v.x))) (ratR.mul μ (ratR.add (pt h (D4 η) j) (ratR.neg v.y))) (ratR.mul μ (ratR.add (pt h (D4 η) k) (ratR.neg v.z)))) :=
    in_up l hl (gv η h i j k) v _ i' (SphPos.inv_pos _ p).1 i0' (LibRat.mul_invQ _ p.2) e' (df_1 η h a h0 g e0 h3 v k1 k2 k3 i j k hi hj hk) M (rr η) μ
      (nr_le _ (D4 η) (w i hi) (w j hj) (w k hk)) (nr_le _ (D4 η) (q _ k1) (q _ k2) (q _ k3)) m0 m1
  rw [ed, ed, ed] at t
  exact t
end

/-- **the count at a point of the group** -/
theorem pt_cnt (M : Nat) (η δ μ l : Q) (p q : Nat) (e0 : Pos ratR ratO η) (d0 : Pos ratR ratO δ) (m0 : ratO.le ratR.zero μ)
    (m1 : ratO.le (ratR.mul μ (ratR.add ratR.one (rr η))) ratR.one) (em : ratR.mul μ (cN ratR q) = cN ratR p) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hl : ratR.add l l = ratR.one) (l0 : ratO.le ratR.zero l)
    (h3 : ratO.le (ratR.add (ratR.add (ratR.mul (D8 η) (D8 η)) (ratR.mul (D8 η) (D8 η))) (ratR.mul (D8 η) (D8 η))) ratR.one) (hM : Gd η δ M) :
    ∃ s, Pos ratR ratO s ∧ ∀ (h : Q) (a N : Nat), ratO.le ratR.zero h → Ah η h a → ratO.le h η → a * 8 = q * N → ratO.le (ratR.mul (cN ratR p) h) s →
      ∀ (x : H4 Q) (j : Q), TwistGap.qn ratR x = ratR.one → ratO.le ratR.zero (ratR.add ratR.one x.w) → ratR.mul j (ratR.add ratR.one x.w) = ratR.one →
        ab ratR ratO (ratR.mul j x.v.x) (ratR.add η η) → ab ratR ratO (ratR.mul j x.v.y) (ratR.add η η) → ab ratR ratO (ratR.mul j x.v.z) (ratR.add η η) →
        ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg δ)) (Rf η h a (M + M)))
          (GridCmp.s3 ratR (fun b c d => PolyCut.pw ratR (ha l (gp η h b c d) x) (M + M)) (a * 8)) ∧
        ratO.le (cu p (GridCmp.s3 ratR (fun b c d => PolyCut.pw ratR (ha l (gp η h b c d) x) (M + M)) (a * 8)))
          (cu q (ratR.mul (ratR.add ratR.one (ratR.add δ (ratR.add δ δ))) (Rf η h a (M + M)))) := by
  have r0 : ratO.le ratR.zero (rr η) := by
    have s := SphPos.sq0 (D4 η)
    exact nn_add ratR ratO _ _ (nn_add ratR ratO _ _ s s) s
  have m2 : ratO.le μ ratR.one := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ m1) (ratO.mul_nonneg _ _ m0 r0)) (by
    generalize rr η = r
    lib_ring)
  obtain ⟨s, s0, H⟩ := cnt M η δ μ p q e0 d0 m0 m2 em hp hpq h3 hM
  refine ⟨s, s0, fun h a N h0 g hη eN hh x j u w0 hj k1 k2 k3 => ?_⟩
  have t := H h a N h0 g hη eN hh _ _ _ k1 k2 k3
  have ei := cy_iv x u j l hj hl
  have i0 := ratO.mul_nonneg _ _ l0 w0
  have lo := pt_lo η h a h0 g e0 h3 l hl ⟨ratR.mul j x.v.x, ratR.mul j x.v.y, ratR.mul j x.v.z⟩ _ i0 ei k1 k2 k3 (M + M)
  have up := pt_up η h a h0 g e0 h3 l hl ⟨ratR.mul j x.v.x, ratR.mul j x.v.y, ratR.mul j x.v.z⟩ _ i0 ei k1 k2 k3 (M + M) μ m0 m1
  rw [cy_on ratR x u j l hj hl] at lo up
  exact ⟨ratO.le_trans _ _ _ t.1 lo, ratO.le_trans _ _ _ (BumpPick.cu_mo p _ _ up) t.2⟩

end GridPt
#print axioms GridPt.nr_le
#print axioms GridPt.sv_pos
#print axioms GridPt.ed
#print axioms GridPt.cy_iv
#print axioms GridPt.gv_ab
#print axioms GridPt.df_ab
#print axioms GridPt.le_24
#print axioms GridPt.df_1
#print axioms GridPt.pt_lo
#print axioms GridPt.pt_up
#print axioms GridPt.pt_cnt
