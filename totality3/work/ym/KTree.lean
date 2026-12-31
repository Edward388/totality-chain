/-
  ym/KTree — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route b, the gap): the time part of the form controls the
  gauge transformation with value 1 at the root.
    gt_form  the part of first order of a time plaquette: v − v' − κ + B'·κ'
    kd       so |B'·κ' − κ|² ≤ 2 |form|² + 4 |v|² + 4 |v'|²
    ktree    **on the cube of side q + 1 with κ = 0 at the root: if |x_μ(z)·κ(z + μ) − κ(z)|² ≤ T at all links, then |κ|² ≤ T · Ck(q²) at all sites**,
             for every unit background x
  With ym/TreeCurl for v and v' all small coordinates are bounded by the form, with a constant from the side alone.  Placing the links and the sites
  of ym/SliceTree is not done here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.TreeCurl
import ym.LinkAbs

namespace KTree

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain UVRec
open TwistGap (H4 V3 qn qm qc nr cr ad ng)
open SheetSum (qo qa qg)
open RectStokes
open SU2Char (cN)
open CurlMove (m1)
open AdGap (rot df3)
open CovGap (it dd v3_ext)
open LineGap (db)
open BoxKer (Tr up3 In cu)
open TreeCurl (o3 f8 f8_nn f8_li db_nn sq2 it0 it1 it2 inn s_nn z_le m_z m_o)

/-- the part of first order of a time plaquette -/
def tf (B' : H4 Q) (a a' k k' : V3 Q) : V3 Q := ad ratR (df3 ratR a a') (df3 ratR (rot ratR B' k') k)

/-- the vector part of the form at a link -/
theorem gt_v (k y' k' B' y B : H4 Q) : (LinkAbs.gt ratR k y' k' B' y B).v = df3 ratR (tf B' y.v y'.v k.v k'.v) (m1 ratR (qm ratR B' (qc ratR B))).v := by
  unfold LinkAbs.gt
  generalize m1 ratR (qm ratR B' (qc ratR B)) = r
  show ad ratR (ad ratR (m1 ratR y).v (ng ratR (ad ratR (ad ratR (ad ratR ⟨ratR.zero, ratR.zero, ratR.zero⟩ (m1 ratR k).v) (m1 ratR y').v)
    (m1 ratR (cj ratR B' (qc ratR k'))).v))) (ng ratR r.v) = _
  rw [TreeCurl.m1v]
  show ad ratR (ad ratR (m1 ratR y).v (ng ratR (ad ratR (ad ratR (ad ratR ⟨ratR.zero, ratR.zero, ratR.zero⟩ (m1 ratR k).v) (m1 ratR y').v)
    (rot ratR B' (ng ratR k'.v))))) (ng ratR r.v) = _
  rw [TreeCurl.rot_ng]
  unfold tf
  generalize rot ratR B' k'.v = b
  apply v3_ext <;>
  · cases y with | mk y0 v =>
    cases v
    cases y' with | mk z0 v =>
    cases v
    cases k with | mk k0 v =>
    cases v
    cases b
    cases r with | mk r0 v =>
    cases v
    dsimp only [AdGap.df3, CurlMove.m1, SheetSum.qa, SheetSum.qg, SheetSum.qo, TwistGap.ad, TwistGap.ng]
    lib_ring

/-- **the form at a link: the difference to its value at 1 is the part of first order** -/
theorem gt_form (k y' k' B' y B : H4 Q) :
    (qa ratR (LinkAbs.gt ratR k y' k' B' y B) (qg ratR (LinkAbs.gt ratR (qo ratR) (qo ratR) (qo ratR) B' (qo ratR) B))).v = tf B' y.v y'.v k.v k'.v := by
  show ad ratR (LinkAbs.gt ratR k y' k' B' y B).v (ng ratR (LinkAbs.gt ratR (qo ratR) (qo ratR) (qo ratR) B' (qo ratR) B).v) = _
  rw [gt_v, gt_v]
  have z : tf B' (qo ratR).v (qo ratR).v (qo ratR).v (qo ratR).v = o3 := by
    show tf B' o3 o3 o3 o3 = o3
    unfold tf
    rw [TreeCurl.rot_o]
    apply v3_ext <;>
    · dsimp only [TreeCurl.o3, AdGap.df3, TwistGap.ad, TwistGap.ng]
      lib_ring
  rw [z]
  generalize tf B' y.v y'.v k.v k'.v = a
  generalize (m1 ratR (qm ratR B' (qc ratR B))).v = b
  apply v3_ext <;>
  · cases a
    cases b
    dsimp only [TreeCurl.o3, AdGap.df3, TwistGap.ad, TwistGap.ng]
    lib_ring

/-- **the covariant difference of the transformation** -/
theorem kd (B' : H4 Q) (a a' k k' : V3 Q) (G Y Y' : Q) (hG : ratO.le (nr ratR (tf B' a a' k k')) G) (hY : ratO.le (nr ratR a) Y) (hY' : ratO.le (nr ratR a') Y') :
    ratO.le (nr ratR (df3 ratR (rot ratR B' k') k)) (ratR.add (db G) (db (ratR.add (db Y) (db Y')))) := by
  have r1 := LinkGap.src (df3 ratR (rot ratR B' k') k) (tf B' a a' k k') (df3 ratR a a') (by
    unfold tf
    generalize df3 ratR (rot ratR B' k') k = u
    generalize df3 ratR a a' = w
    apply v3_ext <;>
    · cases u
      cases w
      dsimp only [AdGap.df3, TwistGap.ad, TwistGap.ng]
      lib_ring)
  have r2 := LinkGap.src (df3 ratR a a') a a' rfl
  have s1 := to_sub ratR ratO _ _ hG
  have s2 := to_sub ratR ratO _ _ hY
  have s3 := to_sub ratR ratO _ _ hY'
  have s4 := nn_add ratR ratO _ _ (to_sub ratR ratO _ _ r2) (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ s2 s2) (nn_add ratR ratO _ _ s3 s3))
  refine ratO.le_trans _ _ _ r1 (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ s1 s1) (nn_add ratR ratO _ _ s4 s4)) ?_)
  unfold db
  generalize nr ratR (tf B' a a' k k') = y1
  generalize nr ratR (df3 ratR a a') = y2
  generalize nr ratR a = y3
  generalize nr ratR a' = y4
  lib_ring

/-! ## the walks -/

def k0 (s T : Q) : Q := f8 s T ratR.zero
def k1 (s T : Q) : Q := f8 s T (k0 s T)
/-- **the constant** -/
def Ck (s T : Q) : Q := f8 s T (k1 s T)

theorem Ck_li (s T : Q) : Ck s T = ratR.mul T (Ck s ratR.one) := by
  have e0 : k0 s T = ratR.mul T (k0 s ratR.one) := by
    have h := f8_li s T ratR.one ratR.zero
    rw [m_z, m_o] at h
    exact h
  have e1 : k1 s T = ratR.mul T (k1 s ratR.one) := by
    have h := f8_li s T ratR.one (k0 s ratR.one)
    rw [m_o, ← e0] at h
    exact h
  have h := f8_li s T ratR.one (k1 s ratR.one)
  rw [m_o, ← e1] at h
  exact h

section
variable (q : Nat) (x : Tr → Nat → H4 Q) (ux : ∀ z μ, qn ratR (x z μ) = ratR.one) (A : Tr → V3 Q) (T : Q) (T0 : ratO.le ratR.zero T)
  (hT : ∀ z, In (cu (q + 1)) z → ∀ μ, μ < 3 → ratO.le (nr ratR (df3 ratR (rot ratR (x z μ) (A (up3 (cu (q + 1)) z μ))) (A z))) T)

include ux T0 hT in
/-- one walk -/
theorem wK (μ : Nat) (hμ : μ < 3) (Z : Nat → Tr) (hZ : ∀ i, i ≤ q → it (fun z => up3 (cu (q + 1)) z μ) i (Z 0) = Z i)
    (hin : ∀ i, i ≤ q → In (cu (q + 1)) (Z i)) (b : Q) (hb : ratO.le (nr ratR (A (Z q))) b) :
    ∀ j, j ≤ q → ratO.le (nr ratR (A (Z j))) (f8 (sq2 q) T b) := by
  intro j hj
  have r := LineGap.line (fun z => up3 (cu (q + 1)) z μ) (fun z => x z μ) (fun z => ux z μ) A (Z 0) q T ratR.zero b T0 (ratO.le_refl _) (fun i hi => by
    have k := Nat.le_of_lt hi
    rw [hZ i k]
    refine ratO.le_trans _ _ _ (hT (Z i) (hin i k) μ hμ) (of_cert ratR ratO _ _ _ T0 ?_)
    unfold db
    generalize nr ratR (A (Z i)) = y
    lib_ring) (by
    rw [hZ q (Nat.le_refl q)]
    exact hb) (by
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ ratR.zero ?_) IntBox.one_nn'
    unfold db
    generalize cN ratR q = c
    lib_ring) j hj
  rw [hZ j hj] at r
  exact r

include ux T0 hT in
/-- **the transformation in the cube** -/
theorem ktree (r0 : A (q, q, q) = o3) (z : Tr) (hz : In (cu (q + 1)) z) : ratO.le (nr ratR (A z)) (ratR.mul T (Ck (sq2 q) ratR.one)) := by
  have lr := Nat.le_refl q
  have S0 : ∀ i, i ≤ q → ratO.le (nr ratR (A (i, q, q))) (k0 (sq2 q) T) :=
    wK q x ux A T T0 hT 0 (Nat.succ_pos 2) (fun i => (i, q, q)) (it0 q q q) (fun i hi => inn q i q q hi lr lr) ratR.zero (z_le _ r0)
  have S1 : ∀ i, i ≤ q → ∀ j, j ≤ q → ratO.le (nr ratR (A (i, j, q))) (k1 (sq2 q) T) := fun i hi =>
    wK q x ux A T T0 hT 1 (Nat.succ_lt_succ (Nat.succ_pos 1)) (fun j => (i, j, q)) (it1 q i q) (fun j hj => inn q i j q hi hj lr) (k0 (sq2 q) T) (S0 i hi)
  have S2 : ∀ i, i ≤ q → ∀ j, j ≤ q → ∀ k, k ≤ q → ratO.le (nr ratR (A (i, j, k))) (Ck (sq2 q) T) := fun i hi j hj =>
    wK q x ux A T T0 hT 2 (Nat.lt_succ_self 2) (fun k => (i, j, k)) (it2 q i j) (fun k hk => inn q i j k hi hj hk) (k1 (sq2 q) T) (S1 i hi j hj)
  rw [← Ck_li]
  obtain ⟨i, j, k⟩ := z
  exact S2 i (Nat.le_of_lt_succ hz.1) j (Nat.le_of_lt_succ hz.2.1) k (Nat.le_of_lt_succ hz.2.2)
end

end KTree
#print axioms KTree.gt_v
#print axioms KTree.gt_form
#print axioms KTree.kd
#print axioms KTree.Ck_li
#print axioms KTree.wK
#print axioms KTree.ktree
