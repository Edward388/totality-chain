/-
  ym/TreeCurl — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route b, the gap): in the tree gauge of a cube the curl
  controls the small coordinates of all links, for every holonomy.
    form     the part of first order of a plaquette with the base links x: v₁ + x₁·v₂ − W·v₃ − P·v₄, W = P x₄, P the plaquette
    curA     the sides in the first direction 0 and |v₃|² ≤ s: |x₁·v₂ − v₄|² ≤ 2 (2 g + 2 s) + 8 p |v₄|²
    curB     the sides in the second direction 0: |x₄·v₃ − v₁|² ≤ 2 g + 8 p |v₁|²
    wA, wB   the walks of q steps (ym/LineGap)
    tree     **on the cube of side q + 1 with v = 0 on the tree and at the root: if |form|² ≤ g and |P_v|² ≤ p at all plaquettes and 32 q² p ≤ 1,
             then |v|² ≤ g · C(q²) at all links**, C the explicit polynomial Bd (q²) 1
    fo_form  the form of ym/PlaqBack in the coordinates of the chart is of this kind
  The constant depends on the side and on nothing else, in particular not on the holonomies.  The bound is one for the largest term, not for the sum
  over the links.  Placing the links of ym/SliceTree and the field k of the time links are not done here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LineGap
import ym.TreeHol

namespace TreeCurl

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain UVRec
open TwistGap (H4 V3 qn qm qc nr cr ad ng)
open SheetSum (qo qa qg)
open RectStokes
open SU2Char (cN)
open CurlMove (m1 plq)
open PlaqBack (fo rd)
open AdGap (rot df3)
open CovGap (it dd v3_ext)
open LineGap (db)
open BoxKer (Tr up3 In pl3 cu up3_in)
open TwistBox (inc inc_lt)
open SliceTree (inc_low)

/-- the vector 0 -/
def o3 : V3 Q := ⟨ratR.zero, ratR.zero, ratR.zero⟩

/-- the part of first order -/
def form (x1 W P : H4 Q) (v1 v2 v3 v4 : V3 Q) : V3 Q := df3 ratR (ad ratR v1 (rot ratR x1 v2)) (ad ratR (rot ratR W v3) (rot ratR P v4))

theorem rot_o (g : H4 Q) : rot ratR g o3 = o3 := by
  apply v3_ext <;>
  · cases g with | mk w v =>
    cases v
    dsimp only [o3, AdGap.rot, RectStokes.cj, TwistGap.qm, TwistGap.qc, TwistGap.dot, TwistGap.cr, TwistGap.ad, TwistGap.ng, TwistGap.sc]
    lib_ring

theorem nr_o : nr ratR o3 = ratR.zero := by
  dsimp only [o3, TwistGap.nr, TwistGap.dot]
  lib_ring

/-- **the walk in the first direction** -/
theorem curA (x1 W P : H4 Q) (uW : qn ratR W = ratR.one) (uP : qn ratR P = ratR.one) (v1 v2 v3 v4 : V3 Q) (g s p : Q) (h1 : v1 = o3)
    (hs : ratO.le (nr ratR v3) s) (hg : ratO.le (nr ratR (form x1 W P v1 v2 v3 v4)) g) (hp : ratO.le (nr ratR P.v) p) :
    ratO.le (nr ratR (df3 ratR (rot ratR x1 v2) v4)) (ratR.add (db (ratR.add (db g) (db s))) (db (db (db (ratR.mul p (nr ratR v4)))))) := by
  refine LineGap.cur P uP (rot ratR x1 v2) v4 _ p ?_ hp
  have r := LinkGap.src (df3 ratR (rot ratR x1 v2) (rot ratR P v4)) (form x1 W P v1 v2 v3 v4) (df3 ratR v1 (rot ratR W v3)) (by
    unfold form
    generalize rot ratR x1 v2 = a
    generalize rot ratR W v3 = b
    generalize rot ratR P v4 = c
    apply v3_ext <;>
    · cases a
      cases b
      cases c
      cases v1
      dsimp only [AdGap.df3, TwistGap.ad, TwistGap.ng]
      lib_ring)
  have e : nr ratR (df3 ratR v1 (rot ratR W v3)) = nr ratR v3 := by
    refine Eq.trans ?_ (CovGap.rot_nr W v3 uW)
    rw [h1]
    generalize rot ratR W v3 = b
    cases b
    dsimp only [o3, AdGap.df3, TwistGap.nr, TwistGap.dot, TwistGap.ad, TwistGap.ng]
    lib_ring
  rw [e] at r
  have a1 := to_sub ratR ratO _ _ hg
  have a2 := to_sub ratR ratO _ _ hs
  refine ratO.le_trans _ _ _ r (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ a1 a1) (nn_add ratR ratO _ _ a2 a2)) ?_)
  unfold db
  generalize nr ratR (form x1 W P v1 v2 v3 v4) = y1
  generalize nr ratR v3 = y2
  lib_ring

/-- **the walk in the second direction** -/
theorem curB (x1 x4 W P : H4 Q) (u4 : qn ratR x4 = ratR.one) (uP : qn ratR P = ratR.one) (hP : P = qm ratR W (qc ratR x4)) (v1 v2 v3 v4 : V3 Q) (g p : Q)
    (h2 : v2 = o3) (h4 : v4 = o3) (hg : ratO.le (nr ratR (form x1 W P v1 v2 v3 v4)) g) (hp : ratO.le (nr ratR P.v) p) :
    ratO.le (nr ratR (df3 ratR (rot ratR x4 v3) v1)) (ratR.add (db g) (db (db (db (ratR.mul p (nr ratR v1)))))) := by
  have eW : qm ratR P x4 = W := by
    rw [hP, qm_assoc, inv_l ratR x4 u4, qm_one]
  have e1 : rot ratR P (df3 ratR (rot ratR x4 v3) (rot ratR (qc ratR P) v1)) = df3 ratR (rot ratR W v3) v1 := by
    rw [CovGap.rot_df, ← CovGap.rot_mu, ← CovGap.rot_mu, eW, inv_r ratR P uP, CovGap.rot_one]
  have e2 : nr ratR (df3 ratR (rot ratR x4 v3) (rot ratR (qc ratR P) v1)) = nr ratR (form x1 W P v1 v2 v3 v4) := by
    rw [← CovGap.rot_nr P _ uP, e1, h2, h4]
    unfold form
    rw [rot_o, rot_o]
    generalize rot ratR W v3 = b
    cases b
    cases v1
    dsimp only [o3, AdGap.df3, TwistGap.nr, TwistGap.dot, TwistGap.ad, TwistGap.ng]
    lib_ring
  refine LineGap.cur (qc ratR P) ((qn_qc ratR P).trans uP) (rot ratR x4 v3) v1 g p (by
    rw [e2]
    exact hg) (by
    have e3 : nr ratR (qc ratR P).v = nr ratR P.v := by
      cases P with | mk w v =>
      cases v
      dsimp only [TwistGap.qc, TwistGap.nr, TwistGap.dot, TwistGap.ng]
      lib_ring
    rw [e3]
    exact hp)

/-! ## the constants -/

/-- the bound of ym/LineGap -/
def f8 (s g b : Q) : Q := ratR.add (db (db (db (ratR.mul s g)))) (db (db b))
/-- the size with a source -/
def gs (g b : Q) : Q := ratR.add (db g) (db b)

def b1 (s g : Q) : Q := f8 s g ratR.zero
def b2 (s g : Q) : Q := f8 s g (b1 s g)
def b3 (s g : Q) : Q := f8 s (gs g (b1 s g)) ratR.zero
def b4 (s g : Q) : Q := f8 s g (b3 s g)
def b5 (s g : Q) : Q := f8 s (gs g (b2 s g)) ratR.zero
def b6 (s g : Q) : Q := f8 s (gs g (b4 s g)) (b5 s g)
/-- **the constant** -/
def Bd (s g : Q) : Q := ratR.add (ratR.add (b2 s g) (b4 s g)) (b6 s g)

theorem db_nn (x : Q) (h : ratO.le ratR.zero x) : ratO.le ratR.zero (db x) := nn_add ratR ratO _ _ h h
theorem f8_nn (s g b : Q) (s0 : ratO.le ratR.zero s) (g0 : ratO.le ratR.zero g) (h : ratO.le ratR.zero b) : ratO.le ratR.zero (f8 s g b) :=
  nn_add ratR ratO _ _ (db_nn _ (db_nn _ (db_nn _ (ratO.mul_nonneg _ _ s0 g0)))) (db_nn _ (db_nn _ h))
theorem gs_nn (g b : Q) (g0 : ratO.le ratR.zero g) (h : ratO.le ratR.zero b) : ratO.le ratR.zero (gs g b) := nn_add ratR ratO _ _ (db_nn _ g0) (db_nn _ h)

theorem f8_li (s g a b : Q) : f8 s (ratR.mul g a) (ratR.mul g b) = ratR.mul g (f8 s a b) := by
  unfold f8 db
  lib_ring
theorem gs_li (g a b : Q) : gs (ratR.mul g a) (ratR.mul g b) = ratR.mul g (gs a b) := by
  unfold gs db
  lib_ring

theorem m_z (g : Q) : ratR.mul g ratR.zero = ratR.zero := by lib_ring
theorem m_o (g : Q) : ratR.mul g ratR.one = g := by lib_ring

/-- **the constant is linear in the size of the curl** -/
theorem Bd_li (s g : Q) : Bd s g = ratR.mul g (Bd s ratR.one) := by
  have e1 : b1 s g = ratR.mul g (b1 s ratR.one) := by
    have h := f8_li s g ratR.one ratR.zero
    rw [m_z, m_o] at h
    exact h
  have e2 : b2 s g = ratR.mul g (b2 s ratR.one) := by
    have h := f8_li s g ratR.one (b1 s ratR.one)
    rw [m_o, ← e1] at h
    exact h
  have e3 : b3 s g = ratR.mul g (b3 s ratR.one) := by
    have h := f8_li s g (gs ratR.one (b1 s ratR.one)) ratR.zero
    rw [m_z, ← gs_li, m_o, ← e1] at h
    exact h
  have e4 : b4 s g = ratR.mul g (b4 s ratR.one) := by
    have h := f8_li s g ratR.one (b3 s ratR.one)
    rw [m_o, ← e3] at h
    exact h
  have e5 : b5 s g = ratR.mul g (b5 s ratR.one) := by
    have h := f8_li s g (gs ratR.one (b2 s ratR.one)) ratR.zero
    rw [m_z, ← gs_li, m_o, ← e2] at h
    exact h
  have e6 : b6 s g = ratR.mul g (b6 s ratR.one) := by
    have h := f8_li s g (gs ratR.one (b4 s ratR.one)) (b5 s ratR.one)
    rw [← gs_li, m_o, ← e4, ← e5] at h
    exact h
  unfold Bd
  rw [e2, e4, e6]
  generalize b2 s ratR.one = x
  generalize b4 s ratR.one = y
  generalize b6 s ratR.one = z
  lib_ring

/-! ## the walks in the cube -/

section
variable (q : Nat)

theorem lq (i : Nat) (h : i < q) : inc (q + 1) i = i + 1 := inc_low (q + 1) i (Nat.succ_lt_succ h)

theorem it0 (b c : Nat) : ∀ i, i ≤ q → it (fun z => up3 (cu (q + 1)) z 0) i ((0, b, c) : Tr) = (i, b, c)
  | 0, _ => rfl
  | i + 1, h => by
    show up3 (cu (q + 1)) (it (fun z => up3 (cu (q + 1)) z 0) i ((0, b, c) : Tr)) 0 = _
    rw [it0 b c i (Nat.le_of_succ_le h)]
    show (inc (q + 1) i, b, c) = _
    rw [lq q i h]
theorem it1 (a c : Nat) : ∀ i, i ≤ q → it (fun z => up3 (cu (q + 1)) z 1) i ((a, 0, c) : Tr) = (a, i, c)
  | 0, _ => rfl
  | i + 1, h => by
    show up3 (cu (q + 1)) (it (fun z => up3 (cu (q + 1)) z 1) i ((a, 0, c) : Tr)) 1 = _
    rw [it1 a c i (Nat.le_of_succ_le h)]
    show (a, inc (q + 1) i, c) = _
    rw [lq q i h]
theorem it2 (a b : Nat) : ∀ i, i ≤ q → it (fun z => up3 (cu (q + 1)) z 2) i ((a, b, 0) : Tr) = (a, b, i)
  | 0, _ => rfl
  | i + 1, h => by
    show up3 (cu (q + 1)) (it (fun z => up3 (cu (q + 1)) z 2) i ((a, b, 0) : Tr)) 2 = _
    rw [it2 a b i (Nat.le_of_succ_le h)]
    show (a, b, inc (q + 1) i) = _
    rw [lq q i h]

variable (x : Tr → Nat → H4 Q) (ux : ∀ z μ, qn ratR (x z μ) = ratR.one) (W P : Tr → Nat × Nat → H4 Q) (uW : ∀ z p, qn ratR (W z p) = ratR.one)
  (uP : ∀ z p, qn ratR (P z p) = ratR.one) (hP : ∀ z p, P z p = qm ratR (W z p) (qc ratR (x z p.2))) (v : Tr → Nat → V3 Q) (g pp : Q)
  (g0 : ratO.le ratR.zero g) (p0 : ratO.le ratR.zero pp)

/-- the form at a plaquette -/
def fm3 (z : Tr) (p : Nat × Nat) : V3 Q :=
  form (x z p.1) (W z p) (P z p) (v z p.1) (v (up3 (cu (q + 1)) z p.1) p.2) (v (up3 (cu (q + 1)) z p.2) p.1) (v z p.2)
/-- the square of the side -/
def sq2 : Q := ratR.mul (cN ratR q) (cN ratR q)

variable (hG : ∀ z, In (cu (q + 1)) z → ∀ p, p ∈ pl3 → ratO.le (nr ratR (fm3 q x W P v z p)) g)
  (hp : ∀ z, In (cu (q + 1)) z → ∀ p, p ∈ pl3 → ratO.le (nr ratR (P z p).v) pp)
  (hs : ratO.le (db (db (db (db (db (ratR.mul (sq2 q) pp)))))) ratR.one)

include ux uW uP g0 p0 hG hp hs in
/-- a walk in the first direction of a plaquette -/
theorem wA (p : Nat × Nat) (hpl : p ∈ pl3) (Z : Nat → Tr) (hZ : ∀ i, i ≤ q → it (fun z => up3 (cu (q + 1)) z p.1) i (Z 0) = Z i)
    (hin : ∀ i, i ≤ q → In (cu (q + 1)) (Z i)) (s b : Q) (s0 : ratO.le ratR.zero s) (h1 : ∀ i, i < q → v (Z i) p.1 = o3)
    (h3 : ∀ i, i < q → ratO.le (nr ratR (v (up3 (cu (q + 1)) (Z i) p.2) p.1)) s) (hb : ratO.le (nr ratR (v (Z q) p.2)) b) :
    ∀ j, j ≤ q → ratO.le (nr ratR (v (Z j) p.2)) (f8 (sq2 q) (gs g s) b) := by
  intro j hj
  have r := LineGap.line (fun z => up3 (cu (q + 1)) z p.1) (fun z => x z p.1) (fun z => ux z p.1) (fun z => v z p.2) (Z 0) q (gs g s) pp b (gs_nn g s g0 s0) p0 (fun i hi => by
    have k := Nat.le_of_lt hi
    rw [hZ i k]
    exact curA (x (Z i) p.1) (W (Z i) p) (P (Z i) p) (uW _ _) (uP _ _) (v (Z i) p.1) (v (up3 (cu (q + 1)) (Z i) p.1) p.2) (v (up3 (cu (q + 1)) (Z i) p.2) p.1) (v (Z i) p.2)
      g s pp (h1 i hi) (h3 i hi) (hG (Z i) (hin i k) p hpl) (hp (Z i) (hin i k) p hpl)) (by
    rw [hZ q (Nat.le_refl q)]
    exact hb) hs j hj
  rw [hZ j hj] at r
  exact r

include ux uP hP g0 p0 hG hp hs in
/-- a walk in the second direction of a plaquette -/
theorem wB (p : Nat × Nat) (hpl : p ∈ pl3) (Z : Nat → Tr) (hZ : ∀ i, i ≤ q → it (fun z => up3 (cu (q + 1)) z p.2) i (Z 0) = Z i)
    (hin : ∀ i, i ≤ q → In (cu (q + 1)) (Z i)) (b : Q) (h2 : ∀ i, i < q → v (up3 (cu (q + 1)) (Z i) p.1) p.2 = o3)
    (h4 : ∀ i, i < q → v (Z i) p.2 = o3) (hb : ratO.le (nr ratR (v (Z q) p.1)) b) :
    ∀ j, j ≤ q → ratO.le (nr ratR (v (Z j) p.1)) (f8 (sq2 q) g b) := by
  intro j hj
  have r := LineGap.line (fun z => up3 (cu (q + 1)) z p.2) (fun z => x z p.2) (fun z => ux z p.2) (fun z => v z p.1) (Z 0) q g pp b g0 p0 (fun i hi => by
    have k := Nat.le_of_lt hi
    rw [hZ i k]
    exact curB (x (Z i) p.1) (x (Z i) p.2) (W (Z i) p) (P (Z i) p) (ux _ _) (uP _ _) (hP _ _) (v (Z i) p.1) (v (up3 (cu (q + 1)) (Z i) p.1) p.2)
      (v (up3 (cu (q + 1)) (Z i) p.2) p.1) (v (Z i) p.2) g pp (h2 i hi) (h4 i hi) (hG (Z i) (hin i k) p hpl) (hp (Z i) (hin i k) p hpl)) (by
    rw [hZ q (Nat.le_refl q)]
    exact hb) hs j hj
  rw [hZ j hj] at r
  exact r

variable (t2 : ∀ i j k, i ≤ q → j ≤ q → k < q → v (i, j, k) 2 = o3) (t1 : ∀ i j, i ≤ q → j < q → v (i, j, q) 1 = o3) (t0 : ∀ i, i < q → v (i, q, q) 0 = o3)
  (r0 : v (q, q, q) 0 = o3) (r1 : v (q, q, q) 1 = o3) (r2 : v (q, q, q) 2 = o3)

theorem inn (a b c : Nat) (h1 : a ≤ q) (h2 : b ≤ q) (h3 : c ≤ q) : In (cu (q + 1)) (a, b, c) := ⟨Nat.lt_succ_of_le h1, Nat.lt_succ_of_le h2, Nat.lt_succ_of_le h3⟩
theorem icl (a : Nat) (h : a ≤ q) : inc (q + 1) a ≤ q := Nat.le_of_lt_succ (inc_lt _ _ (Nat.lt_succ_of_le h))
theorem s_nn : ratO.le ratR.zero (sq2 q) := ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO IntBox.one_nn' q) (B2Box.cN_nn ratR ratO IntBox.one_nn' q)
theorem z_le (a : V3 Q) (h : a = o3) : ratO.le (nr ratR a) ratR.zero := by
  rw [h, nr_o]
  exact ratO.le_refl _

include ux uW uP hP g0 p0 hG hp hs t2 t1 t0 r0 r1 r2 in
/-- **the tree** -/
theorem tree (z : Tr) (hz : In (cu (q + 1)) z) (μ : Nat) (hμ : μ < 3) : ratO.le (nr ratR (v z μ)) (ratR.mul g (Bd (sq2 q) ratR.one)) := by
  have m01 : ((0, 1) : Nat × Nat) ∈ pl3 := List.Mem.head _
  have m02 : ((0, 2) : Nat × Nat) ∈ pl3 := List.Mem.tail _ (List.Mem.head _)
  have m12 : ((1, 2) : Nat × Nat) ∈ pl3 := List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  have lr := Nat.le_refl q
  have s0 := s_nn q
  have zz := ratO.le_refl ratR.zero
  have n1 : ratO.le ratR.zero (b1 (sq2 q) g) := f8_nn _ _ _ s0 g0 zz
  have n2 : ratO.le ratR.zero (b2 (sq2 q) g) := f8_nn _ _ _ s0 g0 n1
  have n3 : ratO.le ratR.zero (b3 (sq2 q) g) := f8_nn _ _ _ s0 (gs_nn _ _ g0 n1) zz
  have n4 : ratO.le ratR.zero (b4 (sq2 q) g) := f8_nn _ _ _ s0 g0 n3
  have n5 : ratO.le ratR.zero (b5 (sq2 q) g) := f8_nn _ _ _ s0 (gs_nn _ _ g0 n2) zz
  have n6 : ratO.le ratR.zero (b6 (sq2 q) g) := f8_nn _ _ _ s0 (gs_nn _ _ g0 n4) n5
  have S1 : ∀ i, i ≤ q → ∀ j, j ≤ q → ratO.le (nr ratR (v (i, j, q) 0)) (b1 (sq2 q) g) := fun i hi =>
    wB q x ux W P uP hP v g pp g0 p0 hG hp hs (0, 1) m01 (fun j => (i, j, q)) (it1 q i q) (fun j hj => inn q i j q hi hj lr) ratR.zero
      (fun j hj => t1 (inc (q + 1) i) j (icl q i hi) hj) (fun j hj => t1 i j hi hj) (by
        cases Nat.lt_or_ge i q with
        | inl h => exact z_le _ (t0 i h)
        | inr h =>
          have e := Nat.le_antisymm hi h
          rw [e]
          exact z_le _ r0)
  have S2 : ∀ i, i ≤ q → ∀ j, j ≤ q → ∀ k, k ≤ q → ratO.le (nr ratR (v (i, j, k) 0)) (b2 (sq2 q) g) := fun i hi j hj =>
    wB q x ux W P uP hP v g pp g0 p0 hG hp hs (0, 2) m02 (fun k => (i, j, k)) (it2 q i j) (fun k hk => inn q i j k hi hj hk) (b1 (sq2 q) g)
      (fun k hk => t2 (inc (q + 1) i) j k (icl q i hi) hj hk) (fun k hk => t2 i j k hi hj hk) (S1 i hi j hj)
  have S3 : ∀ i, i ≤ q → ratO.le (nr ratR (v (i, q, q) 1)) (b3 (sq2 q) g) :=
    wA q x ux W P uW uP v g pp g0 p0 hG hp hs (0, 1) m01 (fun i => (i, q, q)) (it0 q q q) (fun i hi => inn q i q q hi lr lr) (b1 (sq2 q) g) ratR.zero n1
      (fun i hi => t0 i hi) (fun i hi => S1 i (Nat.le_of_lt hi) (inc (q + 1) q) (icl q q lr)) (z_le _ r1)
  have S4 : ∀ i, i ≤ q → ∀ j, j ≤ q → ∀ k, k ≤ q → ratO.le (nr ratR (v (i, j, k) 1)) (b4 (sq2 q) g) := fun i hi j hj =>
    wB q x ux W P uP hP v g pp g0 p0 hG hp hs (1, 2) m12 (fun k => (i, j, k)) (it2 q i j) (fun k hk => inn q i j k hi hj hk) (b3 (sq2 q) g)
      (fun k hk => t2 i (inc (q + 1) j) k hi (icl q j hj) hk) (fun k hk => t2 i j k hi hj hk) (by
        cases Nat.lt_or_ge j q with
        | inl h => exact ratO.le_trans _ _ _ (z_le _ (t1 i j hi h)) n3
        | inr h =>
          have e := Nat.le_antisymm hj h
          rw [e]
          exact S3 i hi)
  have S5 : ∀ i, i ≤ q → ratO.le (nr ratR (v (i, q, q) 2)) (b5 (sq2 q) g) :=
    wA q x ux W P uW uP v g pp g0 p0 hG hp hs (0, 2) m02 (fun i => (i, q, q)) (it0 q q q) (fun i hi => inn q i q q hi lr lr) (b2 (sq2 q) g) ratR.zero n2
      (fun i hi => t0 i hi) (fun i hi => S2 i (Nat.le_of_lt hi) q lr (inc (q + 1) q) (icl q q lr)) (z_le _ r2)
  have S6 : ∀ i, i ≤ q → ∀ j, j ≤ q → ratO.le (nr ratR (v (i, j, q) 2)) (b6 (sq2 q) g) := fun i hi =>
    wA q x ux W P uW uP v g pp g0 p0 hG hp hs (1, 2) m12 (fun j => (i, j, q)) (it1 q i q) (fun j hj => inn q i j q hi hj lr) (b4 (sq2 q) g) (b5 (sq2 q) g) n4
      (fun j hj => t1 i j hi hj) (fun j hj => S4 i hi j (Nat.le_of_lt hj) (inc (q + 1) q) (icl q q lr)) (S5 i hi)
  rw [← Bd_li]
  obtain ⟨i, j, k⟩ := z
  have hi : i ≤ q := Nat.le_of_lt_succ hz.1
  have hj : j ≤ q := Nat.le_of_lt_succ hz.2.1
  have hk : k ≤ q := Nat.le_of_lt_succ hz.2.2
  have c0 : ratO.le (b2 (sq2 q) g) (Bd (sq2 q) g) := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ n4 n6) (by
    unfold Bd
    generalize b2 (sq2 q) g = y1
    generalize b4 (sq2 q) g = y2
    generalize b6 (sq2 q) g = y3
    lib_ring)
  have c1 : ratO.le (b4 (sq2 q) g) (Bd (sq2 q) g) := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ n2 n6) (by
    unfold Bd
    generalize b2 (sq2 q) g = y1
    generalize b4 (sq2 q) g = y2
    generalize b6 (sq2 q) g = y3
    lib_ring)
  have c2 : ratO.le (b6 (sq2 q) g) (Bd (sq2 q) g) := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ n2 n4) (by
    unfold Bd
    generalize b2 (sq2 q) g = y1
    generalize b4 (sq2 q) g = y2
    generalize b6 (sq2 q) g = y3
    lib_ring)
  cases μ with
  | zero => exact ratO.le_trans _ _ _ (S2 i hi j hj k hk) c0
  | succ μ =>
    cases μ with
    | zero => exact ratO.le_trans _ _ _ (S4 i hi j hj k hk) c1
    | succ μ =>
      cases μ with
      | zero =>
        cases Nat.lt_or_ge k q with
        | inl h => exact ratO.le_trans _ _ _ (z_le _ (t2 i j k hi hj h)) (ratO.le_trans _ _ _ n6 c2)
        | inr h =>
          have e := Nat.le_antisymm hk h
          rw [e]
          exact ratO.le_trans _ _ _ (S6 i hi j hj) c2
      | succ μ => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hμ))) (Nat.not_lt_zero μ)
end

/-! ## the form of the chart -/

theorem m1v (a y : H4 Q) : (m1 ratR (cj ratR a y)).v = rot ratR a y.v := by
  apply v3_ext <;>
  · cases a with | mk a0 v =>
    cases v
    cases y with | mk y0 v =>
    cases v
    dsimp only [AdGap.rot, CurlMove.m1, SheetSum.qa, SheetSum.qg, SheetSum.qo, RectStokes.cj, TwistGap.qm, TwistGap.qc, TwistGap.dot, TwistGap.cr, TwistGap.ad, TwistGap.ng, TwistGap.sc]
    lib_ring

theorem rot_ng (a : H4 Q) (b : V3 Q) : rot ratR a (ng ratR b) = ng ratR (rot ratR a b) := by
  apply v3_ext <;>
  · cases a with | mk a0 v =>
    cases v
    cases b
    dsimp only [AdGap.rot, RectStokes.cj, TwistGap.qm, TwistGap.qc, TwistGap.dot, TwistGap.cr, TwistGap.ad, TwistGap.ng, TwistGap.sc]
    lib_ring

/-- the vector part of the form -/
theorem fo_v (X y : Nat → H4 Q) (uX : ∀ l, qn ratR (X l) = ratR.one) (p : Nat × Nat × Nat × Nat) : (fo ratR X (rd ratR X y) p).v =
    ad ratR (form (X p.1) (qm ratR (qm ratR (X p.1) (X p.2.1)) (qc ratR (X p.2.2.1))) (plq ratR X p) (y p.1).v (y p.2.1).v (y p.2.2.1).v (y p.2.2.2).v)
      (m1 ratR (plq ratR X p)).v := by
  rw [LinkGap.fo_y X y uX p]
  show ad ratR (ad ratR (ad ratR (ad ratR (m1 ratR (y p.1)).v (m1 ratR (cj ratR (X p.1) (y p.2.1))).v)
    (m1 ratR (cj ratR (qm ratR (qm ratR (X p.1) (X p.2.1)) (qc ratR (X p.2.2.1))) (qc ratR (y p.2.2.1)))).v)
    (m1 ratR (cj ratR (plq ratR X p) (qc ratR (y p.2.2.2)))).v) (m1 ratR (plq ratR X p)).v = _
  rw [m1v, m1v, m1v]
  show ad ratR (ad ratR (ad ratR (ad ratR (m1 ratR (y p.1)).v (rot ratR (X p.1) (y p.2.1).v))
    (rot ratR (qm ratR (qm ratR (X p.1) (X p.2.1)) (qc ratR (X p.2.2.1))) (ng ratR (y p.2.2.1).v))) (rot ratR (plq ratR X p) (ng ratR (y p.2.2.2).v)))
    (m1 ratR (plq ratR X p)).v = _
  rw [rot_ng, rot_ng]
  unfold form
  generalize rot ratR (X p.1) (y p.2.1).v = a2
  generalize rot ratR (qm ratR (qm ratR (X p.1) (X p.2.1)) (qc ratR (X p.2.2.1))) (y p.2.2.1).v = a3
  generalize rot ratR (plq ratR X p) (y p.2.2.2).v = a4
  generalize (m1 ratR (plq ratR X p)).v = a5
  generalize y p.1 = a1
  apply v3_ext <;>
  · cases a1 with | mk w v =>
    cases v
    cases a2
    cases a3
    cases a4
    cases a5
    dsimp only [AdGap.df3, CurlMove.m1, SheetSum.qa, SheetSum.qg, SheetSum.qo, TwistGap.ad, TwistGap.ng]
    lib_ring

/-- **the form at two points of the chart: the difference is the part of first order** -/
theorem fo_form (X y : Nat → H4 Q) (uX : ∀ l, qn ratR (X l) = ratR.one) (p : Nat × Nat × Nat × Nat) :
    (qa ratR (fo ratR X (rd ratR X y) p) (qg ratR (fo ratR X (rd ratR X (fun _ => qo ratR)) p))).v =
      form (X p.1) (qm ratR (qm ratR (X p.1) (X p.2.1)) (qc ratR (X p.2.2.1))) (plq ratR X p) (y p.1).v (y p.2.1).v (y p.2.2.1).v (y p.2.2.2).v := by
  show ad ratR (fo ratR X (rd ratR X y) p).v (ng ratR (fo ratR X (rd ratR X (fun _ => qo ratR)) p).v) = _
  rw [fo_v X y uX p, fo_v X (fun _ => qo ratR) uX p]
  have z : form (X p.1) (qm ratR (qm ratR (X p.1) (X p.2.1)) (qc ratR (X p.2.2.1))) (plq ratR X p) o3 o3 o3 o3 = o3 := by
    unfold form
    rw [rot_o, rot_o, rot_o]
    apply v3_ext <;>
    · dsimp only [o3, AdGap.df3, TwistGap.ad, TwistGap.ng]
      lib_ring
  show ad ratR (ad ratR _ _) (ng ratR (ad ratR (form (X p.1) (qm ratR (qm ratR (X p.1) (X p.2.1)) (qc ratR (X p.2.2.1))) (plq ratR X p) o3 o3 o3 o3) _)) = _
  rw [z]
  generalize form (X p.1) (qm ratR (qm ratR (X p.1) (X p.2.1)) (qc ratR (X p.2.2.1))) (plq ratR X p) (y p.1).v (y p.2.1).v (y p.2.2.1).v (y p.2.2.2).v = a
  generalize (m1 ratR (plq ratR X p)).v = b
  apply v3_ext <;>
  · cases a
    cases b
    dsimp only [o3, TwistGap.ad, TwistGap.ng]
    lib_ring

end TreeCurl
#print axioms TreeCurl.rot_o
#print axioms TreeCurl.nr_o
#print axioms TreeCurl.curA
#print axioms TreeCurl.curB
#print axioms TreeCurl.db_nn
#print axioms TreeCurl.f8_nn
#print axioms TreeCurl.gs_nn
#print axioms TreeCurl.f8_li
#print axioms TreeCurl.gs_li
#print axioms TreeCurl.m_z
#print axioms TreeCurl.m_o
#print axioms TreeCurl.Bd_li
#print axioms TreeCurl.lq
#print axioms TreeCurl.it0
#print axioms TreeCurl.it1
#print axioms TreeCurl.it2
#print axioms TreeCurl.wA
#print axioms TreeCurl.wB
#print axioms TreeCurl.inn
#print axioms TreeCurl.icl
#print axioms TreeCurl.s_nn
#print axioms TreeCurl.z_le
#print axioms TreeCurl.tree
#print axioms TreeCurl.m1v
#print axioms TreeCurl.rot_ng
#print axioms TreeCurl.fo_v
#print axioms TreeCurl.fo_form
