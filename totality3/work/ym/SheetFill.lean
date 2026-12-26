/-
  ym/SheetFill — T45, CL1-b3, step 4b, route 3, step 3-5b1g: filling one plaquette of the coarse box by four plaquettes of the fine box.
  The boundary has the half links a1 a2 (bottom), b1 b2 (right), c1 c2 (top), d1 d2 (left); x, y, z, w are the four inner half links:
  x from the middle of the bottom to the centre, y from the middle of the left side to the centre, z from the centre to the middle of the
  right side, w from the centre to the middle of the top.  s1 (lower left), s2 (lower right), s3 (upper right), s4 (upper left) are the
  fine plaquettes, each read from its own lower left corner, and P is the coarse plaquette.
    loop4      in every group, for all inner links, P is a product of conjugates of s2, s3, s1, s4
    fill       **in every group, if q^4 = P, the inner links can be chosen, with y free, so that s1, s2, s3, s4 are all conjugate to q**
    sheet_low  unit quaternions, any inner links: the defect of P is at most 4 times the sum of the defects of the four fine plaquettes
    sheet_eq   **unit quaternions, q^4 = P: with the inner links of fill every fine plaquette has the defect of q**
  So the sheets that lie on coarse plaquettes carry only the second-order artefact of ym/RootFour.  The other fine plaquettes, those
  that lie half a coarse side away in a transverse direction, contain inner links of several coarse plaquettes and are not in this file.
  Lean 4 core only, no axioms.
-/
import ym.RectStokes
import ym.RootFour
import lib.GroupSum

namespace SheetFill

open LibGS (Grp)

section grp
variable {G : Type} (K : Grp G)

theorem ca (a x : G) : K.mul (K.inv a) (K.mul a x) = x := by rw [← K.assoc, K.inv_mul, K.one_mul]
theorem cb (a x : G) : K.mul a (K.mul (K.inv a) x) = x := by rw [← K.assoc, K.mul_inv, K.one_mul]
theorem inv_uniq (a b : G) (h : K.mul a b = K.one) : K.inv a = b := by
  have e := ca K a b
  rw [h, K.mul_one] at e
  exact e
theorem inv_inv (a : G) : K.inv (K.inv a) = a := inv_uniq K _ _ (K.inv_mul a)
theorem inv_ab (a b : G) : K.inv (K.mul a b) = K.mul (K.inv b) (K.inv a) :=
  inv_uniq K _ _ (by rw [K.assoc, cb, K.mul_inv])

/-- conjugate -/
def cj (g x : G) : G := K.mul (K.mul g x) (K.inv g)
def p4 (q : G) : G := K.mul (K.mul q q) (K.mul q q)

variable (a1 a2 b1 b2 c1 c2 d1 d2 : G)

/-- the coarse plaquette -/
def P : G := K.mul (K.mul (K.mul (K.mul a1 a2) (K.mul b1 b2)) (K.inv (K.mul c1 c2))) (K.inv (K.mul d1 d2))
def s1 (x y : G) : G := K.mul (K.mul (K.mul a1 x) (K.inv y)) (K.inv d1)
def s2 (x z : G) : G := K.mul (K.mul (K.mul a2 b1) (K.inv z)) (K.inv x)
def s3 (z w : G) : G := K.mul (K.mul (K.mul z b2) (K.inv c2)) (K.inv w)
def s4 (y w : G) : G := K.mul (K.mul (K.mul y w) (K.inv c1)) (K.inv d2)

/-- **the coarse plaquette from the four fine ones** -/
theorem loop4 (x y z w : G) :
    K.mul (K.mul (K.mul (cj K a1 (s2 K a2 b1 x z)) (cj K (K.mul a1 x) (s3 K b2 c2 z w))) (s1 K a1 d1 x y)) (cj K d1 (s4 K c1 d2 y w))
      = P K a1 a2 b1 b2 c1 c2 d1 d2 := by
  unfold cj s1 s2 s3 s4 P
  repeat (first | rw [inv_ab] | rw [inv_inv] | rw [K.assoc] | rw [ca] | rw [cb])

/-- the inner links -/
def fx (q y : G) : G := K.mul (K.inv a1) (K.mul q (K.mul d1 y))
def fz (q y : G) : G := K.mul (K.inv (fx K a1 d1 q y)) (K.mul (K.inv a1) (K.mul (K.inv q) (K.mul a1 (K.mul a2 b1))))
def fw (q y : G) : G := K.mul (K.inv y) (K.mul (K.inv d1) (K.mul q (K.mul d1 (K.mul d2 c1))))

theorem f1 (q y : G) : s1 K a1 d1 (fx K a1 d1 q y) y = q := by
  unfold s1 fx
  repeat (first | rw [inv_ab] | rw [inv_inv] | rw [K.assoc] | rw [ca] | rw [cb] | rw [K.mul_inv] | rw [K.mul_one])

theorem f2 (q y : G) : cj K a1 (s2 K a2 b1 (fx K a1 d1 q y) (fz K a1 a2 b1 d1 q y)) = q := by
  unfold cj s2 fz fx
  repeat (first | rw [inv_ab] | rw [inv_inv] | rw [K.assoc] | rw [ca] | rw [cb] | rw [K.mul_inv] | rw [K.mul_one])

theorem f4 (q y : G) : cj K d1 (s4 K c1 d2 y (fw K c1 d1 d2 q y)) = q := by
  unfold cj s4 fw
  repeat (first | rw [inv_ab] | rw [inv_inv] | rw [K.assoc] | rw [ca] | rw [cb] | rw [K.mul_inv] | rw [K.mul_one])

/-- the last one follows from q^4 = P -/
theorem f3 (q y : G) (h : p4 K q = P K a1 a2 b1 b2 c1 c2 d1 d2) :
    cj K (K.mul a1 (fx K a1 d1 q y)) (s3 K b2 c2 (fz K a1 a2 b1 d1 q y) (fw K c1 d1 d2 q y)) = q := by
  have l := loop4 K a1 a2 b1 b2 c1 c2 d1 d2 (fx K a1 d1 q y) y (fz K a1 a2 b1 d1 q y) (fw K c1 d1 d2 q y)
  rw [f1, f2, f4, ← h] at l
  generalize cj K (K.mul a1 (fx K a1 d1 q y)) (s3 K b2 c2 (fz K a1 a2 b1 d1 q y) (fw K c1 d1 d2 q y)) = t at l ⊢
  unfold p4 at l
  have r := congrArg (fun u => K.mul (K.inv q) (K.mul (K.mul u (K.inv q)) (K.inv q))) l
  have e1 : K.mul (K.inv q) (K.mul (K.mul (K.mul (K.mul (K.mul q t) q) q) (K.inv q)) (K.inv q)) = t := by
    repeat (first | rw [K.assoc] | rw [ca] | rw [cb] | rw [K.mul_inv] | rw [K.mul_one])
  have e2 : K.mul (K.inv q) (K.mul (K.mul (K.mul (K.mul q q) (K.mul q q)) (K.inv q)) (K.inv q)) = q := by
    repeat (first | rw [K.assoc] | rw [ca] | rw [cb] | rw [K.mul_inv] | rw [K.mul_one])
  exact e1.symm.trans (r.trans e2)

/-- **the filling** -/
theorem fill (q y : G) (h : p4 K q = P K a1 a2 b1 b2 c1 c2 d1 d2) :
    ∃ x z w, s1 K a1 d1 x y = q ∧ cj K a1 (s2 K a2 b1 x z) = q ∧ cj K (K.mul a1 x) (s3 K b2 c2 z w) = q ∧ cj K d1 (s4 K c1 d2 y w) = q :=
  ⟨fx K a1 d1 q y, fz K a1 a2 b1 d1 q y, fw K c1 d1 d2 q y, f1 K a1 d1 q y, f2 K a1 a2 b1 d1 q y, f3 K a1 a2 b1 b2 c1 c2 d1 d2 q y h, f4 K c1 d1 d2 q y⟩

end grp

/-! ## unit quaternions -/

open YMChain QBinom UVRec TwistGap SheetSum RectStokes
open SU2Char (cN)

variable {R : Type} (K : DetChain.CRing R)

/-- unit quaternions -/
abbrev U : Type := { q : H4 R // qn K q = K.one }

theorem ue (a b : U K) (h : a.1 = b.1) : a = b := by
  cases a; cases b; cases h; rfl

def ug : LibGS.Grp (U K) where
  mul a b := ⟨qm K a.1 b.1, un_mul K a.1 b.1 a.2 b.2⟩
  inv a := ⟨qc K a.1, (qn_qc K a.1).trans a.2⟩
  one := ⟨qo K, qo_un K⟩
  assoc a b c := ue K _ _ (qm_assoc K a.1 b.1 c.1)
  one_mul a := ue K _ _ (one_qm K a.1)
  mul_one a := ue K _ _ (qm_one K a.1)
  inv_mul a := ue K _ _ (inv_l K a.1 a.2)
  mul_inv a := ue K _ _ (inv_r K a.1 a.2)

/-- the defect -/
def d (q : U K) : R := df K q.1

theorem d_cj (g q : U K) : d K (cj (ug K) g q) = d K q := df_conj K g.1 q.1 g.2

variable (a1 a2 b1 b2 c1 c2 d1 d2 : U K)

/-- **every fine plaquette of the filling has the defect of q** -/
theorem sheet_eq (q y : U K) (h : p4 (ug K) q = P (ug K) a1 a2 b1 b2 c1 c2 d1 d2) :
    ∃ x z w, d K (s1 (ug K) a1 d1 x y) = d K q ∧ d K (s2 (ug K) a2 b1 x z) = d K q ∧ d K (s3 (ug K) b2 c2 z w) = d K q ∧ d K (s4 (ug K) c1 d2 y w) = d K q := by
  obtain ⟨x, z, w, h1, h2, h3, h4⟩ := fill (ug K) a1 a2 b1 b2 c1 c2 d1 d2 q y h
  exact ⟨x, z, w, congrArg (d K) h1, (d_cj K _ _).symm.trans (congrArg (d K) h2), (d_cj K _ _).symm.trans (congrArg (d K) h3),
    (d_cj K _ _).symm.trans (congrArg (d K) h4)⟩

variable (O : ORing K)

/-- **no filling does better than the coarse defect divided by four** -/
theorem sheet_low (x y z w : U K) :
    O.le (d K (P (ug K) a1 a2 b1 b2 c1 c2 d1 d2)) (K.mul (cN K 4) (K.add (K.add (K.add (d K (s2 (ug K) a2 b1 x z)) (d K (s3 (ug K) b2 c2 z w))) (d K (s1 (ug K) a1 d1 x y))) (d K (s4 (ug K) c1 d2 y w)))) := by
  have l := congrArg Subtype.val (loop4 (ug K) a1 a2 b1 b2 c1 c2 d1 d2 x y z w)
  rw [← d_cj K a1 (s2 (ug K) a2 b1 x z), ← d_cj K ((ug K).mul a1 x) (s3 (ug K) b2 c2 z w), ← d_cj K d1 (s4 (ug K) c1 d2 y w)]
  unfold d
  rw [← l]
  generalize cj (ug K) a1 (s2 (ug K) a2 b1 x z) = t2
  generalize cj (ug K) ((ug K).mul a1 x) (s3 (ug K) b2 c2 z w) = t3
  generalize s1 (ug K) a1 d1 x y = t1
  generalize cj (ug K) d1 (s4 (ug K) c1 d2 y w) = t4
  have s := sheet K O [t4.1, t1.1, t3.1, t2.1] (fun q hq => by
    cases hq with
    | head => exact t4.2
    | tail _ hq => cases hq with
      | head => exact t1.2
      | tail _ hq => cases hq with
        | head => exact t3.2
        | tail _ hq => cases hq with
          | head => exact t2.2
          | tail _ hq => exact nomatch hq)
  have e : prd K [t4.1, t1.1, t3.1, t2.1] = qm K (qm K (qm K t2.1 t3.1) t1.1) t4.1 := by
    show qm K (qm K (qm K (qm K (qo K) t2.1) t3.1) t1.1) t4.1 = _
    rw [one_qm]
  have f : sdf K [t4.1, t1.1, t3.1, t2.1] = K.add (K.add (K.add (df K t2.1) (df K t3.1)) (df K t1.1)) (df K t4.1) := by
    show K.add (K.add (K.add (K.add K.zero (df K t2.1)) (df K t3.1)) (df K t1.1)) (df K t4.1) = _
    generalize df K t2.1 = u2
    lib_ring
  rw [e, f] at s
  exact s

end SheetFill

#print axioms SheetFill.loop4
#print axioms SheetFill.fill
#print axioms SheetFill.sheet_eq
#print axioms SheetFill.sheet_low
