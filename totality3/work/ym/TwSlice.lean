/-
  ym/TwSlice — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 19): the whole form of a slice for a flat background
  with commuting phases, mode by mode.
  a and a' are the fields of the links at the two times, k the gauge field, all with the three phases (ym/TwCurl).  The form at a site is
  Σ_μ |a_μ − a'_μ − D_μ k|² + |curl a|² + |curl a'|²; k enters ym/KTree with the other sign.
    slice    **N³ Σ over the sites of the form = Σ over the modes of Fm**
    dec      for m w = 1 every a is t + d c with a transverse t, c = w Σ d̄ a
    diag     **Fm = |t − t'|² + m |t|² + m |t'|² + m |c − c' − k|²** for a = t + d c, a' = t' + d c'
  So the longitudinal parts enter only through c − c' − k, which a shift of k removes, and the transverse parts are the one step form of a chain
  with mass m.  Coordinates on the transverse fields and the change from the tree gauge, with its determinant, are not made here, nor holonomies which
  do not commute.  Over every commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwCurl

namespace TwSlice

open YMChain
open SU2Char (cN)
open TwMode (Cx cm ca cn cc cq cxe cl dv ma tra lon tim)
open TwFour (Es rs)
open TwCurl (B s3 s3_cg s3_pl pars3 Pd s1 s2 s3' mo cd B_cd cs dd curl_cl)

variable {R : Type} (K : DetChain.CRing R)

/-- a − a' − d k -/
def md (d k a a' : Cx R) : Cx R := ca K (ca K a (cm K (mo K) a')) (cm K (mo K) (cm K d k))

theorem cd_md (e k a a' : Cx R) : cd K a a' (cm K e k) k = md K (ca K e (mo K)) k a a' := by
  cases e
  cases k
  cases a
  cases a'
  apply cxe
  · dsimp only [cd, md, ca, cm, mo]
    lib_ring
  · dsimp only [cd, md, ca, cm, mo]
    lib_ring

/-- the form in one mode -/
def Fm (d1 d2 d3 a1 a2 a3 b1 b2 b3 k : Cx R) : R :=
  K.add (ma K (md K d1 k a1 b1) (md K d2 k a2 b2) (md K d3 k a3 b3)) (K.add (cl K d1 d2 d3 a1 a2 a3) (cl K d1 d2 d3 b1 b2 b3))

/-! ## one mode -/

section
variable (d1 d2 d3 : Cx R)

theorem md_l (d k t t' c c' : Cx R) : md K d k (ca K t (cm K d c)) (ca K t' (cm K d c')) = ca K (ca K t (cm K (mo K) t')) (cm K d (md K ⟨K.one, K.zero⟩ k c c')) := by
  cases d
  cases k
  cases t
  cases t'
  cases c
  cases c'
  apply cxe
  · dsimp only [md, ca, cm, mo]
    lib_ring
  · dsimp only [md, ca, cm, mo]
    lib_ring

theorem dv1 (d t t' : Cx R) : cm K (cc K d) (ca K t (cm K (mo K) t')) = ca K (cm K (cc K d) t) (cm K (mo K) (cm K (cc K d) t')) := by
  cases d
  cases t
  cases t'
  apply cxe
  · dsimp only [ca, cm, cc, mo]
    lib_ring
  · dsimp only [ca, cm, cc, mo]
    lib_ring

theorem ca6 (x y z x' y' z' : Cx R) : ca K (ca K (ca K x (cm K (mo K) x')) (ca K y (cm K (mo K) y'))) (ca K z (cm K (mo K) z')) =
    ca K (ca K (ca K x y) z) (cm K (mo K) (ca K (ca K x' y') z')) := by
  cases x
  cases y
  cases z
  cases x'
  cases y'
  cases z'
  apply cxe
  · dsimp only [ca, cm, mo]
    lib_ring
  · dsimp only [ca, cm, mo]
    lib_ring

/-- the difference of two transverse fields is transverse -/
theorem dv_d (t1 t2 t3 u1 u2 u3 : Cx R) (h : dv K d1 d2 d3 t1 t2 t3 = ⟨K.zero, K.zero⟩) (h' : dv K d1 d2 d3 u1 u2 u3 = ⟨K.zero, K.zero⟩) :
    dv K d1 d2 d3 (ca K t1 (cm K (mo K) u1)) (ca K t2 (cm K (mo K) u2)) (ca K t3 (cm K (mo K) u3)) = ⟨K.zero, K.zero⟩ := by
  have e : dv K d1 d2 d3 (ca K t1 (cm K (mo K) u1)) (ca K t2 (cm K (mo K) u2)) (ca K t3 (cm K (mo K) u3)) = ca K (dv K d1 d2 d3 t1 t2 t3) (cm K (mo K) (dv K d1 d2 d3 u1 u2 u3)) := by
    unfold dv
    rw [dv1, dv1, dv1, ca6]
  rw [e, h, h']
  apply cxe
  · dsimp only [ca, cm, mo]
    lib_ring
  · dsimp only [ca, cm, mo]
    lib_ring

/-- **the form of one mode is diagonal** -/
theorem diag (t1 t2 t3 u1 u2 u3 c c' k : Cx R) (h : dv K d1 d2 d3 t1 t2 t3 = ⟨K.zero, K.zero⟩) (h' : dv K d1 d2 d3 u1 u2 u3 = ⟨K.zero, K.zero⟩) :
    Fm K d1 d2 d3 (ca K t1 (cm K d1 c)) (ca K t2 (cm K d2 c)) (ca K t3 (cm K d3 c)) (ca K u1 (cm K d1 c')) (ca K u2 (cm K d2 c')) (ca K u3 (cm K d3 c')) k =
    K.add (K.add (ma K (ca K t1 (cm K (mo K) u1)) (ca K t2 (cm K (mo K) u2)) (ca K t3 (cm K (mo K) u3)))
        (K.mul (ma K d1 d2 d3) (cq K (md K ⟨K.one, K.zero⟩ k c c'))))
      (K.add (K.mul (ma K d1 d2 d3) (ma K t1 t2 t3)) (K.mul (ma K d1 d2 d3) (ma K u1 u2 u3))) := by
  unfold Fm
  rw [md_l, md_l, md_l, tim K d1 d2 d3 _ _ _ _ (dv_d K d1 d2 d3 t1 t2 t3 u1 u2 u3 h h'), lon, lon, tra K d1 d2 d3 t1 t2 t3 h, tra K d1 d2 d3 u1 u2 u3 h']

theorem dvl (d a c : Cx R) : cm K (cc K d) (ca K a (cm K d c)) = ca K (cm K (cc K d) a) (rs K (cq K d) c) := by
  cases d
  cases a
  cases c
  apply cxe
  · dsimp only [ca, cm, cc, cq, rs]
    lib_ring
  · dsimp only [ca, cm, cc, cq, rs]
    lib_ring

theorem ca_rs (x y z c : Cx R) (p q r : R) : ca K (ca K (ca K x (rs K p c)) (ca K y (rs K q c))) (ca K z (rs K r c)) =
    ca K (ca K (ca K x y) z) (rs K (K.add p (K.add q r)) c) := by
  cases x
  cases y
  cases z
  cases c
  apply cxe
  · dsimp only [ca, rs]
    lib_ring
  · dsimp only [ca, rs]
    lib_ring

/-- **every field is transverse plus longitudinal** when the mass has an inverse -/
theorem dec (w : R) (hw : K.mul (ma K d1 d2 d3) w = K.one) (a1 a2 a3 : Cx R) : ∃ t1 t2 t3 c : Cx R, dv K d1 d2 d3 t1 t2 t3 = ⟨K.zero, K.zero⟩ ∧
    a1 = ca K t1 (cm K d1 c) ∧ a2 = ca K t2 (cm K d2 c) ∧ a3 = ca K t3 (cm K d3 c) ∧ c = rs K w (dv K d1 d2 d3 a1 a2 a3) := by
  have b : ∀ d a c : Cx R, a = ca K (ca K a (cm K d (cn K c))) (cm K d c) := fun d a c => by
    cases d
    cases a
    cases c
    apply cxe
    · dsimp only [ca, cm, cn]
      lib_ring
    · dsimp only [ca, cm, cn]
      lib_ring
  refine ⟨ca K a1 (cm K d1 (cn K (rs K w (dv K d1 d2 d3 a1 a2 a3)))), ca K a2 (cm K d2 (cn K (rs K w (dv K d1 d2 d3 a1 a2 a3)))),
    ca K a3 (cm K d3 (cn K (rs K w (dv K d1 d2 d3 a1 a2 a3)))), rs K w (dv K d1 d2 d3 a1 a2 a3), ?_, b _ _ _, b _ _ _, b _ _ _, rfl⟩
  have e : ∀ c, dv K d1 d2 d3 (ca K a1 (cm K d1 c)) (ca K a2 (cm K d2 c)) (ca K a3 (cm K d3 c)) = ca K (dv K d1 d2 d3 a1 a2 a3) (rs K (ma K d1 d2 d3) c) := fun c => by
    unfold dv ma
    rw [dvl, dvl, dvl, ca_rs]
  rw [e]
  have g : ∀ x : Cx R, ca K x (rs K (ma K d1 d2 d3) (cn K (rs K w x))) = ca K x (cn K (rs K (K.mul (ma K d1 d2 d3) w) x)) := fun x => by
    generalize ma K d1 d2 d3 = m
    cases x
    apply cxe
    · dsimp only [ca, cn, rs]
      lib_ring
    · dsimp only [ca, cn, rs]
      lib_ring
  rw [g, hw]
  generalize dv K d1 d2 d3 a1 a2 a3 = x
  cases x
  apply cxe
  · dsimp only [ca, cn, rs]
    lib_ring
  · dsimp only [ca, cn, rs]
    lib_ring
end

/-! ## the box -/

section
variable (e1 e2 e3 : Nat → Nat → Cx R) (D : Nat) (a1 a2 a3 b1 b2 b3 k : Nat → Nat → Nat → Cx R)

/-- the time part at a site -/
def ts (x y z : Nat) : R :=
  K.add (cq K (cd K (a1 x y z) (b1 x y z) (k (x + 1) y z) (k x y z)))
    (K.add (cq K (cd K (a2 x y z) (b2 x y z) (k x (y + 1) z) (k x y z))) (cq K (cd K (a3 x y z) (b3 x y z) (k x y (z + 1)) (k x y z))))

/-- three factors N -/
def n3 (x : R) : R := K.mul (cN K (2 ^ D)) (K.mul (cN K (2 ^ D)) (K.mul (cN K (2 ^ D)) x))

theorem n3_ad (x y : R) : n3 K D (K.add x y) = K.add (n3 K D x) (n3 K D y) := by
  unfold n3
  generalize cN K (2 ^ D) = n
  lib_ring

variable (pk : Pd K e1 e2 e3 D k) (h1 : Es K e1) (h2 : Es K e2) (h3 : Es K e3)

include pk h1 h2 h3 in
theorem time : n3 K D (s3 K D (ts K a1 a2 a3 b1 b2 b3 k)) = s3 K D (fun i j l => ma K
    (md K (dd K D e1 i) (B K e1 e2 e3 D i j l k) (B K e1 e2 e3 D i j l a1) (B K e1 e2 e3 D i j l b1))
    (md K (dd K D e2 j) (B K e1 e2 e3 D i j l k) (B K e1 e2 e3 D i j l a2) (B K e1 e2 e3 D i j l b2))
    (md K (dd K D e3 l) (B K e1 e2 e3 D i j l k) (B K e1 e2 e3 D i j l a3) (B K e1 e2 e3 D i j l b3))) := by
  have q := pars3 K e1 e2 e3 D h1 h2 h3
  have q1 := q (fun x y z => cd K (a1 x y z) (b1 x y z) (k (x + 1) y z) (k x y z))
  have q2 := q (fun x y z => cd K (a2 x y z) (b2 x y z) (k x (y + 1) z) (k x y z))
  have q3 := q (fun x y z => cd K (a3 x y z) (b3 x y z) (k x y (z + 1)) (k x y z))
  have l : s3 K D (ts K a1 a2 a3 b1 b2 b3 k) = K.add (s3 K D (fun x y z => cq K (cd K (a1 x y z) (b1 x y z) (k (x + 1) y z) (k x y z))))
      (K.add (s3 K D (fun x y z => cq K (cd K (a2 x y z) (b2 x y z) (k x (y + 1) z) (k x y z)))) (s3 K D (fun x y z => cq K (cd K (a3 x y z) (b3 x y z) (k x y (z + 1)) (k x y z))))) := by
    unfold ts
    rw [s3_pl, s3_pl]
  rw [l, n3_ad, n3_ad]
  unfold n3
  rw [← q1, ← q2, ← q3, ← s3_pl, ← s3_pl]
  exact s3_cg K D _ _ (fun i hi j hj l hl => by
    rw [B_cd K e1 e2 e3 D i j l a1 b1 (fun x y z => k (x + 1) y z) k, B_cd K e1 e2 e3 D i j l a2 b2 (fun x y z => k x (y + 1) z) k,
      B_cd K e1 e2 e3 D i j l a3 b3 (fun x y z => k x y (z + 1)) k, s1 K e1 e2 e3 D k pk h1 i j l hi, s2 K e1 e2 e3 D k pk h2 i j l hj,
      s3' K e1 e2 e3 D k pk h3 i j l hl, cd_md, cd_md, cd_md]
    rfl)

variable (p1 : Pd K e1 e2 e3 D a1) (p2 : Pd K e1 e2 e3 D a2) (p3 : Pd K e1 e2 e3 D a3) (r1 : Pd K e1 e2 e3 D b1) (r2 : Pd K e1 e2 e3 D b2) (r3 : Pd K e1 e2 e3 D b3)

include pk h1 h2 h3 p1 p2 p3 r1 r2 r3 in
/-- **the form of the slice as a sum over the modes** -/
theorem slice : n3 K D (s3 K D (fun x y z => K.add (ts K a1 a2 a3 b1 b2 b3 k x y z) (K.add (cs K a1 a2 a3 x y z) (cs K b1 b2 b3 x y z)))) =
    s3 K D (fun i j l => Fm K (dd K D e1 i) (dd K D e2 j) (dd K D e3 l) (B K e1 e2 e3 D i j l a1) (B K e1 e2 e3 D i j l a2) (B K e1 e2 e3 D i j l a3)
      (B K e1 e2 e3 D i j l b1) (B K e1 e2 e3 D i j l b2) (B K e1 e2 e3 D i j l b3) (B K e1 e2 e3 D i j l k)) := by
  have x : n3 K D (s3 K D (cs K a1 a2 a3)) = _ := curl_cl K e1 e2 e3 D a1 a2 a3 p1 p2 p3 h1 h2 h3
  have y : n3 K D (s3 K D (cs K b1 b2 b3)) = _ := curl_cl K e1 e2 e3 D b1 b2 b3 r1 r2 r3 h1 h2 h3
  rw [s3_pl, s3_pl, n3_ad, n3_ad, time K e1 e2 e3 D a1 a2 a3 b1 b2 b3 k pk h1 h2 h3, x, y, ← s3_pl, ← s3_pl]
  rfl
end

end TwSlice
#print axioms TwSlice.cd_md
#print axioms TwSlice.md_l
#print axioms TwSlice.dv1
#print axioms TwSlice.ca6
#print axioms TwSlice.dv_d
#print axioms TwSlice.diag
#print axioms TwSlice.dvl
#print axioms TwSlice.ca_rs
#print axioms TwSlice.dec
#print axioms TwSlice.n3_ad
#print axioms TwSlice.time
#print axioms TwSlice.slice
