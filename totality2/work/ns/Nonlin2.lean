/-
  ns/Nonlin2.lean — T37 goal NS-CN1c-9d2 (the nonlinearity as a bilinear form): the Galerkin nonlinearity of
  ns/GalerkinQ is the diagonal nonlin R u = nonlin2 R u u of
    nonlin2 R u v k = −P_k Σ_{p + q = k} i (u_p · q) v_q,
  and nonlin2 is additive in its second argument (the first argument is the next piece). With it the dual
  coordinates of the midpoint field are quadratic forms in the coordinates c (ns/BdLip.quadF).
    cadd_comm4, csc_cadd, cmul_cadd       ℚ(i) laws used componentwise
    vneg_add, vcm_add, vadd_mid4, vz_add  the same on ℚ(i)³
    kdot_add, kvec_add, proj_add          the Leray projection is additive
    vsum_add, ite_add                     box sums and the truncation test
    nonlin_eq                             nonlin R u = nonlin2 R u u
    nonlin2_add2                          additivity in the second argument
  Lean 4 core plus ns/CNZero. Proofs by hand.
-/
import ns.CNZero

namespace Nonlin2
open LibRat LibRing GalerkinQ

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem cadd_comm4 (a b c d : Cx) : cadd (cadd a b) (cadd c d) = cadd (cadd a c) (cadd b d) := by
  have e1 : A (A a.re b.re) (A c.re d.re) = A (A a.re c.re) (A b.re d.re) := by lib_ring
  have e2 : A (A a.im b.im) (A c.im d.im) = A (A a.im c.im) (A b.im d.im) := by lib_ring
  show (⟨A (A a.re b.re) (A c.re d.re), A (A a.im b.im) (A c.im d.im)⟩ : Cx)
    = ⟨A (A a.re c.re) (A b.re d.re), A (A a.im c.im) (A b.im d.im)⟩
  rw [e1, e2]

theorem csc_cadd (q : Q) (a b : Cx) : csc q (cadd a b) = cadd (csc q a) (csc q b) := by
  have e1 : M q (A a.re b.re) = A (M q a.re) (M q b.re) := by lib_ring
  have e2 : M q (A a.im b.im) = A (M q a.im) (M q b.im) := by lib_ring
  show (⟨M q (A a.re b.re), M q (A a.im b.im)⟩ : Cx) = ⟨A (M q a.re) (M q b.re), A (M q a.im) (M q b.im)⟩
  rw [e1, e2]

theorem cmul_cadd (c a b : Cx) : cmul c (cadd a b) = cadd (cmul c a) (cmul c b) := by
  have e1 : A (M c.re (A a.re b.re)) (N (M c.im (A a.im b.im)))
      = A (A (M c.re a.re) (N (M c.im a.im))) (A (M c.re b.re) (N (M c.im b.im))) := by lib_ring
  have e2 : A (M c.re (A a.im b.im)) (M c.im (A a.re b.re))
      = A (A (M c.re a.im) (M c.im a.re)) (A (M c.re b.im) (M c.im b.re)) := by lib_ring
  show (⟨A (M c.re (A a.re b.re)) (N (M c.im (A a.im b.im))), A (M c.re (A a.im b.im)) (M c.im (A a.re b.re))⟩ : Cx)
    = ⟨A (A (M c.re a.re) (N (M c.im a.im))) (A (M c.re b.re) (N (M c.im b.im))),
       A (A (M c.re a.im) (M c.im a.re)) (A (M c.re b.im) (M c.im b.re))⟩
  rw [e1, e2]

theorem cz_add : cadd cz cz = cz := by
  have e : A ratR.zero ratR.zero = ratR.zero := by lib_ring
  show (⟨A ratR.zero ratR.zero, A ratR.zero ratR.zero⟩ : Cx) = ⟨ratR.zero, ratR.zero⟩
  rw [e]

theorem vneg_add (a b : V) : vneg (vadd a b) = vadd (vneg a) (vneg b) := by
  show (⟨csc (negQ oneQ) (cadd a.x b.x), csc (negQ oneQ) (cadd a.y b.y), csc (negQ oneQ) (cadd a.z b.z)⟩ : V)
    = ⟨cadd (csc (negQ oneQ) a.x) (csc (negQ oneQ) b.x), cadd (csc (negQ oneQ) a.y) (csc (negQ oneQ) b.y),
       cadd (csc (negQ oneQ) a.z) (csc (negQ oneQ) b.z)⟩
  rw [csc_cadd, csc_cadd, csc_cadd]

theorem vcm_add (c : Cx) (a b : V) : vcm c (vadd a b) = vadd (vcm c a) (vcm c b) := by
  show (⟨cmul c (cadd a.x b.x), cmul c (cadd a.y b.y), cmul c (cadd a.z b.z)⟩ : V)
    = ⟨cadd (cmul c a.x) (cmul c b.x), cadd (cmul c a.y) (cmul c b.y), cadd (cmul c a.z) (cmul c b.z)⟩
  rw [cmul_cadd, cmul_cadd, cmul_cadd]

theorem vadd_mid4 (a b c d : V) : vadd (vadd a b) (vadd c d) = vadd (vadd a c) (vadd b d) := by
  show (⟨cadd (cadd a.x b.x) (cadd c.x d.x), cadd (cadd a.y b.y) (cadd c.y d.y), cadd (cadd a.z b.z) (cadd c.z d.z)⟩ : V)
    = ⟨cadd (cadd a.x c.x) (cadd b.x d.x), cadd (cadd a.y c.y) (cadd b.y d.y), cadd (cadd a.z c.z) (cadd b.z d.z)⟩
  rw [cadd_comm4 a.x, cadd_comm4 a.y, cadd_comm4 a.z]

theorem vz_add : vadd vz vz = vz := by
  show (⟨cadd cz cz, cadd cz cz, cadd cz cz⟩ : V) = ⟨cz, cz, cz⟩
  rw [cz_add]

theorem kdot_add (k : K3) (a b : V) : kdot k (vadd a b) = cadd (kdot k a) (kdot k b) := by
  show cadd (cadd (csc (qI k.1) (cadd a.x b.x)) (csc (qI k.2.1) (cadd a.y b.y))) (csc (qI k.2.2) (cadd a.z b.z))
    = cadd (cadd (cadd (csc (qI k.1) a.x) (csc (qI k.2.1) a.y)) (csc (qI k.2.2) a.z))
        (cadd (cadd (csc (qI k.1) b.x) (csc (qI k.2.1) b.y)) (csc (qI k.2.2) b.z))
  rw [csc_cadd, csc_cadd, csc_cadd,
    cadd_comm4 (csc (qI k.1) a.x) (csc (qI k.1) b.x) (csc (qI k.2.1) a.y) (csc (qI k.2.1) b.y),
    cadd_comm4 (cadd (csc (qI k.1) a.x) (csc (qI k.2.1) a.y)) (cadd (csc (qI k.1) b.x) (csc (qI k.2.1) b.y))
      (csc (qI k.2.2) a.z) (csc (qI k.2.2) b.z)]

theorem kvec_add (k : K3) (c d : Cx) : kvec k (cadd c d) = vadd (kvec k c) (kvec k d) := by
  show (⟨csc (qI k.1) (cadd c d), csc (qI k.2.1) (cadd c d), csc (qI k.2.2) (cadd c d)⟩ : V)
    = ⟨cadd (csc (qI k.1) c) (csc (qI k.1) d), cadd (csc (qI k.2.1) c) (csc (qI k.2.1) d),
       cadd (csc (qI k.2.2) c) (csc (qI k.2.2) d)⟩
  rw [csc_cadd, csc_cadd, csc_cadd]

/-- **The Leray projection is additive.** -/
theorem proj_add (k : K3) (a b : V) : proj k (vadd a b) = vadd (proj k a) (proj k b) := by
  show vadd (vadd a b) (vneg (kvec k (csc (invQ (k2 k)) (kdot k (vadd a b)))))
    = vadd (vadd a (vneg (kvec k (csc (invQ (k2 k)) (kdot k a))))) (vadd b (vneg (kvec k (csc (invQ (k2 k)) (kdot k b)))))
  rw [kdot_add, csc_cadd, kvec_add, vneg_add, vadd_mid4]

theorem foldl_add (f g : K3 → V) : ∀ (l : List K3) (a b : V),
    l.foldl (fun s p => vadd s (vadd (f p) (g p))) (vadd a b)
      = vadd (l.foldl (fun s p => vadd s (f p)) a) (l.foldl (fun s p => vadd s (g p)) b)
  | [], _, _ => rfl
  | p :: l, a, b => by
    show l.foldl (fun s p => vadd s (vadd (f p) (g p))) (vadd (vadd a b) (vadd (f p) (g p)))
      = vadd (l.foldl (fun s p => vadd s (f p)) (vadd a (f p))) (l.foldl (fun s p => vadd s (g p)) (vadd b (g p)))
    rw [vadd_mid4]
    exact foldl_add f g l _ _

theorem vsum_add (l : List K3) (f g : K3 → V) :
    vsum l (fun p => vadd (f p) (g p)) = vadd (vsum l f) (vsum l g) := by
  show l.foldl (fun s p => vadd s (vadd (f p) (g p))) vz = vadd (l.foldl (fun s p => vadd s (f p)) vz)
    (l.foldl (fun s p => vadd s (g p)) vz)
  rw [← foldl_add f g l vz vz, vz_add]

theorem ite_add (b : Bool) (x y : V) :
    (if b = true then vadd x y else vz) = vadd (if b = true then x else vz) (if b = true then y else vz) := by
  cases b with
  | true => rfl
  | false => exact vz_add.symm

/-- The box sum Σ_{p + q = k} i (u_p · q) v_q. -/
def bsum (R : Nat) (u v : K3 → V) (k : K3) : V :=
  vsum (box R) (fun p => if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (u p))) (v (ksub k p)) else vz)

/-- The nonlinearity as a function of two fields. -/
def nonlin2 (R : Nat) (u v : K3 → V) (k : K3) : V := vneg (proj k (bsum R u v k))

theorem nonlin_eq (R : Nat) (u : K3 → V) (k : K3) : nonlin R u k = nonlin2 R u u k := rfl

theorem bsum_add2 (R : Nat) (u v w : K3 → V) (k : K3) :
    bsum R u (fun q => vadd (v q) (w q)) k = vadd (bsum R u v k) (bsum R u w k) := by
  show vsum (box R) (fun p => if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (u p)))
      (vadd (v (ksub k p)) (w (ksub k p))) else vz) = _
  have h : ∀ p, (if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (u p)))
      (vadd (v (ksub k p)) (w (ksub k p))) else vz)
      = vadd (if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (u p))) (v (ksub k p)) else vz)
          (if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (u p))) (w (ksub k p)) else vz) := by
    intro p
    rw [vcm_add]
    exact ite_add _ _ _
  exact (CNZero.foldl_congr _ _ h (box R) vz).trans (vsum_add (box R) _ _)

/-- **nonlin2 is additive in its second argument.** -/
theorem nonlin2_add2 (R : Nat) (u v w : K3 → V) (k : K3) :
    nonlin2 R u (fun q => vadd (v q) (w q)) k = vadd (nonlin2 R u v k) (nonlin2 R u w k) := by
  show vneg (proj k (bsum R u (fun q => vadd (v q) (w q)) k)) = vadd (vneg (proj k (bsum R u v k))) (vneg (proj k (bsum R u w k)))
  rw [bsum_add2, proj_add, vneg_add]

end Nonlin2

#print axioms Nonlin2.cadd_comm4
#print axioms Nonlin2.csc_cadd
#print axioms Nonlin2.cmul_cadd
#print axioms Nonlin2.cz_add
#print axioms Nonlin2.vneg_add
#print axioms Nonlin2.vcm_add
#print axioms Nonlin2.vadd_mid4
#print axioms Nonlin2.vz_add
#print axioms Nonlin2.kdot_add
#print axioms Nonlin2.kvec_add
#print axioms Nonlin2.proj_add
#print axioms Nonlin2.foldl_add
#print axioms Nonlin2.vsum_add
#print axioms Nonlin2.ite_add
#print axioms Nonlin2.bsum
#print axioms Nonlin2.nonlin2
#print axioms Nonlin2.nonlin_eq
#print axioms Nonlin2.bsum_add2
#print axioms Nonlin2.nonlin2_add2
