/-
  ns/Nonlin2S.lean — T37 goal NS-CN1c-9d2 (nonlin2 is bilinear): ns/Nonlin2.nonlin2 is additive in its first
  argument and commutes with rational scalars in both arguments, so
    nonlin2 R (Σ c_i E_i) (Σ c_j E_j) = Σ_i Σ_j c_i c_j nonlin2 R E_i E_j
  follows by induction on the sums (next piece).
    csc_csc, cmul_csc, csc_cmul_l, cI_cadd, cI_csc, cmul_cadd_l   ℚ(i) laws
    vsc_add, vsc_vsc, vcm_vsc, vcm_csc, vcm_cadd, vz_sc           the same on ℚ(i)³
    kdot_sc, kvec_sc, proj_sc, vneg_sc                            the projection commutes with scalars
    vsum_sc, ite_sc, ite_add'                                     box sums
    nonlin2_sc2, nonlin2_add1, nonlin2_sc1                        the statements
  Lean 4 core plus ns/Nonlin2. Proofs by hand.
-/
import ns.Nonlin2

namespace Nonlin2S
open LibRat LibRing GalerkinQ Nonlin2

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem csc_csc (r s : Q) (a : Cx) : csc r (csc s a) = csc (M r s) a := by
  have e1 : M r (M s a.re) = M (M r s) a.re := by lib_ring
  have e2 : M r (M s a.im) = M (M r s) a.im := by lib_ring
  show (⟨M r (M s a.re), M r (M s a.im)⟩ : Cx) = ⟨M (M r s) a.re, M (M r s) a.im⟩
  rw [e1, e2]

theorem csc_comm (r s : Q) (a : Cx) : csc r (csc s a) = csc s (csc r a) := by
  rw [csc_csc, csc_csc]
  have e : M r s = M s r := by lib_ring
  rw [e]

theorem cmul_csc (c : Cx) (r : Q) (a : Cx) : cmul c (csc r a) = csc r (cmul c a) := by
  have e1 : A (M c.re (M r a.re)) (N (M c.im (M r a.im))) = M r (A (M c.re a.re) (N (M c.im a.im))) := by lib_ring
  have e2 : A (M c.re (M r a.im)) (M c.im (M r a.re)) = M r (A (M c.re a.im) (M c.im a.re)) := by lib_ring
  show (⟨A (M c.re (M r a.re)) (N (M c.im (M r a.im))), A (M c.re (M r a.im)) (M c.im (M r a.re))⟩ : Cx)
    = ⟨M r (A (M c.re a.re) (N (M c.im a.im))), M r (A (M c.re a.im) (M c.im a.re))⟩
  rw [e1, e2]

theorem csc_cmul_l (r : Q) (c a : Cx) : cmul (csc r c) a = csc r (cmul c a) := by
  have e1 : A (M (M r c.re) a.re) (N (M (M r c.im) a.im)) = M r (A (M c.re a.re) (N (M c.im a.im))) := by lib_ring
  have e2 : A (M (M r c.re) a.im) (M (M r c.im) a.re) = M r (A (M c.re a.im) (M c.im a.re)) := by lib_ring
  show (⟨A (M (M r c.re) a.re) (N (M (M r c.im) a.im)), A (M (M r c.re) a.im) (M (M r c.im) a.re)⟩ : Cx)
    = ⟨M r (A (M c.re a.re) (N (M c.im a.im))), M r (A (M c.re a.im) (M c.im a.re))⟩
  rw [e1, e2]

theorem cmul_cadd_l (c d a : Cx) : cmul (cadd c d) a = cadd (cmul c a) (cmul d a) := by
  have e1 : A (M (A c.re d.re) a.re) (N (M (A c.im d.im) a.im))
      = A (A (M c.re a.re) (N (M c.im a.im))) (A (M d.re a.re) (N (M d.im a.im))) := by lib_ring
  have e2 : A (M (A c.re d.re) a.im) (M (A c.im d.im) a.re)
      = A (A (M c.re a.im) (M c.im a.re)) (A (M d.re a.im) (M d.im a.re)) := by lib_ring
  show (⟨A (M (A c.re d.re) a.re) (N (M (A c.im d.im) a.im)), A (M (A c.re d.re) a.im) (M (A c.im d.im) a.re)⟩ : Cx)
    = ⟨A (A (M c.re a.re) (N (M c.im a.im))) (A (M d.re a.re) (N (M d.im a.im))),
       A (A (M c.re a.im) (M c.im a.re)) (A (M d.re a.im) (M d.im a.re))⟩
  rw [e1, e2]

theorem cI_cadd (a b : Cx) : cI (cadd a b) = cadd (cI a) (cI b) := by
  have e1 : N (A a.im b.im) = A (N a.im) (N b.im) := by lib_ring
  show (⟨N (A a.im b.im), A a.re b.re⟩ : Cx) = ⟨A (N a.im) (N b.im), A a.re b.re⟩
  rw [e1]

theorem cI_csc (r : Q) (a : Cx) : cI (csc r a) = csc r (cI a) := by
  have e1 : N (M r a.im) = M r (N a.im) := by lib_ring
  show (⟨N (M r a.im), M r a.re⟩ : Cx) = ⟨M r (N a.im), M r a.re⟩
  rw [e1]

theorem vneg_sc (r : Q) (a : V) : vneg (vsc r a) = vsc r (vneg a) := by
  show (⟨csc (negQ oneQ) (csc r a.x), csc (negQ oneQ) (csc r a.y), csc (negQ oneQ) (csc r a.z)⟩ : V)
    = ⟨csc r (csc (negQ oneQ) a.x), csc r (csc (negQ oneQ) a.y), csc r (csc (negQ oneQ) a.z)⟩
  rw [csc_comm (negQ oneQ) r a.x, csc_comm (negQ oneQ) r a.y, csc_comm (negQ oneQ) r a.z]

theorem vsc_add (r : Q) (a b : V) : vsc r (vadd a b) = vadd (vsc r a) (vsc r b) := by
  show (⟨csc r (cadd a.x b.x), csc r (cadd a.y b.y), csc r (cadd a.z b.z)⟩ : V)
    = ⟨cadd (csc r a.x) (csc r b.x), cadd (csc r a.y) (csc r b.y), cadd (csc r a.z) (csc r b.z)⟩
  rw [csc_cadd, csc_cadd, csc_cadd]

theorem vcm_vsc (c : Cx) (r : Q) (a : V) : vcm c (vsc r a) = vsc r (vcm c a) := by
  show (⟨cmul c (csc r a.x), cmul c (csc r a.y), cmul c (csc r a.z)⟩ : V)
    = ⟨csc r (cmul c a.x), csc r (cmul c a.y), csc r (cmul c a.z)⟩
  rw [cmul_csc, cmul_csc, cmul_csc]

theorem vcm_csc (r : Q) (c : Cx) (a : V) : vcm (csc r c) a = vsc r (vcm c a) := by
  show (⟨cmul (csc r c) a.x, cmul (csc r c) a.y, cmul (csc r c) a.z⟩ : V)
    = ⟨csc r (cmul c a.x), csc r (cmul c a.y), csc r (cmul c a.z)⟩
  rw [csc_cmul_l, csc_cmul_l, csc_cmul_l]

theorem vcm_cadd (c d : Cx) (a : V) : vcm (cadd c d) a = vadd (vcm c a) (vcm d a) := by
  show (⟨cmul (cadd c d) a.x, cmul (cadd c d) a.y, cmul (cadd c d) a.z⟩ : V)
    = ⟨cadd (cmul c a.x) (cmul d a.x), cadd (cmul c a.y) (cmul d a.y), cadd (cmul c a.z) (cmul d a.z)⟩
  rw [cmul_cadd_l, cmul_cadd_l, cmul_cadd_l]

theorem vz_sc (r : Q) : vsc r vz = vz := by
  have e : M r ratR.zero = ratR.zero := by lib_ring
  show (⟨⟨M r ratR.zero, M r ratR.zero⟩, ⟨M r ratR.zero, M r ratR.zero⟩, ⟨M r ratR.zero, M r ratR.zero⟩⟩ : V)
    = ⟨⟨ratR.zero, ratR.zero⟩, ⟨ratR.zero, ratR.zero⟩, ⟨ratR.zero, ratR.zero⟩⟩
  rw [e]

theorem kdot_sc (k : K3) (r : Q) (a : V) : kdot k (vsc r a) = csc r (kdot k a) := by
  show cadd (cadd (csc (qI k.1) (csc r a.x)) (csc (qI k.2.1) (csc r a.y))) (csc (qI k.2.2) (csc r a.z))
    = csc r (cadd (cadd (csc (qI k.1) a.x) (csc (qI k.2.1) a.y)) (csc (qI k.2.2) a.z))
  rw [csc_cadd, csc_cadd, csc_comm (qI k.1) r, csc_comm (qI k.2.1) r, csc_comm (qI k.2.2) r]

theorem kvec_sc (k : K3) (r : Q) (c : Cx) : kvec k (csc r c) = vsc r (kvec k c) := by
  show (⟨csc (qI k.1) (csc r c), csc (qI k.2.1) (csc r c), csc (qI k.2.2) (csc r c)⟩ : V)
    = ⟨csc r (csc (qI k.1) c), csc r (csc (qI k.2.1) c), csc r (csc (qI k.2.2) c)⟩
  rw [csc_comm (qI k.1) r, csc_comm (qI k.2.1) r, csc_comm (qI k.2.2) r]

/-- **The Leray projection commutes with rational scalars.** -/
theorem proj_sc (k : K3) (r : Q) (a : V) : proj k (vsc r a) = vsc r (proj k a) := by
  show vadd (vsc r a) (vneg (kvec k (csc (invQ (k2 k)) (kdot k (vsc r a)))))
    = vsc r (vadd a (vneg (kvec k (csc (invQ (k2 k)) (kdot k a)))))
  rw [kdot_sc, csc_comm (invQ (k2 k)) r, kvec_sc, vneg_sc, vsc_add]

theorem foldl_sc (r : Q) (f : K3 → V) : ∀ (l : List K3) (a : V),
    l.foldl (fun s p => vadd s (vsc r (f p))) (vsc r a) = vsc r (l.foldl (fun s p => vadd s (f p)) a)
  | [], _ => rfl
  | p :: l, a => by
    show l.foldl (fun s p => vadd s (vsc r (f p))) (vadd (vsc r a) (vsc r (f p)))
      = vsc r (l.foldl (fun s p => vadd s (f p)) (vadd a (f p)))
    rw [← vsc_add]
    exact foldl_sc r f l _

theorem vsum_sc (l : List K3) (r : Q) (f : K3 → V) : vsum l (fun p => vsc r (f p)) = vsc r (vsum l f) := by
  show l.foldl (fun s p => vadd s (vsc r (f p))) vz = vsc r (l.foldl (fun s p => vadd s (f p)) vz)
  rw [← foldl_sc r f l vz, vz_sc]

theorem ite_sc (b : Bool) (r : Q) (x : V) :
    (if b = true then vsc r x else vz) = vsc r (if b = true then x else vz) := by
  cases b with
  | true => rfl
  | false => exact (vz_sc r).symm

/-- **Scalars in the second argument.** -/
theorem nonlin2_sc2 (R : Nat) (u v : K3 → V) (r : Q) (k : K3) :
    nonlin2 R u (fun q => vsc r (v q)) k = vsc r (nonlin2 R u v k) := by
  have h : ∀ p, (if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (u p))) (vsc r (v (ksub k p))) else vz)
      = vsc r (if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (u p))) (v (ksub k p)) else vz) := by
    intro p
    rw [vcm_vsc]
    exact ite_sc _ _ _
  have hb : bsum R u (fun q => vsc r (v q)) k = vsc r (bsum R u v k) :=
    (CNZero.foldl_congr _ _ h (box R) vz).trans (vsum_sc (box R) r _)
  show vneg (proj k (bsum R u (fun q => vsc r (v q)) k)) = vsc r (vneg (proj k (bsum R u v k)))
  rw [hb, proj_sc, vneg_sc]

/-- **Additivity in the first argument.** -/
theorem nonlin2_add1 (R : Nat) (u w v : K3 → V) (k : K3) :
    nonlin2 R (fun q => vadd (u q) (w q)) v k = vadd (nonlin2 R u v k) (nonlin2 R w v k) := by
  have h : ∀ p, (if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (vadd (u p) (w p)))) (v (ksub k p)) else vz)
      = vadd (if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (u p))) (v (ksub k p)) else vz)
          (if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (w p))) (v (ksub k p)) else vz) := by
    intro p
    rw [kdot_add, cI_cadd, vcm_cadd]
    exact ite_add _ _ _
  have hb : bsum R (fun q => vadd (u q) (w q)) v k = vadd (bsum R u v k) (bsum R w v k) :=
    (CNZero.foldl_congr _ _ h (box R) vz).trans (vsum_add (box R) _ _)
  show vneg (proj k (bsum R (fun q => vadd (u q) (w q)) v k)) = vadd (vneg (proj k (bsum R u v k))) (vneg (proj k (bsum R w v k)))
  rw [hb, proj_add, vneg_add]

/-- **Scalars in the first argument.** -/
theorem nonlin2_sc1 (R : Nat) (u v : K3 → V) (r : Q) (k : K3) :
    nonlin2 R (fun q => vsc r (u q)) v k = vsc r (nonlin2 R u v k) := by
  have h : ∀ p, (if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (vsc r (u p)))) (v (ksub k p)) else vz)
      = vsc r (if inBox R (ksub k p) then vcm (cI (kdot (ksub k p) (u p))) (v (ksub k p)) else vz) := by
    intro p
    rw [kdot_sc, cI_csc, vcm_csc]
    exact ite_sc _ _ _
  have hb : bsum R (fun q => vsc r (u q)) v k = vsc r (bsum R u v k) :=
    (CNZero.foldl_congr _ _ h (box R) vz).trans (vsum_sc (box R) r _)
  show vneg (proj k (bsum R (fun q => vsc r (u q)) v k)) = vsc r (vneg (proj k (bsum R u v k)))
  rw [hb, proj_sc, vneg_sc]

end Nonlin2S

#print axioms Nonlin2S.csc_csc
#print axioms Nonlin2S.csc_comm
#print axioms Nonlin2S.cmul_csc
#print axioms Nonlin2S.csc_cmul_l
#print axioms Nonlin2S.cmul_cadd_l
#print axioms Nonlin2S.cI_cadd
#print axioms Nonlin2S.cI_csc
#print axioms Nonlin2S.vneg_sc
#print axioms Nonlin2S.vsc_add
#print axioms Nonlin2S.vcm_vsc
#print axioms Nonlin2S.vcm_csc
#print axioms Nonlin2S.vcm_cadd
#print axioms Nonlin2S.vz_sc
#print axioms Nonlin2S.kdot_sc
#print axioms Nonlin2S.kvec_sc
#print axioms Nonlin2S.proj_sc
#print axioms Nonlin2S.foldl_sc
#print axioms Nonlin2S.vsum_sc
#print axioms Nonlin2S.ite_sc
#print axioms Nonlin2S.nonlin2_sc2
#print axioms Nonlin2S.nonlin2_add1
#print axioms Nonlin2S.nonlin2_sc1
