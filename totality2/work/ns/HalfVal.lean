/-
  ns/HalfVal.lean — T37 goal NS-CN1c-9e4j (3d) (the four terms of one mode): for the basis ns/HalfE.bE on h :: t,
  the first four terms of s(c) vanish at every k other than h and -h, and at h they are
    c0 e1 + c1 i e1 + c2 e2 + c3 i e2 = (c0 + i c1) e1 + (c2 + i c3) e2,
  so by ns/CrossGram.norm_cross their squared norm is |e1|^2 (c0^2 + c1^2) + |e2|^2 (c2^2 + c3^2); conjugation
  keeps the squared norm (the value at -h is the conjugate, ns/HalfE.hR_bE).
    lt4, wv_off, four_off      the terms vanish off h, -h
    wv_at, four_sum, four_at   the value at h
    norm_at                    its squared norm
    cnorm2_conj, vnorm2_conj   conjugation keeps squared norms
  Lean 4 core plus ns/HalfE, ns/CrossGram. Proofs by hand.
-/
import ns.HalfE
import ns.CrossGram

namespace HalfVal
open LibRat LibRing GalerkinQ DualSum CrossBasis HalfE

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem lt4 (n : Nat) (h : n + 4 < 4) : False :=
  Nat.not_succ_le_zero n (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
    (Nat.le_of_succ_le_succ h))))

theorem wv_off (h e : K3) (c : Cx) (k : K3) (p1 : ¬ k = h) (p2 : ¬ k = kneg h) : wv h e c k = vz := by
  unfold wv
  rw [ite_eq_right p1, ite_eq_right p2]

/-- **The four terms of the mode h vanish off h and -h.** -/
theorem four_off (h : K3) (t : List K3) (c : Nat → Q) (k : K3) (p1 : ¬ k = h) (p2 : ¬ k = kneg h) :
    sfield (bE (h :: t)) c 4 k = vz :=
  sfield_off (bE (h :: t)) c k 4 (fun i hi =>
    match i, hi with
    | 0, _ => wv_off h (HalfBasis.e1 h) c1 k p1 p2
    | 1, _ => wv_off h (HalfBasis.e1 h) ci k p1 p2
    | 2, _ => wv_off h (crossI h (HalfBasis.e1 h)) c1 k p1 p2
    | 3, _ => wv_off h (crossI h (HalfBasis.e1 h)) ci k p1 p2
    | n + 4, hn => (lt4 n hn).elim)

theorem wv_at (h e : K3) (c : Cx) : wv h e c h = kvec e c := by
  unfold wv
  rw [ite_eq_left (rfl : h = h)]

theorem four_sum (e f : K3) (c : Nat → Q) :
    vadd (vadd (vadd (vadd vz (vsc (c 0) (kvec e c1))) (vsc (c 1) (kvec e ci))) (vsc (c 2) (kvec f c1)))
      (vsc (c 3) (kvec f ci)) = vadd (kvec e ⟨c 0, c 1⟩) (kvec f ⟨c 2, c 3⟩) := by
  have er : ∀ u w a b p q : Q, A (A (A (A ratR.zero (M a (M u ratR.one))) (M b (M u ratR.zero))) (M p (M w ratR.one)))
      (M q (M w ratR.zero)) = A (M u a) (M w p) := fun u w a b p q => by lib_ring
  have ei : ∀ u w a b p q : Q, A (A (A (A ratR.zero (M a (M u ratR.zero))) (M b (M u ratR.one))) (M p (M w ratR.zero)))
      (M q (M w ratR.one)) = A (M u b) (M w q) := fun u w a b p q => by lib_ring
  show (⟨⟨(A (A (A (A ratR.zero (M (c 0) (M (qI e.1) ratR.one))) (M (c 1) (M (qI e.1) ratR.zero))) (M (c 2) (M (qI f.1) ratR.one))) (M (c 3) (M (qI f.1) ratR.zero))), (A (A (A (A ratR.zero (M (c 0) (M (qI e.1) ratR.zero))) (M (c 1) (M (qI e.1) ratR.one))) (M (c 2) (M (qI f.1) ratR.zero))) (M (c 3) (M (qI f.1) ratR.one)))⟩, ⟨(A (A (A (A ratR.zero (M (c 0) (M (qI e.2.1) ratR.one))) (M (c 1) (M (qI e.2.1) ratR.zero))) (M (c 2) (M (qI f.2.1) ratR.one))) (M (c 3) (M (qI f.2.1) ratR.zero))), (A (A (A (A ratR.zero (M (c 0) (M (qI e.2.1) ratR.zero))) (M (c 1) (M (qI e.2.1) ratR.one))) (M (c 2) (M (qI f.2.1) ratR.zero))) (M (c 3) (M (qI f.2.1) ratR.one)))⟩, ⟨(A (A (A (A ratR.zero (M (c 0) (M (qI e.2.2) ratR.one))) (M (c 1) (M (qI e.2.2) ratR.zero))) (M (c 2) (M (qI f.2.2) ratR.one))) (M (c 3) (M (qI f.2.2) ratR.zero))), (A (A (A (A ratR.zero (M (c 0) (M (qI e.2.2) ratR.zero))) (M (c 1) (M (qI e.2.2) ratR.one))) (M (c 2) (M (qI f.2.2) ratR.zero))) (M (c 3) (M (qI f.2.2) ratR.one)))⟩⟩ : V)
      = ⟨⟨A (M (qI e.1) (c 0)) (M (qI f.1) (c 2)), A (M (qI e.1) (c 1)) (M (qI f.1) (c 3))⟩, ⟨A (M (qI e.2.1) (c 0)) (M (qI f.2.1) (c 2)), A (M (qI e.2.1) (c 1)) (M (qI f.2.1) (c 3))⟩, ⟨A (M (qI e.2.2) (c 0)) (M (qI f.2.2) (c 2)), A (M (qI e.2.2) (c 1)) (M (qI f.2.2) (c 3))⟩⟩
  rw [er, ei, er, ei, er, ei]

/-- **The four terms of the mode h at h.** -/
theorem four_at (h : K3) (t : List K3) (c : Nat → Q) :
    sfield (bE (h :: t)) c 4 h
      = vadd (kvec (HalfBasis.e1 h) ⟨c 0, c 1⟩) (kvec (crossI h (HalfBasis.e1 h)) ⟨c 2, c 3⟩) := by
  show vadd (vadd (vadd (vadd vz (vsc (c 0) (wv h (HalfBasis.e1 h) c1 h))) (vsc (c 1) (wv h (HalfBasis.e1 h) ci h)))
      (vsc (c 2) (wv h (crossI h (HalfBasis.e1 h)) c1 h))) (vsc (c 3) (wv h (crossI h (HalfBasis.e1 h)) ci h)) = _
  rw [wv_at, wv_at, wv_at, wv_at]
  exact four_sum _ _ c

/-- **Squared norm of the four terms at h.** -/
theorem norm_at (h : K3) (t : List K3) (c : Nat → Q) :
    vnorm2 (sfield (bE (h :: t)) c 4 h)
      = A (M (qI (dot3 (HalfBasis.e1 h) (HalfBasis.e1 h))) (A (M (c 0) (c 0)) (M (c 1) (c 1))))
        (M (qI (dot3 (crossI h (HalfBasis.e1 h)) (crossI h (HalfBasis.e1 h)))) (A (M (c 2) (c 2)) (M (c 3) (c 3)))) := by
  rw [four_at]
  exact CrossGram.norm_cross h (HalfBasis.auxA h) ⟨c 0, c 1⟩ ⟨c 2, c 3⟩

theorem cnorm2_conj (a : Cx) : cnorm2 (conj a) = cnorm2 a := by
  show A (M a.re a.re) (M (N a.im) (N a.im)) = A (M a.re a.re) (M a.im a.im)
  lib_ring

theorem vnorm2_conj (v : V) : vnorm2 (vconj v) = vnorm2 v := by
  show A (A (cnorm2 (conj v.x)) (cnorm2 (conj v.y))) (cnorm2 (conj v.z)) = A (A (cnorm2 v.x) (cnorm2 v.y)) (cnorm2 v.z)
  rw [cnorm2_conj, cnorm2_conj, cnorm2_conj]

end HalfVal

#print axioms HalfVal.lt4
#print axioms HalfVal.wv_off
#print axioms HalfVal.four_off
#print axioms HalfVal.wv_at
#print axioms HalfVal.four_sum
#print axioms HalfVal.four_at
#print axioms HalfVal.norm_at
#print axioms HalfVal.cnorm2_conj
#print axioms HalfVal.vnorm2_conj
