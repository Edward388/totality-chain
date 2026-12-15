/-
  ns/DualWv.lean — T37 goal NS-CN1c-9e4j (3i2) (the dual coordinate of one basis field): for a real field m
  (m(-k) = conj m(k)) and a box mode h with h different from -h, the field wv h e c of ns/HalfE (c e at h,
  conj(c) e at -h, 0 elsewhere) has dual coordinate on the box
      sum_{k in box R} m(k) . wv h e c (k) = 2 (m(h) . c e).
    vdot_vz          m . 0 = 0
    vdot_conj_kvec   conj(u) . conj(c) e = u . c e
    wv_at', wv_neg, wv_off'   the values of wv h e c
    dual_wv          the statement
  Lean 4 core plus ns/SumTwo. Proofs by hand.
-/
import ns.SumTwo

namespace DualWv
open LibRat LibRing GalerkinQ FlatV TriZero HalfE BoxGood SumTwo

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem vdot_vz (a : V) : vdot a vz = ratR.zero := by
  show A (A (A (A (A (M a.x.re ratR.zero) (M a.x.im ratR.zero)) (M a.y.re ratR.zero)) (M a.y.im ratR.zero))
    (M a.z.re ratR.zero)) (M a.z.im ratR.zero) = ratR.zero
  lib_ring

theorem vdot_conj_kvec (u : V) (e : K3) (c : Cx) : vdot (vconj u) (kvec e (conj c)) = vdot u (kvec e c) := by
  show A (A (A (A (A (M u.x.re (M (qI e.1) c.re)) (M (N u.x.im) (M (qI e.1) (N c.im))))
      (M u.y.re (M (qI e.2.1) c.re))) (M (N u.y.im) (M (qI e.2.1) (N c.im))))
      (M u.z.re (M (qI e.2.2) c.re))) (M (N u.z.im) (M (qI e.2.2) (N c.im)))
    = A (A (A (A (A (M u.x.re (M (qI e.1) c.re)) (M u.x.im (M (qI e.1) c.im)))
      (M u.y.re (M (qI e.2.1) c.re))) (M u.y.im (M (qI e.2.1) c.im)))
      (M u.z.re (M (qI e.2.2) c.re))) (M u.z.im (M (qI e.2.2) c.im))
  lib_ring

theorem wv_at' (h e : K3) (c : Cx) : wv h e c h = kvec e c := by
  unfold wv
  exact FlatU.ite_t _ _ rfl

theorem wv_neg (h e : K3) (c : Cx) (hn : ¬ kneg h = h) : wv h e c (kneg h) = kvec e (conj c) := by
  unfold wv
  rw [FlatU.ite_f _ _ hn]
  exact FlatU.ite_t _ _ rfl

theorem wv_off' (h e : K3) (c : Cx) (k : K3) (p1 : ¬ k = h) (p2 : ¬ k = kneg h) : wv h e c k = vz := by
  unfold wv
  rw [FlatU.ite_f _ _ p1]
  exact FlatU.ite_f _ _ p2

/-- **The dual coordinate of one basis field is twice m(h) . c e.** -/
theorem dual_wv (R : Nat) (m : K3 → V) (hreal : ∀ k, vconj (m k) = m (kneg k)) (h : K3)
    (hb : inBox R h = true) (hne : ¬ h = kneg h) (e : K3) (c : Cx) :
    lsumK (fun k => vdot (m k) (wv h e c k)) (box R) = A (vdot (m h) (kvec e c)) (vdot (m h) (kvec e c)) := by
  have hb' : inBox R (kneg h) = true := (nbox R h).trans hb
  rw [sum_two_box R _ h (kneg h) hne (fun k p1 p2 => by
      show vdot (m k) (wv h e c k) = ratR.zero
      rw [wv_off' h e c k p1 p2]
      exact vdot_vz (m k)) hb hb']
  show A (vdot (m h) (wv h e c h)) (vdot (m (kneg h)) (wv h e c (kneg h)))
    = A (vdot (m h) (kvec e c)) (vdot (m h) (kvec e c))
  rw [wv_at', wv_neg h e c (fun t => hne t.symm), ← hreal h, vdot_conj_kvec]

end DualWv

#print axioms DualWv.vdot_vz
#print axioms DualWv.vdot_conj_kvec
#print axioms DualWv.wv_at'
#print axioms DualWv.wv_neg
#print axioms DualWv.wv_off'
#print axioms DualWv.dual_wv
