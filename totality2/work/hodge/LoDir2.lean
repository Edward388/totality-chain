/-
  hodge/LoDir2.lean — HODGE goal HC-T1c-e4d (onto, lower case, direction in the first octant): for u = p + iq with
  0 ≤ q ≤ p and |3t| ≤ 1, the unit direction d = r̄·d(t), r̄ = (12 − 5i)/13, d(t) of hodge/CircIota, has
    nd d = 1,   Re(u d) ≥ 0,   13 (1 + t²) Im(u d) = wq(a, b, t)     (a = 12p + 5q, b = 5p − 12q)
  so the CircDir bisection on [−1/3, 1/3] for (a, b) (bracket ends from LoDir1.wq_lo, wq_hi) controls Im(u d) while
  Re(u d) stays nonnegative (LoDir1.base_rho, oct_cone).
    nn_inv            x ≥ 0 ⇒ 1/x ≥ 0
    gm, cj            product and conjugate of Gaussian rationals; rho_gm, iota_gm, nd_gm, rho_cj, iota_cj, nd_cj
    rho_dir           (1 + t²) Re(u d(t)) = u₁(1 − t²) − u₂·2t
    rb, nd_rb         r̄ and |r̄|² = 1
    oct_dir           the three facts above
  Lean 4 core plus hodge/CircIota, hodge/LoDir1, lib/RatField. Proofs by hand.
-/
import hodge.CircIota
import hodge.LoDir1

namespace LoDir2
open Open.HodgeF LibRat Open.RQ P1OctBox CircDir LoWedge CircIota LoDir1 LibRing DetChain

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "q2" => ratR.add ratR.one ratR.one

/-- **The inverse of a nonnegative rational is nonnegative.** -/
theorem nn_inv (x : Q) (h : ratPos.nn x) : ratPos.nn (invQ x) := by
  match x, h with
  | ⟨.ofNat 0, _, _, _⟩, _ => exact ⟨0, rfl⟩
  | ⟨.ofNat (a + 1), d, _, _⟩, _ => exact nn_normQ (Nat.succ_le_succ (Nat.zero_le a)) ⟨d, rfl⟩
  | ⟨.negSucc _, _, _, _⟩, ⟨_, hk⟩ => exact Int.noConfusion hk

/-- Product of Gaussian rationals. -/
def gm (e d : GQ) : GQ := (A (M e.1 d.1) (N (M e.2 d.2)), A (M e.1 d.2) (M e.2 d.1))

/-- Conjugate. -/
def cj (d : GQ) : GQ := (d.1, N d.2)

theorem rho_gm (u e d : GQ) : rho u (gm e d) = rho (gm u e) d := by
  show A (M u.1 (A (M e.1 d.1) (N (M e.2 d.2)))) (N (M u.2 (A (M e.1 d.2) (M e.2 d.1))))
    = A (M (A (M u.1 e.1) (N (M u.2 e.2))) d.1) (N (M (A (M u.1 e.2) (M u.2 e.1)) d.2))
  lib_ring

theorem iota_gm (u e d : GQ) : iota u (gm e d) = iota (gm u e) d := by
  show A (M u.1 (A (M e.1 d.2) (M e.2 d.1))) (M u.2 (A (M e.1 d.1) (N (M e.2 d.2))))
    = A (M (A (M u.1 e.1) (N (M u.2 e.2))) d.2) (M (A (M u.1 e.2) (M u.2 e.1)) d.1)
  lib_ring

theorem nd_gm (e d : GQ) : nd (gm e d) = M (nd e) (nd d) := by
  show A (M (A (M e.1 d.1) (N (M e.2 d.2))) (A (M e.1 d.1) (N (M e.2 d.2))))
      (M (A (M e.1 d.2) (M e.2 d.1)) (A (M e.1 d.2) (M e.2 d.1)))
    = M (A (M e.1 e.1) (M e.2 e.2)) (A (M d.1 d.1) (M d.2 d.2))
  lib_ring

theorem rho_cj (u d : GQ) : rho u (cj d) = rho (cj u) d := by
  show A (M u.1 d.1) (N (M u.2 (N d.2))) = A (M u.1 d.1) (N (M (N u.2) d.2))
  lib_ring

theorem iota_cj (u d : GQ) : iota u (cj d) = N (iota (cj u) d) := by
  show A (M u.1 (N d.2)) (M u.2 d.1) = N (A (M u.1 d.2) (M (N u.2) d.1))
  lib_ring

theorem nd_cj (d : GQ) : nd (cj d) = nd d := by
  show A (M d.1 d.1) (M (N d.2) (N d.2)) = A (M d.1 d.1) (M d.2 d.2)
  lib_ring

/-- **(1 + t²) Re(u d(t)).** -/
theorem rho_dir (u : GQ) (t : Q) :
    M (wt t) (rho u (dir t)) = A (M u.1 (A ratR.one (N (M t t)))) (N (M u.2 (M q2 t))) := by
  show M (wt t) (A (M u.1 (M (A ratR.one (N (M t t))) (invQ (wt t)))) (N (M u.2 (M (M q2 t) (invQ (wt t))))))
      = A (M u.1 (A ratR.one (N (M t t)))) (N (M u.2 (M q2 t)))
  have h := wt_inv t
  generalize invQ (wt t) = v at h ⊢
  calc M (wt t) (A (M u.1 (M (A ratR.one (N (M t t))) v)) (N (M u.2 (M (M q2 t) v))))
      = M (M (wt t) v) (A (M u.1 (A ratR.one (N (M t t)))) (N (M u.2 (M q2 t)))) := by lib_ring
    _ = A (M u.1 (A ratR.one (N (M t t)))) (N (M u.2 (M q2 t))) := by rw [h]; lib_ring

/-- 1/13. -/
def i13 : Q := normQ 1 13 (Nat.succ_le_succ (Nat.zero_le 12))

theorem inv13 : M (castN ratR 13) i13 = ratR.one := rfl

theorem i13_nn : ratPos.nn i13 := ⟨1, rfl⟩

/-- r̄ = (12 − 5i)/13. -/
def rb : GQ := (M (castN ratR 12) i13, N (M (castN ratR 5) i13))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 12² + 5² = 13², over any commutative ring. -/
theorem nd_rb_g {R : Type} (K : CRing R) (c : R) :
    K.add (K.mul (K.mul (castN K 12) c) (K.mul (castN K 12) c)) (K.mul (K.neg (K.mul (castN K 5) c)) (K.neg (K.mul (castN K 5) c)))
      = K.mul (K.mul (castN K 13) c) (K.mul (castN K 13) c) := by
  lib_ring

theorem nd_rb : nd rb = ratR.one := by
  show A (M (M (castN ratR 12) i13) (M (castN ratR 12) i13)) (M (N (M (castN ratR 5) i13)) (N (M (castN ratR 5) i13)))
    = ratR.one
  have e := nd_rb_g ratR i13
  rw [e, inv13]
  lib_ring

theorem gm_rb (p q : Q) : gm (p, q) rb = (M i13 (A (M (castN ratR 12) p) (M (castN ratR 5) q)),
    M i13 (A (M (castN ratR 12) q) (N (M (castN ratR 5) p)))) := by
  show (A (M p (M (castN ratR 12) i13)) (N (M q (N (M (castN ratR 5) i13)))),
      A (M p (N (M (castN ratR 5) i13))) (M q (M (castN ratR 12) i13))) = _
  have e1 : A (M p (M (castN ratR 12) i13)) (N (M q (N (M (castN ratR 5) i13))))
      = M i13 (A (M (castN ratR 12) p) (M (castN ratR 5) q)) := by
    generalize i13 = c
    lib_ring
  have e2 : A (M p (N (M (castN ratR 5) i13))) (M q (M (castN ratR 12) i13))
      = M i13 (A (M (castN ratR 12) q) (N (M (castN ratR 5) p))) := by
    generalize i13 = c
    lib_ring
  rw [e1, e2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The wedge identity behind oct_dir, over any commutative ring. -/
theorem wq13_g {R : Type} (K : CRing R) (p q t c : R) :
    K.mul (castN K 13) (K.add (K.mul (K.mul c (K.add (K.mul (castN K 12) p) (K.mul (castN K 5) q))) (K.mul (K.add K.one K.one) t))
        (K.neg (K.mul (K.neg (K.mul c (K.add (K.mul (castN K 12) q) (K.neg (K.mul (castN K 5) p))))) (K.add K.one (K.neg (K.mul t t))))))
      = K.mul (K.mul (castN K 13) c) (K.add (K.mul (K.add (K.mul (castN K 12) p) (K.mul (castN K 5) q)) (K.mul (K.add K.one K.one) t))
          (K.neg (K.mul (K.add (K.mul (castN K 5) p) (K.neg (K.mul (castN K 12) q))) (K.add K.one (K.neg (K.mul t t)))))) := by
  lib_ring

/-- **The direction in the first octant.** -/
theorem oct_dir (p q t : Q) (hq : ratPos.nn q) (hpq : ratPos.nn (A p (N q)))
    (h1 : ratPos.nn (A ratR.one (N (M (castN ratR 3) t)))) (h2 : ratPos.nn (A ratR.one (M (castN ratR 3) t))) :
    nd (gm rb (dir t)) = ratR.one
    ∧ ratPos.nn (rho (p, q) (gm rb (dir t)))
    ∧ M (M (castN ratR 13) (wt t)) (iota (p, q) (gm rb (dir t)))
        = wq (A (M (castN ratR 12) p) (M (castN ratR 5) q)) (A (M (castN ratR 5) p) (N (M (castN ratR 12) q))) t := by
  refine ⟨?_, ?_, ?_⟩
  · rw [nd_gm, nd_rb, nd_dir]
    lib_ring
  · rw [rho_gm, gm_rb]
    have hc := oct_cone p q hq hpq
    have hb := base_rho (A (M (castN ratR 12) p) (M (castN ratR 5) q)) (A (M (castN ratR 5) p) (N (M (castN ratR 12) q))) t
      hc.1 hc.2 h1 h2
    have hw : ratPos.nn (wt t) := ratPos.nn_add _ _ LoDir1.one_nn (ratPos.nn_sq t)
    have e : rho (M i13 (A (M (castN ratR 12) p) (M (castN ratR 5) q)), M i13 (A (M (castN ratR 12) q) (N (M (castN ratR 5) p)))) (dir t)
        = M (invQ (wt t)) (M i13 (A (M (A (M (castN ratR 12) p) (M (castN ratR 5) q)) (A ratR.one (N (M t t))))
            (M (A (M (castN ratR 5) p) (N (M (castN ratR 12) q))) (M (castN ratR 2) t)))) := by
      have r := rho_dir (M i13 (A (M (castN ratR 12) p) (M (castN ratR 5) q)), M i13 (A (M (castN ratR 12) q) (N (M (castN ratR 5) p)))) t
      have h := wt_inv t
      calc rho (M i13 (A (M (castN ratR 12) p) (M (castN ratR 5) q)), M i13 (A (M (castN ratR 12) q) (N (M (castN ratR 5) p)))) (dir t)
          = M (M (wt t) (invQ (wt t))) (rho (M i13 (A (M (castN ratR 12) p) (M (castN ratR 5) q)), M i13 (A (M (castN ratR 12) q) (N (M (castN ratR 5) p)))) (dir t)) := by
            rw [h]
            lib_ring
        _ = M (invQ (wt t)) (M (wt t) (rho (M i13 (A (M (castN ratR 12) p) (M (castN ratR 5) q)), M i13 (A (M (castN ratR 12) q) (N (M (castN ratR 5) p)))) (dir t))) := by
            generalize invQ (wt t) = v
            generalize wt t = w
            generalize rho (M i13 (A (M (castN ratR 12) p) (M (castN ratR 5) q)), M i13 (A (M (castN ratR 12) q) (N (M (castN ratR 5) p)))) (dir t) = R
            lib_ring
        _ = _ := by
            rw [r]
            show M (invQ (wt t)) (A (M (M i13 (A (M (castN ratR 12) p) (M (castN ratR 5) q))) (A ratR.one (N (M t t))))
                (N (M (M i13 (A (M (castN ratR 12) q) (N (M (castN ratR 5) p)))) (M q2 t)))) = _
            generalize invQ (wt t) = v
            generalize i13 = c
            lib_ring
    rw [e]
    exact ratPos.nn_mul _ _ (nn_inv _ hw) (ratPos.nn_mul _ _ i13_nn hb)
  · rw [iota_gm, gm_rb]
    have r := iota_dir (M i13 (A (M (castN ratR 12) p) (M (castN ratR 5) q)), M i13 (A (M (castN ratR 12) q) (N (M (castN ratR 5) p)))) t
    have e : M (M (castN ratR 13) (wt t)) (iota (M i13 (A (M (castN ratR 12) p) (M (castN ratR 5) q)), M i13 (A (M (castN ratR 12) q) (N (M (castN ratR 5) p)))) (dir t))
        = M (castN ratR 13) (M (wt t) (iota (M i13 (A (M (castN ratR 12) p) (M (castN ratR 5) q)), M i13 (A (M (castN ratR 12) q) (N (M (castN ratR 5) p)))) (dir t))) := by
      generalize wt t = w
      generalize iota (M i13 (A (M (castN ratR 12) p) (M (castN ratR 5) q)), M i13 (A (M (castN ratR 12) q) (N (M (castN ratR 5) p)))) (dir t) = I
      lib_ring
    rw [e, r]
    show M (castN ratR 13) (A (M (M i13 (A (M (castN ratR 12) p) (M (castN ratR 5) q))) (M q2 t))
        (N (M (N (M i13 (A (M (castN ratR 12) q) (N (M (castN ratR 5) p))))) (A ratR.one (N (M t t))))))
      = A (M (A (M (castN ratR 12) p) (M (castN ratR 5) q)) (M q2 t))
        (N (M (A (M (castN ratR 5) p) (N (M (castN ratR 12) q))) (A ratR.one (N (M t t)))))
    have e2 := wq13_g ratR p q t i13
    rw [e2, inv13]
    lib_ring

end LoDir2

#print axioms LoDir2.nn_inv
#print axioms LoDir2.rho_gm
#print axioms LoDir2.iota_gm
#print axioms LoDir2.nd_gm
#print axioms LoDir2.rho_cj
#print axioms LoDir2.iota_cj
#print axioms LoDir2.nd_cj
#print axioms LoDir2.rho_dir
#print axioms LoDir2.inv13
#print axioms LoDir2.nd_rb_g
#print axioms LoDir2.nd_rb
#print axioms LoDir2.wq13_g
#print axioms LoDir2.gm_rb
#print axioms LoDir2.oct_dir
