/-
  lang/SimpCup1C — SC_MAP step S4b, piece (b2b-5): the coboundary formula of Steenrod's cup-1 product
      δ(u ∪₁ v) = (−1)^(p+q+1) u ∪ v + (−1)^(pq+p+q) v ∪ u + δu ∪₁ v + (−1)^p u ∪₁ δv
  on simplices σ with |σ| = p + q + 1 (u a p-cochain, v a q-cochain). From lang/SimpCup1T: the middle sum B is the
  inner part of u ∪₁ δv; the outer faces of δv (lang/SimpCup1E mid0, midq) cancel the end faces e0(i+1), e1(i)
  (lo_end, hi_end); what is left is e0(0) = v ∪ u (end0_front) and e1(p) = u ∪ v (endp_front).
  So on cohomology u ∪ v = ± v ∪ u (graded commutativity) once u, v are cocycles.
    sg_w, sg_e0, sg_e1, sg_A, sg_B, sg_C, eq_of_sub, cobv, w_split, e1_eq, e0_eq, f0_eq, e1p_eq, alg2, cup1_cob
  Lean 4 core plus lang/SimpCup1T; proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.SimpCup1T

namespace SimpCup1C

open DetChain LibSum SimpCup SimpCob SimpCup1 SimpCup1S SimpCup1P SimpCup1T

variable {R : Type} (K : CRing R)

/-- (−1)^(i(q+2)) (−1)^(t+1) = (−1)^(i(q+1)) (−1)^(i+1+t). -/
theorem sg_w (i q t : Nat) :
    K.mul (sg K (i * (q + 1 + 1))) (sg K (t + 1)) = K.mul (sg K (i * (q + 1))) (sg K (i + 1 + t)) := by
  rw [← sg_add K (i * (q + 1 + 1)) (t + 1), ← sg_add K (i * (q + 1)) (i + 1 + t)]
  have e : i * (q + 1 + 1) + (t + 1) = i * (q + 1) + (i + 1 + t) := by lib_nat
  rw [e]

/-- the sign of e0(i+1). -/
theorem sg_e0 (i q : Nat) :
    K.mul (sg K (q + 1)) (K.mul (sg K ((i + 1) * (q + 1))) (sg K (i + 1))) = K.neg (sg K (i * (q + 1 + 1))) := by
  rw [← sg_add K ((i + 1) * (q + 1)) (i + 1), ← sg_add K (q + 1) ((i + 1) * (q + 1) + (i + 1))]
  have e : q + 1 + ((i + 1) * (q + 1) + (i + 1)) = (i * (q + 1 + 1) + 1) + ((q + 1) + (q + 1)) := by lib_nat
  rw [e, sg_add K (i * (q + 1 + 1) + 1) ((q + 1) + (q + 1)), sg_add K (q + 1) (q + 1), SimpRevCob.sg_sq]
  show K.mul (K.neg (sg K (i * (q + 1 + 1)))) K.one = _
  lib_ring

/-- the sign of e1(i). -/
theorem sg_e1 (i q : Nat) :
    K.mul (sg K (q + 1)) (K.mul (sg K (i * (q + 1))) (sg K (i + 1)))
      = K.neg (K.mul (sg K (i * (q + 1 + 1))) (sg K (q + 1))) := by
  rw [← sg_add K (i * (q + 1)) (i + 1), ← sg_add K (q + 1) (i * (q + 1) + (i + 1)),
    ← sg_add K (i * (q + 1 + 1)) (q + 1)]
  have e : q + 1 + (i * (q + 1) + (i + 1)) = (i * (q + 1 + 1) + (q + 1)) + 1 := by lib_nat
  rw [e]
  rfl

/-- −(−1)^(p(q+1)) (−1)^(q+1) = (−1)^(pq+p+q). -/
theorem sg_A (p q : Nat) : K.neg (K.mul (sg K (p * (q + 1))) (sg K (q + 1))) = sg K (p * q + p + q) := by
  rw [← sg_add K (p * (q + 1)) (q + 1)]
  have e : p * (q + 1) + (q + 1) = (p * q + p + q) + 1 := by lib_nat
  rw [e]
  show K.neg (K.neg _) = _
  lib_ring

/-- −(−1)^(q+1) (−1)^(p+1) = (−1)^(p+q+1). -/
theorem sg_B (p q : Nat) : K.neg (K.mul (sg K (q + 1)) (sg K (p + 1))) = sg K (p + q + 1) := by
  rw [← sg_add K (q + 1) (p + 1)]
  have e : q + 1 + (p + 1) = (p + q + 1) + 1 := by lib_nat
  rw [e]
  show K.neg (K.neg _) = _
  lib_ring

/-- (−1)^p (−1)^(p(q+2)) = (−1)^(p(q+1)). -/
theorem sg_C (p q : Nat) : K.mul (sg K p) (sg K (p * (q + 1 + 1))) = sg K (p * (q + 1)) := by
  rw [← sg_add K p (p * (q + 1 + 1))]
  have e : p + p * (q + 1 + 1) = p * (q + 1) + (p + p) := by lib_nat
  rw [e, sg_add K (p * (q + 1)) (p + p), sg_add K p p, SimpRevCob.sg_sq]
  lib_ring

theorem eq_of_sub (a b : R) (h : K.add a (K.neg b) = K.zero) : a = b :=
  calc a = K.add (K.add a (K.neg b)) b := by lib_ring
    _ = K.add K.zero b := by rw [h]
    _ = b := by lib_ring

section
variable (q : Nat) (u v : List Nat → R) (σ : List Nat)

/-- u(F_i^(q+1)) v(M_i^q). -/
def xx (i : Nat) : R := K.mul (u (front i (q + 1) σ)) (v (mid i q σ))
/-- u(F_i^(q+1)) v(M_(i+1)^q). -/
def yy (i : Nat) : R := K.mul (u (front i (q + 1) σ)) (v (mid (i + 1) q σ))
/-- (−1)^(i(q+2)) (−1)^(q+1) xx(i). -/
def aX (i : Nat) : R := K.mul (sg K (i * (q + 1 + 1))) (K.mul (sg K (q + 1)) (xx K q u v σ i))
/-- (−1)^(i(q+2)) yy(i). -/
def aY (i : Nat) : R := K.mul (sg K (i * (q + 1 + 1))) (yy K q u v σ i)
/-- the i-th term of u ∪₁ δv. -/
def sW (i : Nat) : R :=
  K.mul (sg K (i * (q + 1 + 1))) (K.mul (u (front i (q + 1) σ)) (cob K (q + 1) v (mid i (q + 1) σ)))
/-- s_i e0(i). -/
def ff (i : Nat) : R := K.mul (sg K (i * (q + 1))) (e0 K q u v σ i)
/-- s_i e1(i). -/
def gg (i : Nat) : R := K.mul (sg K (i * (q + 1))) (e1 K q u v σ i)
end

/-- δv = δ_(q+1) v on M_i^(q+1): the outer faces and the inner faces. -/
theorem cobv (q i : Nat) (v : List Nat → R) (σ : List Nat) :
    cob K (q + 1) v (mid i (q + 1) σ)
      = K.add (K.add (v (mid (i + 1) q σ))
          (sum (toSemi K) (fun t => K.mul (sg K (t + 1)) (v (del (mid i (q + 1) σ) (t + 1)))) (rng q)))
          (K.mul (sg K (q + 1)) (v (mid i q σ))) := by
  show sum (toSemi K) (fun t => K.mul (sg K t) (v (del (mid i (q + 1) σ) t))) (rng (q + 1 + 1)) = _
  rw [sum_rng_succ (toSemi K) _ (q + 1), sum_shift K _ q]
  show K.add (K.add (K.mul K.one (v (del (mid i (q + 1) σ) 0)))
      (sum (toSemi K) (fun t => K.mul (sg K (t + 1)) (v (del (mid i (q + 1) σ) (t + 1)))) (rng q)))
      (K.mul (sg K (q + 1)) (v (del (mid i (q + 1) σ) (q + 1)))) = _
  rw [SimpCup1E.mid0 i q σ, SimpCup1E.midq i q σ]
  lib_ring

/-- the i-th term of u ∪₁ δv = aY(i) + s_i B(i) + aX(i). -/
theorem w_split (q i : Nat) (u v : List Nat → R) (σ : List Nat) :
    sW K q u v σ i = K.add (K.add (aY K q u v σ i) (sB K q u v σ i)) (aX K q u v σ i) := by
  have pw : ∀ t, K.mul (sg K (i * (q + 1 + 1))) (K.mul (u (front i (q + 1) σ))
        (K.mul (sg K (t + 1)) (v (del (mid i (q + 1) σ) (t + 1)))))
      = K.mul (sg K (i * (q + 1))) (K.mul (sg K (i + 1 + t))
        (K.mul (u (front i (q + 1) σ)) (v (del (mid i (q + 1) σ) (t + 1))))) := fun t => by
    have s := sg_w K i q t
    show K.mul (sg K (i * (q + 1 + 1))) (K.mul (u (front i (q + 1) σ))
        (K.mul (sg K (t + 1)) (v (del (mid i (q + 1) σ) (t + 1)))))
      = K.mul (sg K (i * (q + 1))) (K.mul (sg K (i + 1 + t))
        (K.mul (u (front i (q + 1) σ)) (v (del (mid i (q + 1) σ) (t + 1)))))
    calc _ = K.mul (K.mul (sg K (i * (q + 1 + 1))) (sg K (t + 1)))
          (K.mul (u (front i (q + 1) σ)) (v (del (mid i (q + 1) σ) (t + 1)))) := by lib_ring
      _ = K.mul (K.mul (sg K (i * (q + 1))) (sg K (i + 1 + t)))
          (K.mul (u (front i (q + 1) σ)) (v (del (mid i (q + 1) σ) (t + 1)))) := by rw [s]
      _ = _ := by lib_ring
  have hB : K.mul (sg K (i * (q + 1 + 1))) (K.mul (u (front i (q + 1) σ))
        (sum (toSemi K) (fun t => K.mul (sg K (t + 1)) (v (del (mid i (q + 1) σ) (t + 1)))) (rng q)))
      = sB K q u v σ i :=
    (congrArg (K.mul (sg K (i * (q + 1 + 1)))) (LibSum.mul_sum (toSemi K) (u (front i (q + 1) σ)) _ (rng q))).trans
      ((LibSum.mul_sum (toSemi K) (sg K (i * (q + 1 + 1))) _ (rng q)).trans
        ((LibSum.sum_ext (toSemi K) _ (fun t => K.mul (sg K (i * (q + 1))) (K.mul (sg K (i + 1 + t))
            (K.mul (u (front i (q + 1) σ)) (v (del (mid i (q + 1) σ) (t + 1)))))) (fun t => (pw t : _)) (rng q)).trans
          (LibSum.mul_sum (toSemi K) (sg K (i * (q + 1))) (fun t => K.mul (sg K (i + 1 + t))
            (K.mul (u (front i (q + 1) σ)) (v (del (mid i (q + 1) σ) (t + 1))))) (rng q)).symm))
  show K.mul (sg K (i * (q + 1 + 1))) (K.mul (u (front i (q + 1) σ)) (cob K (q + 1) v (mid i (q + 1) σ))) = _
  rw [cobv K q i v σ, ← hB]
  show _ = K.add (K.add (K.mul (sg K (i * (q + 1 + 1))) (K.mul (u (front i (q + 1) σ)) (v (mid (i + 1) q σ)))) _)
    (K.mul (sg K (i * (q + 1 + 1))) (K.mul (sg K (q + 1)) (K.mul (u (front i (q + 1) σ)) (v (mid i q σ)))))
  lib_ring

/-- (−1)^(q+1) s_i e1(i) = −aX(i). -/
theorem e1_eq (p q i : Nat) (hi : i < p) (u v : List Nat → R) (σ : List Nat) (hl : σ.length = p + q + 1) :
    K.mul (sg K (q + 1)) (gg K q u v σ i) = K.neg (aX K q u v σ i) := by
  have h1 : i + 1 ≤ σ.length := by
    rw [hl]; exact Nat.le_trans hi (Nat.le_trans (Nat.le_add_right p q) (Nat.le_succ _))
  show K.mul (sg K (q + 1)) (K.mul (sg K (i * (q + 1))) (K.mul (sg K (i + 1))
      (K.mul (u (del (front i q σ) (i + 1))) (v (mid i q σ))))) = _
  rw [SimpCup1E.hi_end i q σ h1]
  have s := sg_e1 K i q
  show _ = K.neg (K.mul (sg K (i * (q + 1 + 1))) (K.mul (sg K (q + 1))
    (K.mul (u (front i (q + 1) σ)) (v (mid i q σ)))))
  calc _ = K.mul (K.mul (sg K (q + 1)) (K.mul (sg K (i * (q + 1))) (sg K (i + 1))))
        (K.mul (u (front i (q + 1) σ)) (v (mid i q σ))) := by lib_ring
    _ = K.mul (K.neg (K.mul (sg K (i * (q + 1 + 1))) (sg K (q + 1))))
        (K.mul (u (front i (q + 1) σ)) (v (mid i q σ))) := by rw [s]
    _ = _ := by lib_ring

/-- (−1)^(q+1) s_(i+1) e0(i+1) = −aY(i). -/
theorem e0_eq (p q i : Nat) (hi : i < p) (u v : List Nat → R) (σ : List Nat) (hl : σ.length = p + q + 1) :
    K.mul (sg K (q + 1)) (ff K q u v σ (i + 1)) = K.neg (aY K q u v σ i) := by
  have h2 : i + 2 ≤ σ.length := by
    rw [hl]; exact Nat.le_trans (Nat.succ_le_succ hi) (Nat.succ_le_succ (Nat.le_add_right p q))
  show K.mul (sg K (q + 1)) (K.mul (sg K ((i + 1) * (q + 1))) (K.mul (sg K (i + 1))
      (K.mul (u (del (front (i + 1) q σ) (i + 1))) (v (mid (i + 1) q σ))))) = _
  rw [SimpCup1E.lo_end i q σ h2]
  have s := sg_e0 K i q
  show _ = K.neg (K.mul (sg K (i * (q + 1 + 1))) (K.mul (u (front i (q + 1) σ)) (v (mid (i + 1) q σ))))
  calc _ = K.mul (K.mul (sg K (q + 1)) (K.mul (sg K ((i + 1) * (q + 1))) (sg K (i + 1))))
        (K.mul (u (front i (q + 1) σ)) (v (mid (i + 1) q σ))) := by lib_ring
    _ = K.mul (K.neg (sg K (i * (q + 1 + 1)))) (K.mul (u (front i (q + 1) σ)) (v (mid (i + 1) q σ))) := by
        rw [s]
    _ = _ := by lib_ring

/-- s_0 e0(0) = (v ∪ u)(σ). -/
theorem f0_eq (q : Nat) (u v : List Nat → R) (σ : List Nat) (h : 1 ≤ σ.length) :
    ff K q u v σ 0 = cup K q v u σ := by
  show K.mul (sg K (0 * (q + 1))) (K.mul (sg K 0) (K.mul (u (del (front 0 q σ) 0)) (v (mid 0 q σ)))) = _
  rw [SimpCup1E.end0_front q σ h, SimpCup1E.end0_mid q σ, (by lib_nat : 0 * (q + 1) = 0)]
  show K.mul K.one (K.mul K.one (K.mul (u (σ.drop q)) (v (σ.take (q + 1)))))
    = K.mul (v (σ.take (q + 1))) (u (σ.drop q))
  lib_ring

/-- e1(p) = (−1)^(p+1) (u ∪ v)(σ). -/
theorem e1p_eq (p q : Nat) (u v : List Nat → R) (σ : List Nat) (hl : σ.length = p + q + 1) :
    e1 K q u v σ p = K.mul (sg K (p + 1)) (cup K p u v σ) := by
  show K.mul (sg K (p + 1)) (K.mul (u (del (front p q σ) (p + 1))) (v (mid p q σ))) = _
  rw [SimpCup1E.endp_front p q σ hl, SimpCup1E.endp_mid p q σ hl]
  rfl

/-- the ring bookkeeping of the last step, with the sums as variables. -/
theorem alg2 (sp c g1 D Du SB SY SX SF SF1 S1 E0p Cuv Cvu : R)
    (T : K.add (K.add D (K.mul sp (K.mul c (K.add SF S1)))) (K.mul c (K.add E0p (K.mul g1 Cuv)))
      = K.add Du (K.mul sp SB))
    (hS1 : K.mul c S1 = K.neg SX) (hY : K.mul c SF1 = K.neg SY)
    (Tl : K.add SF1 Cvu = K.add SF (K.mul sp E0p)) (hs : K.mul sp sp = K.one) :
    D = K.add (K.add (K.add (K.mul (K.neg (K.mul c g1)) Cuv) (K.mul (K.neg (K.mul sp c)) Cvu)) Du)
      (K.mul sp (K.add (K.add SY SB) SX)) := by
  apply eq_of_sub K
  have k : K.add D (K.neg (K.add (K.add (K.add (K.mul (K.neg (K.mul c g1)) Cuv) (K.mul (K.neg (K.mul sp c)) Cvu)) Du)
        (K.mul sp (K.add (K.add SY SB) SX))))
      = K.add (K.add (K.add (K.add
          (K.add (K.add (K.add D (K.mul sp (K.mul c (K.add SF S1)))) (K.mul c (K.add E0p (K.mul g1 Cuv))))
            (K.neg (K.add Du (K.mul sp SB))))
          (K.neg (K.mul sp (K.add (K.mul c S1) SX))))
          (K.neg (K.mul sp (K.add (K.mul c SF1) SY))))
          (K.mul (K.mul sp c) (K.add (K.add SF1 Cvu) (K.neg (K.add SF (K.mul sp E0p))))))
          (K.mul (K.mul c E0p) (K.add (K.mul sp sp) (K.neg K.one))) := by
    lib_ring
  rw [k, T, hS1, hY, Tl, hs]
  lib_ring

/-- **the coboundary of the cup-1 product** (b2b-5):
    δ(u ∪₁ v) = (−1)^(p+q+1) u ∪ v + (−1)^(pq+p+q) v ∪ u + δu ∪₁ v + (−1)^p u ∪₁ δv. -/
theorem cup1_cob (p q : Nat) (u v : List Nat → R) (σ : List Nat) (hl : σ.length = p + q + 1) :
    cob K (p + q) (cup1 K p q u v) σ
      = K.add (K.add (K.add (K.mul (sg K (p + q + 1)) (cup K p u v σ)) (K.mul (sg K (p * q + p + q)) (cup K q v u σ)))
          (cup1 K (p + 1) q (cob K (p + 1) u) v σ))
          (K.mul (sg K p) (cup1 K p (q + 1) u (cob K (q + 1) v) σ)) := by
  have T := tele K p q u v σ hl
  have hE : sum (toSemi K) (sE K q u v σ) (rng p)
      = K.add (sum (toSemi K) (ff K q u v σ) (rng p)) (sum (toSemi K) (gg K q u v σ) (rng p)) :=
    (LibSum.sum_ext (toSemi K) (sE K q u v σ) (fun i => K.add (ff K q u v σ i) (gg K q u v σ i)) (fun i => by
      show K.mul (sg K (i * (q + 1))) (K.add (e0 K q u v σ i) (e1 K q u v σ i))
        = K.add (K.mul (sg K (i * (q + 1))) (e0 K q u v σ i)) (K.mul (sg K (i * (q + 1))) (e1 K q u v σ i))
      lib_ring) (rng p)).trans (LibSum.sum_add (toSemi K) _ _ _)
  rw [hE, e1p_eq K p q u v σ hl] at T
  have hS1 : K.mul (sg K (q + 1)) (sum (toSemi K) (gg K q u v σ) (rng p))
      = K.neg (sum (toSemi K) (aX K q u v σ) (rng p)) :=
    (LibSum.mul_sum (toSemi K) _ _ _).trans ((sum_ext_lt K _ (fun i => K.neg (aX K q u v σ i)) p
      (fun i hi => e1_eq K p q i hi u v σ hl)).trans (LibSum.sum_neg K _ _))
  have hY : K.mul (sg K (q + 1)) (sum (toSemi K) (fun i => ff K q u v σ (i + 1)) (rng p))
      = K.neg (sum (toSemi K) (aY K q u v σ) (rng p)) :=
    (LibSum.mul_sum (toSemi K) _ _ _).trans ((sum_ext_lt K _ (fun i => K.neg (aY K q u v σ i)) p
      (fun i hi => e0_eq K p q i hi u v σ hl)).trans (LibSum.sum_neg K _ _))
  have Tl := tele_add K (ff K q u v σ) p
  rw [f0_eq K q u v σ (by rw [hl]; exact Nat.succ_le_succ (Nat.zero_le _))] at Tl
  have hW : sum (toSemi K) (sW K q u v σ) (rng p)
      = K.add (K.add (sum (toSemi K) (aY K q u v σ) (rng p)) (sum (toSemi K) (sB K q u v σ) (rng p)))
          (sum (toSemi K) (aX K q u v σ) (rng p)) :=
    (LibSum.sum_ext (toSemi K) _ _ (fun i => w_split K q i u v σ) (rng p)).trans
      ((LibSum.sum_add (toSemi K) _ _ _).trans
        (congrArg (fun x => K.add x (sum (toSemi K) (aX K q u v σ) (rng p))) (LibSum.sum_add (toSemi K) _ _ _)))
  have U : K.mul (sg K p) (cup1 K p (q + 1) u (cob K (q + 1) v) σ)
      = K.mul (sg K (p * (q + 1))) (K.add (K.add (sum (toSemi K) (aY K q u v σ) (rng p))
          (sum (toSemi K) (sB K q u v σ) (rng p))) (sum (toSemi K) (aX K q u v σ) (rng p))) := by
    show K.mul (sg K p) (K.mul (sg K (p * (q + 1 + 1))) (sum (toSemi K) (sW K q u v σ) (rng p))) = _
    rw [hW, ← sg_C K p q]
    lib_ring
  rw [U, ← sg_B K p q, ← sg_A K p q]
  exact alg2 K _ _ _ _ _ _ _ _ _ _ _ _ _ _ T hS1 hY Tl (SimpRevCob.sg_sq K (p * (q + 1)))

end SimpCup1C

#print axioms SimpCup1C.sg_w
#print axioms SimpCup1C.sg_e0
#print axioms SimpCup1C.sg_e1
#print axioms SimpCup1C.sg_A
#print axioms SimpCup1C.sg_B
#print axioms SimpCup1C.sg_C
#print axioms SimpCup1C.eq_of_sub
#print axioms SimpCup1C.cobv
#print axioms SimpCup1C.w_split
#print axioms SimpCup1C.e1_eq
#print axioms SimpCup1C.e0_eq
#print axioms SimpCup1C.f0_eq
#print axioms SimpCup1C.e1p_eq
#print axioms SimpCup1C.alg2
#print axioms SimpCup1C.cup1_cob
