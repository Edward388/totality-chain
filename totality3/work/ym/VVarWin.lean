/-
  ym/VVarWin — T45, G78m 6f-A′-2c: the variance window on a box, from the exact moments (VMomBd) and the rescaled inequalities (VLrVar).
  Q·r = 1, r = 1 + s, 9s ≤ 1, w = r² − 1, A = Σ_{|c| ≤ n+2} Q^(c²), V = Σ_{|c| ≤ n+2} c²·Q^(c²):
    om_eq    ω = p + q − 2 = (p − 1)²·q when p·q = 1
    win      **A ≤ w·V  and  2w·V ≤ (2 + w)·A**   once 10·Q^((n+1)²) ≤ s³
  Lean 4 core only, no axioms.
-/
import ym.VLrVar

namespace VVarWin

open YMChain LinkIntegral SU2Char VSosP VLrVar VMomBd
open LibRing hiding P

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem om_eq (p q : R) (h : K.mul q p = K.one) :
    K.add (K.add p q) (K.neg (cN K 2)) = K.mul (K.mul (K.add p (K.neg K.one)) (K.add p (K.neg K.one))) q := by
  have e : K.mul (K.mul (K.add p (K.neg K.one)) (K.add p (K.neg K.one))) q
      = K.add (K.add (K.mul p (K.mul q p)) q) (K.neg (K.add (K.mul q p) (K.mul q p))) := by lib_ring
  rw [e, h]
  show K.add (K.add p q) (K.neg (K.add K.one (K.add K.one K.zero))) = _
  lib_ring

/-- q·m = t·X, q·p = 1 ⇒ m − t·A = t·((p − 1)·A + p·e) for X = A + e -/
theorem mk_of (p q m t A e : R) (h : K.mul q p = K.one) (hm : K.mul q m = K.mul t (K.add A e)) :
    K.add m (K.neg (K.mul t A)) = K.mul t (K.add (K.mul (K.add p (K.neg K.one)) A) (K.mul p e)) := by
  have a : m = K.mul p (K.mul t (K.add A e)) := by
    rw [← hm, show K.mul p (K.mul q m) = K.mul (K.mul q p) m by lib_ring, h, K.one_mul]
  rw [a]
  lib_ring

theorem resc_up (p q W1 W2 W3 V X1 X2 X3 k10 k15 k6 t : R) (h : K.mul q p = K.one) (hp : O.le K.zero p)
    (H : O.le (K.mul (K.mul k10 (K.mul (K.mul W1 q) (K.mul (K.mul W2 (K.mul q q)) (K.mul W3 (K.mul (K.mul q q) q))))) V)
      (K.add (K.add (K.mul (K.mul k15 (K.mul (K.mul W2 (K.mul q q)) (K.mul W3 (K.mul (K.mul q q) q)))) (K.mul t X1))
        (K.neg (K.mul (K.mul k6 (K.mul (K.mul W1 q) (K.mul W3 (K.mul (K.mul q q) q)))) (K.mul t X2))))
        (K.mul (K.mul (K.mul W1 q) (K.mul W2 (K.mul q q))) (K.mul t X3)))) :
    O.le (K.mul (K.mul k10 (K.mul W1 (K.mul W2 W3))) V)
      (K.add (K.add (K.mul (K.mul (K.mul k15 t) (K.mul p (K.mul W2 W3))) X1) (K.neg (K.mul (K.mul (K.mul k6 t) (K.mul (K.mul p p) (K.mul W1 W3))) X2)))
        (K.mul (K.mul t (K.mul (K.mul (K.mul p p) p) (K.mul W1 W2))) X3)) := by
  have p3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ hp hp) hp
  have m := O.mul_le_mul_right _ _ _ H (O.mul_nonneg _ _ p3 p3)
  refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ m (R2aAbs.leq K O _ _ ?_))
  · have e : K.mul (K.mul (K.mul k10 (K.mul (K.mul W1 q) (K.mul (K.mul W2 (K.mul q q)) (K.mul W3 (K.mul (K.mul q q) q))))) V) (K.mul (K.mul (K.mul p p) p) (K.mul (K.mul p p) p))
        = K.mul (K.mul (K.mul (K.mul (K.mul q p) (K.mul q p)) (K.mul q p)) (K.mul (K.mul (K.mul q p) (K.mul q p)) (K.mul q p))) (K.mul (K.mul k10 (K.mul W1 (K.mul W2 W3))) V) := by lib_ring
    rw [e, h]
    lib_ring
  · have e : K.mul (K.add (K.add (K.mul (K.mul k15 (K.mul (K.mul W2 (K.mul q q)) (K.mul W3 (K.mul (K.mul q q) q)))) (K.mul t X1))
        (K.neg (K.mul (K.mul k6 (K.mul (K.mul W1 q) (K.mul W3 (K.mul (K.mul q q) q)))) (K.mul t X2))))
        (K.mul (K.mul (K.mul W1 q) (K.mul W2 (K.mul q q))) (K.mul t X3))) (K.mul (K.mul (K.mul p p) p) (K.mul (K.mul p p) p))
        = K.add (K.add (K.mul (K.mul (K.mul (K.mul (K.mul q p) (K.mul q p)) (K.mul q p)) (K.mul (K.mul q p) (K.mul q p))) (K.mul (K.mul (K.mul k15 t) (K.mul p (K.mul W2 W3))) X1))
            (K.neg (K.mul (K.mul (K.mul (K.mul q p) (K.mul q p)) (K.mul (K.mul q p) (K.mul q p))) (K.mul (K.mul (K.mul k6 t) (K.mul (K.mul p p) (K.mul W1 W3))) X2))))
          (K.mul (K.mul (K.mul (K.mul q p) (K.mul q p)) (K.mul q p)) (K.mul (K.mul t (K.mul (K.mul (K.mul p p) p) (K.mul W1 W2))) X3)) := by lib_ring
    rw [e, h]
    lib_ring

theorem resc_lo (p q W1 W2 V X1 X2 k4 k3 t : R) (h : K.mul q p = K.one) (hp : O.le K.zero p)
    (H : O.le (K.add (K.mul (K.mul k4 (K.mul W2 (K.mul q q))) (K.mul t X1)) (K.neg (K.mul (K.mul W1 q) (K.mul t X2))))
      (K.mul (K.mul k3 (K.mul (K.mul W1 q) (K.mul W2 (K.mul q q)))) V)) :
    O.le (K.add (K.mul (K.mul (K.mul k4 t) (K.mul p W2)) X1) (K.neg (K.mul (K.mul t (K.mul (K.mul p p) W1)) X2)))
      (K.mul (K.mul k3 (K.mul W1 W2)) V) := by
  have m := O.mul_le_mul_right _ _ _ H (O.mul_nonneg _ _ (O.mul_nonneg _ _ hp hp) hp)
  refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ m (R2aAbs.leq K O _ _ ?_))
  · have e : K.mul (K.add (K.mul (K.mul k4 (K.mul W2 (K.mul q q))) (K.mul t X1)) (K.neg (K.mul (K.mul W1 q) (K.mul t X2)))) (K.mul (K.mul p p) p)
        = K.add (K.mul (K.mul (K.mul q p) (K.mul q p)) (K.mul (K.mul (K.mul k4 t) (K.mul p W2)) X1))
            (K.neg (K.mul (K.mul q p) (K.mul (K.mul t (K.mul (K.mul p p) W1)) X2))) := by lib_ring
    rw [e, h]
    lib_ring
  · have e : K.mul (K.mul (K.mul k3 (K.mul (K.mul W1 q) (K.mul W2 (K.mul q q)))) V) (K.mul (K.mul p p) p)
        = K.mul (K.mul (K.mul (K.mul q p) (K.mul q p)) (K.mul q p)) (K.mul (K.mul k3 (K.mul W1 W2)) V) := by lib_ring
    rw [e, h]
    lib_ring

theorem pw_eq (x : R) : ∀ k, LibRing.pw K x k = pwR K x k
  | 0 => rfl
  | k + 1 => by
    show K.mul (LibRing.pw K x k) x = K.mul (pwR K x k) x
    rw [pw_eq x k]

theorem an_one (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) : ∀ N, O.le K.one (AN K Q N)
  | 0 => O.le_refl _
  | N + 1 => by
    have g : O.le K.zero (gq K Q (N + 1)) := ThetaDup5.pw_nn K O Q hQ h1 _
    have e : AN K Q (N + 1) = K.add (AN K Q N) (K.add (gq K Q (N + 1)) (gq K Q (N + 1))) := by
      rw [← VMomBd.two_mul]
      rfl
    rw [e]
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ (an_one h1 Q hQ N)) (HeatGoodL.add_nn K O _ _ g g)) (R2aAbs.leq K O _ _ ?_)
    generalize gq K Q (N + 1) = a
    generalize AN K Q N = b
    lib_ring

section win
variable (Q r s : R) (hr : K.mul Q r = K.one) (hrs : r = K.add K.one s)

include hrs in
theorem erp : ev K s rp = r := by
  rw [hrs]
  show K.add (K.add K.one K.zero) s = _
  rw [DetChain.add_zero']

include hrs in
theorem erk (k : Nat) : ev K s (.pw rp k) = pwR K r k := by
  show LibRing.pw K (ev K s rp) k = _
  rw [erp K r s hrs, pw_eq]

include hrs in
theorem es : s = K.add r (K.neg K.one) := by rw [hrs]; lib_ring

include hrs in
theorem ewp : ev K s wp = K.add (pwR K r 2) (K.neg K.one) := by
  show K.add (K.mul (K.add K.one (K.add K.one K.zero)) s) (K.mul s s) = K.add (K.mul (K.mul K.one r) r) (K.neg K.one)
  rw [hrs]
  lib_ring

include hrs in
theorem ewa : ev K s (.mul wp a1) = K.add (pwR K r 4) (K.neg K.one) := by
  show K.mul (ev K s wp) (K.add (ev K s (.pw rp 2)) (K.add K.one K.zero)) = _
  rw [ewp K r s hrs, erk K r s hrs, GKS.pwR_add K r 2 2]
  generalize pwR K r 2 = p
  lib_ring

include hrs in
theorem ewb : ev K s (.mul wp b1) = K.add (pwR K r 6) (K.neg K.one) := by
  show K.mul (ev K s wp) (K.add (K.add (ev K s (.pw rp 4)) (ev K s (.pw rp 2))) (K.add K.one K.zero)) = _
  rw [ewp K r s hrs, erk K r s hrs, erk K r s hrs, GKS.pwR_add K r 4 2, GKS.pwR_add K r 2 2]
  generalize pwR K r 2 = p
  lib_ring

include hrs in
theorem eg9 : K.mul s (ev K s g9) = K.add (pwR K r 9) (K.neg K.one) := by
  have e : ev K s g9 = (K.add (K.add K.one K.zero) (K.mul (ev K s rp) (K.add (K.add K.one K.zero) (K.mul (ev K s rp) (K.add (K.add K.one K.zero) (K.mul (ev K s rp) (K.add (K.add K.one K.zero) (K.mul (ev K s rp) (K.add (K.add K.one K.zero) (K.mul (ev K s rp) (K.add (K.add K.one K.zero) (K.mul (ev K s rp) (K.add (K.add K.one K.zero) (K.mul (ev K s rp) (K.add (K.add K.one K.zero) (K.mul (ev K s rp) (K.add K.one K.zero))))))))))))))))) := rfl
  rw [e, erp K r s hrs, es K r s hrs]
  show _ = K.add (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one r) r) r) r) r) r) r) r) r) (K.neg K.one)
  generalize r = x
  lib_ring

include hr hrs in
theorem omW (k : Nat) (p : P) (hp : ev K s p = K.add (pwR K r (2 * k)) (K.neg K.one)) :
    om K Q r k = K.mul (ev K s (.pw p 2)) (pwR K Q (2 * k)) := by
  rw [pw2, hp]
  exact om_eq K _ _ (inv K Q r hr (2 * k))

include hr hrs in
/-- **the variance window on the box |c| ≤ n + 2** -/
theorem win (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (hs : YMChain.Pos K O s) (hs9 : O.le (K.mul (cN K 9) s) K.one)
    (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one) (w : R) (hw : K.add K.one w = K.mul r r) (n : Nat)
    (hg : O.le (K.mul (cN K 10) (pwR K Q ((n + 1) * (n + 1)))) (K.mul (K.mul s s) s)) :
    O.le (AN K Q (n + 2)) (K.mul w (VN K Q (n + 2)))
    ∧ O.le (K.mul (cN K 2) (K.mul w (VN K Q (n + 2)))) (K.mul (K.add (cN K 2) w) (AN K Q (n + 2))) := by
  have gn : ∀ c, O.le K.zero (gq K Q c) := fun c => ThetaDup5.pw_nn K O Q hQ h1 _
  have ga : ∀ c d, c ≤ d → O.le (gq K Q d) (gq K Q c) := fun c d h => ConeBound.pw_anti K O h1 Q hQ hQ1 _ _ (Nat.mul_le_mul h h)
  have hA := an_one K O h1 Q hQ (n + 2)
  have ew : w = ev K s wp := by
    rw [ewp K r s hrs, show w = K.add (K.add K.one w) (K.neg K.one) by lib_ring, hw]
    show _ = K.add (K.mul (K.mul K.one r) r) (K.neg K.one)
    rw [K.one_mul]
  have tw : AltDiff.two K = cN K 2 := by
    show K.add K.one K.one = K.add K.one (K.add K.one K.zero)
    lib_ring
  have i2 := inv K Q r hr 2
  have q4 : pwR K Q 4 = K.mul (pwR K Q 2) (pwR K Q 2) := GKS.pwR_add K Q 2 2
  have q6 : pwR K Q 6 = K.mul (K.mul (pwR K Q 2) (pwR K Q 2)) (pwR K Q 2) := by rw [← q4]; exact GKS.pwR_add K Q 4 2
  have r4 : pwR K r 4 = K.mul (pwR K r 2) (pwR K r 2) := GKS.pwR_add K r 2 2
  have r6 : pwR K r 6 = K.mul (K.mul (pwR K r 2) (pwR K r 2)) (pwR K r 2) := by rw [← r4]; exact GKS.pwR_add K r 4 2
  have r1 : pwR K r 1 = r := K.one_mul r
  have o1 : om K Q r 1 = K.mul (ev K s W1) (pwR K Q 2) := omW K Q r s hr hrs 1 wp (ewp K r s hrs)
  have o2 : om K Q r 2 = K.mul (ev K s W2) (K.mul (pwR K Q 2) (pwR K Q 2)) := by rw [← q4]; exact omW K Q r s hr hrs 2 _ (ewa K r s hrs)
  have o3 : om K Q r 3 = K.mul (ev K s W3) (K.mul (K.mul (pwR K Q 2) (pwR K Q 2)) (pwR K Q 2)) := by rw [← q6]; exact omW K Q r s hr hrs 3 _ (ewb K r s hrs)
  have M1 := mk_of K _ _ _ _ _ _ (inv K Q r hr 1) (m1 K Q r hr (n + 2))
  have M2 := mk_of K _ _ _ _ _ _ (inv K Q r hr 4) (m2 K Q r hr (n + 1))
  have M3 := mk_of K _ _ _ _ _ _ (inv K Q r hr 9) (m3 K Q r hr n)
  change K.add (mk K Q r 2 (n + 2)) (K.neg (K.mul (AltDiff.two K) (AN K Q (n + 2)))) = _ at M2
  change K.add (mk K Q r 3 (n + 2)) (K.neg (K.mul (AltDiff.two K) (AN K Q (n + 2)))) = _ at M3
  rw [tw, r1, ← es K r s hrs] at M1
  rw [tw, ← ewa K r s hrs, ← erk K r s hrs 4] at M2
  rw [tw, ← eg9 K r s hrs, ← erk K r s hrs 9] at M3
  have hp2 : O.le K.zero (pwR K r 2) := by
    show O.le K.zero (K.mul (K.mul K.one r) r)
    rw [K.one_mul]
    exact QuatUnit.sq_nn K O r
  have U := V_up K O Q r hr h1 hQ (n + 2)
  have D := V_lo K O Q r hr h1 hQ (n + 2)
  unfold O3 at U
  unfold O2 at D
  rw [M1, M2, M3, o1, o2, o3] at U
  rw [M1, M2, o1, o2] at D
  have U' := resc_up K O _ _ _ _ _ _ _ _ _ _ _ _ _ i2 hp2 U
  have D' := resc_lo K O _ _ _ _ _ _ _ _ _ _ i2 hp2 D
  rw [← r6, ← r4, ← erk K r s hrs 2, ← erk K r s hrs 4, ← erk K r s hrs 6, ← erp K r s hrs, ← SU2CharExp.cN_mul K 15 2, ← SU2CharExp.cN_mul K 6 2] at U'
  rw [← r4, ← erk K r s hrs 2, ← erk K r s hrs 4, ← erp K r s hrs, ← SU2CharExp.cN_mul K 4 2] at D'
  -- signs of the boundary terms
  have e1n : O.le (K.add (gq K Q (n + 2 + 1)) (K.neg (gq K Q (n + 2)))) K.zero := by
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (VHPart.le_sub K O _ _ (ga (n + 2) (n + 2 + 1) (Nat.le_succ _))) (R2aAbs.leq K O _ _ ?_)
    generalize gq K Q (n + 2 + 1) = a
    generalize gq K Q (n + 2) = b
    lib_ring
  have e1l : O.le (K.neg (gq K Q (n + 1))) (K.add (gq K Q (n + 2 + 1)) (K.neg (gq K Q (n + 2)))) := by
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ (ga (n + 1) (n + 2) (Nat.le_succ _))) (gn (n + 2 + 1))) (R2aAbs.leq K O _ _ ?_)
    generalize gq K Q (n + 2 + 1) = a
    generalize gq K Q (n + 2) = b
    generalize gq K Q (n + 1) = c
    lib_ring
  have e2n : O.le (K.add (K.add (gq K Q (n + 1 + 2)) (gq K Q (n + 1 + 3))) (K.neg (K.add (gq K Q (n + 1 + 1)) (gq K Q (n + 1))))) K.zero := by
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ (ga (n + 1 + 1) (n + 1 + 2) (Nat.le_succ _))) (VHPart.le_sub K O _ _ (ga (n + 1) (n + 1 + 3) (Nat.le_add_right _ _)))) (R2aAbs.leq K O _ _ ?_)
    generalize gq K Q (n + 1 + 2) = a
    generalize gq K Q (n + 1 + 3) = b
    generalize gq K Q (n + 1 + 1) = c
    generalize gq K Q (n + 1) = d
    lib_ring
  have e2l : O.le (K.neg (K.mul (cN K 2) (gq K Q (n + 1)))) (K.add (K.add (gq K Q (n + 1 + 2)) (gq K Q (n + 1 + 3))) (K.neg (K.add (gq K Q (n + 1 + 1)) (gq K Q (n + 1))))) := by
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ (ga (n + 1) (n + 1 + 1) (Nat.le_succ _))) (HeatGoodL.add_nn K O _ _ (gn (n + 1 + 2)) (gn (n + 1 + 3)))) (R2aAbs.leq K O _ _ ?_)
    rw [← tw, VMomBd.two_mul]
    generalize gq K Q (n + 1 + 2) = a
    generalize gq K Q (n + 1 + 3) = b
    generalize gq K Q (n + 1 + 1) = c
    generalize gq K Q (n + 1) = d
    lib_ring
  have e3n : O.le (K.add (K.add (K.add (gq K Q (n + 3)) (gq K Q (n + 4))) (gq K Q (n + 5))) (K.neg (K.add (K.add (gq K Q (n + 2)) (gq K Q (n + 1))) (gq K Q n)))) K.zero := by
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ (ga (n + 2) (n + 3) (Nat.le_succ _))) (VHPart.le_sub K O _ _ (ga (n + 1) (n + 4) (Nat.le_add_right (n + 1) 3))))
      (VHPart.le_sub K O _ _ (ga n (n + 5) (Nat.le_add_right n 5)))) (R2aAbs.leq K O _ _ ?_)
    generalize gq K Q (n + 3) = a
    generalize gq K Q (n + 4) = b
    generalize gq K Q (n + 5) = c
    generalize gq K Q (n + 2) = d
    generalize gq K Q (n + 1) = e
    generalize gq K Q n = f
    lib_ring
  rw [ew]
  exact ⟨lo_core K O h1 h10 s hs hs9 _ _ _ _ _ hA hg e1l e2n (gn (n + 1)) D', up_core K O h1 h10 s hs hs9 _ _ _ _ _ _ hA hg e1n e2l e3n (gn (n + 1)) U'⟩

end win

end VVarWin

#print axioms VVarWin.om_eq
#print axioms VVarWin.win
