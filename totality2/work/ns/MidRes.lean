/-
  ns/MidRes.lean — T37 goal G795cnB-S6e3b (the Crank-Nicolson residual of a midpoint Picard iterate): for the
  iterates b_j = midIt a j of ns/MidIter (b_{j+1} = midNext a b_j), on the box
      cnRes a b_{J+1} = c (b_{J+1} - b_{J+2})                (c_k = 1 + h nu |k|^2 / 2),
  because c b_{J+1} = d a + h N(mid a b_J) and c b_{J+2} = d a + h N(mid a b_{J+1}) (ns/MidNext.mid_rel) while
  cnRes a b_{J+1} = h (N(mid a b_J) - N(mid a b_{J+1})) (ns/MidNext.mid_res). Hence its Wiener size is at most
  Z(b_{J+2} - b_{J+1}) (Z_u = X_u + h (nu/2) D_u, ns/PicardRes.res_le), and with ns/MidIter.halve
      2^(J+1) (Wiener size of the residual) <= Z(b_1 - b_0).
    it_succ          b_{J+1} = midNext a b_J
    sc2, vec2        the identity behind the residual, for numbers and for mode vectors
    res_eq           the residual as a scaled difference
    abs_swap, vabs_swap, zm_swap    |x - y| = |y - x|
    res_wn           the Wiener size of the residual is at most Z(b_{J+2} - b_{J+1})
    res_halve        2^(J+1) times the Wiener size is at most Z(b_1 - b_0)
  Lean 4 core plus ns/MidIter, ns/PicardRes. Proofs by hand.
-/
import ns.MidIter
import ns.PicardRes

namespace MidRes
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **b_{J+1} = midNext a b_J.** -/
theorem it_succ (R : Nat) (h nu : Q) (a : K3 → V) (J : Nat) :
    MidIter.midIt R h nu a (J + 1) = midNext R h nu a (MidIter.midIt R h nu a J) := rfl

/-- **h (n0 - n1) = c (y1 - y2) when c y1 = d + h n0 and c y2 = d + h n1.** -/
theorem sc2 (c h d y1 y2 n0 n1 : Q) (e1 : M c y1 = A d (M h n0)) (e2 : M c y2 = A d (M h n1)) :
    M h (A n0 (M (N ratR.one) n1)) = M c (A y1 (M (N ratR.one) y2)) := by
  calc M h (A n0 (M (N ratR.one) n1)) = A (A d (M h n0)) (N (A d (M h n1))) := by lib_ring
    _ = A (M c y1) (N (M c y2)) := by rw [e1, e2]
    _ = M c (A y1 (M (N ratR.one) y2)) := by lib_ring

/-- **The vector form of sc2.** -/
theorem vec2 (c h : Q) (d y1 y2 n0 n1 : V) (e1 : vsc c y1 = vadd d (vsc h n0))
    (e2 : vsc c y2 = vadd d (vsc h n1)) : vsc h (vadd n0 (vneg n1)) = vsc c (vadd y1 (vneg y2)) := by
  have axr : M c y1.x.re = A d.x.re (M h n0.x.re) := congrArg (fun v : V => v.x.re) e1
  have bxr : M c y2.x.re = A d.x.re (M h n1.x.re) := congrArg (fun v : V => v.x.re) e2
  have axi : M c y1.x.im = A d.x.im (M h n0.x.im) := congrArg (fun v : V => v.x.im) e1
  have bxi : M c y2.x.im = A d.x.im (M h n1.x.im) := congrArg (fun v : V => v.x.im) e2
  have ayr : M c y1.y.re = A d.y.re (M h n0.y.re) := congrArg (fun v : V => v.y.re) e1
  have byr : M c y2.y.re = A d.y.re (M h n1.y.re) := congrArg (fun v : V => v.y.re) e2
  have ayi : M c y1.y.im = A d.y.im (M h n0.y.im) := congrArg (fun v : V => v.y.im) e1
  have byi : M c y2.y.im = A d.y.im (M h n1.y.im) := congrArg (fun v : V => v.y.im) e2
  have azr : M c y1.z.re = A d.z.re (M h n0.z.re) := congrArg (fun v : V => v.z.re) e1
  have bzr : M c y2.z.re = A d.z.re (M h n1.z.re) := congrArg (fun v : V => v.z.re) e2
  have azi : M c y1.z.im = A d.z.im (M h n0.z.im) := congrArg (fun v : V => v.z.im) e1
  have bzi : M c y2.z.im = A d.z.im (M h n1.z.im) := congrArg (fun v : V => v.z.im) e2
  show (⟨⟨M h (A n0.x.re (M (N ratR.one) n1.x.re)), M h (A n0.x.im (M (N ratR.one) n1.x.im))⟩, ⟨M h (A n0.y.re (M (N ratR.one) n1.y.re)), M h (A n0.y.im (M (N ratR.one) n1.y.im))⟩, ⟨M h (A n0.z.re (M (N ratR.one) n1.z.re)), M h (A n0.z.im (M (N ratR.one) n1.z.im))⟩⟩ : V)
    = ⟨⟨M c (A y1.x.re (M (N ratR.one) y2.x.re)), M c (A y1.x.im (M (N ratR.one) y2.x.im))⟩, ⟨M c (A y1.y.re (M (N ratR.one) y2.y.re)), M c (A y1.y.im (M (N ratR.one) y2.y.im))⟩, ⟨M c (A y1.z.re (M (N ratR.one) y2.z.re)), M c (A y1.z.im (M (N ratR.one) y2.z.im))⟩⟩
  rw [sc2 c h d.x.re y1.x.re y2.x.re n0.x.re n1.x.re axr bxr,
    sc2 c h d.x.im y1.x.im y2.x.im n0.x.im n1.x.im axi bxi,
    sc2 c h d.y.re y1.y.re y2.y.re n0.y.re n1.y.re ayr byr,
    sc2 c h d.y.im y1.y.im y2.y.im n0.y.im n1.y.im ayi byi,
    sc2 c h d.z.re y1.z.re y2.z.re n0.z.re n1.z.re azr bzr,
    sc2 c h d.z.im y1.z.im y2.z.im n0.z.im n1.z.im azi bzi]

/-- **The residual of b_{J+1} is c (b_{J+1} - b_{J+2}) on the box.** -/
theorem res_eq (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a : K3 → V) (J : Nat) :
    ∀ k, k ∈ box R → Open.NS.cnRes R nu h a (MidIter.midIt R h nu a (J + 1)) k
      = vsc (cM h nu k) (vadd (MidIter.midIt R h nu a (J + 1) k) (vneg (MidIter.midIt R h nu a (J + 1 + 1) k))) := by
  intro k hk
  have r := mid_res R h nu hh hnu a (MidIter.midIt R h nu a J) k hk
  have e1 := mid_rel R h nu hh hnu a (MidIter.midIt R h nu a J) k hk
  have e2 := mid_rel R h nu hh hnu a (MidIter.midIt R h nu a (J + 1)) k hk
  rw [← it_succ R h nu a J] at r e1
  rw [← it_succ R h nu a (J + 1)] at e2
  exact r.trans (vec2 (cM h nu k) h _ _ _ _ _ e1 e2)

/-- **|x - y| = |y - x|.** -/
theorem abs_swap (x y : Q) : absQ (A x (M (N ratR.one) y)) = absQ (A y (M (N ratR.one) x)) := by
  have e : A x (M (N ratR.one) y) = N (A y (M (N ratR.one) x)) := by lib_ring
  rw [e]
  exact LoSym.abs_neg _

/-- **|x - y| = |y - x| for mode vectors.** -/
theorem vabs_swap (x y : V) : vabs (vadd x (vneg y)) = vabs (vadd y (vneg x)) := by
  show A (A (A (A (A (absQ (A x.x.re (M (N ratR.one) y.x.re))) (absQ (A x.x.im (M (N ratR.one) y.x.im)))) (absQ (A x.y.re (M (N ratR.one) y.y.re)))) (absQ (A x.y.im (M (N ratR.one) y.y.im)))) (absQ (A x.z.re (M (N ratR.one) y.z.re)))) (absQ (A x.z.im (M (N ratR.one) y.z.im)))
    = A (A (A (A (A (absQ (A y.x.re (M (N ratR.one) x.x.re))) (absQ (A y.x.im (M (N ratR.one) x.x.im)))) (absQ (A y.y.re (M (N ratR.one) x.y.re)))) (absQ (A y.y.im (M (N ratR.one) x.y.im)))) (absQ (A y.z.re (M (N ratR.one) x.z.re)))) (absQ (A y.z.im (M (N ratR.one) x.z.im)))
  rw [abs_swap x.x.re y.x.re, abs_swap x.x.im y.x.im, abs_swap x.y.re y.y.re, abs_swap x.y.im y.y.im, abs_swap x.z.re y.z.re, abs_swap x.z.im y.z.im]

/-- **Z(u - w) = Z(w - u).** -/
theorem zm_swap (R : Nat) (h nu : Q) (u w : K3 → V) :
    MidIter.Zm R h nu (fun q => vadd (u q) (vneg (w q))) = MidIter.Zm R h nu (fun q => vadd (w q) (vneg (u q))) := by
  have e1 : wX R (fun q => vadd (u q) (vneg (w q))) = wX R (fun q => vadd (w q) (vneg (u q))) :=
    lsum_congr _ _ (fun q => vabs_swap (u q) (w q)) (box R)
  have e2 : wD R (fun q => vadd (u q) (vneg (w q))) = wD R (fun q => vadd (w q) (vneg (u q))) :=
    lsum_congr _ _ (fun q => congrArg (fun x => M (k2 q) x) (vabs_swap (u q) (w q))) (box R)
  show A (wX R (fun q => vadd (u q) (vneg (w q)))) (M (M h (M nu GalerkinCN.halfQ)) (wD R (fun q => vadd (u q) (vneg (w q)))))
    = A (wX R (fun q => vadd (w q) (vneg (u q)))) (M (M h (M nu GalerkinCN.halfQ)) (wD R (fun q => vadd (w q) (vneg (u q)))))
  rw [e1, e2]

/-- **The Wiener size of the residual of b_{J+1} is at most Z(b_{J+2} - b_{J+1}).** -/
theorem res_wn (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a : K3 → V) (J : Nat) :
    ratPos.nn (A (MidIter.Zm R h nu (MidIter.eM R h nu a (J + 1)))
      (N (WienerRun.wn R (fun k => Open.NS.cnRes R nu h a (MidIter.midIt R h nu a (J + 1)) k)))) := by
  have hc : ∀ k, cM h nu k = A ratR.one (M (M h (M nu GalerkinCN.halfQ)) (k2 k)) := fun k => by
    show A ratR.one (M (M h nu) (M GalerkinCN.halfQ (k2 k))) = A ratR.one (M (M h (M nu GalerkinCN.halfQ)) (k2 k))
    lib_ring
  have hrel : ∀ k, k ∈ box R → Open.NS.cnRes R nu h a (MidIter.midIt R h nu a (J + 1)) k
      = vsc (A ratR.one (M (M h (M nu GalerkinCN.halfQ)) (k2 k)))
          (vadd (MidIter.midIt R h nu a (J + 1) k) (vneg (MidIter.midIt R h nu a (J + 1 + 1) k))) := fun k hk =>
    (res_eq R h nu hh hnu a J k hk).trans (congrArg (fun c : Q =>
      vsc c (vadd (MidIter.midIt R h nu a (J + 1) k) (vneg (MidIter.midIt R h nu a (J + 1 + 1) k)))) (hc k))
  have s := PicardRes.res_le R h (M nu GalerkinCN.halfQ) hh (ratPos.nn_mul _ _ hnu hf_nn)
    (fun q => vadd (MidIter.midIt R h nu a (J + 1) q) (vneg (MidIter.midIt R h nu a (J + 1 + 1) q)))
    (fun k => Open.NS.cnRes R nu h a (MidIter.midIt R h nu a (J + 1)) k) hrel
  exact CxBd.nn_eq _ _ (congrArg (fun z => A z (N (WienerRun.wn R (fun k => Open.NS.cnRes R nu h a (MidIter.midIt R h nu a (J + 1)) k))))
    (zm_swap R h nu (MidIter.midIt R h nu a (J + 1 + 1)) (MidIter.midIt R h nu a (J + 1)))) s

/-- **2^(J+1) times the Wiener size of the residual of b_{J+1} is at most Z(b_1 - b_0).** -/
theorem res_halve (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : M nu GalerkinCN.halfQ ≠ zeroQ)
    (a : K3 → V) (ha : ∀ q, inBox R q = false → a q = vz)
    (hsmall : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48
      (A (A (MidIter.Zm R h nu a) (MidIter.Zm R h nu a)) (A (MidIter.Zm R h nu a) (MidIter.Zm R h nu a))))))) (J : Nat) :
    ratPos.nn (A (MidIter.Zm R h nu (MidIter.eM R h nu a 0))
      (N (M (HalveSeq.tw (J + 1)) (WienerRun.wn R (fun k => Open.NS.cnRes R nu h a (MidIter.midIt R h nu a (J + 1)) k))))) := by
  have hv := MidIter.halve R h nu hh hnu hz a ha hsmall (J + 1)
  have hw := res_wn R h nu hh hnu a J
  have t := HalveSeq.tw_nn (J + 1)
  have hvn : ratPos.nn (M nu GalerkinCN.halfQ) := ratPos.nn_mul _ _ hnu hf_nn
  apply PicardSize.nn_cancel (M nu GalerkinCN.halfQ) _ hvn hz
  generalize WienerRun.wn R (fun k => Open.NS.cnRes R nu h a (MidIter.midIt R h nu a (J + 1)) k) = W at hw ⊢
  generalize MidIter.Zm R h nu (MidIter.eM R h nu a 0) = Z0 at hv ⊢
  generalize MidIter.Zm R h nu (MidIter.eM R h nu a (J + 1)) = Z1 at hv hw
  generalize HalveSeq.tw (J + 1) = T at hv t ⊢
  generalize M nu GalerkinCN.halfQ = v at hv hvn ⊢
  exact CxBd.nn_eq _ (A (A (M v Z0) (N (M T (M v Z1)))) (M (M T v) (A Z1 (N W)))) (by lib_ring)
    (ratPos.nn_add _ _ hv (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ t hvn) hw))

end MidRes

#print axioms MidRes.it_succ
#print axioms MidRes.sc2
#print axioms MidRes.vec2
#print axioms MidRes.res_eq
#print axioms MidRes.abs_swap
#print axioms MidRes.vabs_swap
#print axioms MidRes.zm_swap
#print axioms MidRes.res_wn
#print axioms MidRes.res_halve
