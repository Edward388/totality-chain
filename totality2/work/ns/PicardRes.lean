/-
  ns/PicardRes.lean — T37 goal G795cnB-S6c2 (the residual of a Picard iterate is the scaled difference): if the next
  Picard iterate y solves, on the box,
      c_k y_k = a_k + h N(x)_k                         (c_k = 1 + h nu |k|^2)
  then the iterate x itself solves the residual implicit step of ns/WienerRun,
      c_k x_k = (a_k + r_k) + h N(x)_k      with      r_k = c_k (x_k - y_k),
  and the Wiener size of this residual is at most the weighted size of the difference e = x - y:
      sum_box |r| <= X_e + h nu D_e                    (X = sum_box |.|, D = sum_box |k|^2 |.|).
  With ns/PicardContr (the weighted size halves at every iteration) and ns/HalveSeq this makes the residual of the
  j-th iterate at most 2^(-j) times the first difference.
    sc_res        the rational identity behind one component
    vec_res       the vector form
    pic_res       the residual relation on the box
    lsum_res      linearity of the box sum used below
    res_le        the size bound
  Lean 4 core plus ns/PicardBall, ns/WienerRun. Proofs by hand.
-/
import ns.PicardBall
import ns.WienerRun

namespace PicardRes
open LibRat LibRing GalerkinQ FlatV BdLip CxBd ShiftSum VAbs WienerImp WienerImpStep PicardBall WienerRun

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **c x = (a + c (x - y)) + h n when c y = a + h n.** -/
theorem sc_res (c h x y a n : Q) (e : M c y = A a (M h n)) :
    M c x = A (A a (M c (A x (M (N ratR.one) y)))) (M h n) := by
  calc M c x = A (M c (A x (M (N ratR.one) y))) (M c y) := by lib_ring
    _ = A (M c (A x (M (N ratR.one) y))) (A a (M h n)) := by rw [e]
    _ = A (A a (M c (A x (M (N ratR.one) y)))) (M h n) := by
          generalize M c (A x (M (N ratR.one) y)) = d
          lib_ring

/-- **The vector form.** -/
theorem vec_res (c h : Q) (a x y n : V) (hy : vsc c y = vadd a (vsc h n)) :
    vsc c x = vadd (vadd a (vsc c (vadd x (vneg y)))) (vsc h n) := by
  have xr : M c y.x.re = A a.x.re (M h n.x.re) := congrArg (fun v : V => v.x.re) hy
  have xi : M c y.x.im = A a.x.im (M h n.x.im) := congrArg (fun v : V => v.x.im) hy
  have yr : M c y.y.re = A a.y.re (M h n.y.re) := congrArg (fun v : V => v.y.re) hy
  have yi : M c y.y.im = A a.y.im (M h n.y.im) := congrArg (fun v : V => v.y.im) hy
  have zr : M c y.z.re = A a.z.re (M h n.z.re) := congrArg (fun v : V => v.z.re) hy
  have zi : M c y.z.im = A a.z.im (M h n.z.im) := congrArg (fun v : V => v.z.im) hy
  show (⟨⟨M c x.x.re, M c x.x.im⟩, ⟨M c x.y.re, M c x.y.im⟩, ⟨M c x.z.re, M c x.z.im⟩⟩ : V)
    = ⟨⟨A (A a.x.re (M c (A x.x.re (M (N ratR.one) y.x.re)))) (M h n.x.re),
        A (A a.x.im (M c (A x.x.im (M (N ratR.one) y.x.im)))) (M h n.x.im)⟩,
      ⟨A (A a.y.re (M c (A x.y.re (M (N ratR.one) y.y.re)))) (M h n.y.re),
        A (A a.y.im (M c (A x.y.im (M (N ratR.one) y.y.im)))) (M h n.y.im)⟩,
      ⟨A (A a.z.re (M c (A x.z.re (M (N ratR.one) y.z.re)))) (M h n.z.re),
        A (A a.z.im (M c (A x.z.im (M (N ratR.one) y.z.im)))) (M h n.z.im)⟩⟩
  rw [sc_res c h x.x.re y.x.re a.x.re n.x.re xr, sc_res c h x.x.im y.x.im a.x.im n.x.im xi,
    sc_res c h x.y.re y.y.re a.y.re n.y.re yr, sc_res c h x.y.im y.y.im a.y.im n.y.im yi,
    sc_res c h x.z.re y.z.re a.z.re n.z.re zr, sc_res c h x.z.im y.z.im a.z.im n.z.im zi]

/-- **The iterate x solves the residual implicit step with r = c (x - y).** -/
theorem pic_res (R : Nat) (h nu : Q) (a x y : K3 → V)
    (hy : ∀ k, k ∈ box R → vsc (A ratR.one (M (M h nu) (k2 k))) (y k) = vadd (a k) (vsc h (nonlin R x k))) :
    ∀ k, k ∈ box R → vsc (A ratR.one (M (M h nu) (k2 k))) (x k)
      = vadd (vadd (a k) (vsc (A ratR.one (M (M h nu) (k2 k))) (vadd (x k) (vneg (y k))))) (vsc h (nonlin R x k)) :=
  fun k hk => vec_res _ h (a k) (x k) (y k) (nonlin R x k) (hy k hk)

/-- **sum ((1 + c w) e - r) = (sum e + c sum w e) - sum r.** -/
theorem lsum_res (e r w : K3 → Q) (c : Q) : ∀ l : List K3,
    lsumK (fun k => A (M (A ratR.one (M c (w k))) (e k)) (N (r k))) l
      = A (A (lsumK e l) (M c (lsumK (fun k => M (w k) (e k)) l))) (N (lsumK r l))
  | [] => by
    show ratR.zero = A (A ratR.zero (M c ratR.zero)) (N ratR.zero)
    lib_ring
  | k :: ks => by
    show A (A (M (A ratR.one (M c (w k))) (e k)) (N (r k)))
        (lsumK (fun k => A (M (A ratR.one (M c (w k))) (e k)) (N (r k))) ks)
      = A (A (A (e k) (lsumK e ks)) (M c (A (M (w k) (e k)) (lsumK (fun k => M (w k) (e k)) ks))))
        (N (A (r k) (lsumK r ks)))
    rw [lsum_res e r w c ks]
    generalize lsumK e ks = E
    generalize lsumK (fun k => M (w k) (e k)) ks = W
    generalize lsumK r ks = S
    generalize w k = wk
    generalize e k = ek
    generalize r k = rk
    lib_ring

/-- **sum_box |r| <= X_e + h nu D_e when r = c e on the box.** -/
theorem res_le (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (e r : K3 → V)
    (hrel : ∀ k, k ∈ box R → r k = vsc (A ratR.one (M (M h nu) (k2 k))) (e k)) :
    ratPos.nn (A (A (wX R e) (M (M h nu) (wD R e))) (N (wn R r))) := by
  have hm : ∀ q, q ∈ box R →
      ratPos.nn (A (M (A ratR.one (M (M h nu) (k2 q))) (vabs (e q))) (N (vabs (r q)))) := fun q hq => by
    rw [hrel q hq]
    exact vabs_sc_le _ (e q)
      (ratPos.nn_add _ _ ex_one_nn (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh hnu) (GridCoer.k2_nn q)))
  have s := lsum_nn_mem _ (box R) hm
  rw [lsum_res (fun q => vabs (e q)) (fun q => vabs (r q)) k2 (M h nu) (box R)] at s
  exact s

end PicardRes

#print axioms PicardRes.sc_res
#print axioms PicardRes.vec_res
#print axioms PicardRes.pic_res
#print axioms PicardRes.lsum_res
#print axioms PicardRes.res_le
