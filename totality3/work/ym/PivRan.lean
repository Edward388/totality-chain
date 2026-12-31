/-
  ym/PivRan — T45, CL1-b3 (Band0, region of BandP, step 47m-15cb): **the range of the pivots**.
    lo hi    if μ |x|² ≤ S(x) ≤ ν |x|² then every pivot of S is between μ and ν
    cu_t     the square of the length of the curl is at most 8 (|A_i|² + |A_j|²)
    cb_nn cb_t   0 ≤ cB(A) ≤ 24 Σ |A_i|²
    ran      **the pivots of the form FF of ym/GridBox are between μ and 24 + μ, for every box and every twist**
  So the range needed in ym/CellThree does not depend on the size of the box, except through μ.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridBox
import ym.CellDbl

namespace PivRan

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open OrthSys OpHodge SiteForm GaugeLow HalfOb BoxShift SiteOrd TreeAll FreeLnk AxOne GridBox
open NumSys (Nm')
open PivAdd (PD pd ok Vc S ev zc ev_zc)
open PivFun (Is su tv)
open ModeSum (su_add su_mul su_nn)
open CellDbl (pvs)
open BoxPiv (pick_t pick_f)
open BoxPlq (cb_e D6)
open BoxAt (nB)
open TorCurl (pm n2)

/-! ## the pivots and the size of the form -/

theorem pv_t (n : Nat) (D : PD (n + 1)) : pvs (n + 1) D n = D.1.1 := pick_t _ _ rfl _
theorem pv_f (n : Nat) (D : PD (n + 1)) (k : Nat) (hk : k < n) : pvs (n + 1) D k = pvs n D.2 k := pick_f _ _ (fun g : k = n => absurd hk (g ▸ Nat.lt_irrefl k)) _

theorem nr_zc : ∀ n, PivMove.nr n (zc n) = ratR.zero
  | 0 => rfl
  | n + 1 => by
    show ratR.add (ratR.mul ratR.zero ratR.zero) (PivMove.nr n (zc n)) = ratR.zero
    rw [nr_zc n]
    lib_ring

/-- the first unit vector -/
theorem s_e (n : Nat) (D : PD (n + 1)) : S (n + 1) D (ratR.one, zc n) = D.1.1 := by
  show ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add ratR.one (ev n D.1.2 (zc n))) (ratR.add ratR.one (ev n D.1.2 (zc n))))) (S n D.2 (zc n)) = _
  rw [ev_zc, PivAdd.s_zc]
  generalize D.1.1 = t
  lib_ring

theorem nr_e (n : Nat) : PivMove.nr (n + 1) (ratR.one, zc n) = ratR.one := by
  show ratR.add (ratR.mul ratR.one ratR.one) (PivMove.nr n (zc n)) = ratR.one
  rw [nr_zc]
  lib_ring

/-- **the pivots from below** -/
theorem lo (μ : Q) (μ0 : ratO.le ratR.zero μ) : ∀ (n : Nat) (D : PD n), (∀ x, ratO.le (ratR.mul μ (PivMove.nr n x)) (S n D x)) → ∀ k, k < n → ratO.le μ (pvs n D k)
  | 0, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, D, H, k, hk => by
    cases Nat.lt_or_ge k n with
    | inr l =>
      have e : k = n := Nat.le_antisymm (Nat.le_of_lt_succ hk) l
      rw [e, pv_t]
      have h := H (ratR.one, zc n)
      rw [s_e, nr_e] at h
      refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) h
      lib_ring
    | inl l =>
      rw [pv_f n D k l]
      refine lo μ μ0 n D.2 (fun y => ?_) k l
      have h := H (ratR.neg (ev n D.1.2 y), y)
      have e1 : S (n + 1) D (ratR.neg (ev n D.1.2 y), y) = S n D.2 y := by
        show ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add (ratR.neg (ev n D.1.2 y)) (ev n D.1.2 y)) (ratR.add (ratR.neg (ev n D.1.2 y)) (ev n D.1.2 y)))) (S n D.2 y) = _
        generalize ev n D.1.2 y = u
        generalize S n D.2 y = v
        generalize D.1.1 = t
        lib_ring
      rw [e1] at h
      refine ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ μ0 ?_) h
      show ratO.le (PivMove.nr n y) (ratR.add (ratR.mul (ratR.neg (ev n D.1.2 y)) (ratR.neg (ev n D.1.2 y))) (PivMove.nr n y))
      refine of_cert ratR ratO _ _ _ (TwistGap.sq0 ratR ratO (ratR.neg (ev n D.1.2 y))) ?_
      generalize ratR.neg (ev n D.1.2 y) = u
      generalize PivMove.nr n y = v
      lib_ring

/-- **the pivots from above** -/
theorem hi (ν : Q) : ∀ (n : Nat) (D : PD n), ok n D → (∀ x, ratO.le (S n D x) (ratR.mul ν (PivMove.nr n x))) → ∀ k, k < n → ratO.le (pvs n D k) ν
  | 0, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, D, o, H, k, hk => by
    cases Nat.lt_or_ge k n with
    | inr l =>
      have e : k = n := Nat.le_antisymm (Nat.le_of_lt_succ hk) l
      rw [e, pv_t]
      have h := H (ratR.one, zc n)
      rw [s_e, nr_e] at h
      refine ratO.le_trans _ _ _ h (R2aAbs.leq ratR ratO _ _ ?_)
      lib_ring
    | inl l =>
      rw [pv_f n D k l]
      refine hi ν n D.2 o.2 (fun y => ?_) k l
      have h := H (ratR.zero, y)
      have e1 : ratO.le (S n D.2 y) (S (n + 1) D (ratR.zero, y)) := by
        show ratO.le _ (ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add ratR.zero (ev n D.1.2 y)) (ratR.add ratR.zero (ev n D.1.2 y)))) (S n D.2 y))
        refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ o.1.1 (TwistGap.sq0 ratR ratO (ratR.add ratR.zero (ev n D.1.2 y)))) ?_
        generalize ratR.add ratR.zero (ev n D.1.2 y) = u
        generalize S n D.2 y = v
        lib_ring
      refine ratO.le_trans _ _ _ e1 (ratO.le_trans _ _ _ h (R2aAbs.leq ratR ratO _ _ ?_))
      show ratR.mul ν (ratR.add (ratR.mul ratR.zero ratR.zero) (PivMove.nr n y)) = _
      generalize PivMove.nr n y = v
      lib_ring

/-! ## the size of the curl form -/

/-- the constant 24 -/
def Kc : Q := ratR.mul (ratR.mul (ratR.mul OpHodge.t2 OpHodge.t2) OpHodge.t2) (ratR.add OpHodge.t2 ratR.one)

theorem kc_nn : ratO.le ratR.zero Kc := by
  have o := RootLow.o1
  have t0 : ratO.le ratR.zero OpHodge.t2 := nn_add ratR ratO _ _ o o
  exact ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ t0 t0) t0) (nn_add ratR ratO _ _ t0 o)

section
variable {X : Type} {s : (X → Q) → Q} (hs : Sm s) (U R : Nat → (X → Q) → X → Q) (o : ∀ i, Ob s s (U i) (R i) ratR.one) (V : Nat) (κ : Nat → X) (κ' : X → Nat) (hN : Nm' s V κ κ')

include hN in
theorem s_nn (f : X → Q) (h : ∀ x, ratO.le ratR.zero (f x)) : ratO.le ratR.zero (s f) := by
  rw [hN.2.2.2]
  exact su_nn V _ (fun _ _ => h _)

include hs o in
theorem nm_U (i : Nat) (f : X → Q) : nm (s := s) (U i f) = nm (s := s) f := (pars hs (o i) f).trans (ratR.one_mul _)

include hs o hN in
/-- **the size of the curl** -/
theorem cu_t (A : Nat → X → Q) (i j : Nat) : ratO.le (nm (s := s) (cu U A i j)) (ratR.mul (ratR.mul (ratR.mul OpHodge.t2 OpHodge.t2) OpHodge.t2) (ratR.add (nm (s := s) (A i)) (nm (s := s) (A j)))) := by
  have a := s_nn V κ κ' hN (fun x => ratR.add (ratR.mul (ratR.mul OpHodge.t2 OpHodge.t2) (ratR.add (ratR.add (ratR.mul (U i (A j) x) (U i (A j) x)) (ratR.mul (A j x) (A j x))) (ratR.add (ratR.mul (U j (A i) x) (U j (A i) x)) (ratR.mul (A i x) (A i x)))))
      (ratR.mul (ratR.neg ratR.one) (ratR.mul (cu U A i j x) (cu U A i j x)))) (fun x => by
    unfold cu df OpHodge.t2
    generalize U i (A j) x = p
    generalize A j x = q
    generalize U j (A i) x = r
    generalize A i x = t
    have sq := TwistGap.sq0 ratR ratO
    refine ratO.le_trans _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (sq (ratR.add p q)) (sq (ratR.add p r))) (nn_add ratR ratO _ _ (sq (ratR.add p (ratR.neg t))) (sq (ratR.add q (ratR.neg r)))))
      (nn_add ratR ratO _ _ (sq (ratR.add q t)) (sq (ratR.add r t)))) (R2aAbs.leq ratR ratO _ _ ?_)
    lib_ring)
  rw [hs.ad, hs.ml, hs.ml, hs.ad, hs.ad, hs.ad] at a
  have e1 : s (fun x => ratR.mul (U i (A j) x) (U i (A j) x)) = nm (s := s) (A j) := nm_U hs U R o i (A j)
  have e2 : s (fun x => ratR.mul (U j (A i) x) (U j (A i) x)) = nm (s := s) (A i) := nm_U hs U R o j (A i)
  rw [e1, e2] at a
  refine of_cert ratR ratO _ _ _ a ?_
  show ratR.add (ratR.mul (ratR.mul (ratR.mul OpHodge.t2 OpHodge.t2) OpHodge.t2) (ratR.add (nm (s := s) (A i)) (nm (s := s) (A j)))) (ratR.neg (nm (s := s) (cu U A i j))) =
    ratR.add (ratR.mul (ratR.mul OpHodge.t2 OpHodge.t2) (ratR.add (ratR.add (nm (s := s) (A j)) (nm (s := s) (A j))) (ratR.add (nm (s := s) (A i)) (nm (s := s) (A i))))) (ratR.mul (ratR.neg ratR.one) (nm (s := s) (cu U A i j)))
  generalize nm (s := s) (cu U A i j) = x
  generalize nm (s := s) (A i) = y
  generalize nm (s := s) (A j) = z
  unfold OpHodge.t2
  lib_ring

include hs o hN in
/-- **the size of the curl form** -/
theorem cb_t (A : Nat → X → Q) : ratO.le (cB (s := s) U 4 A) (ratR.mul Kc (su 4 (fun i => nm (s := s) (A i)))) := by
  rw [cb_e hs U A]
  have c := cu_t hs U R o V κ κ' hN A
  have sb := fun i j => to_sub ratR ratO _ _ (c i j)
  show ratO.le (ratR.add (nm (s := s) (cu U A 0 1)) (ratR.add (nm (s := s) (cu U A 0 2)) (ratR.add (nm (s := s) (cu U A 0 3)) (ratR.add (nm (s := s) (cu U A 1 2)) (ratR.add (nm (s := s) (cu U A 1 3)) (ratR.add (nm (s := s) (cu U A 2 3)) ratR.zero))))))
    (ratR.mul Kc (ratR.add (nm (s := s) (A 3)) (ratR.add (nm (s := s) (A 2)) (ratR.add (nm (s := s) (A 1)) (ratR.add (nm (s := s) (A 0)) ratR.zero)))))
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (sb 0 1) (sb 0 2)) (nn_add ratR ratO _ _ (sb 0 3) (sb 1 2))) (nn_add ratR ratO _ _ (sb 1 3) (sb 2 3))) ?_
  generalize nm (s := s) (cu U A 0 1) = x1
  generalize nm (s := s) (cu U A 0 2) = x2
  generalize nm (s := s) (cu U A 0 3) = x3
  generalize nm (s := s) (cu U A 1 2) = x4
  generalize nm (s := s) (cu U A 1 3) = x5
  generalize nm (s := s) (cu U A 2 3) = x6
  generalize nm (s := s) (A 0) = y0
  generalize nm (s := s) (A 1) = y1
  generalize nm (s := s) (A 2) = y2
  generalize nm (s := s) (A 3) = y3
  unfold Kc OpHodge.t2
  lib_ring

include hs hN in
theorem cb_nn (A : Nat → X → Q) : ratO.le ratR.zero (cB (s := s) U 4 A) := by
  rw [cb_e hs U A]
  have n := fun i j => nm_nn V κ κ' hN (cu U A i j)
  exact nn_add ratR ratO _ _ (n 0 1) (nn_add ratR ratO _ _ (n 0 2) (nn_add ratR ratO _ _ (n 0 3) (nn_add ratR ratO _ _ (n 1 2) (nn_add ratR ratO _ _ (n 1 3) (nn_add ratR ratO _ _ (n 2 3) (ratO.le_refl _))))))
end

/-! ## the form of the action -/

section
variable {i j : Nat} {T : Trs i j} (S' : Sg T) (w0 w1 w2 w3 : Q × Q)

theorem f0_nn (x : Nat → Q) : ratO.le ratR.zero (F0 S' w0 w1 w2 w3 x) :=
  nn_add ratR ratO _ _ (cb_nn (sm_d (S1_sm i j) (S1_sm i j)) _ _ _ _ (roots T.hN) _) (cb_nn (S1_sm i j) _ _ _ _ (N1 T) _)

/-- **the form of the action is at most 24 |x|²** -/
theorem f0_t (h0 : PowTree.C1 w0) (h1 : PowTree.C1 w1) (h2 : PowTree.C1 w2) (h3 : PowTree.C1 w3) (x : Nat → Q) : ratO.le (F0 S' w0 w1 w2 w3 x) (ratR.mul Kc (su (T.b + S'.b) (fun l => ratR.mul (x l) (x l)))) := by
  have m1 : su 4 (fun d => nm (s := S1 i j) (gB S' (ca T x) d)) = su S'.b (fun l => ratR.mul (ca T x l) (ca T x l)) := CurlPiv.mass 1 T.v S'.b T.κ T.κ' (N1 T) S'.σ S'.t1 S'.t2 S'.hb (ca T x)
  have m2 : su 4 (fun d => nm (s := sd (S1 i j) (S1 i j)) (fB T x d)) = su T.b (fun l => ratR.mul (x l) (x l)) := CurlPiv.mass 2 (T.v + T.v) T.b (Kr T.v T.κ) (Kr' T.v T.κ') (roots T.hN) T.σ T.t1 T.t2 T.hb x
  have a := cb_t (sm_d (S1_sm i j) (S1_sm i j)) (bU i w0 j w1 w2 w3) (bR i w0 j w1 w2 w3) (BoxShift.box i j w0 w1 w2 w3 h0 h1 h2 h3).1.ob _ _ _ (roots T.hN) (fB T x)
  have b := cb_t (S1_sm i j) (tU (nB i j)) _ (ob_1 i j) _ _ _ (N1 T) (gB S' (ca T x))
  rw [m2] at a
  rw [m1] at b
  rw [BoxPiv.su_spl]
  unfold F0
  show ratO.le _ (ratR.mul Kc (ratR.add (su S'.b (fun l => ratR.mul (ca T x l) (ca T x l))) (su T.b (fun l => ratR.mul (x l) (x l)))))
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (to_sub ratR ratO _ _ b)) ?_
  generalize su S'.b (fun l => ratR.mul (ca T x l) (ca T x l)) = y1
  generalize su T.b (fun l => ratR.mul (x l) (x l)) = y2
  generalize Kc = k
  lib_ring

/-- **the range of the pivots** -/
theorem ran (h0 : PowTree.C1 w0) (h1 : PowTree.C1 w1) (h2 : PowTree.C1 w2) (h3 : PowTree.C1 w3) (μ : Q) (μ0 : ratO.le ratR.zero μ) (E : PD (T.b + S'.b)) (hE : Is (T.b + S'.b) E (FF S' w0 w1 w2 w3 μ)) :
    ∀ k, k < T.b + S'.b → ratO.le μ (pvs (T.b + S'.b) E k) ∧ ratO.le (pvs (T.b + S'.b) E k) (ratR.add Kc μ) := fun k hk => by
  refine ⟨lo μ μ0 _ E (fun x => ?_) k hk, hi _ _ E hE.1 (fun x => ?_) k hk⟩
  · rw [← PivFun.sur _ x, hE.2, PivFun.nr_tv, GridBox.mass]
    refine of_cert ratR ratO _ _ _ (f0_nn S' w0 w1 w2 w3 (PivFun.fe _ x)) ?_
    generalize F0 S' w0 w1 w2 w3 (PivFun.fe _ x) = y1
    generalize su (T.b + S'.b) (fun i => ratR.mul (PivFun.fe _ x i) (PivFun.fe _ x i)) = y2
    lib_ring
  · rw [← PivFun.sur _ x, hE.2, PivFun.nr_tv, GridBox.mass]
    refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ (f0_t S' w0 w1 w2 w3 h0 h1 h2 h3 (PivFun.fe _ x))) ?_
    generalize F0 S' w0 w1 w2 w3 (PivFun.fe _ x) = y1
    generalize su (T.b + S'.b) (fun i => ratR.mul (PivFun.fe _ x i) (PivFun.fe _ x i)) = y2
    generalize Kc = k'
    lib_ring
end

end PivRan
#print axioms PivRan.pv_t
#print axioms PivRan.pv_f
#print axioms PivRan.nr_zc
#print axioms PivRan.s_e
#print axioms PivRan.nr_e
#print axioms PivRan.lo
#print axioms PivRan.hi
#print axioms PivRan.kc_nn
#print axioms PivRan.s_nn
#print axioms PivRan.nm_U
#print axioms PivRan.cu_t
#print axioms PivRan.cb_t
#print axioms PivRan.cb_nn
#print axioms PivRan.f0_nn
#print axioms PivRan.f0_t
#print axioms PivRan.ran
