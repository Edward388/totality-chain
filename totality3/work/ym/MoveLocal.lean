/-
  ym/MoveLocal — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47c-1): the cost of a move counts only the links and the
  plaquettes which it touches.
  r marks the links which may move: the displacements g, h are 1 at every other link.  A plaquette is touched if one of its links is marked.
    ct         the number of marked elements of a list
    act        the second difference of the action is at most a n 2τ + b m 40 t², n the marked links of L, m the touched plaquettes of P
    step       **the inequality of one step for the truncated kernel of a slice with this cost**
  In ym/FlatStep and ym/TrunStep all links and all plaquettes are counted.  When only the three closing links of ym/SliceTree move, n = 3
  and m is at most 12 for every box; these two numbers are not computed here.
  Lean 4 core only, no axioms.
-/
import ym.TrunStep

namespace MoveLocal

open YMChain QBinom UVRec SheetSum RectStokes GaussSum CellLoss PathShift PlaqMove FlatStep
open TwistGap hiding cs
open SU2Char (cN)

/-- the number of marked elements -/
def ct {B : Type} (f : B → Bool) : List B → Nat
  | [] => 0
  | b :: l => cond (f b) (ct f l + 1) (ct f l)

/-- a plaquette with a marked link -/
def rp {A : Type} (r : A → Bool) (p : A × A × A × A) : Bool := r p.1 || (r p.2.1 || (r p.2.2.1 || r p.2.2.2))

theorem or_f (a b : Bool) (h : (a || b) = false) : a = false ∧ b = false := by
  cases a with
  | true => exact Bool.noConfusion h
  | false => exact ⟨rfl, h⟩

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sm_cd {B : Type} (f : B → Bool) (c : R) : ∀ l : List B, sm K (fun b => cond (f b) c K.zero) l = K.mul (cN K (ct f l)) c
  | [] => by
    show K.zero = K.mul K.zero c
    lib_ring
  | b :: l => by
    show K.add (cond (f b) c K.zero) (sm K (fun b => cond (f b) c K.zero) l) = K.mul (cN K (cond (f b) (ct f l + 1) (ct f l))) c
    rw [sm_cd f c l]
    cases f b with
    | false => exact K.zero_add _
    | true =>
      show K.add c (K.mul (cN K (ct f l)) c) = K.mul (K.add K.one (cN K (ct f l))) c
      generalize cN K (ct f l) = z
      lib_ring

section
variable {A : Type} (r : A → Bool)

/-- a plaquette without marked links does not change -/
theorem pl_one (x g : A → H4 R) (hr : ∀ l, r l = false → g l = qo K) (p : A × A × A × A) (h : rp r p = false) : pl K (mv K x g) p = pl K x p := by
  obtain ⟨h1, h'⟩ := or_f _ _ h
  obtain ⟨h2, h''⟩ := or_f _ _ h'
  obtain ⟨h3, h4⟩ := or_f _ _ h''
  have e : ∀ l, r l = false → mv K x g l = x l := fun l hl => by
    unfold mv
    rw [hr l hl, qm_one]
  unfold pl
  rw [e _ h1, e _ h2, e _ h3, e _ h4]

theorem inv_one (g : A → H4 R) (hr : ∀ l, r l = false → g l = qo K) : ∀ l, r l = false → inv K g l = qo K := fun l hl => by
  unfold inv
  rw [hr l hl, SliceGp.qc_o]

variable (rt : Rt K O)

include rt in
theorem pl_loc (h1 : O.le K.zero K.one) (t : R) (t0 : O.le K.zero t) (x g : A → H4 R) (ux : ∀ l, qn K (x l) = K.one) (dg : ∀ l, Dp K O t (g l)) (hr : ∀ l, r l = false → g l = qo K)
    (p : A × A × A × A) :
    O.le (K.add (K.add (pl K x p) (pl K x p)) (K.neg (cond (rp r p) (K.mul (cN K 20) (K.mul t t)) K.zero))) (K.add (pl K (mv K x g) p) (pl K (mv K x (inv K g)) p)) := by
  cases h : rp r p with
  | true => exact pl_move K O rt h1 t t0 x g ux dg p
  | false =>
    rw [pl_one K r x g hr p h, pl_one K r x (inv K g) (inv_one K r g hr) p h]
    refine of_cert K O _ _ _ (O.le_refl K.zero) ?_
    show K.add (K.add (pl K x p) (pl K x p)) (K.neg (K.add (K.add (pl K x p) (pl K x p)) (K.neg K.zero))) = K.zero
    generalize pl K x p = u
    lib_ring

include rt in
theorem up_loc (h1 : O.le K.zero K.one) (t : R) (t0 : O.le K.zero t) (P : List (A × A × A × A)) (x g : A → H4 R) (ux : ∀ l, qn K (x l) = K.one) (dg : ∀ l, Dp K O t (g l))
    (hr : ∀ l, r l = false → g l = qo K) :
    O.le (K.add (K.add (up K P x) (up K P x)) (K.neg (K.mul (cN K (ct (rp r) P)) (K.mul (cN K 20) (K.mul t t))))) (K.add (up K P (mv K x g)) (up K P (mv K x (inv K g)))) := by
  have m := sm_mo K O _ _ P (fun p _ => pl_loc K O r rt h1 t t0 x g ux dg hr p)
  have e : sm K (fun p => K.neg (cond (rp r p) (K.mul (cN K 20) (K.mul t t)) K.zero)) P = K.neg (K.mul (cN K (ct (rp r) P)) (K.mul (cN K 20) (K.mul t t))) := by
    rw [← sm_cd K (rp r) _ P]
    refine Eq.trans (sm_cg K _ (fun p => K.mul (K.neg K.one) (cond (rp r p) (K.mul (cN K 20) (K.mul t t)) K.zero)) (fun p => ?_) P) ?_
    · generalize cond (rp r p) (K.mul (cN K 20) (K.mul t t)) K.zero = u
      lib_ring
    · rw [sm_sc]
      generalize sm K (fun p => cond (rp r p) (K.mul (cN K 20) (K.mul t t)) K.zero) P = u
      lib_ring
  rw [sm_ad, sm_ad, sm_ad, e] at m
  exact m

theorem tp_loc (h1 : O.le K.zero K.one) (τ : R) (L : List A) (x y g h : A → H4 R) (ux : ∀ l, qn K (x l) = K.one) (uy : ∀ l, qn K (y l) = K.one)
    (ug : ∀ l, qn K (g l) = K.one) (uh : ∀ l, qn K (h l) = K.one) (cm : ∀ l, qm K (g l) (qc K (h l)) = qm K (qc K (h l)) (g l))
    (ht : ∀ l, O.le (K.add K.one (K.neg (qm K (g l) (qc K (h l))).w)) τ) (hr : ∀ l, r l = false → g l = qo K) (hr' : ∀ l, r l = false → h l = qo K) :
    O.le (K.add (K.add (tp K L x y) (tp K L x y)) (K.neg (K.mul (cN K (ct r L)) (K.add τ τ)))) (K.add (tp K L (mv K x g) (mv K y h)) (tp K L (mv K x (inv K g)) (mv K y (inv K h)))) := by
  have m := StepCost.many K O h1 x y g h ux uy ug uh cm L
  have b := sm_mo K O (fun l => K.add (K.add K.one (K.neg (qm K (g l) (qc K (h l))).w)) (K.add K.one (K.neg (qm K (g l) (qc K (h l))).w))) (fun l => cond (r l) (K.add τ τ) K.zero) L (fun l _ => by
    cases e' : r l with
    | true =>
      have e := to_sub K O _ _ (ht l)
      refine of_cert K O _ _ _ (nn_add K O _ _ e e) ?_
      show K.add (K.add τ τ) _ = _
      generalize (qm K (g l) (qc K (h l))).w = z
      lib_ring
    | false =>
      rw [hr l e', hr' l e', SliceGp.qc_o, qm_one]
      refine of_cert K O _ _ _ (O.le_refl K.zero) ?_
      show K.add K.zero (K.neg (K.add (K.add K.one (K.neg K.one)) (K.add K.one (K.neg K.one)))) = K.zero
      lib_ring)
  rw [sm_cd] at b
  refine O.le_trans _ _ _ (of_cert K O _ _ _ (to_sub K O _ _ b) ?_) m
  show K.add (K.add (K.add (tp K L x y) (tp K L x y)) (K.neg (sm K _ L))) (K.neg (K.add (K.add (tp K L x y) (tp K L x y)) (K.neg (K.mul (cN K (ct r L)) (K.add τ τ))))) = _
  generalize tp K L x y = u
  generalize K.mul (cN K (ct r L)) (K.add τ τ) = w
  lib_ring

variable (a b : R) (a0 : O.le K.zero a) (b0 : O.le K.zero b) (L : List A) (P : List (A × A × A × A))

include rt a0 b0 in
/-- **the second difference of the action, counting what is touched** -/
theorem act (h1 : O.le K.zero K.one) (t τ : R) (t0 : O.le K.zero t) (x y g h : A → H4 R) (ux : ∀ l, qn K (x l) = K.one) (uy : ∀ l, qn K (y l) = K.one)
    (dg : ∀ l, Dp K O t (g l)) (dh : ∀ l, Dp K O t (h l)) (cm : ∀ l, qm K (g l) (qc K (h l)) = qm K (qc K (h l)) (g l))
    (ht : ∀ l, O.le (K.add K.one (K.neg (qm K (g l) (qc K (h l))).w)) τ) (hr : ∀ l, r l = false → g l = qo K) (hr' : ∀ l, r l = false → h l = qo K) :
    O.le (K.add (K.neg (cs K a b τ t (ct r L) (ct (rp r) P))) (K.add (ac K a b L P x y) (ac K a b L P x y)))
      (K.add (ac K a b L P (mv K x g) (mv K y h)) (ac K a b L P (mv K x (inv K g)) (mv K y (inv K h)))) := by
  have m1 := O.mul_nonneg _ _ a0 (to_sub K O _ _ (tp_loc K O r h1 τ L x y g h ux uy (fun l => (dg l).un) (fun l => (dh l).un) cm ht hr hr'))
  have m2 := O.mul_nonneg _ _ b0 (nn_add K O _ _ (to_sub K O _ _ (up_loc K O r rt h1 t t0 P x g ux dg hr)) (to_sub K O _ _ (up_loc K O r rt h1 t t0 P y h uy dh hr')))
  refine of_cert K O _ _ _ (nn_add K O _ _ m1 m2) ?_
  unfold ac cs
  generalize tp K L x y = z1
  generalize tp K L (mv K x g) (mv K y h) = z2
  generalize tp K L (mv K x (inv K g)) (mv K y (inv K h)) = z3
  generalize up K P x = u1
  generalize up K P y = u2
  generalize up K P (mv K x g) = u3
  generalize up K P (mv K y h) = u4
  generalize up K P (mv K x (inv K g)) = u5
  generalize up K P (mv K y (inv K h)) = u6
  generalize cN K (ct r L) = n
  generalize cN K (ct (rp r) P) = m
  generalize cN K 20 = c
  lib_ring
end

/-! ## the truncated kernel of a slice -/

section
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing SliceGp TrunStep

variable (n : Nat) (r : Nat → Bool) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b)
variable (N d : Nat) (hN : ratO.le (ratR.mul (cN ratR 8) (Mx a b L P)) (cN ratR (N + 1))) (t τ c κ : Q) (t0 : ratO.le ratR.zero t) (c0 : ratO.le ratR.zero c)
  (hc : ratO.le (cs ratR a b τ t (ct r L) (ct (rp r) P)) c) (hκ : ratO.le (ratR.mul (cN ratR (2 ^ d + 1)) (ExpGain.ex (N + d + (N + d)) c)) (ratR.mul (cN ratR (2 ^ d)) κ))

/-- the displacement is 1 at the links which are not marked -/
def Off (g : Cf ratR n) : Prop := ∀ l, r l = false → vl ratR n g l = qo ratR

include a0 b0 t0 in
theorem s2_loc (g h : Cf ratR n) (T : Two n t τ g h) (hg : Off n r g) (hh : Off n r h) (x y : Cf ratR n) :
    ratO.le (GroupMv.s2 ratR (cfG ratR n) (ax ratR a b L P n) g h x y) (cs ratR a b τ t (ct r L) (ct (rp r) P)) := by
  have m := act ratR ratO r PolyLoss.rtQ a b a0 b0 L P one_nn t τ t0 (vl ratR n x) (vl ratR n y) (vl ratR n g) (vl ratR n h) (vl_un ratR n x) (vl_un ratR n y) T.dg T.dh T.cm T.ht hg hh
  have e1 : ax ratR a b L P n ((cfG ratR n).mu x g) ((cfG ratR n).mu y h) = ac ratR a b L P (mv ratR (vl ratR n x) (vl ratR n g)) (mv ratR (vl ratR n y) (vl ratR n h)) :=
    ac_cg ratR a b L P _ _ _ _ (vl_mu ratR n x g) (vl_mu ratR n y h)
  have e2 : ax ratR a b L P n ((cfG ratR n).mu x ((cfG ratR n).iv g)) ((cfG ratR n).mu y ((cfG ratR n).iv h)) = ac ratR a b L P (mv ratR (vl ratR n x) (inv ratR (vl ratR n g))) (mv ratR (vl ratR n y) (inv ratR (vl ratR n h))) :=
    ac_cg ratR a b L P _ _ _ _ (fun l => by rw [vl_mu, vl_iv]; rfl) (fun l => by rw [vl_mu, vl_iv]; rfl)
  unfold GroupMv.s2
  rw [e1, e2]
  refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ m) ?_
  have e0 : ax ratR a b L P n x y = ac ratR a b L P (vl ratR n x) (vl ratR n y) := rfl
  rw [e0]
  generalize ac ratR a b L P (vl ratR n x) (vl ratR n y) = u
  generalize ac ratR a b L P (mv ratR (vl ratR n x) (vl ratR n g)) (mv ratR (vl ratR n y) (vl ratR n h)) = v
  generalize ac ratR a b L P (mv ratR (vl ratR n x) (inv ratR (vl ratR n g))) (mv ratR (vl ratR n y) (inv ratR (vl ratR n h))) = z
  generalize cs ratR a b τ t (ct r L) (ct (rp r) P) = c
  lib_ring

include a0 b0 hN t0 c0 hc hκ in
/-- **one step of the truncated kernel** -/
theorem step (g h : Cf ratR n) (T : Two n t τ g h) (hg : Off n r g) (hh : Off n r h) (x y : Cf ratR n) :
    ratO.le (ratR.mul (Ve n a b L P (N + d) x y) (Ve n a b L P (N + d) x y))
      (ratR.mul κ (ratR.mul (Ve n a b L P (N + d) ((cfG ratR n).mu x g) ((cfG ratR n).mu y h)) (Ve n a b L P (N + d) ((cfG ratR n).mu x ((cfG ratR n).iv g)) ((cfG ratR n).mu y ((cfG ratR n).iv h))))) := by
  have s := ratO.le_trans _ _ _ (s2_loc n r a b L P a0 b0 t τ t0 g h T hg hh x y) hc
  have e : ∀ x y, Ve n a b L P (N + d) x y = ExpGain.ex (N + d) (ratR.add (ax ratR a b L P n x y) (Mx a b L P)) := fun x y => po_cof _ _ _
  rw [e, e, e]
  obtain ⟨w1, _⟩ := ax_bd n a b L P a0 b0 x y
  obtain ⟨u1, u2⟩ := ax_bd n a b L P a0 b0 ((cfG ratR n).mu x g) ((cfG ratR n).mu y h)
  obtain ⟨v1, v2⟩ := ax_bd n a b L P a0 b0 ((cfG ratR n).mu x ((cfG ratR n).iv g)) ((cfG ratR n).mu y ((cfG ratR n).iv h))
  unfold GroupMv.s2 at s
  generalize ax ratR a b L P n x y = p at *
  generalize ax ratR a b L P n ((cfG ratR n).mu x g) ((cfG ratR n).mu y h) = q at *
  generalize ax ratR a b L P n ((cfG ratR n).mu x ((cfG ratR n).iv g)) ((cfG ratR n).mu y ((cfG ratR n).iv h)) = q' at *
  generalize Mx a b L P = M at *
  refine one N d _ _ _ c u1 v1 w1 c0 (ratO.le_trans _ _ _ ?_ hN) ?_ κ hκ
  · have k := nn_add ratR ratO _ _ (to_sub ratR ratO _ _ u2) (to_sub ratR ratO _ _ v2)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ k k) ?_
    show ratR.add (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))))))) M) _ = _
    lib_ring
  · exact of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ s) (by lib_ring)
end

end MoveLocal

#print axioms MoveLocal.sm_cd
#print axioms MoveLocal.act
#print axioms MoveLocal.step
