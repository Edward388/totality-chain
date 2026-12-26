/-
  ym/SliceTwist — T45, CL1-b3, step 4b, route 3: a change of link signs that leaves a transfer kernel invariant gives a flux kernel.
  e is a set of links of the slice, x ↦ e·x changes the sign of the links in e (U → −U), and V(e·x, e·y) = V(x, y).
    int_fs     the product Haar integral does not change under any change of link signs
    Uk         the kernel U(x, y) = V(x, e·y)
    uk_sy      U is symmetric if V is
    uk_uu      **U∘U = V∘V**
    uk_uv      **U∘V = V∘U**
    twist_conv **the two flux sectors of ym/SliceFlux for U and V**: nonnegative at even times and log-convex
  Lean 4 core only, no axioms.
-/
import ym.SliceFlux
import ym.LinkGauge
import ym.UnitAct

namespace SliceTwist

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer SliceFlux
open LinkSign (sgB)

theorem sg2 (b : Bool) : ratR.mul (sgB b) (sgB b) = ratR.one := by
  cases b
  · show ratR.mul ratR.one ratR.one = ratR.one
    lib_ring
  · show ratR.mul (ratR.neg ratR.one) (ratR.neg ratR.one) = ratR.one
    lib_ring

/-! ## the change of signs of a polynomial -/

/-- F with the signs of the links in e changed -/
def fs (e : Nat → Bool) (F : MP) : MP := subst (fun v => mpMul (mpC (sgB (e (BoxMap.dm 8 v).1))) (mpV v)) F

theorem ev_fs (e : Nat → Bool) (F : MP) (ρ : Nat → Q) : evP ρ (fs e F) = evP (fun v => ratR.mul (sgB (e (BoxMap.dm 8 v).1)) (ρ v)) F := by
  unfold fs
  rw [evP_subst]
  refine evP_ext (fun v => ?_) F
  rw [LinkW.eM, evP_C, evP_V]

/-- c' is c with the signs of the links in e changed -/
def RA (e : Nat → Bool) (c c' : Cf) : Prop := ∀ d r, r < 8 → gt c' d r = ratR.mul (sgB (e d)) (gt c d r)

theorem ra_symm {e : Nat → Bool} {c c' : Cf} (h : RA e c c') : RA e c' c := fun d r hr => by
  rw [h d r hr]
  refine Eq.trans (b := ratR.mul (ratR.mul (sgB (e d)) (sgB (e d))) (gt c d r)) ?_ (by
    generalize sgB (e d) = s
    generalize gt c d r = x
    lib_ring)
  rw [sg2]
  exact (ratR.one_mul _).symm

theorem fs_val (e : Nat → Bool) (F : MP) (c c' : Cf) (h : RA e c c') : evC SU2.N (fs e F) c = evC SU2.N F c' := by
  refine (ev_fs e F (valOf 8 c)).trans (evP_ext (fun v => ?_) F)
  obtain ⟨d, r, hr, ed⟩ := dec8 v
  rw [ed, BoxMap.dm_eq 8 d r hr, val_gt c d r hr]
  exact (h d r hr).symm.trans (val_gt c' d r hr).symm

theorem fs_flip (e : Nat → Bool) (m : Nat) (F : MP) (hm : e m = true) :
    PEq (fs (LinkGauge.trE e (m + 1)) F) (LinkSign.flipP 8 m (fs (LinkGauge.trE e m) F)) := fun ρ => by
  rw [LinkSign.ev_flipP, ev_fs, ev_fs]
  refine evP_ext (fun v => ?_) F
  obtain ⟨d, r, hr, ed⟩ := dec8 v
  rw [ed, BoxMap.dm_eq 8 d r hr]
  unfold LinkSign.sv
  rw [RevBlock.inB_dec 8 m d r hr]
  show ratR.mul (sgB (LinkSign.bx (cond (e m) (Nat.beq m d) false) (LinkGauge.trE e m d))) _ = _
  rw [hm]
  show ratR.mul (sgB (LinkSign.bx (Nat.beq m d) (LinkGauge.trE e m d))) (ρ (d * 8 + r)) = ratR.mul (sgB (LinkGauge.trE e m d)) (ratR.mul (sgB (Nat.beq m d)) (ρ (d * 8 + r)))
  generalize ρ (d * 8 + r) = x
  cases Nat.beq m d <;> cases LinkGauge.trE e m d <;>
  · dsimp only [LinkSign.bx, LinkSign.sgB, cond, not]
    lib_ring

theorem fs_none (e : Nat → Bool) (h : ∀ d, e d = false) (F : MP) : PEq (fs e F) F := fun ρ => by
  rw [ev_fs]
  refine evP_ext (fun v => ?_) F
  rw [h]
  exact ratR.one_mul _

/-- **the integral does not change under changes of link signs** -/
theorem int_tr (n : Nat) (e : Nat → Bool) (F : MP) : ∀ m, m ≤ n → integN SU2 haarSU2 n (fs (LinkGauge.trE e m) F) = integN SU2 haarSU2 n F
  | 0, _ => integN_peq SU2 haarSU2 HaarOKSU2.haar_ok n _ _ (fs_none _ (fun _ => rfl) F)
  | m + 1, h => by
    refine Eq.trans ?_ (int_tr n e F m (Nat.le_of_lt h))
    cases q : e m with
    | true =>
      rw [integN_peq SU2 haarSU2 HaarOKSU2.haar_ok n _ _ (fs_flip e m F q)]
      exact LinkSign.integN_flip SU2 haarSU2 LinkSign.odd_su2 n m h _
    | false =>
      refine integN_peq SU2 haarSU2 HaarOKSU2.haar_ok n _ _ (fun ρ => ?_)
      rw [ev_fs, ev_fs]
      refine evP_ext (fun v => ?_) F
      show ratR.mul (sgB (LinkSign.bx (cond (e m) (Nat.beq m _) false) (LinkGauge.trE e m _))) _ = _
      rw [q]
      rfl

/-- the links of e are below S -/
def Su (S : Nat) (e : Nat → Bool) : Prop := ∀ d, S ≤ d → e d = false

theorem int_fs (S : Nat) (e : Nat → Bool) (he : Su S e) (F : MP) : integN SU2 haarSU2 S (fs e F) = integN SU2 haarSU2 S F := by
  rw [← int_tr S e F S (Nat.le_refl S)]
  refine integN_peq SU2 haarSU2 HaarOKSU2.haar_ok S _ _ (fun ρ => ?_)
  rw [ev_fs, ev_fs]
  refine evP_ext (fun v => ?_) F
  have q : ∀ d, e d = LinkGauge.trE e S d := fun d => by
    cases Nat.lt_or_ge d S with
    | inl g => exact (LinkGauge.trE_lt e S d g).symm
    | inr g => rw [he d g, LinkGauge.trE_ge e S d g]
  rw [q]

/-! ## configurations with changed signs -/

theorem qv_s (s : Q) (ρ : Nat → Q) : ∀ r, r < 8 → qv (fun i => ratR.mul s (ρ i)) r = ratR.mul s (qv ρ r)
  | 0, _ => (UnitAct.v0 _ 0).trans (congrArg (ratR.mul s) (UnitAct.v0 ρ 0).symm)
  | 1, _ => (UnitAct.v0 _ 1).trans (congrArg (ratR.mul s) (UnitAct.v0 ρ 1).symm)
  | 2, _ => (UnitAct.v0 _ 2).trans (congrArg (ratR.mul s) (UnitAct.v0 ρ 2).symm)
  | 3, _ => (UnitAct.v0 _ 3).trans (congrArg (ratR.mul s) (UnitAct.v0 ρ 3).symm)
  | 4, _ => (UnitAct.vn _ 2).trans ((by lib_ring : ratR.neg (ratR.mul s (ρ 2)) = ratR.mul s (ratR.neg (ρ 2))).trans (congrArg (ratR.mul s) (UnitAct.vn ρ 2).symm))
  | 5, _ => (UnitAct.v0 _ 3).trans (congrArg (ratR.mul s) (UnitAct.v0 ρ 3).symm)
  | 6, _ => (UnitAct.v0 _ 0).trans (congrArg (ratR.mul s) (UnitAct.v0 ρ 0).symm)
  | 7, _ => (UnitAct.vn _ 1).trans ((by lib_ring : ratR.neg (ratR.mul s (ρ 1)) = ratR.mul s (ratR.neg (ρ 1))).trans (congrArg (ratR.mul s) (UnitAct.vn ρ 1).symm))
  | n + 8, h => absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 8 n) h) (Nat.lt_irrefl 8)

theorem ex_ra (e : Nat → Bool) : ∀ (c : Cf) (i : Nat), UC c → ∃ c' : Cf, UC c' ∧ c'.length = c.length ∧
    ∀ d r, d < c.length → r < 8 → gt c' d r = ratR.mul (sgB (e (i + d))) (gt c d r)
  | [], _, _ => ⟨[], uc_nil, rfl, fun d _ h _ => absurd h (Nat.not_lt_zero d)⟩
  | σ :: c, i, u => by
    obtain ⟨c', u', l', h'⟩ := ex_ra e c (i + 1) (fun x hx => u x (List.Mem.tail _ hx))
    obtain ⟨ρ, hρ, eσ⟩ := u σ (List.Mem.head _)
    refine ⟨qv (fun j => ratR.mul (sgB (e i)) (ρ j)) :: c', uc_cons _ ?_ c' u', congrArg Nat.succ l', fun d r hd hr => ?_⟩
    · refine Eq.trans (b := ratR.mul (ratR.mul (sgB (e i)) (sgB (e i))) (n4 ρ)) ?_ (by
        rw [sg2, hρ]
        exact ratR.one_mul _)
      dsimp only [n4]
      generalize sgB (e i) = s
      lib_ring
    · cases d with
      | zero =>
        rw [eσ]
        exact qv_s _ ρ r hr
      | succ d =>
        rw [show i + (d + 1) = i + 1 + d by lib_nat]
        exact h' d r (Nat.lt_of_succ_lt_succ hd) hr

theorem ex_R (S : Nat) (e : Nat → Bool) (he : Su S e) (c : Cf) (hc : c.length = S) (uc : UC c) : ∃ c' : Cf, UC c' ∧ c'.length = S ∧ RA e c c' := by
  obtain ⟨c', u', l', h'⟩ := ex_ra e c 0 uc
  refine ⟨c', u', l'.trans hc, fun d r hr => ?_⟩
  cases Nat.lt_or_ge d S with
  | inl g =>
    have q := h' d r (by rw [hc]; exact g) hr
    rw [Nat.zero_add] at q
    exact q
  | inr g =>
    obtain ⟨f, ef⟩ := LibNatSub.le_ex g
    have o1 := gt_out c' f
    have o2 := gt_out c f
    rw [l', hc, ← ef] at o1
    rw [hc, ← ef] at o2
    rw [o1, o2, he d g]
    exact (ratR.one_mul _).symm

/-- signs in the first block -/
theorem ra_fst (S : Nat) (e : Nat → Bool) (he : Su S e) (w w' c : Cf) (hw : w.length = S) (hw' : w'.length = S) (h : RA e w w') : RA e (w ++ c) (w' ++ c) := fun d r hr => by
  cases Nat.lt_or_ge d S with
  | inl g =>
    rw [gt_lo w' c d (by rw [hw']; exact g), gt_lo w c d (by rw [hw]; exact g)]
    exact h d r hr
  | inr g =>
    obtain ⟨f, ef⟩ := LibNatSub.le_ex g
    have o1 := gt_hi w' c f
    have o2 := gt_hi w c f
    rw [hw', ← ef] at o1
    rw [hw, ← ef] at o2
    rw [o1, o2, he d g]
    exact (ratR.one_mul _).symm

/-- the signs e in the second block -/
def e2 (S : Nat) (e : Nat → Bool) (d : Nat) : Bool := cond (Nat.blt d S) false (e (d - S))

theorem ra_snd (S : Nat) (e : Nat → Bool) (x y y' : Cf) (hx : x.length = S) (h : RA e y y') : RA (e2 S e) (cat [x, y]) (cat [x, y']) := fun d r hr => by
  show gt (x ++ (y' ++ [])) d r = ratR.mul _ (gt (x ++ (y ++ [])) d r)
  rw [apnil, apnil]
  unfold e2
  cases Nat.lt_or_ge d S with
  | inl g =>
    rw [HaarSwap.blt_t g, gt_lo x y' d (by rw [hx]; exact g), gt_lo x y d (by rw [hx]; exact g)]
    exact (ratR.one_mul _).symm
  | inr g =>
    obtain ⟨f, ef⟩ := LibNatSub.le_ex g
    have o1 := gt_hi x y' f
    have o2 := gt_hi x y f
    rw [hx, ← ef] at o1 o2
    rw [HaarSwap.blt_f g, o1, o2, ef, LibNatSub.add_sub_l]
    exact h f r hr

/-- the inner integral does not change under changes of sign of the integrated links -/
theorem iL_fs (S : Nat) (e : Nat → Bool) (he : Su S e) (G : MP) (c : Cf) : evC SU2.N (iL S (fs e G)) c = evC SU2.N (iL S G) c := by
  rw [iL_fz, iL_fz, ← int_fs S e he (fz S c G)]
  refine int_eq S _ _ (fun w hw uw => ?_)
  obtain ⟨w', _, hw', r⟩ := ex_R S e he w hw uw
  rw [fz_val S c w _ hw, fs_val e G _ _ (ra_fst S e he w w' c hw hw' r), fs_val e _ w w' r, fz_val S c w' G hw']

/-! ## the flux kernel -/

/-- V(x, e·y) -/
def Uk (S : Nat) (e : Nat → Bool) (V : MP) : MP := fs (e2 S e) V

theorem uk_val (S : Nat) (e : Nat → Bool) (V : MP) (x y y' : Cf) (hx : x.length = S) (h : RA e y y') : evC SU2.N (Uk S e V) (cat [x, y]) = evC SU2.N V (cat [x, y']) :=
  fs_val _ V _ _ (ra_snd S e x y y' hx h)

/-- V is invariant under the change of signs in both slices -/
def Inv (S : Nat) (e : Nat → Bool) (V : MP) : Prop := ∀ x x' y y' : Cf, x.length = S → x'.length = S → y.length = S → y'.length = S → UC x → UC x' → UC y → UC y' →
  RA e x x' → RA e y y' → evC SU2.N V (cat [x', y']) = evC SU2.N V (cat [x, y])

section
variable (S : Nat) (e : Nat → Bool) (he : Su S e) (V : MP) (hV : Sy S V) (hI : Inv S e V)

include he hV hI in
theorem uk_sy : Sy S (Uk S e V) := fun x y hx hy ux uy => by
  obtain ⟨x', ux', hx', rx⟩ := ex_R S e he x hx ux
  obtain ⟨y', uy', hy', ry⟩ := ex_R S e he y hy uy
  rw [uk_val S e V x y y' hx ry, uk_val S e V y x x' hy rx, hV x y' hx hy' ux uy']
  exact (hI y' y x x' hy' hy hx hx' uy' uy ux ux' (ra_symm ry) rx).symm

include he in
/-- the integrands: moving the signs of z -/
theorem move (A B A' B' : MP) (x y : Cf) (hx : x.length = S) (hy : y.length = S)
    (h : ∀ z z' : Cf, z.length = S → z'.length = S → UC z → UC z' → RA e z z' →
      ratR.mul (evC SU2.N A (cat [x, z])) (evC SU2.N B (cat [z, y])) = ratR.mul (evC SU2.N A' (cat [x, z'])) (evC SU2.N B' (cat [z', y]))) :
    evC SU2.N (cmp S A B) (cat [x, y]) = evC SU2.N (cmp S A' B') (cat [x, y]) := by
  refine Eq.trans ?_ (iL_fs S e he (mpMul (pk S 3 1 0 A') (pk S 3 0 2 B')) (cat [x, y]))
  refine iL_ext S _ _ _ _ (fun z hz uz => ?_)
  obtain ⟨z', uz', hz', rz⟩ := ex_R S e he z hz uz
  rw [cmp_in S A B z x y hz hx hy, fs_val e _ _ _ (ra_fst S e he z z' (cat [x, y]) hz hz' rz), cmp_in S A' B' z' x y hz' hx hy]
  exact h z z' hz hz' uz uz' rz

include he hI in
/-- **two fluxes cancel** -/
theorem uk_uu : VE S (cmp S (Uk S e V) (Uk S e V)) (cmp S V V) := fun x y hx hy _ uy => by
  obtain ⟨y', uy', hy', ry⟩ := ex_R S e he y hy uy
  refine move S e he _ _ _ _ x y hx hy (fun z z' hz hz' uz uz' rz => ?_)
  rw [uk_val S e V x z z' hx rz, uk_val S e V z y y' hz ry, hI z z' y' y hz hz' hy' hy uz uz' uy' uy rz (ra_symm ry)]

include he hI in
/-- **the flux commutes with V** -/
theorem uk_uv : VE S (cmp S (Uk S e V) V) (cmp S V (Uk S e V)) := fun x y hx hy _ uy => by
  obtain ⟨y', uy', hy', ry⟩ := ex_R S e he y hy uy
  refine move S e he _ _ _ _ x y hx hy (fun z z' hz hz' uz uz' rz => ?_)
  rw [uk_val S e V x z z' hx rz, uk_val S e V z' y y' hz' ry, hI z z' y y' hz hz' hy hy' uz uz' uy uy' rz ry]

include he hV hI in
/-- **the two flux sectors of an invariant symmetric kernel** -/
theorem twist_conv (s : Q) (hs : ratR.mul s s = ratR.one) (n m : Nat) :
    ratO.le ratR.zero (Zs S V (Uk S e V) s (n + n)) ∧
      ratO.le (ratR.mul (Zs S V (Uk S e V) s (n + m)) (Zs S V (Uk S e V) s (n + m))) (ratR.mul (Zs S V (Uk S e V) s (n + n)) (Zs S V (Uk S e V) s (m + m))) :=
  ⟨sec_nn S V _ s hs hV (uk_sy S e he V hV hI) (uk_uu S e he V hI) (uk_uv S e he V hI) n,
    sec_conv S V _ s hs hV (uk_sy S e he V hV hI) (uk_uu S e he V hI) (uk_uv S e he V hI) n m⟩

end

end SliceTwist

#print axioms SliceTwist.int_fs
#print axioms SliceTwist.uk_sy
#print axioms SliceTwist.uk_uu
#print axioms SliceTwist.uk_uv
#print axioms SliceTwist.twist_conv
