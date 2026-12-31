/-
  ym/CellCube — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 34f): ym/PosCube for a cell weight β which need not be the
  autocorrelation of one function.  Only the function β enters the proofs, so the weights of ym/CubChar can be used as they are.
    b1, OneCub   the one link condition for the weight β i
    comp         **the comparison Σ β(ω) f(ω³) ≤ Σ β(ω) f(ω) for n links, f the autocorrelation of a polynomial**
    one          **the condition holds in every degree for β = X_2 C, the coefficients of C divided by the dimensions ≥ 0 and not increasing**
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CubChar
import ym.ConcLoss

namespace CellCube

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing
open UVRec GaussSum CellLoss GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss InvLoss PushPoly
open PosCube (ev Rp Ps tx ev_tx cb ev_cb cu pos sb ev_sb)
open ChiExp (X cj Exa)

theorem ev_ap {A : Type} (L M : List (Q × A)) (f : A → Q) : ev (L ++ M) f = ratR.add (ev L f) (ev M f) := ChiConv.ev_app L M f

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (a E : Nat) (hE : a + a ≤ E) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f) (w0 : ∀ u, ratO.le ratR.zero (w u))
variable (β : Nat → Un ratR → Q)

def b1 (i : Nat) (g : Un ratR) : Q := ratR.mul (w g) (β i g)

/-- **one link**: the cubed weight, and the weight minus the cubed weight, are sums of squares -/
def OneCub (E i : Nat) : Prop :=
  Rp w l E (cb (b1 w β i) cu l ratR.one) ∧ Rp w l E (cb (b1 w β i) (fun g => g) l ratR.one ++ cb (b1 w β i) cu l (ratR.neg ratR.one))

/-- the weight and the cubed weight for n links -/
def An : (n i : Nat) → List (Q × Cf ratR n)
  | 0, _ => [(ratR.one, ())]
  | n + 1, i => tx (cb (b1 w β i) (fun g => g) l ratR.one) (An n (i + 1))
def Bn : (n i : Nat) → List (Q × Cf ratR n)
  | 0, _ => [(ratR.one, ())]
  | n + 1, i => tx (cb (b1 w β i) cu l ratR.one) (Bn n (i + 1))

theorem ev_An : ∀ (n i : Nat) (f : Cf ratR n → Q), ev (An w l β n i) f = I ratR (wn w n) (ln l n) (fun g => ratR.mul (chn β n i g) (f g))
  | 0, _, f => by
    show ratR.add (ratR.mul ratR.one (f ())) ratR.zero = ratR.add (ratR.mul ratR.one (ratR.mul ratR.one (f ()))) ratR.zero
    generalize f () = x
    lib_ring
  | n + 1, i, f => by
    refine (ev_tx _ _ f).trans ((ev_cb _ _ _ _ l).trans ?_)
    rw [ratR.one_mul]
    refine Eq.symm ((I_pr ratR w l (wn w n) (ln l n) _).trans ?_)
    refine sm_cg ratR _ _ (fun x => ?_) l
    show ratR.mul (w x) _ = ratR.mul (ratR.mul (w x) (β i x)) (ev (An w l β n (i + 1)) (fun y => f (x, y)))
    rw [ev_An n (i + 1) (fun y => f (x, y))]
    refine Eq.trans ?_ (ratR.mul_assoc (w x) _ _).symm
    refine congrArg (ratR.mul (w x)) (Eq.trans ?_ (I_c ratR (wn w n) (ln l n) _ _))
    exact I_cg ratR _ _ _ _ (fun y => ratR.mul_assoc _ _ _)

theorem ev_Bn : ∀ (n i : Nat) (f : Cf ratR n → Q), ev (Bn w l β n i) f = I ratR (wn w n) (ln l n) (fun g => ratR.mul (chn β n i g) (f ((cfG ratR n).mu g ((cfG ratR n).mu g g))))
  | 0, _, f => by
    show ratR.add (ratR.mul ratR.one (f ())) ratR.zero = ratR.add (ratR.mul ratR.one (ratR.mul ratR.one (f ()))) ratR.zero
    generalize f () = x
    lib_ring
  | n + 1, i, f => by
    refine (ev_tx _ _ f).trans ((ev_cb _ _ _ _ l).trans ?_)
    rw [ratR.one_mul]
    refine Eq.symm ((I_pr ratR w l (wn w n) (ln l n) _).trans ?_)
    refine sm_cg ratR _ _ (fun x => ?_) l
    show ratR.mul (w x) _ = ratR.mul (ratR.mul (w x) (β i x)) (ev (Bn w l β n (i + 1)) (fun y => f (cu x, y)))
    rw [ev_Bn n (i + 1) (fun y => f (cu x, y))]
    refine Eq.trans ?_ (ratR.mul_assoc (w x) _ _).symm
    refine congrArg (ratR.mul (w x)) (Eq.trans ?_ (I_c ratR (wn w n) (ln l n) _ _))
    exact I_cg ratR _ _ _ _ (fun y => ratR.mul_assoc _ _ _)

include hE hq w0 in
theorem An_ps (h : ∀ i, OneCub w l β E i) : ∀ n i : Nat, Ps w l a n (An w l β n i)
  | 0, _ => fun d _ => by
    show ratO.le ratR.zero (ratR.add (ratR.mul ratR.one (ratR.add (ratR.mul ratR.one (ratR.mul (d ()) (d ()))) ratR.zero)) ratR.zero)
    refine of_cert ratR ratO _ _ _ (TwistGap.sq0 ratR ratO (d ())) ?_
    generalize d () = x
    lib_ring
  | n + 1, i => fun d hd => by
    have q := An_ps h n (i + 1)
    have p1 := pos w l a E hE hq w0 n _ _ (h i).1 q d hd
    have p2 := pos w l a E hE hq w0 n _ _ (h i).2 q d hd
    rw [ev_tx, ev_cb] at p1
    rw [ev_tx, ev_ap, ev_cb, ev_cb] at p2
    show ratO.le ratR.zero (ev (tx (cb (b1 w β i) (fun g => g) l ratR.one) (An w l β n (i + 1))) _)
    rw [ev_tx, ev_cb]
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ p1 p2) (by
      generalize sm ratR (fun x => ratR.mul (b1 w β i x) (ev (An w l β n (i + 1)) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (cu x, y)))) l = u
      generalize sm ratR (fun x => ratR.mul (b1 w β i x) (ev (An w l β n (i + 1)) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (x, y)))) l = v
      lib_ring)

include hE hq w0 in
theorem df_ps (h : ∀ i, OneCub w l β E i) : ∀ n i : Nat, Ps w l a n (An w l β n i ++ sb (Bn w l β n i))
  | 0, _ => fun d _ => by
    rw [ev_ap, ev_sb]
    refine TripleE.le_of_eq' ratR ratO _ _ ?_
    show ratR.zero = ratR.add (ev [(ratR.one, ())] _) (ratR.neg (ev [(ratR.one, ())] _))
    generalize ev [(ratR.one, ())] (au ratR (cfG ratR 0) (wn w 0) (ln l 0) d) = x
    lib_ring
  | n + 1, i => fun d hd => by
    have p1 := pos w l a E hE hq w0 n _ _ (h i).2 (An_ps w l a E hE hq w0 β h n (i + 1)) d hd
    have p2 := pos w l a E hE hq w0 n _ _ (h i).1 (df_ps h n (i + 1)) d hd
    rw [ev_tx, ev_ap, ev_cb, ev_cb] at p1
    rw [ev_tx, ev_cb] at p2
    rw [ev_ap, ev_sb]
    show ratO.le ratR.zero (ratR.add (ev (tx (cb (b1 w β i) (fun g => g) l ratR.one) (An w l β n (i + 1))) _) (ratR.neg (ev (tx (cb (b1 w β i) cu l ratR.one) (Bn w l β n (i + 1))) _)))
    rw [ev_tx, ev_cb, ev_tx, ev_cb]
    have s : sm ratR (fun x => ratR.mul (b1 w β i x) (ev (An w l β n (i + 1) ++ sb (Bn w l β n (i + 1))) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (cu x, y)))) l =
        ratR.add (sm ratR (fun x => ratR.mul (b1 w β i x) (ev (An w l β n (i + 1)) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (cu x, y)))) l)
          (sm ratR (fun x => ratR.mul (ratR.neg ratR.one) (ratR.mul (b1 w β i x) (ev (Bn w l β n (i + 1)) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (cu x, y))))) l) := by
      refine Eq.trans (sm_cg ratR _ _ (fun x => ?_) l) (sm_ad ratR _ _ l)
      show ratR.mul (b1 w β i x) _ = _
      rw [ev_ap, ev_sb]
      generalize ev (An w l β n (i + 1)) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (cu x, y)) = u
      generalize ev (Bn w l β n (i + 1)) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (cu x, y)) = v
      lib_ring
    rw [s, sm_sc] at p2
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ p1 p2) ?_
    generalize sm ratR (fun x => ratR.mul (b1 w β i x) (ev (An w l β n (i + 1)) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (cu x, y)))) l = u
    generalize sm ratR (fun x => ratR.mul (b1 w β i x) (ev (An w l β n (i + 1)) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (x, y)))) l = v
    generalize sm ratR (fun x => ratR.mul (b1 w β i x) (ev (Bn w l β n (i + 1)) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (cu x, y)))) l = t
    lib_ring

include hE hq w0 in
/-- **the comparison of the weights with the constant 1 for every number of links** -/
theorem comp (h : ∀ i, OneCub w l β E i) (n i : Nat) (d : Cf ratR n → Q) (hd : PN a n d) :
    ratO.le (I ratR (wn w n) (ln l n) (fun g => ratR.mul (chn β n i g) (au ratR (cfG ratR n) (wn w n) (ln l n) d ((cfG ratR n).mu g ((cfG ratR n).mu g g)))))
      (I ratR (wn w n) (ln l n) (fun g => ratR.mul (chn β n i g) (au ratR (cfG ratR n) (wn w n) (ln l n) d g))) := by
  have p := df_ps w l a E hE hq w0 β h n i d hd
  rw [ev_ap, ev_sb, ev_An, ev_Bn] at p
  exact of_cert ratR ratO _ _ _ p rfl

end

/-- **the condition in every degree** -/
theorem one (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (w1 : sm ratR w l = ratR.one) (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f) (hx : Exa w l D)
    (β : Nat → Un ratR → Q) (a E i : Nat) (hD : a + E * 3 ≤ D) (pβ : Pd a (β i)) (cβ : ∀ h g, β i (cj h g) = β i g)
    (C : Un ratR → Q) (hC : ∀ g, β i g = ratR.mul (X 2 g) (C g)) (k : Nat → Q) (h : CubChar.Dec w l C (3 * E + 2) k) : OneCub w l β E i := by
  have hE : E * 2 ≤ D := Nat.le_trans (Nat.mul_le_mul_left E (by decide)) (Nat.le_trans (Nat.le_add_left (E * 3) a) hD)
  have q := fun n (hn : n ≤ E) => CubChar.cub_ok w l C _ k h n (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hn) 2)
  have e1 : ∀ n, I ratR w l (fun g => ratR.mul (β i g) (X n (cu g))) = I ratR w l (fun g => ratR.mul (ratR.mul (X 2 g) (C g)) (X n (cu g))) := fun n => I_cg ratR w l _ _ (fun g => by rw [hC g])
  have e2 : ∀ n, I ratR w l (fun g => ratR.mul (β i g) (X n g)) = I ratR w l (fun g => ratR.mul (ratR.mul (X 2 g) (C g)) (X n g)) := fun n => I_cg ratR w l _ _ (fun g => by rw [hC g])
  have c3 : ∀ s φ, Pd E φ → ev (cb (b1 w β i) cu l s) φ = ev (cb (b1 w β i) cu l s) (ChiExp.Av w l φ) := fun s φ hφ =>
    ChiConv.cls w l D w1 hq (β i) cu s cβ ChiConv.cu_cj φ (pd_le (a + E * 3) D hD _ (pd_mu a (E * 3) _ _ pβ (pd_cmp E 3 φ cu ChiConv.pm_cu hφ)))
  have c1 : ∀ s φ, Pd E φ → ev (cb (b1 w β i) (fun g => g) l s) φ = ev (cb (b1 w β i) (fun g => g) l s) (ChiExp.Av w l φ) := fun s φ hφ =>
    ChiConv.cls w l D w1 hq (β i) (fun g => g) s cβ (fun _ _ => rfl) φ (pd_le (a + E) D (Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right E (by decide)) a) hD) _ (pd_mu a E _ _ pβ hφ))
  constructor
  · refine ChiConv.rp_of w l D w1 hq hx E hE _ (c3 _) (fun n hn => ?_)
    show ratO.le ratR.zero (ev (cb (fun g => ratR.mul (w g) (β i g)) cu l ratR.one) (X n))
    rw [ChiConv.ev_w, ratR.one_mul, e1]
    exact (q n hn).1
  · refine ChiConv.rp_of w l D w1 hq hx E hE _ (fun φ hφ => ?_) (fun n hn => ?_)
    · rw [ev_ap, ev_ap, ← c1 _ φ hφ, ← c3 _ φ hφ]
    · rw [ev_ap]
      show ratO.le ratR.zero (ratR.add (ev (cb (fun g => ratR.mul (w g) (β i g)) (fun g => g) l ratR.one) (X n)) (ev (cb (fun g => ratR.mul (w g) (β i g)) cu l (ratR.neg ratR.one)) (X n)))
      rw [ChiConv.ev_w, ChiConv.ev_w, e1, e2]
      refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ (q n hn).2) ?_
      generalize I ratR w l (fun g => ratR.mul (ratR.mul (X 2 g) (C g)) (X n (cu g))) = x
      generalize I ratR w l (fun g => ratR.mul (ratR.mul (X 2 g) (C g)) (X n g)) = y
      lib_ring

end CellCube

#print axioms CellCube.ev_An
#print axioms CellCube.ev_Bn
#print axioms CellCube.An_ps
#print axioms CellCube.df_ps
#print axioms CellCube.comp
#print axioms CellCube.one
