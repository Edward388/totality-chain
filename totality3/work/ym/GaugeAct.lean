/-
  ym/GaugeAct — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 35b-2): the gauge transformations of a lattice slice.
  A link l runs from the vertex s l to the vertex t l; the transformation h moves x_l to h(s l) x_l h(t l)*.
    ga            the action on the configurations; ga_mu, ga_on: it is an action of the group
    ga_sp         it is a product from the left and from the right, link by link, so the invariant finite sums are invariant (inv_ga)
    ax_ga         **the action of two configurations is invariant when both are transformed**, for plaquettes which close
    jn_ax         it is a finite sum of products of polynomials of degree 4 of the links of the second configuration
    slice         **the hypotheses of ym/GaugeProj hold for V = P(action), P a polynomial**: the kernel with the time links summed has powers
                  which are invariant in each argument alone and are one average of the powers of V
  The finite sums are exact for the polynomials of a given degree; there are such sums for every degree (ym/LinkInv).
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.JointPoly
import ym.GaugeProj

namespace GaugeAct

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open RectStokes (qm_assoc inv_l inv_r one_qm qm_one qc_qm)
open TwistGap SheetSum GaussSum CellLoss FlatStep GroupMv PairCube CubeMono PolyInv SliceGp LinkInv PolyMap PolyLoss JointPoly
open StepCost (S re_cyc)

/-- the link i as an element of the group -/
def ul : (n : Nat) → Cf ratR n → Nat → Un ratR
  | 0, _, _ => (unG ratR).on
  | _ + 1, x, 0 => x.1
  | n + 1, x, i + 1 => ul n x.2 i
theorem ul_vl : ∀ n (x : Cf ratR n) i, (ul n x i).1 = vl ratR n x i
  | 0, _, _ => rfl
  | _ + 1, _, 0 => rfl
  | n + 1, x, i + 1 => ul_vl n x.2 i
theorem ul_mu : ∀ n (x y : Cf ratR n) i, ul n ((cfG ratR n).mu x y) i = (unG ratR).mu (ul n x i) (ul n y i)
  | 0, _, _, _ => ((unG ratR).mu1 _).symm
  | _ + 1, _, _, 0 => rfl
  | n + 1, x, y, i + 1 => ul_mu n x.2 y.2 i
theorem ul_on : ∀ n i, ul n (cfG ratR n).on i = (unG ratR).on
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, i + 1 => ul_on n i

section
variable (v : Nat)

/-- **the gauge transformation of a configuration** -/
def ga : (n : Nat) → (s t : Nat → Nat) → Cf ratR v → Cf ratR n → Cf ratR n
  | 0, _, _, _, _ => ()
  | n + 1, s, t, h, x => ((unG ratR).mu ((unG ratR).mu (ul v h (s 0)) x.1) ((unG ratR).iv (ul v h (t 0))), ga n (fun i => s (i + 1)) (fun i => t (i + 1)) h x.2)

theorem ga_mu : ∀ n s t (g h : Cf ratR v) x, ga v n s t g (ga v n s t h x) = ga v n s t ((cfG ratR v).mu g h) x
  | 0, _, _, _, _, _ => rfl
  | n + 1, s, t, g, h, x => by
    refine Prod.ext ?_ (ga_mu n _ _ g h x.2)
    show (unG ratR).mu ((unG ratR).mu (ul v g (s 0)) ((unG ratR).mu ((unG ratR).mu (ul v h (s 0)) x.1) ((unG ratR).iv (ul v h (t 0))))) ((unG ratR).iv (ul v g (t 0))) =
      (unG ratR).mu ((unG ratR).mu (ul v ((cfG ratR v).mu g h) (s 0)) x.1) ((unG ratR).iv (ul v ((cfG ratR v).mu g h) (t 0)))
    rw [ul_mu, ul_mu]
    refine un_ext ratR _ _ ?_
    show qm ratR (qm ratR (ul v g (s 0)).1 (qm ratR (qm ratR (ul v h (s 0)).1 x.1.1) (qc ratR (ul v h (t 0)).1))) (qc ratR (ul v g (t 0)).1) =
      qm ratR (qm ratR (qm ratR (ul v g (s 0)).1 (ul v h (s 0)).1) x.1.1) (qc ratR (qm ratR (ul v g (t 0)).1 (ul v h (t 0)).1))
    rw [qc_qm]
    repeat rw [qm_assoc]

theorem ga_on : ∀ n s t x, ga v n s t (cfG ratR v).on x = x
  | 0, _, _, _ => rfl
  | n + 1, s, t, x => by
    refine Prod.ext ?_ (ga_on n _ _ x.2)
    show (unG ratR).mu ((unG ratR).mu (ul v (cfG ratR v).on (s 0)) x.1) ((unG ratR).iv (ul v (cfG ratR v).on (t 0))) = x.1
    rw [ul_on, ul_on, (unG ratR).iv1, (unG ratR).mu1, asU.lo]

/-- the values at the ends of the links -/
def en : (n : Nat) → (s : Nat → Nat) → Cf ratR v → Cf ratR n
  | 0, _, _ => ()
  | n + 1, s, h => (ul v h (s 0), en n (fun i => s (i + 1)) h)
theorem ga_sp : ∀ n s t h x, ga v n s t h x = (cfG ratR n).mu ((cfG ratR n).mu (en v n s h) x) ((cfG ratR n).iv (en v n t h))
  | 0, _, _, _, _ => rfl
  | n + 1, s, t, h, x => Prod.ext rfl (ga_sp n _ _ h x.2)

theorem inv_ga (n E : Nat) (w : Cf ratR n → Q) (l : List (Cf ratR n)) (hq : ∀ F, PN E n F → Ri ratR (cfG ratR n) w l F ∧ Li ratR (cfG ratR n) w l F) (s t : Nat → Nat) (h : Cf ratR v)
    (F : Cf ratR n → Q) (hF : PN E n F) : I ratR w l (fun z => F (ga v n s t h z)) = I ratR w l F := by
  refine (I_cg ratR w l _ (fun z => F ((cfG ratR n).mu ((cfG ratR n).mu (en v n s h) z) ((cfG ratR n).iv (en v n t h)))) (fun z => congrArg F (ga_sp v n s t h z))).trans ?_
  refine (I_cg ratR w l _ (fun z => F ((cfG ratR n).mu (en v n s h) ((cfG ratR n).mu z ((cfG ratR n).iv (en v n t h))))) (fun z => congrArg F ((asC n).as _ _ _))).trans ?_
  have p : PN E n (fun z => F ((cfG ratR n).mu (en v n s h) z)) :=
    pn_le (E * 1) E (Nat.le_of_eq (Nat.mul_one E)) n _ (pn_cmp E 1 n F _ (cm_mu 0 1 n _ _ (cm_c 0 n _) (cm_id n)) hF)
  exact ((hq _ p).1 ((cfG ratR n).iv (en v n t h))).trans ((hq F hF).2 (en v n s h))

/-- the transformation is of degree 2 in each vertex -/
theorem qu_ul : ∀ (v i : Nat), QU 1 v (fun h => ul v h i)
  | 0, _ => trivial
  | v + 1, 0 => ⟨fun _ => pm_id, fun a => qu_c 1 a v⟩
  | v + 1, i + 1 => ⟨fun y => pm_c 1 (ul v y i), fun _ => qu_ul v i⟩
theorem qm_ga : ∀ n s t x, QM 2 v n (fun h => ga v n s t h x)
  | 0, _, _, _ => qm_z 2 v _
  | n + 1, s, t, x => qm_s 2 n v _ (qu_mu 1 1 v _ _ (qu_mu 1 0 v _ _ (qu_ul v (s 0)) (qu_c 0 x.1 v)) (qu_iv 1 v _ (qu_ul v (t 0)))) (qm_ga n _ _ x.2)
end

/-- a sum which is invariant from both sides is invariant under the inverse -/
theorem inv_iv {A : Type} (G : Gp A) (Sg : As G) (w : A → Q) (l : List A) (w1 : sm ratR w l = ratR.one) (F : A → Q)
    (r1 : ∀ h, I ratR w l (fun g => F (G.mu (G.iv h) g)) = I ratR w l F) (r2 : ∀ g, Li ratR G w l (fun h => F (G.mu (G.iv h) g))) :
    I ratR w l (fun h => F (G.iv h)) = I ratR w l F := by
  have m : ∀ c : Q, I ratR w l (fun _ => c) = c := fun c => by
    refine (sm_cg ratR _ (fun h => ratR.mul c (w h)) (fun h => ratR.mul_comm _ _) l).trans ?_
    rw [sm_sc, w1, ratR.mul_comm, ratR.one_mul]
  have e1 : I ratR w l (fun h => I ratR w l (fun g => F (G.mu (G.iv h) g))) = I ratR w l F := (I_cg ratR w l _ _ r1).trans (m _)
  have e2 : ∀ g, I ratR w l (fun h => F (G.mu (G.iv h) g)) = I ratR w l (fun h => F (G.iv h)) := fun g => by
    refine (r2 g g).symm.trans (I_cg ratR w l _ _ (fun h => congrArg F ?_))
    -- (g h)⁻¹ g = h⁻¹
    have a : G.mu (G.mu g h) (G.mu (G.iv (G.mu g h)) g) = G.mu (G.mu g h) (G.iv h) := by
      rw [G.can, Sg.as, Sg.ir, G.mu1]
    have b := congrArg (G.mu (G.iv (G.mu g h))) a
    rw [← Sg.as, ← Sg.as, Sg.il, Sg.lo, ← Sg.as, Sg.il, Sg.lo] at b
    exact b
  rw [I_sw ratR w l (fun h g => F (G.mu (G.iv h) g))] at e1
  exact ((I_cg ratR w l _ _ e2).trans (m _)).symm.trans e1

/-! ## the action -/

theorem sm_cgm {A : Type} (g g' : A → Q) : ∀ l : List A, (∀ a, a ∈ l → g a = g' a) → sm ratR g l = sm ratR g' l
  | [], _ => rfl
  | a :: l, h => by
    show ratR.add (g a) (sm ratR g l) = ratR.add (g' a) (sm ratR g' l)
    rw [h a (List.Mem.head _), sm_cgm g g' l (fun b hb => h b (List.Mem.tail _ hb))]

theorem can' (q z : H4 Q) (h : qn ratR q = ratR.one) : qm ratR (qc ratR q) (qm ratR q z) = z := by
  rw [← qm_assoc, inv_l ratR q h, one_qm]
theorem cjw (p z : H4 Q) (h : qn ratR p = ratR.one) : (qm ratR p (qm ratR z (qc ratR p))).w = z.w := by
  rw [re_cyc ratR p, qm_assoc, inv_l ratR p h, qm_one]

/-- one temporal plaquette -/
theorem te (p q x y : H4 Q) (hp : qn ratR p = ratR.one) (hq : qn ratR q = ratR.one) : S ratR (qm ratR (qm ratR p x) (qc ratR q)) (qm ratR (qm ratR p y) (qc ratR q)) = S ratR x y := by
  unfold S
  refine Eq.trans (congrArg H4.w ?_) (cjw p (qm ratR x (qc ratR y)) hp)
  rw [qc_qm, qc_qm, TorusComb.qcc]
  repeat rw [qm_assoc]
  rw [can' q _ hq]

/-- one plaquette -/
theorem pe (a b c d x y z u : H4 Q) (ha : qn ratR a = ratR.one) (hb : qn ratR b = ratR.one) (hc : qn ratR c = ratR.one) (hd : qn ratR d = ratR.one) :
    (qm ratR (qm ratR (qm ratR (qm ratR (qm ratR a x) (qc ratR b)) (qm ratR (qm ratR b y) (qc ratR c))) (qc ratR (qm ratR (qm ratR d z) (qc ratR c)))) (qc ratR (qm ratR (qm ratR a u) (qc ratR d)))).w =
      (qm ratR (qm ratR (qm ratR x y) (qc ratR z)) (qc ratR u)).w := by
  refine Eq.trans (congrArg H4.w ?_) (cjw a (qm ratR (qm ratR (qm ratR x y) (qc ratR z)) (qc ratR u)) ha)
  rw [qc_qm, qc_qm, qc_qm, qc_qm, TorusComb.qcc, TorusComb.qcc]
  repeat rw [qm_assoc]
  rw [can' b _ hb, can' c _ hc, can' d _ hd]

theorem vl_ga (v : Nat) : ∀ n s t h (x : Cf ratR n) i, i < n → vl ratR n (ga v n s t h x) i = qm ratR (qm ratR (vl ratR v h (s i)) (vl ratR n x i)) (qc ratR (vl ratR v h (t i)))
  | 0, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | _ + 1, s, t, h, x, 0, _ => by
    rw [← ul_vl v h (s 0), ← ul_vl v h (t 0)]
    rfl
  | n + 1, s, t, h, x, i + 1, hi => vl_ga v n (fun i => s (i + 1)) (fun i => t (i + 1)) h x.2 i (Nat.lt_of_succ_lt_succ hi)

/-- a plaquette x_1 x_2 x_3* x_4* which closes -/
structure Cl (n : Nat) (s t : Nat → Nat) (p : Nat × Nat × Nat × Nat) : Prop where
  l1 : p.1 < n
  l2 : p.2.1 < n
  l3 : p.2.2.1 < n
  l4 : p.2.2.2 < n
  c1 : s p.2.1 = t p.1
  c2 : t p.2.2.1 = t p.2.1
  c3 : t p.2.2.2 = s p.2.2.1
  c4 : s p.2.2.2 = s p.1

section
variable (v n : Nat) (s t : Nat → Nat) (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (hL : ∀ l, l ∈ L → l < n) (hP : ∀ p, p ∈ P → Cl n s t p)

include hL hP in
/-- **the action is invariant** -/
theorem ax_ga (h : Cf ratR v) (x y : Cf ratR n) : ax ratR a b L P n (ga v n s t h x) (ga v n s t h y) = ax ratR a b L P n x y := by
  have u : ∀ i, qn ratR (vl ratR v h i) = ratR.one := vl_un ratR v h
  have e1 : tp ratR L (vl ratR n (ga v n s t h x)) (vl ratR n (ga v n s t h y)) = tp ratR L (vl ratR n x) (vl ratR n y) := sm_cgm _ _ L (fun l hl => by
    show S ratR (vl ratR n (ga v n s t h x) l) (vl ratR n (ga v n s t h y) l) = S ratR (vl ratR n x l) (vl ratR n y l)
    rw [vl_ga v n s t h x l (hL l hl), vl_ga v n s t h y l (hL l hl)]
    exact te _ _ _ _ (u _) (u _))
  have e2 : ∀ z : Cf ratR n, up ratR P (vl ratR n (ga v n s t h z)) = up ratR P (vl ratR n z) := fun z => sm_cgm _ _ P (fun p hp => by
    obtain ⟨l1, l2, l3, l4, c1, c2, c3, c4⟩ := hP p hp
    unfold pl
    rw [vl_ga v n s t h z _ l1, vl_ga v n s t h z _ l2, vl_ga v n s t h z _ l3, vl_ga v n s t h z _ l4, c1, c2, c3, c4]
    exact pe _ _ _ _ _ _ _ _ (u _) (u _) (u _) (u _))
  unfold ax ac
  rw [e1, e2, e2]

/-- **the action as a function of the second configuration** -/
theorem jn_ax (x : Cf ratR n) : JN 4 n (fun y => ax ratR a b L P n x y) := by
  have c := jq_vl n
  have t1 : JN 4 n (fun y => tp ratR L (vl ratR n x) (vl ratR n y)) :=
    jn_su 4 n (fun l y => S ratR (vl ratR n x l) (vl ratR n y l)) (fun l => jn_le (0 + 1) 4 (by decide) n _ (jq_mu 0 1 n (fun _ => vl ratR n x l) (fun y => qc ratR (vl ratR n y l)) (jq_c 0 n _) (jq_qc 1 n _ (c l)) 0)) L
  have t2 : JN 4 n (fun y => up ratR P (vl ratR n y)) :=
    jn_su 4 n (fun p y => pl ratR (vl ratR n y) p) (fun p => jq_mu 3 1 n _ _ (jq_mu 2 1 n _ _ (jq_mu 1 1 n _ _ (c p.1) (c p.2.1)) (jq_qc 1 n _ (c p.2.2.1))) (jq_qc 1 n _ (c p.2.2.2)) 0) P
  exact jn_ad 4 n _ _ (jn_sc 4 n a _ t1) (jn_sc 4 n b _ (jn_ad 4 n _ _ (jn_c 4 (up ratR P (vl ratR n x)) n) t2))

/-- the powers as functions of the last argument -/
theorem jn_pow (w : Cf ratR n → Q) (l : List (Cf ratR n)) (D : Nat) (V : Cf ratR n → Cf ratR n → Q) (hV : ∀ x, JN D n (fun y => V x y)) : ∀ m x, JN D n (fun y => pow ratR w V l m x y)
  | 0, x => hV x
  | m + 1, x => jn_su D n (fun z y => ratR.mul (w z) (ratR.mul (V x z) (pow ratR w V l m z y))) (fun z => jn_sc D n (w z) _ (jn_sc D n (V x z) _ (jn_pow w l D V hV m z))) l

theorem S_cm (x y : H4 Q) : S ratR x y = S ratR y x := by
  have e : (qc ratR (qm ratR x (qc ratR y))).w = (qm ratR y (qc ratR x)).w := by rw [qc_qm, TorusComb.qcc]
  exact e
/-- the action is symmetric -/
theorem ax_cm (x y : Cf ratR n) : ax ratR a b L P n x y = ax ratR a b L P n y x := by
  have e : tp ratR L (vl ratR n x) (vl ratR n y) = tp ratR L (vl ratR n y) (vl ratR n x) := sm_cg ratR _ _ (fun l => S_cm _ _) L
  unfold ax ac
  rw [e, ratR.add_comm (up ratR P (vl ratR n x))]

/-- the powers as functions of the first argument -/
theorem jn_pox (w : Cf ratR n → Q) (l : List (Cf ratR n)) (D : Nat) (V : Cf ratR n → Cf ratR n → Q) (hV : ∀ y, JN D n (fun x => V x y)) (y : Cf ratR n) : ∀ m, JN D n (fun x => pow ratR w V l m x y)
  | 0 => hV y
  | m + 1 => jn_su D n (fun z x => ratR.mul (w z) (ratR.mul (V x z) (pow ratR w V l m z y))) (fun z => jn_sc D n (w z) _ (jn_cg D n _ _ (fun x => ratR.mul_comm _ _) (jn_sc D n (pow ratR w V l m z y) _ (hV z)))) l

/-- the kernel, a polynomial of the action -/
def Va (cs : List Q) (x y : Cf ratR n) : Q := po cs (ax ratR a b L P n x y)

include hL hP in
/-- **the kernel of a slice with the time links summed** -/
theorem slice (cs : List Q) (w : Cf ratR n → Q) (l : List (Cf ratR n)) (E : Nat) (hE : cs.length * 4 + cs.length * 4 ≤ E)
    (hq : ∀ F, PN E n F → Ri ratR (cfG ratR n) w l F ∧ Li ratR (cfG ratR n) w l F)
    (u : Cf ratR v → Q) (m : List (Cf ratR v)) (E' : Nat) (hE' : n * (cs.length * 4 * 2) ≤ E') (U : sm ratR u m = ratR.one)
    (hu : ∀ F, PN E' v F → Ri ratR (cfG ratR v) u m F ∧ Li ratR (cfG ratR v) u m F) (N : Nat) :
    (∀ x y, pow ratR w (GaugeProj.W ratR u m (Va n a b L P cs) (ga v n s t)) l N x y = I ratR u m (fun h => pow ratR w (Va n a b L P cs) l N x (ga v n s t h y))) ∧
    (∀ g x y, pow ratR w (GaugeProj.W ratR u m (Va n a b L P cs) (ga v n s t)) l N x (ga v n s t g y) = pow ratR w (GaugeProj.W ratR u m (Va n a b L P cs) (ga v n s t)) l N x y) ∧
    (∀ g x y, pow ratR w (GaugeProj.W ratR u m (Va n a b L P cs) (ga v n s t)) l N (ga v n s t g x) y = pow ratR w (GaugeProj.W ratR u m (Va n a b L P cs) (ga v n s t)) l N x y) := by
  have j : ∀ x, JN (cs.length * 4) n (fun y => Va n a b L P cs x y) := fun x => jn_po 4 n _ (jn_ax n a b L P x) cs
  have hx : ∀ y m, PN (cs.length * 4) n (fun x => pow ratR w (Va n a b L P cs) l m x y) := fun y m => jn_pn _ n _ (jn_pox n w l _ _ (fun y' => jn_cg _ n _ _ (fun x => congrArg (po cs) (ax_cm n a b L P x y')) (j y')) y m)
  have ac := fun g h x => ga_mu v n s t g h x
  have o1 := fun x => ga_on v n s t x
  have V1 : ∀ h x y, Va n a b L P cs (ga v n s t h x) (ga v n s t h y) = Va n a b L P cs x y := fun h x y => congrArg (po cs) (ax_ga v n s t a b L P hL hP h x y)
  have iA : ∀ m' h x y, I ratR w l (fun z => ratR.mul (Va n a b L P cs x (ga v n s t h z)) (pow ratR w (Va n a b L P cs) l m' (ga v n s t h z) y)) = I ratR w l (fun z => ratR.mul (Va n a b L P cs x z) (pow ratR w (Va n a b L P cs) l m' z y)) :=
    fun m' h x y => inv_ga v n E w l hq s t h (fun z => ratR.mul (Va n a b L P cs x z) (pow ratR w (Va n a b L P cs) l m' z y))
      (pn_le _ E hE n _ (pn_mu _ _ n _ _ (jn_pn _ n _ (j x)) (hx y m')))
  have pg : ∀ m' x y, PN E' v (fun h => pow ratR w (Va n a b L P cs) l m' x (ga v n s t h y)) := fun m' x y =>
    pn_le _ E' hE' v _ (jn_qm (cs.length * 4) 2 n _ (jn_pow n w l _ _ j m' x) v _ (qm_ga v n s t y))
  have iL : ∀ m' g x y, I ratR u m (fun h => pow ratR w (Va n a b L P cs) l m' x (ga v n s t ((cfG ratR v).mu g h) y)) = I ratR u m (fun h => pow ratR w (Va n a b L P cs) l m' x (ga v n s t h y)) := fun m' g x y => (hu _ (pg m' x y)).2 g
  have iR : ∀ m' g x y, I ratR u m (fun h => pow ratR w (Va n a b L P cs) l m' x (ga v n s t ((cfG ratR v).mu h g) y)) = I ratR u m (fun h => pow ratR w (Va n a b L P cs) l m' x (ga v n s t h y)) := fun m' g x y => (hu _ (pg m' x y)).1 g
  exact ⟨GaugeProj.proj ratR w l u m _ (cfG ratR v) (ga v n s t) ac V1 iA iL U N,
    GaugeProj.ri ratR w l u m _ (cfG ratR v) (ga v n s t) ac V1 iA iL iR U N,
    GaugeProj.le ratR w l u m _ (cfG ratR v) (asC v) (ga v n s t) ac o1 V1 iA iL U N⟩

end

end GaugeAct

#print axioms GaugeAct.ga_mu
#print axioms GaugeAct.ga_sp
#print axioms GaugeAct.inv_ga
#print axioms GaugeAct.qm_ga
#print axioms GaugeAct.inv_iv
#print axioms GaugeAct.te
#print axioms GaugeAct.pe
#print axioms GaugeAct.ax_ga
#print axioms GaugeAct.jn_ax
#print axioms GaugeAct.ax_cm
#print axioms GaugeAct.jn_pox
#print axioms GaugeAct.slice
