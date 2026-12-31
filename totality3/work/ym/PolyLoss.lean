/-
  ym/PolyLoss — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 30c-5): the loss of ym/InvLoss for the configurations of
  n links of SU(2), with every hypothesis on invariance proved.
    TK        a kernel V(x,y) which is a finite sum of products f(x) g(y) of functions of the class PN of ym/LinkInv
    tk_pow    the powers of V are of this form with the same degree
    pn_dia    the diagonal of a power is of the class
    all       **the functions in ym/InvLoss for which the invariance is used are of the class PN E, E = 2 b + c + 12 a**
    loss      **for a kernel of degree a, a cell weight χ of degree b and a spreading kernel r of degree c there are finitely many points with
              weights ≥ 0 of sum 1, the same for every length of the path, for which the bound of the loss of ym/InvLoss holds**
  The hypotheses left are those on the kernel (one step), on the cost and the comparison of the weights; they are not proved here for the
  kernel of a lattice slice.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PolyMap
import ym.InvLoss
import ym.WilsonZdE
import lib.NatLe

namespace PolyLoss

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open RectStokes (qm_assoc inv_r one_qm qn_qc)
open GaussSum CellLoss PathShift PathMean TwoLoop CellPair GroupMv PairCube CubeMono PolyInv SliceGp LinkInv PolyMap InvLoss

theorem rtQ : Rt ratR ratO := rt_f ratR ratO WilsonZdE.ratF (fun a => match LibSqrtLip.decQ a ratR.zero with
  | isTrue h => Or.inl h
  | isFalse h => Or.inr h)

theorem pn_sc (D n : Nat) (c : Q) (F : Cf ratR n → Q) (h : PN D n F) : PN D n (fun x => ratR.mul c (F x)) :=
  pn_le (0 + D) D (Nat.le_of_eq (Nat.zero_add D)) n _ (pn_mu 0 D n _ _ (pn_c 0 c n) h)

theorem pn_cs (D n : Nat) (c : Q) (F : Cf ratR n → Q) (h : PN D n F) : PN D n (fun x => ratR.mul (F x) c) :=
  pn_cg D n _ _ (fun x => ratR.mul_comm _ _) (pn_sc D n c F h)

theorem pn_su {B : Type} (D n : Nat) (l : List B) (F : Cf ratR n → B → Q) (h : ∀ b, PN D n (fun x => F x b)) : PN D n (fun x => sm ratR (fun b => F x b) l) :=
  pn_cg D n _ _ (fun x => sm_cg ratR _ _ (fun b => by
    show F x b = ratR.mul ratR.one (F x b)
    rw [ratR.one_mul]) l) (pn_sm D (fun _ => ratR.one) l n F h)

/-- a finite sum of products -/
def TK (a n : Nat) (V : Cf ratR n → Cf ratR n → Q) : Prop :=
  ∃ (B : Type) (l : List B) (f g : B → Cf ratR n → Q), (∀ b, PN a n (f b)) ∧ (∀ b, PN a n (g b)) ∧ ∀ x y, V x y = sm ratR (fun b => ratR.mul (f b x) (g b y)) l

theorem tk_x (a n : Nat) (V : Cf ratR n → Cf ratR n → Q) (y : Cf ratR n) : TK a n V → PN a n (fun x => V x y) := fun ⟨_, l, f, g, hf, _, e⟩ =>
  pn_cg a n _ _ (fun x => e x y) (pn_su a n l (fun x b => ratR.mul (f b x) (g b y)) (fun b => pn_cs a n _ _ (hf b)))
theorem tk_y (a n : Nat) (V : Cf ratR n → Cf ratR n → Q) (x : Cf ratR n) : TK a n V → PN a n (fun y => V x y) := fun ⟨_, l, f, g, _, hg, e⟩ =>
  pn_cg a n _ _ (fun y => e x y) (pn_su a n l (fun y b => ratR.mul (f b x) (g b y)) (fun b => pn_sc a n _ _ (hg b)))
theorem tk_d (a n : Nat) (V : Cf ratR n → Cf ratR n → Q) : TK a n V → PN (a + a) n (fun x => V x x) := fun ⟨_, l, f, g, hf, hg, e⟩ =>
  pn_cg _ n _ _ (fun x => e x x) (pn_su _ n l (fun x b => ratR.mul (f b x) (g b x)) (fun b => pn_mu a a n _ _ (hf b) (hg b)))

section
variable (n : Nat) (w : Cf ratR n → Q) (l : List (Cf ratR n))

theorem tk_pow (a : Nat) (V : Cf ratR n → Cf ratR n → Q) (h : TK a n V) : ∀ m : Nat, TK a n (pow ratR w V l m)
  | 0 => h
  | m + 1 => by
    have i := tk_pow a V h m
    obtain ⟨B, k, f, g, hf, hg, e⟩ := h
    refine ⟨B, k, f, fun b y => sm ratR (fun z => ratR.mul (w z) (ratR.mul (g b z) (pow ratR w V l m z y))) l, hf,
      fun b => pn_sm a w l n (fun y z => ratR.mul (g b z) (pow ratR w V l m z y)) (fun z => pn_sc a n _ _ (tk_y a n _ z i)), fun x y => ?_⟩
    show sm ratR (fun z => ratR.mul (w z) (ratR.mul (V x z) (pow ratR w V l m z y))) l = _
    have e1 : ∀ z, ratR.mul (w z) (ratR.mul (V x z) (pow ratR w V l m z y)) = sm ratR (fun b => ratR.mul (f b x) (ratR.mul (w z) (ratR.mul (g b z) (pow ratR w V l m z y)))) k := fun z => by
      rw [e x z]
      generalize pow ratR w V l m z y = p
      have e2 : ratR.mul (w z) (ratR.mul (sm ratR (fun b => ratR.mul (f b x) (g b z)) k) p) = ratR.mul (ratR.mul (w z) p) (sm ratR (fun b => ratR.mul (f b x) (g b z)) k) := by
        generalize sm ratR (fun b => ratR.mul (f b x) (g b z)) k = s
        lib_ring
      rw [e2, ← sm_sc]
      exact sm_cg ratR _ _ (fun b => by lib_ring) k
    rw [sm_cg ratR _ _ e1 l]
    refine (LoopMean.sw ratR (fun z b => ratR.mul (f b x) (ratR.mul (w z) (ratR.mul (g b z) (pow ratR w V l m z y)))) k l).trans ?_
    exact sm_cg ratR _ _ (fun b => sm_sc ratR (f b x) _ l) k

variable (a b c : Nat) (V : Cf ratR n → Cf ratR n → Q) (hV : TK a n V) (χ : Cf ratR n → Q) (hχ : PN b n χ)
  (r : Cf ratR n → Cf ratR n → Q) (rx : ∀ y, PN c n (fun x => r x y)) (ry : ∀ x, PN c n (fun y => r x y))

include hV in
theorem pn_dia (m : Nat) : PN (a + a) n (di ratR w l V m) := tk_d a n (pow ratR w V l m) (tk_pow n w l a V hV m)

theorem pn_au (D : Nat) (d : Cf ratR n → Q) (h : PN D n d) : PN D n (au ratR (cfG ratR n) w l d) :=
  pn_sm D w l n (fun g u => ratR.mul (d ((cfG ratR n).mu g u)) (d u)) (fun u => pn_cs D n _ _
    (pn_cmp D 1 n d (fun g => (cfG ratR n).mu g u) (cm_mu 1 0 n _ _ (cm_id n) (cm_c 0 n u)) h |> pn_le (D * 1) D (Nat.le_of_eq (Nat.mul_one D)) n _))

theorem pn_sp (D : Nat) (h : PN D n χ) : PN D n (sp ratR (cfG ratR n) w l χ r) :=
  pn_sm D w l n (fun g x => I ratR w l (fun x' => ratR.mul (r x x') (ratR.mul (χ ((cfG ratR n).mu g x)) (χ x')))) (fun x =>
    pn_sm D w l n (fun g x' => ratR.mul (r x x') (ratR.mul (χ ((cfG ratR n).mu g x)) (χ x'))) (fun x' => pn_sc D n _ _ (pn_cs D n _ _
      (pn_cmp D 1 n χ (fun g => (cfG ratR n).mu g x) (cm_mu 1 0 n _ _ (cm_id n) (cm_c 0 n x)) h |> pn_le (D * 1) D (Nat.le_of_eq (Nat.mul_one D)) n _))))

/-- a function of the class after a map of degree k -/
theorem cmp' (D k E : Nat) (h : D * k ≤ E) (F : Cf ratR n → Q) (φ : Cf ratR n → Cf ratR n) (hφ : PM k n φ) (hF : PN D n F) : PN E n (fun x => F (φ x)) :=
  pn_le (D * k) E h n _ (pn_cmp D k n F φ hφ hF)

variable (E : Nat) (hE : b + b + c + 12 * a ≤ E) (hq : ∀ F, PN E n F → Ri ratR (cfG ratR n) w l F ∧ Li ratR (cfG ratR n) w l F)

include hV hχ rx ry hE hq in
/-- **the functions for which the invariance is used** -/
theorem all (m : Nat) : Use ratR (cfG ratR n) w l χ (di ratR w l V m) r ∧ Li ratR (cfG ratR n) w l χ ∧
    (∀ m x y, Ri ratR (cfG ratR n) w l (fun z => ratR.mul (V x z) (pow ratR w V l m z y))) ∧
    (∀ z, Ri ratR (cfG ratR n) w l (fun y => Hh ratR (cfG ratR n) w l V χ m y z)) ∧
    ∀ g, Li ratR (cfG ratR n) w l (fun z => Hh ratR (cfG ratR n) w l V χ m ((cfG ratR n).mu g z) z) := by
  have d := pn_dia n w l a V hV m
  have A := pn_au n w l b χ hχ
  have B := pn_sp n w l χ r b hχ
  have id := cm_id n
  have cc := cm_c 0 n
  -- the degrees
  have t1 : b * 1 + (a + a) ≤ E := Nat.le_trans (by lib_nat_le) hE
  have t2 : c + b * 1 ≤ E := Nat.le_trans (by lib_nat_le) hE
  have t3 : b * 1 + b * 1 ≤ E := Nat.le_trans (by lib_nat_le) hE
  have t4 : b ≤ E := Nat.le_trans (by lib_nat_le) hE
  have t5 : a + a ≤ E := Nat.le_trans (by lib_nat_le) hE
  have t6 : b * 1 + ((a + a) * 2 + (a + a) * 1) ≤ E := Nat.le_trans (by lib_nat_le) hE
  have t7 : b * 2 + ((a + a) * 3 + (a + a) * 3) ≤ E := Nat.le_trans (by lib_nat_le) hE
  have lft : ∀ g, PM 1 n (fun x => (cfG ratR n).mu g x) := fun g => cm_mu 0 1 n _ _ (cc g) id
  have rgt : ∀ g, PM 1 n (fun x => (cfG ratR n).mu x g) := fun g => cm_mu 1 0 n _ _ id (cc g)
  refine ⟨⟨fun z => (hq _ ?_).1, fun z => (hq _ ?_).1, fun y z => (hq _ ?_).2, fun y z x => (hq _ ?_).2, fun y z => (hq _ ?_).2⟩, (hq _ (pn_le b E t4 n _ hχ)).2, fun m x y => (hq _ ?_).1, fun z => (hq _ ?_).1, fun g => (hq _ ?_).2⟩
  · exact pn_le _ E t1 n _ (pn_mu (b * 1) (a + a) n _ _ (pn_cmp b 1 n _ _ (rgt _) B) (pn_cs _ n _ _ d))
  · exact pn_le _ E t1 n _ (pn_mu (b * 1) (a + a) n _ _ (pn_cmp b 1 n _ _ (rgt _) A) (pn_cs _ n _ _ d))
  · exact pn_sm E w l n (fun x x' => ratR.mul (r x x') (ratR.mul (χ ((cfG ratR n).mu y x)) (χ ((cfG ratR n).mu z x')))) (fun x' =>
      pn_le _ E t2 n _ (pn_mu c (b * 1) n _ _ (rx x') (pn_cs _ n _ _ (pn_cmp b 1 n _ _ (lft y) hχ))))
  · exact pn_le _ E t2 n _ (pn_mu c (b * 1) n _ _ (ry x) (pn_sc _ n _ _ (pn_cmp b 1 n _ _ (lft z) hχ)))
  · exact pn_le _ E t3 n _ (pn_mu (b * 1) (b * 1) n _ _ (pn_cmp b 1 n _ _ (lft y) hχ) (pn_cmp b 1 n _ _ (lft z) hχ))
  · exact pn_le _ E t5 n _ (pn_mu a a n _ _ (tk_y a n V x hV) (tk_x a n _ y (tk_pow n w l a V hV m)))
  · have p1 : PM 1 n (fun y => (cfG ratR n).mu ((cfG ratR n).iv y) z) := cm_mu 1 0 n _ _ (cm_iv 1 n _ id) (cc z)
    have p2 : PM 2 n (fun y => (cfG ratR n).mu y ((cfG ratR n).iv ((cfG ratR n).mu ((cfG ratR n).iv y) z))) := cm_mu 1 1 n _ _ id (cm_iv 1 n _ p1)
    have p3 : PM 1 n (fun y => (cfG ratR n).mu z ((cfG ratR n).mu ((cfG ratR n).iv y) z)) := cm_mu 0 1 n _ _ (cc z) p1
    exact pn_le _ E t6 n _ (pn_mu (b * 1) ((a + a) * 2 + (a + a) * 1) n _ _ (pn_cmp b 1 n _ _ (rgt _) A) (pn_mu ((a + a) * 2) ((a + a) * 1) n _ _ (pn_cmp (a + a) 2 n _ _ p2 d) (pn_cmp (a + a) 1 n _ _ p3 d)))
  · have p0 : PM 2 n (fun z => (cfG ratR n).mu ((cfG ratR n).mu g z) ((cfG ratR n).iv z)) := cm_mu 1 1 n _ _ (lft g) (cm_iv 1 n _ id)
    have p1 : PM 2 n (fun z => (cfG ratR n).mu ((cfG ratR n).iv ((cfG ratR n).mu g z)) z) := cm_mu 1 1 n _ _ (cm_iv 1 n _ (lft g)) id
    have p2 : PM 3 n (fun z => (cfG ratR n).mu ((cfG ratR n).mu g z) ((cfG ratR n).iv ((cfG ratR n).mu ((cfG ratR n).iv ((cfG ratR n).mu g z)) z))) := cm_mu 1 2 n _ _ (lft g) (cm_iv 2 n _ p1)
    have p3 : PM 3 n (fun z => (cfG ratR n).mu z ((cfG ratR n).mu ((cfG ratR n).iv ((cfG ratR n).mu g z)) z)) := cm_mu 1 2 n _ _ id p1
    exact pn_le _ E t7 n _ (pn_mu (b * 2) ((a + a) * 3 + (a + a) * 3) n _ _ (pn_cmp b 2 n _ _ p0 A) (pn_mu ((a + a) * 3) ((a + a) * 3) n _ _ (pn_cmp (a + a) 3 n _ _ p2 d) (pn_cmp (a + a) 3 n _ _ p3 d)))

end

theorem asU : As (unG ratR) where
  as := fun x y z => un_ext ratR _ _ (qm_assoc ratR _ _ _)
  il := fun x => un_ext ratR _ _ (by
    have h := inv_r ratR (TwistGap.qc ratR x.1) (by rw [qn_qc]; exact x.2)
    rw [TorusComb.qcc] at h
    exact h)
  ir := fun x => un_ext ratR _ _ (inv_r ratR _ x.2)
  lo := fun x => un_ext ratR _ _ (one_qm ratR _)

theorem asC : ∀ n : Nat, As (cfG ratR n)
  | 0 => ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | n + 1 => ⟨fun x y z => Prod.ext (asU.as _ _ _) ((asC n).as _ _ _), fun x => Prod.ext (asU.il _) ((asC n).il _), fun x => Prod.ext (asU.ir _) ((asC n).ir _),
      fun x => Prod.ext (asU.lo _) ((asC n).lo _)⟩

/-- **the loss for the configurations of n links** -/
theorem loss (n a b c : Nat) (V : Cf ratR n → Cf ratR n → Q) (hV : TK a n V) (V0 : ∀ x y, ratO.le ratR.zero (V x y))
    (χ : Cf ratR n → Q) (hχ : PN b n χ) (χ0 : ∀ x, ratO.le ratR.zero (χ x)) (χ1 : ∀ x, ratO.le (χ x) ratR.one)
    (r : Cf ratR n → Cf ratR n → Q) (rx : ∀ y, PN c n (fun x => r x y)) (ry : ∀ x, PN c n (fun y => r x y)) :
    ∃ (w : Cf ratR n → Q) (l : List (Cf ratR n)), (∀ x, ratO.le ratR.zero (w x)) ∧ sm ratR w l = ratR.one ∧ (∀ m, Use ratR (cfG ratR n) w l χ (di ratR w l V m) r) ∧
      ∀ (ex : Q → Q) (m : Nat), (∀ u, ratO.le ratR.zero (ex u)) → (∀ u, ratO.le (ratR.add ratR.one u) (ex u)) →
      (∀ x y, pow ratR w V l m x y = pow ratR w V l m y x) →
      (∀ x y, ratO.le (ratR.mul (pow ratR w V l m x y) (pow ratR w V l m x y)) (ratR.mul (pow ratR w V l m x x) (pow ratR w V l m y y))) →
      ∀ (γ : Cf ratR n × Cf ratR n → Nat → Cf ratR n), (∀ p, γ p 0 = (cfG ratR n).on) → (∀ p, γ p (0 + m + 1) = (cfG ratR n).mu ((cfG ratR n).iv p.1) p.2) →
      ∀ (δ : Cf ratR n × Cf ratR n → Nat → Cf ratR n × Cf ratR n → Cf ratR n × Cf ratR n → Q), (∀ i t x y, ratO.le ratR.zero (δ i t x y)) →
      (∀ i t x y, ratO.le (ratR.mul (g ratR (V2 ratR V) ex (δ i) t x y) (g ratR (V2 ratR V) ex (δ i) t x y))
        (ratR.mul (V2 ratR V ((cfG ratR n).mu x.1 (γ i t), (cfG ratR n).mu x.2 ((cfG ratR n).iv (γ i t))) ((cfG ratR n).mu y.1 (γ i (t + 1)), (cfG ratR n).mu y.2 ((cfG ratR n).iv (γ i (t + 1)))))
          (V2 ratR V ((cfG ratR n).mu x.1 ((cfG ratR n).iv (γ i t)), (cfG ratR n).mu x.2 (γ i t)) ((cfG ratR n).mu y.1 ((cfG ratR n).iv (γ i (t + 1))), (cfG ratR n).mu y.2 (γ i (t + 1)))))) →
      ∀ (D J J' s e : Q), ratR.add J J = ratR.add ratR.one J' → ratO.le ratR.zero s → ratO.le ratR.zero e →
      ratO.le (ratR.add e (ratR.mul (ratR.mul s s) J)) (ratR.mul (ratR.add s s) (ratR.add ratR.one (ratR.neg D))) →
      ratO.le (I ratR w l (fun g => ratR.mul (au ratR (cfG ratR n) w l χ g) (au ratR (cfG ratR n) w l (di ratR w l V m) ((cfG ratR n).mu g ((cfG ratR n).mu g g)))))
        (ratR.mul J' (I ratR w l (fun g => ratR.mul (au ratR (cfG ratR n) w l χ g) (au ratR (cfG ratR n) w l (di ratR w l V m) g)))) →
      ratO.le (sm ratR (fun p => ratR.mul (AvgLoss.nu ratR (cfG ratR n) w l χ p) (kp ratR (w2 ratR w) (V2 ratR V) (prs l l) (δ p) 0 m p p)) (prs l l))
        (ratR.mul D (I ratR w l (fun g => ratR.mul (au ratR (cfG ratR n) w l χ g) (au ratR (cfG ratR n) w l (di ratR w l V m) g)))) →
      ratO.le (ratR.mul e (ratR.mul (ratR.mul (I ratR w l χ) (tr ratR w (pow ratR w V l m) l)) (ratR.mul (I ratR w l χ) (tr ratR w (pow ratR w V l m) l))))
        (ratR.mul (I ratR w l χ) (hs ratR w (pow ratR w V l m) l)) := by
  obtain ⟨w1, l1, w0, W, hq⟩ := LinkInv.one (b + b + c + 12 * a)
  have H := conf w1 l1 (b + b + c + 12 * a) hq n
  have A := all n (wn w1 n) (ln l1 n) a b c V hV χ hχ r rx ry (b + b + c + 12 * a) (Nat.le_refl _) H
  refine ⟨wn w1 n, ln l1 n, wn_nn w1 w0 n, wn_one w1 l1 W n, fun m => (A m).1, fun ex m e0 tan sn pd γ γ0 γT δ δ0 h D J J' s e hJ s0 ee he hc hD => ?_⟩
  obtain ⟨U, b0, hR, c1, c2⟩ := A m
  exact InvLoss.loss ratR ratO (cfG ratR n) (asC n) (wn w1 n) (ln l1 n) V χ r ex m rtQ IntBox.one_nn' (wn_nn w1 w0 n) (by rw [wn_one w1 l1 W n]; exact ratO.le_refl _) V0 e0 tan sn pd χ0 χ1 hR U b0 c1 c2
    γ γ0 γT δ δ0 h D J J' s e hJ s0 ee he hc hD

end PolyLoss

#print axioms PolyLoss.rtQ
#print axioms PolyLoss.pn_su
#print axioms PolyLoss.tk_pow
#print axioms PolyLoss.pn_dia
#print axioms PolyLoss.pn_au
#print axioms PolyLoss.pn_sp
#print axioms PolyLoss.all
#print axioms PolyLoss.asC
#print axioms PolyLoss.loss
