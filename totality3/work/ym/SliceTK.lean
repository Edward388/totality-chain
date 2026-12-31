/-
  ym/SliceTK — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 35d): the kernel of a slice, with and without the time links
  summed, is a finite sum of products f(x) g(y) of polynomials, so the finite sums are exact for the functions of ym/GaugeMid.
    tk_ad, tk_mu, tk_su, tk_po    sums, products, finite sums, polynomials of such kernels
    tk_ax                         the action of two configurations, degree 4
    tk_W                          **the kernel with the time links summed has the degree of V**
    cj, tc, ci                    a displacement turned by a gauge transformation, τ_h(x) cj_h(g) = τ_h(x g)
    sl                            **the hypotheses of ym/GaugeMid on the invariance and on the powers hold for the slice**; the symmetry
                                  and the positivity of the powers, the one step inequality and the costs are not treated here
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GaugeAct
import ym.GaugeMid

namespace SliceTK

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TwistGap SheetSum GaussSum CellLoss FlatStep GroupMv PairCube CubeMono PolyInv SliceGp LinkInv PolyMap PolyLoss JointPoly GaugeAct
open StepCost (S)
open GaugeProj (W)

section
variable (n : Nat)

theorem tk_cg (a : Nat) (V V' : Cf ratR n → Cf ratR n → Q) (h : ∀ x y, V' x y = V x y) : TK a n V → TK a n V' := fun ⟨B, l, f, g, hf, hg, e⟩ => ⟨B, l, f, g, hf, hg, fun x y => (h x y).trans (e x y)⟩

theorem tk_le (a b : Nat) (h : a ≤ b) (V : Cf ratR n → Cf ratR n → Q) : TK a n V → TK b n V := fun ⟨B, l, f, g, hf, hg, e⟩ =>
  ⟨B, l, f, g, fun b' => pn_le a b h n _ (hf b'), fun b' => pn_le a b h n _ (hg b'), e⟩

/-- a product of a function of x and a function of y -/
theorem tk_fg (a : Nat) (f g : Cf ratR n → Q) (hf : PN a n f) (hg : PN a n g) : TK a n (fun x y => ratR.mul (f x) (g y)) :=
  ⟨Unit, [()], fun _ => f, fun _ => g, fun _ => hf, fun _ => hg, fun x y => by
    show ratR.mul (f x) (g y) = ratR.add (ratR.mul (f x) (g y)) ratR.zero
    generalize ratR.mul (f x) (g y) = t
    lib_ring⟩
theorem tk_f (a : Nat) (f : Cf ratR n → Q) (hf : PN a n f) : TK a n (fun x _ => f x) := tk_cg n a _ _ (fun x y => by
  show f x = ratR.mul (f x) ratR.one
  rw [ratR.mul_comm, ratR.one_mul]) (tk_fg n a f (fun _ => ratR.one) hf (pn_c a _ n))
theorem tk_g (a : Nat) (g : Cf ratR n → Q) (hg : PN a n g) : TK a n (fun _ y => g y) := tk_cg n a _ _ (fun x y => (ratR.one_mul _).symm) (tk_fg n a (fun _ => ratR.one) g (pn_c a _ n) hg)
theorem tk_c (a : Nat) (c : Q) : TK a n (fun _ _ => c) := tk_f n a (fun _ => c) (pn_c a c n)

theorem tk_ad (a : Nat) (V V' : Cf ratR n → Cf ratR n → Q) : TK a n V → TK a n V' → TK a n (fun x y => ratR.add (V x y) (V' x y)) :=
  fun ⟨B, l, f, g, hf, hg, e⟩ ⟨B', l', f', g', hf', hg', e'⟩ =>
    ⟨B ⊕ B', l.map Sum.inl ++ l'.map Sum.inr, fun b => Sum.casesOn (motive := fun _ => Cf ratR n → Q) b f f', fun b => Sum.casesOn (motive := fun _ => Cf ratR n → Q) b g g',
      fun b => by
        cases b with
        | inl b => exact hf b
        | inr b => exact hf' b,
      fun b => by
        cases b with
        | inl b => exact hg b
        | inr b => exact hg' b, fun x y => by
      rw [sm_app, sm_mpp, sm_mpp]
      exact (congrArg (fun t => ratR.add t _) (e x y)).trans (congrArg (ratR.add _) (e' x y))⟩

theorem tk_mu (a b : Nat) (V V' : Cf ratR n → Cf ratR n → Q) : TK a n V → TK b n V' → TK (a + b) n (fun x y => ratR.mul (V x y) (V' x y)) :=
  fun ⟨B, l, f, g, hf, hg, e⟩ ⟨B', l', f', g', hf', hg', e'⟩ =>
    ⟨B × B', pr2 l' l, fun p x => ratR.mul (f p.1 x) (f' p.2 x), fun p y => ratR.mul (g p.1 y) (g' p.2 y), fun p => pn_mu a b n _ _ (hf p.1) (hf' p.2),
      fun p => pn_mu a b n _ _ (hg p.1) (hg' p.2), fun x y => by
      show ratR.mul (V x y) (V' x y) = _
      rw [e, e', sm_two, sm_pr2]
      refine sm_cg ratR _ _ (fun b => sm_cg ratR _ _ (fun b' => ?_) l') l
      show ratR.mul (ratR.mul (f b x) (g b y)) (ratR.mul (f' b' x) (g' b' y)) = ratR.mul (ratR.mul (f b x) (f' b' x)) (ratR.mul (g b y) (g' b' y))
      generalize f b x = p
      generalize g b y = q
      generalize f' b' x = r
      generalize g' b' y = s
      lib_ring⟩

theorem tk_sc (a : Nat) (c : Q) (V : Cf ratR n → Cf ratR n → Q) (h : TK a n V) : TK a n (fun x y => ratR.mul c (V x y)) :=
  tk_le n (0 + a) a (Nat.le_of_eq (Nat.zero_add a)) _ (tk_mu n 0 a _ _ (tk_c n 0 c) h)
theorem tk_ng (a : Nat) (V : Cf ratR n → Cf ratR n → Q) (h : TK a n V) : TK a n (fun x y => ratR.neg (V x y)) := tk_cg n a _ _ (fun x y => by
  show ratR.neg (V x y) = ratR.mul (ratR.neg ratR.one) (V x y)
  lib_ring) (tk_sc n a (ratR.neg ratR.one) V h)
theorem tk_su {C : Type} (a : Nat) (F : C → Cf ratR n → Cf ratR n → Q) (h : ∀ c, TK a n (F c)) : ∀ l : List C, TK a n (fun x y => sm ratR (fun c => F c x y) l)
  | [] => tk_c n a ratR.zero
  | c :: l => tk_ad n a _ _ (h c) (tk_su a F h l)
theorem tk_po (a : Nat) (V : Cf ratR n → Cf ratR n → Q) (h : TK a n V) : ∀ cs : List Q, TK (cs.length * a) n (fun x y => po cs (V x y))
  | [] => tk_c n _ ratR.zero
  | c :: r => by
    have e : a + r.length * a ≤ (r.length + 1) * a := Nat.le_of_eq (by lib_nat)
    exact tk_ad n _ _ _ (tk_c n _ c) (tk_le n _ _ e _ (tk_mu n a (r.length * a) _ _ h (tk_po a V h r)))

/-- the function is a finite sum of products of polynomials, of the class of ym/LinkInv -/
theorem jq_pn (D : Nat) (φ : Cf ratR n → H4 Q) (h : JQ D n φ) (i : Nat) : PN D n (fun y => co (φ y) i) := jn_pn D n _ (h i)

/-- **the action** -/
theorem tk_ax (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) : TK 4 n (fun x y => ax ratR a b L P n x y) := by
  have c := jq_vl n
  have t1 : TK 4 n (fun x y => tp ratR L (vl ratR n x) (vl ratR n y)) := tk_su n 4 (fun l x y => S ratR (vl ratR n x l) (vl ratR n y l)) (fun l => tk_le n 1 4 (by decide) _ (by
    have p : ∀ i, TK 1 n (fun x y => ratR.mul (co (vl ratR n x l) i) (co (qc ratR (vl ratR n y l)) i)) := fun i => tk_fg n 1 _ _ (jq_pn n 1 _ (c l) i) (jq_pn n 1 _ (jq_qc 1 n _ (c l)) i)
    exact tk_ad n 1 _ _ (p 0) (tk_ng n 1 _ (tk_ad n 1 _ _ (tk_ad n 1 _ _ (p 1) (p 2)) (p 3))))) L
  have t2 : PN 4 n (fun y => up ratR P (vl ratR n y)) :=
    pn_su 4 n P (fun y p => pl ratR (vl ratR n y) p) (fun p => jq_pn n 4 _ (jq_mu 3 1 n _ _ (jq_mu 2 1 n _ _ (jq_mu 1 1 n _ _ (c p.1) (c p.2.1)) (jq_qc 1 n _ (c p.2.2.1))) (jq_qc 1 n _ (c p.2.2.2))) 0)
  exact tk_ad n 4 _ _ (tk_sc n 4 a _ t1) (tk_sc n 4 b _ (tk_ad n 4 _ _ (tk_f n 4 _ t2) (tk_g n 4 _ t2)))

variable (v : Nat) (s t : Nat → Nat)

/-- a transformation is of degree 1 in every link -/
theorem pm_ga (h : Cf ratR v) : PM 1 n (fun x => ga v n s t h x) := by
  have e : ∀ (φ ψ : Cf ratR n → Cf ratR n), (∀ x, ψ x = φ x) → PM 1 n φ → PM 1 n ψ := pm_cg n
  exact e _ _ (fun x => ga_sp v n s t h x) (cm_mu 1 0 n _ _ (cm_mu 0 1 n _ _ (cm_c 0 n _) (cm_id n)) (cm_c 0 n _))
where
  pm_cg : ∀ (n : Nat) (φ ψ : Cf ratR n → Cf ratR n), (∀ x, ψ x = φ x) → PM 1 n φ → PM 1 n ψ
    | 0, _, _, _, _ => trivial
    | _ + 1, _, _, h, ⟨a, b, ha, hb, e⟩ => ⟨a, b, ha, hb, fun x y => (h (x, y)).trans (e x y)⟩

/-- **the kernel with the time links summed** -/
theorem tk_W (a : Nat) (V : Cf ratR n → Cf ratR n → Q) (hV : TK a n V) (u : Cf ratR v → Q) (m : List (Cf ratR v)) : TK a n (W ratR u m V (ga v n s t)) := by
  obtain ⟨B, l, f, g, hf, hg, e⟩ := hV
  exact tk_su n a (fun h x y => ratR.mul (u h) (V x (ga v n s t h y))) (fun h => tk_sc n a (u h) _
    ⟨B, l, f, fun b y => g b (ga v n s t h y), hf, fun b => pn_le (a * 1) a (Nat.le_of_eq (Nat.mul_one a)) n _ (pn_cmp a 1 n (g b) _ (pm_ga n v s t h) (hg b)), fun x y => e x _⟩) m

/-! ## displacements turned by a transformation -/

/-- the displacement g turned by h -/
def cj (h : Cf ratR v) (g : Cf ratR n) : Cf ratR n := (cfG ratR n).mu ((cfG ratR n).mu (en v n t h) g) ((cfG ratR n).iv (en v n t h))

theorem tc (h : Cf ratR v) (x g : Cf ratR n) : (cfG ratR n).mu (ga v n s t h x) (cj n v t h g) = ga v n s t h ((cfG ratR n).mu x g) := by
  rw [ga_sp, ga_sp]
  unfold cj
  generalize en v n s h = p
  generalize en v n t h = q
  rw [(asC n).as, (asC n).as q g, ← (asC n).as ((cfG ratR n).iv q) q, (asC n).il, (asC n).lo, ← (asC n).as, (asC n).as p x g]

theorem iv_mu (a b : Cf ratR n) : (cfG ratR n).iv ((cfG ratR n).mu a b) = (cfG ratR n).mu ((cfG ratR n).iv b) ((cfG ratR n).iv a) := by
  have e := congrArg ((cfG ratR n).mu ((cfG ratR n).iv ((cfG ratR n).mu a b))) (show (cfG ratR n).mu ((cfG ratR n).mu a b) ((cfG ratR n).mu ((cfG ratR n).iv b) ((cfG ratR n).iv a)) = (cfG ratR n).on by
    rw [(asC n).as, ← (asC n).as b, (asC n).ir, (asC n).lo, (asC n).ir])
  rw [← (asC n).as, (asC n).il, (asC n).lo, (cfG ratR n).mu1] at e
  exact e.symm
theorem iv_iv (a : Cf ratR n) : (cfG ratR n).iv ((cfG ratR n).iv a) = a := by
  have e := congrArg (fun z => (cfG ratR n).mu z a) ((asC n).il ((cfG ratR n).iv a))
  have e' : (cfG ratR n).mu ((cfG ratR n).mu ((cfG ratR n).iv ((cfG ratR n).iv a)) ((cfG ratR n).iv a)) a = (cfG ratR n).mu (cfG ratR n).on a := e
  rw [(asC n).as, (asC n).il, (cfG ratR n).mu1, (asC n).lo] at e'
  exact e'

theorem ci (h : Cf ratR v) (g : Cf ratR n) : (cfG ratR n).iv (cj n v t h g) = cj n v t h ((cfG ratR n).iv g) := by
  unfold cj
  rw [iv_mu, iv_mu, iv_iv, (asC n).as]

/-! ## the hypotheses for the slice -/

variable (a b : Q) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (hL : ∀ l, l ∈ L → l < n) (hP : ∀ p, p ∈ P → Cl n s t p)

include hL hP in
/-- **the hypotheses of ym/GaugeMid on the invariance and on the powers** -/
theorem sl (cs : List Q) (β : Cf ratR n → Q) (c : Nat) (A : PN c n β) (w : Cf ratR n → Q) (l : List (Cf ratR n)) (E : Nat) (hE : c + c + 0 + 12 * (cs.length * 4) ≤ E)
    (hq : ∀ F, PN E n F → Ri ratR (cfG ratR n) w l F ∧ Li ratR (cfG ratR n) w l F)
    (u : Cf ratR v → Q) (m : List (Cf ratR v)) (E' : Nat) (hE' : n * (cs.length * 4 * 2) ≤ E') (U : sm ratR u m = ratR.one)
    (hu : ∀ F, PN E' v F → Ri ratR (cfG ratR v) u m F ∧ Li ratR (cfG ratR v) u m F) (N : Nat) :
    (∀ x y, pow ratR w (W ratR u m (Va n a b L P cs) (ga v n s t)) l N x y = I ratR u m (fun h => pow ratR w (Va n a b L P cs) l N x (ga v n s t h y))) ∧
    (∀ h x y, pow ratR w (W ratR u m (Va n a b L P cs) (ga v n s t)) l N x (ga v n s t h y) = pow ratR w (W ratR u m (Va n a b L P cs) (ga v n s t)) l N x y) ∧
    (∀ m' x y, Ri ratR (cfG ratR n) w l (fun z => ratR.mul (Va n a b L P cs x z) (pow ratR w (Va n a b L P cs) l m' z y))) ∧
    (∀ z, Ri ratR (cfG ratR n) w l (fun y => ratR.mul (β ((cfG ratR n).mu y ((cfG ratR n).iv z))) (ratR.mul (InvLoss.di ratR w l (W ratR u m (Va n a b L P cs) (ga v n s t)) N y) (InvLoss.di ratR w l (W ratR u m (Va n a b L P cs) (ga v n s t)) N z)))) ∧
    (∀ z, Ri ratR (cfG ratR n) w l (fun y => CellMean.Hh ratR (cfG ratR n) w l (W ratR u m (Va n a b L P cs) (ga v n s t)) β N y z)) ∧
    (∀ g, Li ratR (cfG ratR n) w l (fun z => CellMean.Hh ratR (cfG ratR n) w l (W ratR u m (Va n a b L P cs) (ga v n s t)) β N ((cfG ratR n).mu g z) z)) ∧
    (∀ h p, I ratR w l (fun q => ratR.mul (β ((cfG ratR n).mu p ((cfG ratR n).iv (ga v n s t h q)))) (ratR.mul (pow ratR w (W ratR u m (Va n a b L P cs) (ga v n s t)) l N p (ga v n s t h q)) (pow ratR w (W ratR u m (Va n a b L P cs) (ga v n s t)) l N p (ga v n s t h q)))) =
      I ratR w l (fun q => ratR.mul (β ((cfG ratR n).mu p ((cfG ratR n).iv q))) (ratR.mul (pow ratR w (W ratR u m (Va n a b L P cs) (ga v n s t)) l N p q) (pow ratR w (W ratR u m (Va n a b L P cs) (ga v n s t)) l N p q)))) := by
  have tV : TK (cs.length * 4) n (Va n a b L P cs) := tk_po n 4 _ (tk_ax n a b L P) cs
  have tW := tk_W n v s t _ _ tV u m
  have sp := slice v n s t a b L P hL hP cs w l E (Nat.le_trans (by lib_nat_le) hE) hq u m E' hE' U hu N
  obtain ⟨_, r2, _, _⟩ := CellMean.all n w l (cs.length * 4) c _ tV β A E hE hq N
  obtain ⟨q1, _, q3, q4⟩ := CellMean.all n w l (cs.length * 4) c _ tW β A E hE hq N
  refine ⟨sp.1, sp.2.1, r2, q1, q3, q4, fun h p => ?_⟩
  have pw : PN (cs.length * 4) n (fun q => pow ratR w (W ratR u m (Va n a b L P cs) (ga v n s t)) l N p q) := tk_y _ n _ p (tk_pow n w l _ _ tW N)
  have pb : PN (c * 1) n (fun q => β ((cfG ratR n).mu p ((cfG ratR n).iv q))) := pn_cmp c 1 n β _ (cm_mu 0 1 n _ _ (cm_c 0 n p) (cm_iv 1 n _ (cm_id n))) A
  exact inv_ga v n E w l hq s t h (fun q => ratR.mul (β ((cfG ratR n).mu p ((cfG ratR n).iv q))) (ratR.mul (pow ratR w (W ratR u m (Va n a b L P cs) (ga v n s t)) l N p q) (pow ratR w (W ratR u m (Va n a b L P cs) (ga v n s t)) l N p q)))
    (pn_le _ E (Nat.le_trans (by lib_nat_le) hE) n _ (pn_mu _ _ n _ _ pb (pn_mu _ _ n _ _ pw pw)))

end

end SliceTK

#print axioms SliceTK.tk_ax
#print axioms SliceTK.tk_po
#print axioms SliceTK.tk_W
#print axioms SliceTK.tc
#print axioms SliceTK.ci
#print axioms SliceTK.sl
