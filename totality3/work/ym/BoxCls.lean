/-
  ym/BoxCls — T45, CL1-b3 (Band0, region of BandP, step 47m-11v): the last point of a classical path of the lattice, with no hypothesis left on the step.
  Hz is the set of the points whose link coordinates are 0: they are time links only.
    mkh      the time links with given coordinates
    best     **the best time links of ym/LastAve exist for the lattice**
    round    **and the step can be turned round** (ym/StepRev.rev, turn)
    last     **2 n A(h_n, h_n) ≤ A(h_0, h_0) along every classical path of the lattice that ends at 0**
  The base has equal slices and time links 1; the configuration X of a slice is any unit configuration, so no gap and no position of the holonomies enters.
  Lean 4 core only, no axioms.
-/
import ym.BoxPt

namespace BoxCls

open YMChain QBinom UVRec TwistGap SheetSum RectStokes PathShift PlaqMove FlatStep CurlMove
open GaussSum (sm)
open FixBase (lq z0)
open FormBase (ip_sy ip_qn)
open StepForm (Ix cfg tq px py)
open StepPt (Bt)
open StepRev (bs Fo)
open VecSol (Vc co ze)
open TreeWt (Lf)
open BoxPt
open SU2Char (cN)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the vector with given coordinates -/
def mk : ∀ d, (Nat → R) → Vc R d
  | 0, _ => ()
  | d + 1, f => (f 0, mk d (fun i => f (i + 1)))
theorem co_mk : ∀ d (f : Nat → R) i, (d ≤ i → f i = K.zero) → co K d (mk d f) i = f i
  | 0, f, i, h => (h (Nat.zero_le i)).symm
  | _ + 1, _, 0, _ => rfl
  | d + 1, f, i + 1, h => co_mk d (fun i => f (i + 1)) i (fun g => h (Nat.succ_le_succ g))

theorem bl_f : ∀ a b, b ≤ a → bl a b = false
  | 0, 0, _ => rfl
  | _ + 1, 0, _ => rfl
  | 0, b + 1, h => absurd h (Nat.not_succ_le_zero b)
  | a + 1, b + 1, h => bl_f a b (Nat.le_of_succ_le_succ h)

/-- f from the number c on, and 0 before -/
def fr (c : Nat) (f : Nat → R) (i : Nat) : R :=
  match bl i c with
  | true => K.zero
  | false => f i
theorem fr_t (c : Nat) (f : Nat → R) (i : Nat) (h : i < c) : fr K c f i = K.zero := by
  unfold fr
  rw [bl_t i c h]
theorem fr_f (c : Nat) (f : Nat → R) (i : Nat) (h : c ≤ i) : fr K c f i = f i := by
  unfold fr
  rw [bl_f i c h]

variable (nl m : Nat)

/-- time links only -/
def Hz (u : Vc R (dm nl m)) : Prop := ∀ l, xc K nl m u l = z0 K

/-- the time links with the coordinates f -/
def tl (f : Nat → R) : Vc R (dm nl m) := mk (dm nl m) (fr K (th nl) f)

theorem tl_hz (f : Nat → R) (h : ∀ i, dm nl m ≤ i → f i = K.zero) : Hz K nl m (tl K nl m f) := fun l => by
  have c : ∀ i, i < th nl → co K (dm nl m) (tl K nl m f) i = K.zero := fun i hi =>
    (co_mk K _ _ i (fun _ => fr_t K _ f i hi)).trans (fr_t K _ f i hi)
  unfold xc
  cases Nat.lt_or_ge l nl with
  | inl g =>
    have b : th l + 3 ≤ th nl := th_mo (l + 1) nl g
    rw [bl_t l nl g]
    show pv K (dm nl m) (tl K nl m f) l = z0 K
    unfold pv
    rw [c (th l) (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 2)) b), c (th l + 1) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.succ_pos 1)) _) b),
      c (th l + 2) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) b)]
    rfl
  | inr g =>
    rw [bl_f l nl g]
    rfl

theorem tl_hc (f : Nat → R) (h : ∀ i, dm nl m ≤ i → f i = K.zero) (v : Nat) :
    hc K nl m (tl K nl m f) v = ⟨K.zero, ⟨f (th (nl + v)), f (th (nl + v) + 1), f (th (nl + v) + 2)⟩⟩ := by
  have c : ∀ i, th nl ≤ i → co K (dm nl m) (tl K nl m f) i = f i := fun i hi =>
    (co_mk K _ _ i (fun g => (fr_f K _ f i hi).trans (h i g))).trans (fr_f K _ f i hi)
  have b := th_mo nl (nl + v) (Nat.le_add_right nl v)
  unfold hc pv
  rw [c _ b, c _ (Nat.le_trans b (Nat.le_add_right _ 1)), c _ (Nat.le_trans b (Nat.le_add_right _ 2))]

theorem hz_ze : Hz K nl m (ze K _) := fun l => xc_ze K nl m l

section
variable (X : Nat → H4 R) (a b n : R) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (Tr : List Nat)

theorem i1_z (η : Vc R (dm nl m)) (h : Hz K nl m η) : ∀ i, i1 K nl m η i = FormBase.lz K i
  | Sum.inl _ => rfl
  | Sum.inr (Sum.inl l) => h l
  | Sum.inr (Sum.inr _) => rfl

/-- the first point of a step does not see time links -/
theorem zA (η : Vc R (dm nl m)) (h : Hz K nl m η) (v : Vc R (dm nl m)) : Af K nl m X a b n s t L P Tr η v = K.zero := by
  have B := StepPt.lbt K (bs K X) a b s t L P
  have e1 : Bt K (bs K X) a b s t L P (i1 K nl m η) (i1 K nl m v) = K.zero := by
    rw [StepPt.bt_cg K (bs K X) a b s t L P _ (FormBase.lz K) _ _ (i1_z K nl m η h) (fun _ => rfl), B.bi.sy, B.zr]
  have e2 : Tf K nl m n Tr η v = K.zero := by
    refine Eq.trans ?_ ((lT K nl m n Tr).zr v)
    rw [(lT K nl m n Tr).bi.sy]
    unfold Tf
    exact congrArg (K.mul n) (CellLoss.sm_cg K _ _ (fun i => by rw [h i, xc_ze]) Tr)
  unfold Af
  rw [e1, e2]
  lib_ring
theorem zC (η : Vc R (dm nl m)) (h : Hz K nl m η) (v : Vc R (dm nl m)) : Cf K nl m X a b s t L P η v = K.zero := by
  have B := StepPt.lbt K (bs K X) a b s t L P
  unfold Cf
  rw [StepPt.bt_cg K (bs K X) a b s t L P _ (FormBase.lz K) _ _ (i1_z K nl m η h) (fun _ => rfl), B.bi.sy, B.zr]

/-- the diagonal of a form as a sum of squares -/
theorem b_qn (Q : List (Ix × Ix × Ix × Ix)) (l : Ix → H4 R) : FormBase.B K (bs K X) Q l l = sm K (fun q => qn K (lq K (bs K X) l q)) Q :=
  CellLoss.sm_cg K _ _ (fun q => ip_qn K _) Q
theorem sm_map {A B : Type} (f : B → R) (g : A → B) : ∀ L : List A, sm K f (L.map g) = sm K (fun a => f (g a)) L
  | [] => rfl
  | a :: L => congrArg (K.add (f (g a))) (sm_map f g L)
theorem bt_qn (l : Ix → H4 R) : Bt K (bs K X) a b s t L P l l = K.add (K.mul a (sm K (fun i => qn K (lq K (bs K X) l (tq s t i))) L))
    (K.mul b (K.add (sm K (fun p => qn K (lq K (bs K X) l (px p))) P) (sm K (fun p => qn K (lq K (bs K X) l (py p))) P))) := by
  unfold Bt
  rw [b_qn, b_qn, b_qn, sm_map, sm_map, sm_map]

theorem sm_00 : sm K (fun i => qn K ((fun _ : Nat => z0 K) i)) Tr = K.zero := by
  have z : qn K (z0 K) = K.zero := by
    dsimp only [qn, nr, dot, z0]
    lib_ring
  refine (CellLoss.sm_cg K _ (fun _ => K.mul K.zero K.zero) (fun i => ?_) Tr).trans ?_
  · show qn K (z0 K) = _
    rw [z]
    lib_ring
  · rw [CellLoss.sm_sc]
    generalize sm K (fun _ => K.zero) Tr = y
    lib_ring

/-- the step from 0 to w -/
theorem d_fo (w : Vc R (dm nl m)) : Df K nl m X a b n s t L P Tr w w = Fo K X s t a b n L P Tr (hc K nl m w) (fun _ => z0 K) (xc K nl m w) := by
  unfold Df Fo Tf
  rw [bt_qn, sm_00]
  have e : sm K (fun i => ip K (xc K nl m w i) (xc K nl m w i)) Tr = sm K (fun i => qn K (xc K nl m w i)) Tr := CellLoss.sm_cg K _ _ (fun i => ip_qn K _) Tr
  rw [e]
  show K.add _ (K.mul n (sm K (fun i => qn K (xc K nl m w i)) Tr)) = K.add _ (K.mul n (K.add K.zero (sm K (fun i => qn K (xc K nl m w i)) Tr)))
  rw [show K.add K.zero (sm K (fun i => qn K (xc K nl m w i)) Tr) = sm K (fun i => qn K (xc K nl m w i)) Tr by lib_ring]
  rfl

/-- the step from u to time links only -/
theorem q_fo (u η : Vc R (dm nl m)) (h : Hz K nl m η) :
    GenSwap.q K (Af K nl m X a b n s t L P Tr) (Cf K nl m X a b s t L P) (Df K nl m X a b n s t L P Tr) u η = Fo K X s t a b n L P Tr (hc K nl m η) (xc K nl m u) (fun _ => z0 K) := by
  have g := StepPt.qs K (bs K X) a b s t L P (i1 K nl m) (i2 K nl m) u η
  have g' : Bt K (bs K X) a b s t L P (FormBase.la K (i1 K nl m u) (i2 K nl m η)) (FormBase.la K (i1 K nl m u) (i2 K nl m η)) =
    K.add (K.add (Bt K (bs K X) a b s t L P (i1 K nl m u) (i1 K nl m u)) (FormSwap.tw K (Bt K (bs K X) a b s t L P (i1 K nl m u) (i2 K nl m η)))) (Bt K (bs K X) a b s t L P (i2 K nl m η) (i2 K nl m η)) := g
  have p : ∀ i, FormBase.la K (i1 K nl m u) (i2 K nl m η) i = cfg (hc K nl m η) (xc K nl m u) (fun _ => z0 K) i := fun i => match i with
    | Sum.inl v => FixBase.z_ad K (hc K nl m η v)
    | Sum.inr (Sum.inl l) => StepZero.qa_z K (xc K nl m u l)
    | Sum.inr (Sum.inr l) => (FixBase.z_ad K (xc K nl m η l)).trans (h l)
  rw [StepPt.bt_cg K (bs K X) a b s t L P _ _ _ _ p p, bt_qn] at g'
  have t2 : Tf K nl m n Tr η η = K.zero := by
    refine Eq.trans ?_ ((lT K nl m n Tr).zr (ze K _))
    unfold Tf
    exact congrArg (K.mul n) (CellLoss.sm_cg K _ _ (fun i => by rw [h i, xc_ze]) Tr)
  have t1 : Tf K nl m n Tr u u = K.mul n (sm K (fun i => qn K (xc K nl m u i)) Tr) := congrArg (K.mul n) (CellLoss.sm_cg K _ _ (fun i => ip_qn K _) Tr)
  unfold Fo
  rw [sm_00, g']
  unfold GenSwap.q Af Cf Df
  rw [t1, t2]
  generalize Bt K (bs K X) a b s t L P (i1 K nl m u) (i1 K nl m u) = x1
  generalize Bt K (bs K X) a b s t L P (i1 K nl m u) (i2 K nl m η) = x2
  generalize Bt K (bs K X) a b s t L P (i2 K nl m η) (i2 K nl m η) = x3
  generalize sm K (fun i => qn K (xc K nl m u i)) Tr = x4
  unfold FormSwap.tw
  lib_ring

/-- the form depends only on the values -/
theorem fo_cg (h h' x x' y y' : Nat → H4 R) (e1 : ∀ i, h i = h' i) (e2 : ∀ i, x i = x' i) (e3 : ∀ i, y i = y' i) : Fo K X s t a b n L P Tr h x y = Fo K X s t a b n L P Tr h' x' y' := by
  have c : ∀ i, cfg h x y i = cfg h' x' y' i := fun i => match i with
    | Sum.inl v => e1 v
    | Sum.inr (Sum.inl l) => e2 l
    | Sum.inr (Sum.inr l) => e3 l
  have c1 : ∀ g : Nat → Ix × Ix × Ix × Ix, sm K (fun l => qn K (lq K (bs K X) (cfg h x y) (g l))) L = sm K (fun l => qn K (lq K (bs K X) (cfg h' x' y') (g l))) L := fun g =>
    CellLoss.sm_cg K _ _ (fun l => by rw [StepPt.lq_cg K _ _ _ c]) L
  have c2 : ∀ g : Nat × Nat × Nat × Nat → Ix × Ix × Ix × Ix, sm K (fun l => qn K (lq K (bs K X) (cfg h x y) (g l))) P = sm K (fun l => qn K (lq K (bs K X) (cfg h' x' y') (g l))) P := fun g =>
    CellLoss.sm_cg K _ _ (fun l => by rw [StepPt.lq_cg K _ _ _ c]) P
  have c3 : sm K (fun i => qn K (x i)) Tr = sm K (fun i => qn K (x' i)) Tr := CellLoss.sm_cg K _ _ (fun i => by rw [e2]) Tr
  have c4 : sm K (fun i => qn K (y i)) Tr = sm K (fun i => qn K (y' i)) Tr := CellLoss.sm_cg K _ _ (fun i => by rw [e3]) Tr
  unfold Fo
  rw [c1, c2, c2, c3, c4]

/-- the opposite time links -/
def op (w : Vc R (dm nl m)) : Vc R (dm nl m) := tl K nl m (fun i => K.neg (co K (dm nl m) w i))
theorem op_z (w : Vc R (dm nl m)) (i : Nat) (h : dm nl m ≤ i) : K.neg (co K (dm nl m) w i) = K.zero := by
  rw [co_out K _ w i h]
  lib_ring
theorem op_hz (w : Vc R (dm nl m)) : Hz K nl m (op K nl m w) := tl_hz K nl m _ (op_z K nl m w)
theorem op_hc (w : Vc R (dm nl m)) (v : Nat) : hc K nl m (op K nl m w) v = qg K (hc K nl m w v) := by
  unfold op
  rw [tl_hc K nl m _ (op_z K nl m w)]
  unfold hc pv
  apply h4_ext <;> (dsimp only [qg, ng]; try lib_ring)

theorem xc_w (u : Vc R (dm nl m)) (l : Nat) : (xc K nl m u l).w = K.zero := by
  unfold xc
  cases bl l nl with
  | true => rfl
  | false => rfl

/-- **the step from u + η to 0 and the step from 0 to it** -/
theorem rnd (u w η : Vc R (dm nl m)) (hw : ∀ l, xc K nl m w l = xc K nl m u l) (h : Hz K nl m η) (e : ∀ v, hc K nl m η v = qg K (hc K nl m w v)) :
    Df K nl m X a b n s t L P Tr w w = GenSwap.q K (Af K nl m X a b n s t L P Tr) (Cf K nl m X a b s t L P) (Df K nl m X a b n s t L P Tr) u η := by
  rw [d_fo, q_fo K nl m X a b n s t L P Tr u η h, ← StepRev.rev K X s t a b n L P Tr (hc K nl m w) (fun _ => z0 K) (xc K nl m w) (fun _ => rfl) (xc_w K nl m w) (fun _ => rfl)]
  exact fo_cg K X a b n s t L P Tr _ _ _ _ _ _ (fun v => (e v).symm) hw (fun _ => rfl)

theorem qg_qg (q : H4 R) : qg K (qg K q) = q := by
  cases q with | mk w v =>
  cases v
  apply h4_ext <;> (dsimp only [qg, ng]; lib_ring)

theorem f1 (u η : Vc R (dm nl m)) (h : Hz K nl m η) : ∃ η', Hz K nl m η' ∧ Df K nl m X a b n s t L P Tr (VecSol.ad K _ u η) (VecSol.ad K _ u η) =
    GenSwap.q K (Af K nl m X a b n s t L P Tr) (Cf K nl m X a b s t L P) (Df K nl m X a b n s t L P Tr) u η' :=
  ⟨op K nl m (VecSol.ad K _ u η), op_hz K nl m _, rnd K nl m X a b n s t L P Tr u _ _ (fun l => by rw [xc_ad, h l, StepZero.qa_z]) (op_hz K nl m _) (op_hc K nl m _)⟩
theorem f2 (u η : Vc R (dm nl m)) (h : Hz K nl m η) : ∃ η', Hz K nl m η' ∧ GenSwap.q K (Af K nl m X a b n s t L P Tr) (Cf K nl m X a b s t L P) (Df K nl m X a b n s t L P Tr) u η =
    Df K nl m X a b n s t L P Tr (VecSol.ad K _ u η') (VecSol.ad K _ u η') := by
  have hη := op_hz K nl m (VecSol.ad K _ u η)
  refine ⟨op K nl m (VecSol.ad K _ u η), hη, (rnd K nl m X a b n s t L P Tr u _ η (fun l => by rw [xc_ad, hη l, StepZero.qa_z]) h (fun v => ?_)).symm⟩
  have e1 : hc K nl m (VecSol.ad K _ u (op K nl m (VecSol.ad K _ u η))) v = qa K (hc K nl m u v) (hc K nl m (op K nl m (VecSol.ad K _ u η)) v) := pv_ad K _ _ _ _
  have e2 : hc K nl m (VecSol.ad K _ u η) v = qa K (hc K nl m u v) (hc K nl m η v) := pv_ad K _ _ _ _
  rw [e1, op_hc, e2]
  generalize hc K nl m u v = q1
  generalize hc K nl m η v = q2
  cases q1 with | mk w v =>
  cases v
  cases q2 with | mk w v =>
  cases v
  apply h4_ext <;> (dsimp only [qa, ad, qg, ng]; lib_ring)

/-! ## the best time links -/

theorem co_inj (d : Nat) (x y : Vc R d) (h : ∀ i, i < d → co K d x i = co K d y i) : x = y := by
  induction d with
  | zero => rfl
  | succ d ih =>
    cases x with | mk x1 x2 =>
    cases y with | mk y1 y2 =>
    have a : x1 = y1 := h 0 (Nat.succ_pos d)
    have b := ih x2 y2 (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))
    rw [a, b]

/-- the time links of a point -/
def pi (u : Vc R (dm nl m)) : Vc R (dm nl m) := tl K nl m (co K (dm nl m) u)
theorem pi_hz (u : Vc R (dm nl m)) : Hz K nl m (pi K nl m u) := tl_hz K nl m _ (fun i h => co_out K _ u i h)
theorem pi_co (u : Vc R (dm nl m)) (i : Nat) : co K (dm nl m) (pi K nl m u) i = fr K (th nl) (co K (dm nl m) u) i := co_mk K _ _ i (fun g => by
  have b : th nl ≤ i := Nat.le_trans (th_mo nl (nl + m) (Nat.le_add_right nl m)) g
  rw [fr_f K _ _ i b, co_out K _ u i g])
theorem pi_ad (u v : Vc R (dm nl m)) : pi K nl m (VecSol.ad K _ u v) = VecSol.ad K _ (pi K nl m u) (pi K nl m v) := co_inj K _ _ _ (fun i _ => by
  rw [pi_co, VecSol.co_ad, pi_co, pi_co]
  unfold fr
  cases bl i (th nl) with
  | true =>
    show K.zero = K.add K.zero K.zero
    lib_ring
  | false => exact VecSol.co_ad K _ u v i)
theorem pi_ng (u : Vc R (dm nl m)) : pi K nl m (VecSol.ng K _ u) = VecSol.ng K _ (pi K nl m u) := co_inj K _ _ _ (fun i _ => by
  rw [pi_co, co_ng, pi_co]
  unfold fr
  cases bl i (th nl) with
  | true =>
    show K.zero = K.neg K.zero
    lib_ring
  | false => exact co_ng K _ u i)
theorem pi_sc (c : R) (u : Vc R (dm nl m)) : pi K nl m (VecSol.sc K _ c u) = VecSol.sc K _ c (pi K nl m u) := co_inj K _ _ _ (fun i _ => by
  rw [pi_co, VecSol.co_sc, pi_co]
  unfold fr
  cases bl i (th nl) with
  | true =>
    show K.zero = K.mul c K.zero
    lib_ring
  | false => exact VecSol.co_sc K _ c u i)
/-- a point which is time links only -/
theorem pi_id (u : Vc R (dm nl m)) (h : Hz K nl m u) : pi K nl m u = u := co_inj K _ _ _ (fun i _ => by
  rw [pi_co]
  cases Nat.lt_or_ge i (th nl) with
  | inl g =>
    rw [fr_t K _ _ i g]
    exact (th_all K _ nl (fun j hj => pv_z K _ u j (by
      have e := h j
      unfold xc at e
      rw [bl_t j nl hj] at e
      exact e)) i g).symm
  | inr g => exact fr_f K _ _ i g)
theorem pi_ze : pi K nl m (ze K _) = ze K _ := pi_id K nl m _ (hz_ze K nl m)

/-- a definite form on all points: the time links by D, the links by their squares -/
def Nf (u v : Vc R (dm nl m)) : R := K.add (Df K nl m X a b n s t L P Tr (pi K nl m u) (pi K nl m v)) (Tf K nl m K.one L u v)

theorem lN : ClassPath.Lb K (VecSol.ad K _) (VecSol.ng K _) (VecSol.sc K _) (ze K _) (Nf K nl m X a b n s t L P Tr) := by
  have B := lD K nl m X a b n s t L P Tr
  refine ClassPath.lb_ad (B := fun u v => Df K nl m X a b n s t L P Tr (pi K nl m u) (pi K nl m v)) { bi := { sy := fun u v => B.bi.sy _ _, ar := fun u v w => ?_, nr := fun u v => ?_ }, sr := fun c u v => ?_, zr := fun u => ?_ } (lT K nl m K.one L)
  · rw [pi_ad, B.bi.ar]
  · rw [pi_ng, B.bi.nr]
  · rw [pi_sc, B.sr]
  · rw [pi_ze, B.zr]

theorem tf_z (r : R) (Q : List Nat) (u η : Vc R (dm nl m)) (h : Hz K nl m η) : Tf K nl m r Q u η = K.zero := by
  refine Eq.trans ?_ ((lT K nl m r Q).zr u)
  unfold Tf
  exact congrArg (K.mul r) (CellLoss.sm_cg K _ _ (fun i => by rw [h i, xc_ze]) Q)

variable (a0 : O.le K.zero a) (b0 : O.le K.zero b) (n0 : O.le K.zero n)
  (rt : Rt K O) (uX : ∀ l, qn K (X l) = K.one) (ia i' : R) (ia0 : O.le K.zero ia) (in0 : O.le K.zero i') (ha : K.mul ia a = K.one) (hn : K.mul i' n = K.one)
  (hL : ∀ l, l ∈ L → s l ≤ m ∧ t l ≤ m) (cL : ∀ l, l < nl → l ∈ L) (hT : ∀ i, i < m → i ∈ L ∧ i ∈ Tr) (H : ∀ i, i < m → Lf (s i) (t i) i)
  (h10 : K.one ≠ K.zero) (inv : ∀ a : R, a ≠ K.zero → ∃ c, K.mul a c = K.one) (o10 : O.le K.zero K.one)

include a0 b0 n0 o10 in
theorem n_nn (u : Vc R (dm nl m)) : O.le K.zero (Nf K nl m X a b n s t L P Tr u u) :=
  nn_add K O _ _ (d_nn K O nl m X a b n s t L P Tr a0 b0 n0 _) (t_nn K O nl m K.one L o10 u)

include a0 b0 n0 rt uX ia0 in0 ha hn hL cL hT H o10 in
theorem n_df (u : Vc R (dm nl m)) (z : Nf K nl m X a b n s t L P Tr u u = K.zero) : u = ze K _ := by
  have w := StepZero.two_z K O _ _ (d_nn K O nl m X a b n s t L P Tr a0 b0 n0 (pi K nl m u)) (t_nn K O nl m K.one L o10 u) (R2aAbs.leq K O _ _ z)
  have h : Hz K nl m u := fun l => by
    cases Nat.lt_or_ge l nl with
    | inl g =>
      have e := StepZero.sm_z K O (fun i => ip K (xc K nl m u i) (xc K nl m u i)) (fun i => by
        rw [ip_qn]
        exact qn0 K O _) L (StepZero.fac_z K O K.one K.one _ o10 (by lib_ring) w.2) l (cL l g)
      have e' : O.le (qn K (xc K nl m u l)) K.zero := by
        rw [← ip_qn]
        exact e
      exact StepZero.qn_z K O rt _ e'
    | inr g =>
      unfold xc
      rw [bl_f l nl g]
      rfl
  have d := dfD K O nl m X a b n s t L P Tr a0 b0 n0 rt uX ia i' ia0 in0 ha hn hL cL hT H (pi K nl m u) (O.le_antisymm _ _ w.1 (d_nn K O nl m X a b n s t L P Tr a0 b0 n0 _))
  rw [pi_id K nl m u h] at d
  exact d

include a0 b0 n0 rt uX ia0 in0 ha hn hL cL hT H h10 inv o10 in
/-- **the best time links**, against any bilinear function -/
theorem best (G : Vc R (dm nl m) → Vc R (dm nl m) → R) (bG : GenSwap.Bl K (VecSol.ad K _) (VecSol.ng K _) (VecSol.sc K _) (ze K _) G) :
    ∃ J : Vc R (dm nl m) → Vc R (dm nl m), (∀ u, Hz K nl m (J u)) ∧ ∀ u η, Hz K nl m η → K.add (Df K nl m X a b n s t L P Tr (J u) η) (G u η) = K.zero := by
  obtain ⟨J, hJ⟩ := StepRev.rep K O h10 inv _ _ (Nf K nl m X a b n s t L P Tr) (n_nn K O nl m X a b n s t L P Tr a0 b0 n0 o10) (n_df K O nl m X a b n s t L P Tr a0 b0 n0 rt uX ia i' ia0 in0 ha hn hL cL hT H o10)
    (lN K nl m X a b n s t L P Tr) (fun u v => K.neg (G u (pi K nl m v)))
    (fun v => ⟨fun x y => by
        show K.neg (G (VecSol.ad K _ x y) (pi K nl m v)) = K.add (K.neg (G x (pi K nl m v))) (K.neg (G y (pi K nl m v)))
        rw [bG.al]
        lib_ring, fun c x => by
        show K.neg (G (VecSol.sc K _ c x) (pi K nl m v)) = K.mul c (K.neg (G x (pi K nl m v)))
        rw [bG.sl]
        lib_ring, by
        show K.neg (G (ze K _) (pi K nl m v)) = K.zero
        rw [bG.zl]
        lib_ring⟩)
    (fun u => ⟨fun x y => by
        show K.neg (G u (pi K nl m (VecSol.ad K _ x y))) = K.add (K.neg (G u (pi K nl m x))) (K.neg (G u (pi K nl m y)))
        rw [pi_ad, bG.ar]
        lib_ring, fun c x => by
        show K.neg (G u (pi K nl m (VecSol.sc K _ c x))) = K.mul c (K.neg (G u (pi K nl m x)))
        rw [pi_sc, bG.sr]
        lib_ring, by
        show K.neg (G u (pi K nl m (ze K _))) = K.zero
        rw [pi_ze, bG.zr]
        lib_ring⟩)
  refine ⟨fun u => pi K nl m (J u), fun u => pi_hz K nl m _, fun u η h => ?_⟩
  have e : Nf K nl m X a b n s t L P Tr (J u) η = K.neg (G u (pi K nl m η)) := hJ u η
  unfold Nf at e
  rw [pi_id K nl m η h, tf_z K nl m K.one L (J u) η h] at e
  show K.add (Df K nl m X a b n s t L P Tr (pi K nl m (J u)) η) (G u η) = K.zero
  refine Eq.trans (b := K.add (K.add (Df K nl m X a b n s t L P Tr (pi K nl m (J u)) η) K.zero) (G u η)) (by lib_ring) ?_
  rw [e]
  lib_ring

include a0 b0 n0 rt uX ia0 in0 ha hn hL cL hT H h10 inv o10 in
/-- **the last point of a classical path of the lattice** -/
theorem last (N : Nat) (h : Nat → Vc R (dm nl m)) (E : ∀ k j, k + j + 1 = N → GenSwap.E3 K (Af K nl m X a b n s t L P Tr) (Cf K nl m X a b s t L P) (Df K nl m X a b n s t L P Tr) (h k) (h (k + 1)) (h (k + 2)))
    (hT0 : h (N + 1) = ze K _) : O.le (K.mul (cN K N) (FormSwap.tw K (Af K nl m X a b n s t L P Tr (h N) (h N)))) (Af K nl m X a b n s t L P Tr (h 0) (h 0)) := by
  have bA := lA K nl m X a b n s t L P Tr
  have bD := lD K nl m X a b n s t L P Tr
  have bC := lC K nl m X a b s t L P
  have q0 := qf0 K O nl m X a b n s t L P Tr a0 b0 n0
  have D0 := d_nn K O nl m X a b n s t L P Tr a0 b0 n0
  obtain ⟨J1, s1, o1⟩ := best K O nl m X a b n s t L P Tr a0 b0 n0 rt uX ia i' ia0 in0 ha hn hL cL hT H h10 inv o10 (Cf K nl m X a b s t L P) bC
  obtain ⟨J2, s2, o2'⟩ := best K O nl m X a b n s t L P Tr a0 b0 n0 rt uX ia i' ia0 in0 ha hn hL cL hT H h10 inv o10 (Df K nl m X a b n s t L P Tr)
    { al := bD.bi.al, ar := bD.bi.ar, nl := bD.bi.nl, nr := bD.bi.nr, sl := fun c x z => by rw [bD.bi.sy, bD.sr, bD.bi.sy z x], sr := bD.sr, zl := fun z => by rw [bD.bi.sy, bD.zr], zr := bD.zr }
  have o2 : ∀ u η, Hz K nl m η → Df K nl m X a b n s t L P Tr (VecSol.ad K _ u (J2 u)) η = K.zero := fun u η h => by
    rw [bD.bi.al, K.add_comm]
    exact o2' u η h
  have tr := StepRev.turn O bD D0 (Hz K nl m) J1 J2 s1 s2 o1 o2 (f1 K nl m X a b n s t L P Tr) (f2 K nl m X a b n s t L P Tr)
  exact LastAve.last O bA bD bC q0 (Hz K nl m) (zA K nl m X a b n s t L P Tr) (zC K nl m X a b s t L P) J1 J2 s1 s2 o1 o2 tr N h E hT0 D0
end

end BoxCls
#print axioms BoxCls.co_mk
#print axioms BoxCls.bl_f
#print axioms BoxCls.fr_t
#print axioms BoxCls.fr_f
#print axioms BoxCls.tl_hz
#print axioms BoxCls.tl_hc
#print axioms BoxCls.hz_ze
#print axioms BoxCls.i1_z
#print axioms BoxCls.zA
#print axioms BoxCls.zC
#print axioms BoxCls.b_qn
#print axioms BoxCls.sm_map
#print axioms BoxCls.bt_qn
#print axioms BoxCls.sm_00
#print axioms BoxCls.d_fo
#print axioms BoxCls.q_fo
#print axioms BoxCls.fo_cg
#print axioms BoxCls.op_z
#print axioms BoxCls.op_hz
#print axioms BoxCls.op_hc
#print axioms BoxCls.xc_w
#print axioms BoxCls.rnd
#print axioms BoxCls.qg_qg
#print axioms BoxCls.f1
#print axioms BoxCls.f2
#print axioms BoxCls.co_inj
#print axioms BoxCls.pi_hz
#print axioms BoxCls.pi_co
#print axioms BoxCls.pi_ad
#print axioms BoxCls.pi_ng
#print axioms BoxCls.pi_sc
#print axioms BoxCls.pi_id
#print axioms BoxCls.pi_ze
#print axioms BoxCls.lN
#print axioms BoxCls.tf_z
#print axioms BoxCls.n_nn
#print axioms BoxCls.n_df
#print axioms BoxCls.best
#print axioms BoxCls.last
