/-
  ym/JointPoly — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 35b-1): functions of n links which are finite sums of
  products of polynomials of the single links.
  The class PN of ym/LinkInv asks for a polynomial in every link with the other links fixed.  When one variable enters several links, as a
  gauge transformation at a vertex does, a joint form is needed.
    JN        finite sums of products, of degree at most D in every link
    jn_ad, jn_mu, jn_su, jn_po    sums, products, finite sums, polynomials of such functions
    jn_pn     such a function is of the class PN
    jn_dia    **after a map which moves all the links by one variable, with coordinates of degree k, the degree is at most n D k**
    jn_qm     the same for a map from the configurations of v vertices
    jq_mu     products of quaternions
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PolyLoss

namespace JointPoly

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TwistGap SheetSum GaussSum CellLoss TwoLoop GroupMv CubeMono PolyInv SliceGp LinkInv PolyMap PolyLoss

theorem sm_mpp {A B : Type} (f : A → B) (g : B → Q) : ∀ l : List A, sm ratR g (l.map f) = sm ratR (fun a => g (f a)) l
  | [] => rfl
  | a :: l => congrArg (ratR.add (g (f a))) (sm_mpp f g l)

/-- **finite sums of products of polynomials of the links** -/
def JN (D : Nat) : (n : Nat) → (Cf ratR n → Q) → Prop
  | 0, _ => True
  | n + 1, F => ∃ (B : Type) (l : List B) (f : B → Un ratR → Q) (g : B → Cf ratR n → Q),
      (∀ b, Pd D (f b)) ∧ (∀ b, JN D n (g b)) ∧ ∀ x y, F (x, y) = sm ratR (fun b => ratR.mul (f b x) (g b y)) l

theorem jn_cg (D : Nat) : ∀ (n : Nat) (F G : Cf ratR n → Q), (∀ x, G x = F x) → JN D n F → JN D n G
  | 0, _, _, _, _ => trivial
  | _ + 1, _, _, h, ⟨B, l, f, g, hf, hg, e⟩ => ⟨B, l, f, g, hf, hg, fun x y => (h (x, y)).trans (e x y)⟩

theorem jn_le (D E : Nat) (h : D ≤ E) : ∀ (n : Nat) (F : Cf ratR n → Q), JN D n F → JN E n F
  | 0, _, _ => trivial
  | n + 1, _, ⟨B, l, f, g, hf, hg, e⟩ => ⟨B, l, f, g, fun b => pd_le D E h _ (hf b), fun b => jn_le D E h n _ (hg b), e⟩

theorem jn_c (D : Nat) (c : Q) : ∀ n : Nat, JN D n (fun _ => c)
  | 0 => trivial
  | n + 1 => ⟨Unit, [()], fun _ _ => ratR.one, fun _ _ => c, fun _ => pd_c D _, fun _ => jn_c D c n, fun x y => by
    show c = ratR.add (ratR.mul ratR.one c) ratR.zero
    lib_ring⟩

theorem jn_ad (D : Nat) : ∀ (n : Nat) (F G : Cf ratR n → Q), JN D n F → JN D n G → JN D n (fun x => ratR.add (F x) (G x))
  | 0, _, _, _, _ => trivial
  | n + 1, _, _, ⟨B, l, f, g, hf, hg, e⟩, ⟨B', l', f', g', hf', hg', e'⟩ =>
    ⟨B ⊕ B', l.map Sum.inl ++ l'.map Sum.inr, fun b => Sum.casesOn (motive := fun _ => Un ratR → Q) b f f', fun b => Sum.casesOn (motive := fun _ => Cf ratR n → Q) b g g',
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

theorem sm_two {B B' : Type} (p : B → Q) (q : B' → Q) (l : List B) (l' : List B') : ratR.mul (sm ratR p l) (sm ratR q l') = sm ratR (fun b => sm ratR (fun b' => ratR.mul (p b) (q b')) l') l := by
  refine Eq.trans ?_ (sm_cg ratR _ _ (fun b => (sm_sc ratR (p b) q l').symm) l)
  refine (ratR.mul_comm _ _).trans ((sm_sc ratR (sm ratR q l') p l).symm.trans ?_)
  exact sm_cg ratR _ _ (fun b => ratR.mul_comm _ _) l

/-- all pairs -/
def pr2 {B B' : Type} (l' : List B') : List B → List (B × B')
  | [] => []
  | b :: l => l'.map (fun b' => (b, b')) ++ pr2 l' l
theorem sm_pr2 {B B' : Type} (f : B × B' → Q) (l' : List B') : ∀ l : List B, sm ratR f (pr2 l' l) = sm ratR (fun b => sm ratR (fun b' => f (b, b')) l') l
  | [] => rfl
  | b :: l => by
    show sm ratR f (l'.map (fun b' => (b, b')) ++ pr2 l' l) = ratR.add (sm ratR (fun b' => f (b, b')) l') (sm ratR (fun b => sm ratR (fun b' => f (b, b')) l') l)
    rw [sm_app, sm_mpp, sm_pr2 f l' l]

theorem jn_mu (D E : Nat) : ∀ (n : Nat) (F G : Cf ratR n → Q), JN D n F → JN E n G → JN (D + E) n (fun x => ratR.mul (F x) (G x))
  | 0, _, _, _, _ => trivial
  | n + 1, F, G, ⟨B, l, f, g, hf, hg, e⟩, ⟨B', l', f', g', hf', hg', e'⟩ =>
    ⟨B × B', pr2 l' l, fun p x => ratR.mul (f p.1 x) (f' p.2 x), fun p y => ratR.mul (g p.1 y) (g' p.2 y), fun p => pd_mu D E _ _ (hf p.1) (hf' p.2),
      fun p => jn_mu D E n _ _ (hg p.1) (hg' p.2), fun x y => by
      show ratR.mul (F (x, y)) (G (x, y)) = _
      rw [e, e', sm_two, sm_pr2]
      refine sm_cg ratR _ _ (fun b => sm_cg ratR _ _ (fun b' => ?_) l') l
      show ratR.mul (ratR.mul (f b x) (g b y)) (ratR.mul (f' b' x) (g' b' y)) = ratR.mul (ratR.mul (f b x) (f' b' x)) (ratR.mul (g b y) (g' b' y))
      generalize f b x = p
      generalize g b y = q
      generalize f' b' x = r
      generalize g' b' y = s
      lib_ring⟩

theorem jn_sc (D n : Nat) (c : Q) (F : Cf ratR n → Q) (h : JN D n F) : JN D n (fun x => ratR.mul c (F x)) :=
  jn_le (0 + D) D (Nat.le_of_eq (Nat.zero_add D)) n _ (jn_mu 0 D n _ _ (jn_c 0 c n) h)

theorem jn_ng (D n : Nat) (F : Cf ratR n → Q) (h : JN D n F) : JN D n (fun x => ratR.neg (F x)) :=
  jn_cg D n _ _ (fun x => by
    show ratR.neg (F x) = ratR.mul (ratR.neg ratR.one) (F x)
    lib_ring) (jn_sc D n (ratR.neg ratR.one) F h)

/-- **finite sums** -/
theorem jn_su {C : Type} (D n : Nat) (F : C → Cf ratR n → Q) (h : ∀ c, JN D n (F c)) : ∀ l : List C, JN D n (fun x => sm ratR (fun c => F c x) l)
  | [] => jn_c D ratR.zero n
  | c :: l => jn_ad D n _ _ (h c) (jn_su D n F h l)

/-- a polynomial with the coefficients cs -/
def po : List Q → Q → Q
  | [], _ => ratR.zero
  | c :: r, x => ratR.add c (ratR.mul x (po r x))
theorem jn_po (D n : Nat) (F : Cf ratR n → Q) (h : JN D n F) : ∀ cs : List Q, JN (cs.length * D) n (fun x => po cs (F x))
  | [] => jn_c _ ratR.zero n
  | c :: r => by
    have e : D + r.length * D ≤ (r.length + 1) * D := Nat.le_of_eq (by lib_nat)
    exact jn_ad _ n _ _ (jn_c _ c n) (jn_le _ _ e n _ (jn_mu D (r.length * D) n _ _ h (jn_po D n F h r)))

theorem jn_pn (D : Nat) : ∀ (n : Nat) (F : Cf ratR n → Q), JN D n F → PN D n F
  | 0, _, _ => trivial
  | n + 1, _, ⟨_, l, f, g, hf, hg, e⟩ =>
    ⟨fun y => pd_cg D _ _ (fun x => (e x y).trans (sm_cg ratR _ _ (fun b => ratR.mul_comm _ _) l)) (pd_sm D (fun b => g b y) (fun x b => f b x) hf l),
     fun x => pn_cg D n _ _ (fun y => e x y) (pn_sm D (fun b => f b x) l n (fun y b => g b y) (fun b => jn_pn D n _ (hg b)))⟩

/-! ## one variable in all the links -/

/-- a map of one variable to the configurations, with coordinates of degree k -/
def PmN (k : Nat) : (n : Nat) → (Un ratR → Cf ratR n) → Prop
  | 0, _ => True
  | n + 1, φ => Pm k (fun u => (φ u).1) ∧ PmN k n (fun u => (φ u).2)

/-- **the degree after such a map** -/
theorem jn_dia (D k : Nat) : ∀ (n : Nat) (F : Cf ratR n → Q) (φ : Un ratR → Cf ratR n), PmN k n φ → JN D n F → Pd (n * (D * k)) (fun u => F (φ u))
  | 0, F, _, _, _ => pd_cg _ (fun _ => F ()) _ (fun _ => rfl) (pd_c _ _)
  | n + 1, F, φ, ⟨h1, h2⟩, ⟨B, l, f, g, hf, hg, e⟩ => by
    have q : D * k + n * (D * k) ≤ (n + 1) * (D * k) := Nat.le_of_eq (by
      generalize D * k = m
      lib_nat)
    refine pd_le _ _ q _ (pd_cg _ _ _ (fun u => (e (φ u).1 (φ u).2).trans (sm_cg ratR _ _ (fun b => (ratR.one_mul _).symm) l))
      (pd_sm _ (fun _ => ratR.one) (fun u b => ratR.mul (f b (φ u).1) (g b (φ u).2)) (fun b => ?_) l))
    exact pd_mu _ _ _ _ (pd_cmp D k (f b) _ h1 (hf b)) (jn_dia D k n (g b) _ h2 (hg b))

/-- a map of the configurations of v vertices to those of n links -/
def QM (k : Nat) : (v n : Nat) → (Cf ratR v → Cf ratR n) → Prop
  | 0, _, _ => True
  | v + 1, n, Φ => (∀ y : Cf ratR v, PmN k n (fun x => Φ (x, y))) ∧ ∀ x : Un ratR, QM k v n (fun y => Φ (x, y))

theorem jn_qm (D k n : Nat) (F : Cf ratR n → Q) (hF : JN D n F) : ∀ (v : Nat) (Φ : Cf ratR v → Cf ratR n), QM k v n Φ → PN (n * (D * k)) v (fun h => F (Φ h))
  | 0, _, _ => trivial
  | v + 1, _, ⟨h1, h2⟩ => ⟨fun y => jn_dia D k n F _ (h1 y) hF, fun x => jn_qm D k n F hF v _ (h2 x)⟩

/-- a map of the configurations of v vertices to one link -/
def QU (k : Nat) : (v : Nat) → (Cf ratR v → Un ratR) → Prop
  | 0, _ => True
  | v + 1, c => (∀ y : Cf ratR v, Pm k (fun x => c (x, y))) ∧ ∀ x : Un ratR, QU k v (fun y => c (x, y))

theorem qu_c (k : Nat) (a : Un ratR) : ∀ v : Nat, QU k v (fun _ => a)
  | 0 => trivial
  | v + 1 => ⟨fun _ => pm_c k a, fun _ => qu_c k a v⟩
theorem qu_mu (j k : Nat) : ∀ (v : Nat) (c d : Cf ratR v → Un ratR), QU j v c → QU k v d → QU (j + k) v (fun h => (unG ratR).mu (c h) (d h))
  | 0, _, _, _, _ => trivial
  | v + 1, _, _, ⟨a, b⟩, ⟨a', b'⟩ => ⟨fun y => pm_mu j k _ _ (a y) (a' y), fun x => qu_mu j k v _ _ (b x) (b' x)⟩
theorem qu_iv (k : Nat) : ∀ (v : Nat) (c : Cf ratR v → Un ratR), QU k v c → QU k v (fun h => (unG ratR).iv (c h))
  | 0, _, _ => trivial
  | v + 1, _, ⟨a, b⟩ => ⟨fun y => pm_iv k _ (a y), fun x => qu_iv k v _ (b x)⟩

theorem qm_z (k : Nat) : ∀ (v : Nat) (Φ : Cf ratR v → Cf ratR 0), QM k v 0 Φ
  | 0, _ => trivial
  | v + 1, _ => ⟨fun _ => trivial, fun _ => qm_z k v _⟩
theorem qm_s (k n : Nat) : ∀ (v : Nat) (Φ : Cf ratR v → Cf ratR (n + 1)), QU k v (fun h => (Φ h).1) → QM k v n (fun h => (Φ h).2) → QM k v (n + 1) Φ
  | 0, _, _, _ => trivial
  | v + 1, _, ⟨a, b⟩, ⟨a', b'⟩ => ⟨fun y => ⟨a y, a' y⟩, fun x => qm_s k n v _ (b x) (b' x)⟩

/-! ## quaternions -/

/-- the coordinates of a quaternion -/
def JQ (D n : Nat) (φ : Cf ratR n → H4 Q) : Prop := ∀ i, JN D n (fun y => co (φ y) i)

theorem jq_qc (D n : Nat) (φ : Cf ratR n → H4 Q) (h : JQ D n φ) : JQ D n (fun y => qc ratR (φ y)) := fun i => match i with
  | 0 => h 0
  | 1 => jn_ng D n _ (h 1)
  | 2 => jn_ng D n _ (h 2)
  | _ + 3 => jn_ng D n _ (h 3)

theorem jq_mu (j k n : Nat) (φ ψ : Cf ratR n → H4 Q) (h : JQ j n φ) (g : JQ k n ψ) : JQ (j + k) n (fun y => qm ratR (φ y) (ψ y)) := by
  have p : ∀ a b, JN (j + k) n (fun u => ratR.mul (co (φ u) a) (co (ψ u) b)) := fun a b => jn_mu j k n _ _ (h a) (g b)
  have q : ∀ a b, JN (j + k) n (fun u => ratR.mul (co (ψ u) b) (co (φ u) a)) := fun a b => jn_cg _ n _ _ (fun u => ratR.mul_comm _ _) (p a b)
  have c : ∀ a b a' b' a'' b'' a''' b''', JN (j + k) n (fun u => ratR.add (ratR.add (ratR.mul (co (φ u) a) (co (ψ u) b)) (ratR.mul (co (ψ u) b') (co (φ u) a')))
      (ratR.add (ratR.mul (co (φ u) a'') (co (ψ u) b'')) (ratR.neg (ratR.mul (co (φ u) a''') (co (ψ u) b'''))))) := fun a b a' b' a'' b'' a''' b''' =>
    jn_ad _ n _ _ (jn_ad _ n _ _ (p a b) (q a' b')) (jn_ad _ n _ _ (p a'' b'') (jn_ng _ n _ (p a''' b''')))
  exact fun i => match i with
  | 0 => jn_ad _ n _ _ (p 0 0) (jn_ng _ n _ (jn_ad _ n _ _ (jn_ad _ n _ _ (p 1 1) (p 2 2)) (p 3 3)))
  | 1 => c 0 1 1 0 2 3 3 2
  | 2 => c 0 2 2 0 3 1 1 3
  | _ + 3 => c 0 3 3 0 1 2 2 1

theorem jq_c (D n : Nat) (a : H4 Q) : JQ D n (fun _ => a) := fun _ => jn_c D _ n

/-- the value at a link -/
theorem jq_vl : ∀ (n i : Nat), JQ 1 n (fun y => vl ratR n y i)
  | 0, _ => fun _ => trivial
  | n + 1, 0 => fun c => ⟨Unit, [()], fun _ x => co x.1 c, fun _ _ => ratR.one, fun _ => pm_id c, fun _ => jn_c 1 _ n, fun x y => by
    show co x.1 c = ratR.add (ratR.mul (co x.1 c) ratR.one) ratR.zero
    generalize co x.1 c = t
    lib_ring⟩
  | n + 1, i + 1 => fun c => ⟨Unit, [()], fun _ _ => ratR.one, fun _ y => co (vl ratR n y i) c, fun _ => pd_c 1 _, fun _ => jq_vl n i c, fun x y => by
    show co (vl ratR n y i) c = ratR.add (ratR.mul ratR.one (co (vl ratR n y i) c)) ratR.zero
    generalize co (vl ratR n y i) c = t
    lib_ring⟩

end JointPoly

#print axioms JointPoly.jn_ad
#print axioms JointPoly.jn_mu
#print axioms JointPoly.jn_su
#print axioms JointPoly.jn_po
#print axioms JointPoly.jn_pn
#print axioms JointPoly.jn_dia
#print axioms JointPoly.jn_qm
#print axioms JointPoly.qm_s
#print axioms JointPoly.jq_mu
#print axioms JointPoly.jq_vl
