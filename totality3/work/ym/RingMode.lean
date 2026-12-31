/-
  ym/RingMode — T45, CL1-b3 (Band0, region of BandP, step 47m-15x): the modes of a twisted ring as complex modes.
  The modes of ym/HalfOb carry their real and imaginary parts at the ends of the tree; here they are put in the form real parts | imaginary parts over the
  places Pt j, which is what a product of several directions needs.
    em, un     the two ways of writing the modes, inverse to each other
    rel        an orthogonal system with its modes renamed
    cT, cR     the transform and its inverse in the new form; **an orthogonal system** (full)
    comm       **the transform commutes with the multiplication by i**
    modes      the form of the ring is Σ_k m_k |f̂_k|² up to 32 (j + 1) δ |f|² on both sides, for every twist and every δ > 0
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.TreeFit

namespace RingMode

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open OrthSys HalfOb RingForm

/-- the modes renamed -/
theorem rel {X K K' : Type} {s : (X → Q) → Q} {t : (K → Q) → Q} {t' : (K' → Q) → Q} {T : (X → Q) → K → Q} {R : (K → Q) → X → Q} {lam : Q} (h : Ob s t T R lam)
    (e : K' → K) (e' : K → K') (a : ∀ k, e (e' k) = k) (b : ∀ k, e' (e k) = k) (ht : Sm t') (w : ∀ g : K → Q, t' (fun k => g (e k)) = t g) :
    Ob s t' (fun f k => T f (e k)) (fun c => R (fun k => c (e' k))) lam := by
  refine ⟨⟨fun f g q k => h.lT.ex f g q (e k), fun c f g k => h.lT.ln c f g (e k)⟩, ⟨fun f g q x => h.lR.ex _ _ (fun k => q (e' k)) x, fun c f g x => h.lR.ln c _ _ x⟩,
    fun c k => ?_, fun g x => (h.lR.ex _ _ (fun k => congrArg (T g) (a k)) x).trans (h.rt g x), fun g c => ?_⟩
  · exact (h.tr (fun k => c (e' k)) (e k)).trans (congrArg c (b k))
  · have i := w (fun k => ratR.mul (T g k) (c (e' k)))
    have v : (∀ k, ratR.mul (T g (e k)) (c (e' (e k))) = ratR.mul (T g (e k)) (c k)) := fun k => by rw [b]
    exact (ht.ex _ _ (fun k => (v k).symm)).trans (i.trans (h.dl g (fun k => c (e' k))))

/-- real parts | imaginary parts, written as an end of the tree with its part -/
def em : (j : Nat) → Sum (Pt j) (Pt j) → Md j
  | 0, k => k
  | j + 1, Sum.inl (Sum.inl x) => Sum.inl (em j (Sum.inl x))
  | j + 1, Sum.inl (Sum.inr x) => Sum.inr (em j (Sum.inl x))
  | j + 1, Sum.inr (Sum.inl x) => Sum.inl (em j (Sum.inr x))
  | j + 1, Sum.inr (Sum.inr x) => Sum.inr (em j (Sum.inr x))

/-- a choice of the half -/
def lf {P : Type} : Sum P P → Sum (Sum P P) (Sum P P)
  | Sum.inl x => Sum.inl (Sum.inl x)
  | Sum.inr x => Sum.inr (Sum.inl x)

def rg {P : Type} : Sum P P → Sum (Sum P P) (Sum P P)
  | Sum.inl x => Sum.inl (Sum.inr x)
  | Sum.inr x => Sum.inr (Sum.inr x)

def un : (j : Nat) → Md j → Sum (Pt j) (Pt j)
  | 0, k => k
  | j + 1, Sum.inl k => lf (un j k)
  | j + 1, Sum.inr k => rg (un j k)

theorem em_lf (j : Nat) : ∀ k : Sum (Pt j) (Pt j), em (j + 1) (lf k) = Sum.inl (em j k)
  | Sum.inl _ => rfl
  | Sum.inr _ => rfl

theorem em_rg (j : Nat) : ∀ k : Sum (Pt j) (Pt j), em (j + 1) (rg k) = Sum.inr (em j k)
  | Sum.inl _ => rfl
  | Sum.inr _ => rfl

theorem em_un : ∀ (j : Nat) (k : Md j), em j (un j k) = k
  | 0, _ => rfl
  | j + 1, Sum.inl k => (em_lf j (un j k)).trans (congrArg Sum.inl (em_un j k))
  | j + 1, Sum.inr k => (em_rg j (un j k)).trans (congrArg Sum.inr (em_un j k))

theorem un_em : ∀ (j : Nat) (k : Sum (Pt j) (Pt j)), un j (em j k) = k
  | 0, _ => rfl
  | j + 1, Sum.inl (Sum.inl x) => congrArg lf (un_em j (Sum.inl x))
  | j + 1, Sum.inl (Sum.inr x) => congrArg rg (un_em j (Sum.inl x))
  | j + 1, Sum.inr (Sum.inl x) => congrArg lf (un_em j (Sum.inr x))
  | j + 1, Sum.inr (Sum.inr x) => congrArg rg (un_em j (Sum.inr x))

theorem ks_em : ∀ (j : Nat) (g : Md j → Q), sd (ps j) (ps j) (fun k => g (em j k)) = ks j g
  | 0, _ => rfl
  | j + 1, g => by
    have a := ks_em j (fun k => g (Sum.inl k))
    have b := ks_em j (fun k => g (Sum.inr k))
    show ratR.add (ratR.add (ps j (fun x => g (Sum.inl (em j (Sum.inl x))))) (ps j (fun x => g (Sum.inr (em j (Sum.inl x))))))
      (ratR.add (ps j (fun x => g (Sum.inl (em j (Sum.inr x))))) (ps j (fun x => g (Sum.inr (em j (Sum.inr x)))))) =
      ratR.add (ks j (fun k => g (Sum.inl k))) (ks j (fun k => g (Sum.inr k)))
    rw [← a, ← b]
    unfold sd
    generalize ps j (fun x => g (Sum.inl (em j (Sum.inl x)))) = p
    generalize ps j (fun x => g (Sum.inr (em j (Sum.inl x)))) = q
    generalize ps j (fun x => g (Sum.inl (em j (Sum.inr x)))) = r
    generalize ps j (fun x => g (Sum.inr (em j (Sum.inr x)))) = s
    lib_ring

/-- the transform -/
def cT {j : Nat} (t : Tr j) (f : Sum (Pt j) (Pt j) → Q) (k : Sum (Pt j) (Pt j)) : Q := pT t f (em j k)

def cR {j : Nat} (t : Tr j) (c : Sum (Pt j) (Pt j) → Q) : Sum (Pt j) (Pt j) → Q := pR t (fun k => c (un j k))

/-- **an orthogonal system** -/
theorem full {j : Nat} (t : Tr j) (h : On t) : Ob (sd (ps j) (ps j)) (sd (ps j) (ps j)) (cT t) (cR t) (l2 j) :=
  rel (HalfOb.full t h) (em j) (un j) (em_un j) (un_em j) (sm_d (ps_sm j) (ps_sm j)) (ks_em j)

/-- multiplication by i -/
def Ji {X : Type} (f : Sum X X → Q) : Sum X X → Q
  | Sum.inl x => ratR.neg (f (Sum.inr x))
  | Sum.inr x => f (Sum.inl x)

theorem fT_i {X : Type} (c s : Q) (f : Sum (Sum X X) (Sum X X) → Q) : ∀ k : Sum X X,
    fT c s (Ji f) (Sum.inl k) = Ji (fun k => fT c s f (Sum.inl k)) k ∧ fT c s (Ji f) (Sum.inr k) = Ji (fun k => fT c s f (Sum.inr k)) k := fun k => by
  cases k with
  | inl x =>
    unfold fT Ji
    dsimp only
    exact ⟨by lib_ring, by lib_ring⟩
  | inr x =>
    unfold fT Ji
    dsimp only
    exact ⟨by lib_ring, by lib_ring⟩

theorem pT_ex {j : Nat} (t : Tr j) (h : On t) (f g : Sum (Pt j) (Pt j) → Q) (e : ∀ x, f x = g x) (k : Md j) : pT t f k = pT t g k := (HalfOb.full t h).lT.ex f g e k

/-- **the transform commutes with the multiplication by i** -/
theorem comm : ∀ {j : Nat} (t : Tr j), On t → ∀ (f : Sum (Pt j) (Pt j) → Q) (k : Sum (Pt j) (Pt j)), cT t (Ji f) k = Ji (cT t f) k
  | _, Tr.en _ _, _, _, Sum.inl _ => rfl
  | _, Tr.en _ _, _, _, Sum.inr _ => rfl
  | _, Tr.br c s l r, h, f, Sum.inl (Sum.inl x) => (pT_ex l h.2.1 _ _ (fun k => (fT_i c s f k).1) _).trans (comm l h.2.1 (fun k => fT c s f (Sum.inl k)) (Sum.inl x))
  | _, Tr.br c s l r, h, f, Sum.inl (Sum.inr x) => (pT_ex r h.2.2 _ _ (fun k => (fT_i c s f k).2) _).trans (comm r h.2.2 (fun k => fT c s f (Sum.inr k)) (Sum.inl x))
  | _, Tr.br c s l r, h, f, Sum.inr (Sum.inl x) => (pT_ex l h.2.1 _ _ (fun k => (fT_i c s f k).1) _).trans (comm l h.2.1 (fun k => fT c s f (Sum.inl k)) (Sum.inr x))
  | _, Tr.br c s l r, h, f, Sum.inr (Sum.inr x) => (pT_ex r h.2.2 _ _ (fun k => (fT_i c s f k).2) _).trans (comm r h.2.2 (fun k => fT c s f (Sum.inr k)) (Sum.inr x))

/-- the mass of a mode -/
def lm : {j : Nat} → Tr j → Pt j → Q
  | _, Tr.en c s => fun _ => TwCirc.n2 (ratR.add c (ratR.neg ratR.one)) s
  | _, Tr.br _ _ l r => fun k => Sum.casesOn k (fun k => lm l k) (fun k => lm r k)

/-- the place of a part -/
def pl {X : Type} : Sum X X → X
  | Sum.inl x => x
  | Sum.inr x => x

theorem ms_em : ∀ {j : Nat} (t : Tr j) (k : Sum (Pt j) (Pt j)), ms t (em j k) = lm t (pl k)
  | _, Tr.en _ _, _ => rfl
  | _, Tr.br _ _ l _, Sum.inl (Sum.inl x) => ms_em l (Sum.inl x)
  | _, Tr.br _ _ _ r, Sum.inl (Sum.inr x) => ms_em r (Sum.inl x)
  | _, Tr.br _ _ l _, Sum.inr (Sum.inl x) => ms_em l (Sum.inr x)
  | _, Tr.br _ _ _ r, Sum.inr (Sum.inr x) => ms_em r (Sum.inr x)

theorem lm_nn : ∀ {j : Nat} (t : Tr j) (k : Pt j), ratO.le ratR.zero (lm t k)
  | _, Tr.en _ _, _ => UVRec.nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO _) (TwistGap.sq0 ratR ratO _)
  | _, Tr.br _ _ l _, Sum.inl x => lm_nn l x
  | _, Tr.br _ _ _ r, Sum.inr x => lm_nn r x

/-- the diagonal form Σ_k m_k |f̂_k|² -/
def Di {X : Type} (s : (X → Q) → Q) (m : X → Q) (g : Sum X X → Q) : Q := sd s s (fun k => ratR.mul (m (pl k)) (ratR.mul (g k) (g k)))

theorem dg_di {j : Nat} (t : Tr j) (f : Sum (Pt j) (Pt j) → Q) : Dg t f = Di (ps j) (lm t) (cT t f) := by
  have a := ks_em j (fun k => ratR.mul (ms t k) (ratR.mul (pT t f k) (pT t f k)))
  exact a.symm.trans ((sm_d (ps_sm j) (ps_sm j)).ex _ _ (fun k => congrArg (fun z => ratR.mul z (ratR.mul (pT t f (em j k)) (pT t f (em j k)))) (ms_em t k)))

/-- **the modes of a ring with any twist** -/
theorem modes (δ : Q) (hδ : YMChain.Pos ratR ratO δ) (δ1 : ratO.le δ ratR.one) (j : Nat) (c s : Q) (h : ratR.add (ratR.mul c c) (ratR.mul s s) = ratR.one) :
    ∃ t : Tr j, On t ∧ Nr δ c s (rt t).1 (rt t).2 ∧ Fit δ t ∧ ∀ f : Sum (Pt j) (Pt j) → Q,
      ratO.le (ratR.mul (l2 j) (En j c s f)) (ratR.add (Di (ps j) (lm t) (cT t f)) (ratR.mul (l2 j) (ratR.mul (er δ (j + 1)) (Nm j f)))) ∧
      ratO.le (Di (ps j) (lm t) (cT t f)) (ratR.add (ratR.mul (l2 j) (En j c s f)) (ratR.mul (l2 j) (ratR.mul (er δ (j + 1)) (Nm j f)))) := by
  obtain ⟨t, t1, t2, t3⟩ := TreeFit.tree δ hδ j c s h
  refine ⟨t, t1, t3, t2, fun f => ?_⟩
  rw [← dg_di]
  obtain ⟨a, b⟩ := diag δ hδ.1 δ1 t t1 t2 f
  have u := nudgE j δ _ _ c s hδ.1 δ1 (rt_on t t1) (nr_s _ _ _ _ _ t3) f
  have v := nudgE j δ c s _ _ hδ.1 δ1 h t3 f
  have L0 := l2_nn j
  show ratO.le (ratR.mul (l2 j) (En j c s f)) (ratR.add (Dg t f) (ratR.mul (l2 j) (ratR.mul (ratR.add (er δ j) (kp δ)) (Nm j f)))) ∧
    ratO.le (Dg t f) (ratR.add (ratR.mul (l2 j) (En j c s f)) (ratR.mul (l2 j) (ratR.mul (ratR.add (er δ j) (kp δ)) (Nm j f))))
  generalize En j c s f = X at u v ⊢
  generalize En j (rt t).1 (rt t).2 f = Y at a b u v
  generalize Dg t f = S at a b ⊢
  generalize Nm j f = N at a b u v ⊢
  generalize l2 j = L at a b L0 ⊢
  generalize er δ j = e at a b ⊢
  generalize kp δ = κ at u v ⊢
  exact ⟨UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.to_sub ratR ratO _ _ a) (ratO.mul_nonneg _ _ L0 (UVRec.to_sub ratR ratO _ _ u))) (by lib_ring),
    UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.to_sub ratR ratO _ _ b) (ratO.mul_nonneg _ _ L0 (UVRec.to_sub ratR ratO _ _ v))) (by lib_ring)⟩

end RingMode
#print axioms RingMode.rel
#print axioms RingMode.em_lf
#print axioms RingMode.em_rg
#print axioms RingMode.em_un
#print axioms RingMode.un_em
#print axioms RingMode.ks_em
#print axioms RingMode.full
#print axioms RingMode.fT_i
#print axioms RingMode.pT_ex
#print axioms RingMode.comm
#print axioms RingMode.ms_em
#print axioms RingMode.lm_nn
#print axioms RingMode.dg_di
#print axioms RingMode.modes
