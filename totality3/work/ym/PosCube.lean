/-
  ym/PosCube — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 31b): the comparison of the weights with the constant 1,
  whatever the number of links.
  The function f of the comparison is an autocorrelation, so it is of positive type.  For such f the hypothesis of ym/PushPoly for every
  nonnegative f is too strong: it is enough that the functional f ↦ Σ β(ω) f(ω) - Σ β(ω) f(ω³) is a sum of squares, and this passes to
  products with no loss.
    ev, tn    a signed finite combination of values; the product of two of them
    Rp        one link: the functional is Σ_b c_b Σ_s Σ_t h_b(s) h_b(t) φ(s t⁻¹) with c_b ≥ 0 on the polynomials of degree at most E
    pos       **Rp for one link and positivity on the autocorrelations for n links give the positivity for n + 1 links**
    OneCub    one link: the cubed weight and its difference from the weight are of the form Rp (open; numerically true for a cell of fixed size)
    comp      **OneCub for every link gives Σ β(ω) f(ω³) ≤ Σ β(ω) f(ω) for n links, f the autocorrelation of a polynomial**
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PushPoly

namespace PosCube

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing
open UVRec GaussSum CellLoss GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss InvLoss PushPoly

section
variable {A B : Type}

/-- a signed combination of values -/
def ev (L : List (Q × A)) (f : A → Q) : Q := sm ratR (fun z => ratR.mul z.1 (f z.2)) L

theorem ev_cg (L : List (Q × A)) (f g : A → Q) (h : ∀ x, f x = g x) : ev L f = ev L g := sm_cg ratR _ _ (fun z => by rw [h z.2]) L

/-- the sum over a list of points of a combination of values -/
theorem ev_I (w : B → Q) (l : List B) (L : List (Q × A)) (F : A → B → Q) : ev L (fun x => I ratR w l (F x)) = I ratR w l (fun u => ev L (fun x => F x u)) := by
  have e1 : ∀ z : Q × A, ratR.mul z.1 (I ratR w l (F z.2)) = sm ratR (fun u => ratR.mul (w u) (ratR.mul z.1 (F z.2 u))) l := fun z => (I_c ratR w l z.1 (F z.2)).symm
  refine (sm_cg ratR _ _ e1 L).trans ?_
  refine (LoopMean.sw ratR (fun (z : Q × A) (u : B) => ratR.mul (w u) (ratR.mul z.1 (F z.2 u))) l L).trans ?_
  exact sm_cg ratR _ _ (fun u => sm_sc ratR (w u) _ L) l

theorem swI {A B : Type} (w : A → Q) (l : List A) (w' : B → Q) (l' : List B) (F : A → B → Q) : I ratR w l (fun x => I ratR w' l' (F x)) = I ratR w' l' (fun y => I ratR w l (fun x => F x y)) := by
  refine (sm_cg ratR _ _ (fun x => (sm_sc ratR (w x) (fun y => ratR.mul (w' y) (F x y)) l').symm) l).trans ?_
  refine (LoopMean.sw ratR (fun (x : A) (y : B) => ratR.mul (w x) (ratR.mul (w' y) (F x y))) l' l).trans ?_
  refine sm_cg ratR _ _ (fun y => ?_) l'
  exact (sm_cg ratR _ _ (fun x => by lib_ring) l).trans (sm_sc ratR (w' y) (fun x => ratR.mul (w x) (F x y)) l)

theorem ev_c (L : List (Q × A)) (c : Q) (f : A → Q) : ev L (fun x => ratR.mul c (f x)) = ratR.mul c (ev L f) :=
  (sm_cg ratR _ _ (fun z => by
    show ratR.mul z.1 (ratR.mul c (f z.2)) = ratR.mul c (ratR.mul z.1 (f z.2))
    lib_ring) L).trans (sm_sc ratR c _ L)

/-- the product of two combinations -/
def tn : List (Q × A) → List (Q × B) → List (Q × (A × B))
  | [], _ => []
  | z :: L, M => M.map (fun y => (ratR.mul z.1 y.1, (z.2, y.2))) ++ tn L M

theorem ev_mp (c : Q) (x : A) (f : A × B → Q) : ∀ M : List (Q × B), ev (M.map (fun y => (ratR.mul c y.1, (x, y.2)))) f = ratR.mul c (ev M (fun y => f (x, y)))
  | [] => by
    show ratR.zero = ratR.mul c ratR.zero
    lib_ring
  | y :: M => by
    show ratR.add (ratR.mul (ratR.mul c y.1) (f (x, y.2))) (ev (M.map (fun y => (ratR.mul c y.1, (x, y.2)))) f) = ratR.mul c (ratR.add (ratR.mul y.1 (f (x, y.2))) (ev M (fun y => f (x, y))))
    rw [ev_mp c x f M]
    generalize ev M (fun y => f (x, y)) = s
    lib_ring

theorem ev_tn (f : A × B → Q) (M : List (Q × B)) : ∀ L : List (Q × A), ev (tn L M) f = ev L (fun x => ev M (fun y => f (x, y)))
  | [] => rfl
  | z :: L => by
    show sm ratR _ (M.map (fun y => (ratR.mul z.1 y.1, (z.2, y.2))) ++ tn L M) = ratR.add (ratR.mul z.1 (ev M (fun y => f (z.2, y)))) (ev L (fun x => ev M (fun y => f (x, y))))
    rw [sm_app]
    exact (congrArg (fun t => ratR.add t _) (ev_mp z.1 z.2 f M)).trans (congrArg (ratR.add _) (ev_tn f M L))
end

/-- one more link -/
def tx {n : Nat} (L : List (Q × Un ratR)) (M : List (Q × Cf ratR n)) : List (Q × Cf ratR (n + 1)) := tn L M
theorem ev_tx {n : Nat} (L : List (Q × Un ratR)) (M : List (Q × Cf ratR n)) (f : Cf ratR (n + 1) → Q) : ev (tx L M) f = ev L (fun x => ev M (fun y => f (x, y))) := ev_tn f M L

section
variable (w : Un ratR → Q) (l : List (Un ratR))

/-- one link: a sum of squares on the polynomials of degree at most E -/
def Rp (E : Nat) (L : List (Q × Un ratR)) : Prop :=
  ∃ (B : Type) (k : List B) (c : B → Q) (h : B → Un ratR → Q), (∀ b, ratO.le ratR.zero (c b)) ∧
    ∀ φ : Un ratR → Q, Pd E φ → ev L φ = sm ratR (fun b => ratR.mul (c b) (I ratR w l (fun s => I ratR w l (fun t => ratR.mul (ratR.mul (h b s) (h b t)) (φ ((unG ratR).mu s ((unG ratR).iv t))))))) k

/-- n links: nonnegative on the autocorrelations of the polynomials of degree at most a -/
def Ps (a n : Nat) (M : List (Q × Cf ratR n)) : Prop := ∀ d : Cf ratR n → Q, PN a n d → ratO.le ratR.zero (ev M (au ratR (cfG ratR n) (wn w n) (ln l n) d))

variable (a E : Nat) (hE : a + a ≤ E) (hq : ∀ f, Pd E f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f) (w0 : ∀ u, ratO.le ratR.zero (w u))

include hE hq w0 in
/-- **one more link** -/
theorem pos (n : Nat) (L : List (Q × Un ratR)) (M : List (Q × Cf ratR n)) (hL : Rp w l E L) (hM : Ps w l a n M) : Ps w l a (n + 1) (tx L M) := fun d hd => by
  obtain ⟨B, k, c, h, c0, e⟩ := hL
  let G := unG ratR
  let H := cfG ratR n
  let W := wn w n
  let N := ln l n
  -- the two factors of the autocorrelation
  let T : Un ratR → Un ratR → Un ratR → Q := fun s t u => ev M (fun y => I ratR W N (fun v => ratR.mul (d (G.mu s u, H.mu y v)) (d (G.mu t u, v))))
  let φ : Un ratR → Q := fun x => ev M (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (x, y))
  have lft : ∀ g : Un ratR, Pm 1 (fun x => G.mu g x) := fun g => pm_mu 0 1 _ _ (pm_c 0 g) pm_id
  have rgt : ∀ g : Un ratR, Pm 1 (fun x => G.mu x g) := fun g => pm_mu 1 0 _ _ pm_id (pm_c 0 g)
  have pd1 : ∀ (f : Un ratR → Q) (g : Un ratR → Un ratR), Pm 1 g → Pd a f → Pd a (fun x => f (g x)) := fun f g hg hf => pd_le (a * 1) a (Nat.le_of_eq (Nat.mul_one a)) _ (pd_cmp a 1 f g hg hf)
  have ph : ∀ x, φ x = I ratR w l (fun u => ev M (fun y => I ratR W N (fun v => ratR.mul (d (G.mu x u, H.mu y v)) (d (u, v))))) := fun x => by
    refine Eq.trans (ev_cg M _ _ (fun y => I_pr ratR w l W N (fun p => ratR.mul (d ((cfG ratR (n + 1)).mu (x, y) p)) (d p)))) ?_
    exact ev_I w l M (fun y u => I ratR W N (fun v => ratR.mul (d (G.mu x u, H.mu y v)) (d (u, v))))
  have pφ : Pd E φ := by
    refine pd_cg E _ _ ph ?_
    refine pd_sm E w (fun x u => ev M (fun y => I ratR W N (fun v => ratR.mul (d (G.mu x u, H.mu y v)) (d (u, v))))) (fun u => ?_) l
    refine pd_sm E (fun z : Q × Cf ratR n => z.1) (fun x z => I ratR W N (fun v => ratR.mul (d (G.mu x u, H.mu z.2 v)) (d (u, v)))) (fun z => ?_) M
    refine pd_sm E W (fun x v => ratR.mul (d (G.mu x u, H.mu z.2 v)) (d (u, v))) (fun v => ?_) N
    exact pd_le a E (Nat.le_trans (Nat.le_add_right a a) hE) _ (pd_cg a _ _ (fun x => ratR.mul_comm _ _) (pd_sc a (d (u, v)) _ (pd1 (fun x => d (x, H.mu z.2 v)) _ (rgt u) (hd.1 _))))
  -- the invariance in the first link
  have shf : ∀ s t, φ (G.mu s (G.iv t)) = I ratR w l (T s t) := fun s t => by
    rw [ph]
    let g : Un ratR → Q := fun u => ev M (fun y => I ratR W N (fun v => ratR.mul (d (G.mu (G.mu s (G.iv t)) u, H.mu y v)) (d (u, v))))
    have pg : Pd E g := by
      refine pd_sm E (fun z : Q × Cf ratR n => z.1) (fun u z => I ratR W N (fun v => ratR.mul (d (G.mu (G.mu s (G.iv t)) u, H.mu z.2 v)) (d (u, v)))) (fun z => ?_) M
      refine pd_sm E W (fun u v => ratR.mul (d (G.mu (G.mu s (G.iv t)) u, H.mu z.2 v)) (d (u, v))) (fun v => ?_) N
      exact pd_le (a + a) E hE _ (pd_mu a a _ _ (pd1 (fun x => d (x, H.mu z.2 v)) _ (lft _) (hd.1 _)) (hd.1 v))
    refine ((hq g pg).2 t).symm.trans ?_
    refine I_cg ratR w l _ _ (fun u => ev_cg M _ _ (fun y => I_cg ratR W N _ _ (fun v => ?_)))
    have q : G.mu (G.mu s (G.iv t)) (G.mu t u) = G.mu s u := by
      rw [asU.as, ← asU.as (G.iv t) t u, asU.il, asU.lo]
    exact congrArg (fun p => ratR.mul (d (p, H.mu y v)) (d (G.mu t u, v))) q
  -- each square
  have sqr : ∀ b, I ratR w l (fun s => I ratR w l (fun t => ratR.mul (ratR.mul (h b s) (h b t)) (φ (G.mu s (G.iv t))))) =
      I ratR w l (fun u => ev M (au ratR H W N (fun y => I ratR w l (fun s => ratR.mul (h b s) (d (G.mu s u, y)))))) := fun b => by
    have r1 : ∀ s t, ratR.mul (ratR.mul (h b s) (h b t)) (φ (G.mu s (G.iv t))) = I ratR w l (fun u => ratR.mul (ratR.mul (h b s) (h b t)) (T s t u)) := fun s t => by
      rw [shf s t, I_c]
    have r2 : ∀ u, ev M (au ratR H W N (fun y => I ratR w l (fun s => ratR.mul (h b s) (d (G.mu s u, y))))) = I ratR w l (fun s => I ratR w l (fun t => ratR.mul (ratR.mul (h b s) (h b t)) (T s t u))) := fun u => by
      have q1 : ∀ y, au ratR H W N (fun y => I ratR w l (fun s => ratR.mul (h b s) (d (G.mu s u, y)))) y =
          I ratR w l (fun s => I ratR w l (fun t => ratR.mul (ratR.mul (h b s) (h b t)) (I ratR W N (fun v => ratR.mul (d (G.mu s u, H.mu y v)) (d (G.mu t u, v)))))) := fun y => by
        have q2 : ∀ v, ratR.mul (I ratR w l (fun s => ratR.mul (h b s) (d (G.mu s u, H.mu y v)))) (I ratR w l (fun s => ratR.mul (h b s) (d (G.mu s u, v)))) =
            I ratR w l (fun s => I ratR w l (fun t => ratR.mul (ratR.mul (h b s) (h b t)) (ratR.mul (d (G.mu s u, H.mu y v)) (d (G.mu t u, v))))) := fun v => by
          rw [I_mu]
          exact I_cg ratR w l _ _ (fun s => I_cg ratR w l _ _ (fun t => by
            generalize d (G.mu s u, H.mu y v) = p
            generalize d (G.mu t u, v) = q
            lib_ring))
        refine Eq.trans (I_cg ratR W N _ _ q2) ?_
        refine Eq.trans (swI W N w l (fun v s => I ratR w l (fun t => ratR.mul (ratR.mul (h b s) (h b t)) (ratR.mul (d (G.mu s u, H.mu y v)) (d (G.mu t u, v)))))) ?_
        refine I_cg ratR w l _ _ (fun s => ?_)
        refine Eq.trans (swI W N w l (fun v t => ratR.mul (ratR.mul (h b s) (h b t)) (ratR.mul (d (G.mu s u, H.mu y v)) (d (G.mu t u, v))))) ?_
        exact I_cg ratR w l _ _ (fun t => I_c ratR W N _ _)
      refine Eq.trans (ev_cg M _ _ q1) ?_
      refine Eq.trans (ev_I w l M (fun y s => I ratR w l (fun t => ratR.mul (ratR.mul (h b s) (h b t)) (I ratR W N (fun v => ratR.mul (d (G.mu s u, H.mu y v)) (d (G.mu t u, v))))))) ?_
      refine I_cg ratR w l _ _ (fun s => ?_)
      refine Eq.trans (ev_I w l M (fun y t => ratR.mul (ratR.mul (h b s) (h b t)) (I ratR W N (fun v => ratR.mul (d (G.mu s u, H.mu y v)) (d (G.mu t u, v)))))) ?_
      exact I_cg ratR w l _ _ (fun t => ev_c M _ _)
    refine Eq.trans (I_cg ratR w l _ _ (fun s => I_cg ratR w l _ _ (r1 s))) ?_
    refine Eq.trans (I_cg ratR w l _ _ (fun s => I_sw ratR w l (fun t u => ratR.mul (ratR.mul (h b s) (h b t)) (T s t u)))) ?_
    refine Eq.trans (I_sw ratR w l (fun s u => I ratR w l (fun t => ratR.mul (ratR.mul (h b s) (h b t)) (T s t u)))) ?_
    exact I_cg ratR w l _ _ (fun u => (r2 u).symm)
  have fin : ev (tx L M) (au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d) = sm ratR (fun b => ratR.mul (c b) (I ratR w l (fun u => ev M (au ratR H W N (fun y => I ratR w l (fun s => ratR.mul (h b s) (d (G.mu s u, y)))))))) k := by
    refine (ev_tx L M _).trans ((e φ pφ).trans ?_)
    exact sm_cg ratR _ _ (fun b => congrArg (ratR.mul (c b)) (sqr b)) k
  rw [fin]
  refine sm_nn ratR ratO _ k (fun b _ => ratO.mul_nonneg _ _ (c0 b) (I_nn ratR ratO w l w0 _ (fun u => hM _ ?_)))
  exact pn_su a n l (fun y s => ratR.mul (w s) (ratR.mul (h b s) (d (G.mu s u, y)))) (fun s => pn_sc a n _ _ (pn_sc a n _ _ (hd.2 _)))

/-! ## the weight and the cubed weight -/

/-- the combination f ↦ Σ β(ω) f(κ ω) -/
def cb {A : Type} (v : A → Q) (κ : A → A) (m : List A) (s : Q) : List (Q × A) := m.map (fun x => (ratR.mul s (v x), κ x))

theorem ev_cb {A : Type} (v : A → Q) (κ : A → A) (s : Q) (f : A → Q) : ∀ m : List A, ev (cb v κ m s) f = ratR.mul s (sm ratR (fun x => ratR.mul (v x) (f (κ x))) m)
  | [] => by
    show ratR.zero = ratR.mul s ratR.zero
    lib_ring
  | x :: m => by
    show ratR.add (ratR.mul (ratR.mul s (v x)) (f (κ x))) (ev (cb v κ m s) f) = ratR.mul s (ratR.add (ratR.mul (v x) (f (κ x))) (sm ratR (fun x => ratR.mul (v x) (f (κ x))) m))
    rw [ev_cb v κ s f m]
    generalize sm ratR (fun x => ratR.mul (v x) (f (κ x))) m = t
    generalize f (κ x) = r
    lib_ring

theorem ev_ap {A : Type} (L M : List (Q × A)) (f : A → Q) : ev (L ++ M) f = ratR.add (ev L f) (ev M f) := sm_app ratR _ M L

variable (χ : Nat → Un ratR → Q)

def b1 (i : Nat) (g : Un ratR) : Q := ratR.mul (w g) (au ratR (unG ratR) w l (χ i) g)
def cu (g : Un ratR) : Un ratR := (unG ratR).mu g ((unG ratR).mu g g)

/-- **one link**: the cubed weight, and the weight minus the cubed weight, are sums of squares -/
def OneCub (E i : Nat) : Prop :=
  Rp w l E (cb (b1 w l χ i) cu l ratR.one) ∧ Rp w l E (cb (b1 w l χ i) (fun g => g) l ratR.one ++ cb (b1 w l χ i) cu l (ratR.neg ratR.one))

/-- the weight and the cubed weight for n links -/
def An : (n i : Nat) → List (Q × Cf ratR n)
  | 0, _ => [(ratR.one, ())]
  | n + 1, i => tx (cb (b1 w l χ i) (fun g => g) l ratR.one) (An n (i + 1))
def Bn : (n i : Nat) → List (Q × Cf ratR n)
  | 0, _ => [(ratR.one, ())]
  | n + 1, i => tx (cb (b1 w l χ i) cu l ratR.one) (Bn n (i + 1))

theorem ev_An : ∀ (n i : Nat) (f : Cf ratR n → Q), ev (An w l χ n i) f = I ratR (wn w n) (ln l n) (fun g => ratR.mul (au ratR (cfG ratR n) (wn w n) (ln l n) (chn χ n i) g) (f g))
  | 0, _, f => by
    show ratR.add (ratR.mul ratR.one (f ())) ratR.zero = ratR.add (ratR.mul ratR.one (ratR.mul (ratR.add (ratR.mul ratR.one (ratR.mul ratR.one ratR.one)) ratR.zero) (f ()))) ratR.zero
    generalize f () = x
    lib_ring
  | n + 1, i, f => by
    refine (ev_tx _ _ f).trans ((ev_cb _ _ _ _ l).trans ?_)
    rw [ratR.one_mul]
    refine Eq.symm ((I_pr ratR w l (wn w n) (ln l n) _).trans ?_)
    refine sm_cg ratR _ _ (fun x => ?_) l
    show ratR.mul (w x) _ = ratR.mul (ratR.mul (w x) (au ratR (unG ratR) w l (χ i) x)) (ev (An w l χ n (i + 1)) (fun y => f (x, y)))
    rw [ev_An n (i + 1) (fun y => f (x, y))]
    refine Eq.trans ?_ (ratR.mul_assoc (w x) _ _).symm
    refine congrArg (ratR.mul (w x)) (Eq.trans ?_ (I_c ratR (wn w n) (ln l n) _ _))
    refine I_cg ratR _ _ _ _ (fun y => ?_)
    refine (congrArg (fun t => ratR.mul t (f (x, y))) (au_pr ratR (unG ratR) (cfG ratR n) w l (χ i) (wn w n) (ln l n) (chn χ n (i + 1)) (x, y))).trans ?_
    exact ratR.mul_assoc _ _ _

theorem ev_Bn : ∀ (n i : Nat) (f : Cf ratR n → Q), ev (Bn w l χ n i) f = I ratR (wn w n) (ln l n) (fun g => ratR.mul (au ratR (cfG ratR n) (wn w n) (ln l n) (chn χ n i) g) (f ((cfG ratR n).mu g ((cfG ratR n).mu g g))))
  | 0, _, f => by
    show ratR.add (ratR.mul ratR.one (f ())) ratR.zero = ratR.add (ratR.mul ratR.one (ratR.mul (ratR.add (ratR.mul ratR.one (ratR.mul ratR.one ratR.one)) ratR.zero) (f ()))) ratR.zero
    generalize f () = x
    lib_ring
  | n + 1, i, f => by
    refine (ev_tx _ _ f).trans ((ev_cb _ _ _ _ l).trans ?_)
    rw [ratR.one_mul]
    refine Eq.symm ((I_pr ratR w l (wn w n) (ln l n) _).trans ?_)
    refine sm_cg ratR _ _ (fun x => ?_) l
    show ratR.mul (w x) _ = ratR.mul (ratR.mul (w x) (au ratR (unG ratR) w l (χ i) x)) (ev (Bn w l χ n (i + 1)) (fun y => f (cu x, y)))
    rw [ev_Bn n (i + 1) (fun y => f (cu x, y))]
    refine Eq.trans ?_ (ratR.mul_assoc (w x) _ _).symm
    refine congrArg (ratR.mul (w x)) (Eq.trans ?_ (I_c ratR (wn w n) (ln l n) _ _))
    refine I_cg ratR _ _ _ _ (fun y => ?_)
    refine (congrArg (fun t => ratR.mul t (f (cu x, (cfG ratR n).mu y ((cfG ratR n).mu y y)))) (au_pr ratR (unG ratR) (cfG ratR n) w l (χ i) (wn w n) (ln l n) (chn χ n (i + 1)) (x, y))).trans ?_
    exact ratR.mul_assoc _ _ _

include hE hq w0 in
theorem An_ps (h : ∀ i, OneCub w l χ E i) : ∀ n i : Nat, Ps w l a n (An w l χ n i)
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
    show ratO.le ratR.zero (ev (tx (cb (b1 w l χ i) (fun g => g) l ratR.one) (An w l χ n (i + 1))) _)
    rw [ev_tx, ev_cb]
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ p1 p2) (by
      generalize sm ratR (fun x => ratR.mul (b1 w l χ i x) (ev (An w l χ n (i + 1)) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (cu x, y)))) l = u
      generalize sm ratR (fun x => ratR.mul (b1 w l χ i x) (ev (An w l χ n (i + 1)) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (x, y)))) l = v
      lib_ring)

/-- the difference of two combinations -/
def sb {A : Type} (L : List (Q × A)) : List (Q × A) := L.map (fun z => (ratR.neg z.1, z.2))
theorem ev_sb {A : Type} (f : A → Q) : ∀ L : List (Q × A), ev (sb L) f = ratR.neg (ev L f)
  | [] => by
    show ratR.zero = ratR.neg ratR.zero
    lib_ring
  | z :: L => by
    show ratR.add (ratR.mul (ratR.neg z.1) (f z.2)) (ev (sb L) f) = ratR.neg (ratR.add (ratR.mul z.1 (f z.2)) (ev L f))
    rw [ev_sb f L]
    generalize ev L f = t
    generalize f z.2 = r
    lib_ring

include hE hq w0 in
theorem df_ps (h : ∀ i, OneCub w l χ E i) : ∀ n i : Nat, Ps w l a n (An w l χ n i ++ sb (Bn w l χ n i))
  | 0, _ => fun d _ => by
    rw [ev_ap, ev_sb]
    refine TripleE.le_of_eq' ratR ratO _ _ ?_
    show ratR.zero = ratR.add (ev [(ratR.one, ())] _) (ratR.neg (ev [(ratR.one, ())] _))
    generalize ev [(ratR.one, ())] (au ratR (cfG ratR 0) (wn w 0) (ln l 0) d) = x
    lib_ring
  | n + 1, i => fun d hd => by
    have p1 := pos w l a E hE hq w0 n _ _ (h i).2 (An_ps w l a E hE hq w0 χ h n (i + 1)) d hd
    have p2 := pos w l a E hE hq w0 n _ _ (h i).1 (df_ps h n (i + 1)) d hd
    rw [ev_tx, ev_ap, ev_cb, ev_cb] at p1
    rw [ev_tx, ev_cb] at p2
    rw [ev_ap, ev_sb]
    show ratO.le ratR.zero (ratR.add (ev (tx (cb (b1 w l χ i) (fun g => g) l ratR.one) (An w l χ n (i + 1))) _) (ratR.neg (ev (tx (cb (b1 w l χ i) cu l ratR.one) (Bn w l χ n (i + 1))) _)))
    rw [ev_tx, ev_cb, ev_tx, ev_cb]
    have s : sm ratR (fun x => ratR.mul (b1 w l χ i x) (ev (An w l χ n (i + 1) ++ sb (Bn w l χ n (i + 1))) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (cu x, y)))) l =
        ratR.add (sm ratR (fun x => ratR.mul (b1 w l χ i x) (ev (An w l χ n (i + 1)) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (cu x, y)))) l)
          (sm ratR (fun x => ratR.mul (ratR.neg ratR.one) (ratR.mul (b1 w l χ i x) (ev (Bn w l χ n (i + 1)) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (cu x, y))))) l) := by
      refine Eq.trans (sm_cg ratR _ _ (fun x => ?_) l) (sm_ad ratR _ _ l)
      show ratR.mul (b1 w l χ i x) _ = _
      rw [ev_ap, ev_sb]
      generalize ev (An w l χ n (i + 1)) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (cu x, y)) = u
      generalize ev (Bn w l χ n (i + 1)) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (cu x, y)) = v
      lib_ring
    rw [s, sm_sc] at p2
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ p1 p2) ?_
    generalize sm ratR (fun x => ratR.mul (b1 w l χ i x) (ev (An w l χ n (i + 1)) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (cu x, y)))) l = u
    generalize sm ratR (fun x => ratR.mul (b1 w l χ i x) (ev (An w l χ n (i + 1)) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (x, y)))) l = v
    generalize sm ratR (fun x => ratR.mul (b1 w l χ i x) (ev (Bn w l χ n (i + 1)) (fun y => au ratR (cfG ratR (n + 1)) (wn w (n + 1)) (ln l (n + 1)) d (cu x, y)))) l = t
    lib_ring

include hE hq w0 in
/-- **the comparison of the weights with the constant 1 for every number of links** -/
theorem comp (h : ∀ i, OneCub w l χ E i) (n i : Nat) (d : Cf ratR n → Q) (hd : PN a n d) :
    ratO.le (I ratR (wn w n) (ln l n) (fun g => ratR.mul (au ratR (cfG ratR n) (wn w n) (ln l n) (chn χ n i) g) (au ratR (cfG ratR n) (wn w n) (ln l n) d ((cfG ratR n).mu g ((cfG ratR n).mu g g)))))
      (I ratR (wn w n) (ln l n) (fun g => ratR.mul (au ratR (cfG ratR n) (wn w n) (ln l n) (chn χ n i) g) (au ratR (cfG ratR n) (wn w n) (ln l n) d g))) := by
  have p := df_ps w l a E hE hq w0 χ h n i d hd
  rw [ev_ap, ev_sb, ev_An, ev_Bn] at p
  exact of_cert ratR ratO _ _ _ p rfl

end

end PosCube

#print axioms PosCube.ev_I
#print axioms PosCube.swI
#print axioms PosCube.ev_tn
#print axioms PosCube.pos
#print axioms PosCube.ev_An
#print axioms PosCube.ev_Bn
#print axioms PosCube.An_ps
#print axioms PosCube.df_ps
#print axioms PosCube.comp
