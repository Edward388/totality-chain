/-
  ym/OrthSys — T45, CL1-b3 (Band0, region of BandP, step 47m-15t): orthogonal systems given by a transform and its inverse.
  X are the points, K the modes, each with a sum.  A system is a linear map T from functions on X to functions on K with the inverse R and one number λ:
  T R = 1, R T = 1 and Σ_k (T g)_k c_k = λ Σ_x g_x (R c)_x.  No basis, no numbering and no square roots are used.
    pars    Σ_k (T g)_k² = λ Σ_x g_x²
    comp    two systems one after the other, λ λ'
    prod    **the system on X × Y, by lines**, λ λ'; only the exchange of two sums is needed
    dsum    two systems side by side
  With ym/TwCirc (the halving of a twisted ring) these are to give the modes of a time slice with three directions; that is not carried out here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.TwNudge

namespace OrthSys

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing

/-- a sum -/
structure Sm {X : Type} (s : (X → Q) → Q) : Prop where
  ex : ∀ f g : X → Q, (∀ x, f x = g x) → s f = s g
  ad : ∀ f g : X → Q, s (fun x => ratR.add (f x) (g x)) = ratR.add (s f) (s g)
  ml : ∀ (c : Q) (f : X → Q), s (fun x => ratR.mul c (f x)) = ratR.mul c (s f)

/-- the exchange of two sums -/
def Sw {X Y : Type} (s : (X → Q) → Q) (t : (Y → Q) → Q) : Prop := ∀ f : X → Y → Q, s (fun x => t (fun y => f x y)) = t (fun y => s (fun x => f x y))

/-- a linear map which sees only the values -/
structure Ln {X K : Type} (T : (X → Q) → K → Q) : Prop where
  ex : ∀ f g : X → Q, (∀ x, f x = g x) → ∀ k, T f k = T g k
  ln : ∀ (c : Q) (f g : X → Q) (k : K), T (fun x => ratR.add (ratR.mul c (f x)) (g x)) k = ratR.add (ratR.mul c (T f k)) (T g k)

structure Ob {X K : Type} (s : (X → Q) → Q) (t : (K → Q) → Q) (T : (X → Q) → K → Q) (R : (K → Q) → X → Q) (lam : Q) : Prop where
  lT : Ln T
  lR : Ln R
  tr : ∀ (c : K → Q) (k : K), T (R c) k = c k
  rt : ∀ (g : X → Q) (x : X), R (T g) x = g x
  dl : ∀ (g : X → Q) (c : K → Q), t (fun k => ratR.mul (T g k) (c k)) = ratR.mul lam (s (fun x => ratR.mul (g x) (R c x)))

/-- **the square of the length** -/
theorem pars {X K : Type} {s : (X → Q) → Q} {t : (K → Q) → Q} {T : (X → Q) → K → Q} {R : (K → Q) → X → Q} {lam : Q} (hs : Sm s) (h : Ob s t T R lam) (g : X → Q) :
    t (fun k => ratR.mul (T g k) (T g k)) = ratR.mul lam (s (fun x => ratR.mul (g x) (g x))) := by
  rw [h.dl g (T g)]
  exact congrArg (ratR.mul lam) (hs.ex _ _ (fun x => congrArg (ratR.mul (g x)) (h.rt g x)))

/-- nothing changed -/
theorem idn {X : Type} {s : (X → Q) → Q} : Ob s s (fun f => f) (fun f => f) ratR.one :=
  ⟨⟨fun _ _ h => h, fun _ _ _ _ => rfl⟩, ⟨fun _ _ h => h, fun _ _ _ _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => (ratR.one_mul _).symm⟩

/-- **one after the other** -/
theorem comp {X K L : Type} {s : (X → Q) → Q} {t : (K → Q) → Q} {u : (L → Q) → Q} {T : (X → Q) → K → Q} {R : (K → Q) → X → Q} {lam : Q} {T' : (K → Q) → L → Q} {R' : (L → Q) → K → Q} {lam' : Q}
    (h : Ob s t T R lam) (h' : Ob t u T' R' lam') : Ob s u (fun f => T' (T f)) (fun c => R (R' c)) (ratR.mul lam' lam) := by
  refine ⟨⟨fun f g e => h'.lT.ex _ _ (h.lT.ex f g e), fun c f g k => ?_⟩, ⟨fun f g e => h.lR.ex _ _ (h'.lR.ex f g e), fun c f g x => ?_⟩, fun c k => ?_, fun g x => ?_, fun g c => ?_⟩
  · exact (h'.lT.ex _ _ (h.lT.ln c f g) k).trans (h'.lT.ln c (T f) (T g) k)
  · exact (h.lR.ex _ _ (h'.lR.ln c f g) x).trans (h.lR.ln c (R' f) (R' g) x)
  · exact (h'.lT.ex _ _ (h.tr (R' c)) k).trans (h'.tr c k)
  · exact (h.lR.ex _ _ (h'.rt (T g)) x).trans (h.rt g x)
  · rw [h'.dl (T g) c, h.dl g (R' c), ratR.mul_assoc]

/-- the sum over the pairs -/
def sp {X Y : Type} (s : (X → Q) → Q) (t : (Y → Q) → Q) (f : X × Y → Q) : Q := s (fun x => t (fun y => f (x, y)))

theorem sm_p {X Y : Type} {s : (X → Q) → Q} {t : (Y → Q) → Q} (hs : Sm s) (ht : Sm t) : Sm (sp s t) :=
  ⟨fun f g h => hs.ex _ _ (fun x => ht.ex _ _ (fun y => h (x, y))),
   fun f g => (hs.ex _ _ (fun x => ht.ad (fun y => f (x, y)) (fun y => g (x, y)))).trans (hs.ad _ _),
   fun c f => (hs.ex _ _ (fun x => ht.ml c (fun y => f (x, y)))).trans (hs.ml c _)⟩

/-- **the system on the pairs** -/
theorem prod {X Y K L : Type} {s : (X → Q) → Q} {s' : (Y → Q) → Q} {t : (K → Q) → Q} {t' : (L → Q) → Q} {T : (X → Q) → K → Q} {R : (K → Q) → X → Q} {lam : Q}
    {T' : (Y → Q) → L → Q} {R' : (L → Q) → Y → Q} {lam' : Q} (hs : Sm s) (hs' : Sm s') (ht : Sm t) (w : Sw t s') (w' : Sw s' s) (h : Ob s t T R lam) (h' : Ob s' t' T' R' lam') :
    Ob (sp s s') (sp t t') (fun f k => T' (fun y => T (fun x => f (x, y)) k.1) k.2) (fun c x => R (fun k => R' (fun l => c (k, l)) x.2) x.1) (ratR.mul lam' lam) := by
  refine ⟨⟨fun f g e k => h'.lT.ex _ _ (fun y => h.lT.ex _ _ (fun x => e (x, y)) k.1) k.2, fun c f g k => ?_⟩, ⟨fun f g e x => h.lR.ex _ _ (fun k => h'.lR.ex _ _ (fun l => e (k, l)) x.2) x.1, fun c f g x => ?_⟩,
    fun c k => ?_, fun g x => ?_, fun g c => ?_⟩
  · exact (h'.lT.ex _ _ (fun y => h.lT.ln c (fun x => f (x, y)) (fun x => g (x, y)) k.1) k.2).trans (h'.lT.ln c _ _ k.2)
  · exact (h.lR.ex _ _ (fun k => h'.lR.ln c (fun l => f (k, l)) (fun l => g (k, l)) x.2) x.1).trans (h.lR.ln c _ _ x.1)
  · exact (h'.lT.ex _ _ (fun y => h.tr (fun k => R' (fun l => c (k, l)) y) k.1) k.2).trans (h'.tr (fun l => c (k.1, l)) k.2)
  · exact (h.lR.ex _ _ (fun k => h'.rt (fun y => T (fun x => g (x, y)) k) x.2) x.1).trans (h.rt (fun x' => g (x', x.2)) x.1)
  · show t (fun k => t' (fun l => ratR.mul (T' (fun y => T (fun x => g (x, y)) k) l) (c (k, l)))) = ratR.mul (ratR.mul lam' lam) (s (fun x => s' (fun y => ratR.mul (g (x, y)) (R (fun k => R' (fun l => c (k, l)) y) x))))
    rw [ht.ex _ _ (fun k => h'.dl (fun y => T (fun x => g (x, y)) k) (fun l => c (k, l))), ht.ml, w, hs'.ex _ _ (fun y => h.dl (fun x => g (x, y)) (fun k => R' (fun l => c (k, l)) y)), hs'.ml, w', ratR.mul_assoc]

/-- the sum over two copies side by side -/
def sd {X Y : Type} (s : (X → Q) → Q) (t : (Y → Q) → Q) (f : Sum X Y → Q) : Q := ratR.add (s (fun x => f (Sum.inl x))) (t (fun y => f (Sum.inr y)))

theorem sm_d {X Y : Type} {s : (X → Q) → Q} {t : (Y → Q) → Q} (hs : Sm s) (ht : Sm t) : Sm (sd s t) :=
  ⟨fun f g h => by
    unfold sd
    rw [hs.ex _ _ (fun x => h (Sum.inl x)), ht.ex _ _ (fun y => h (Sum.inr y))],
   fun f g => by
    unfold sd
    rw [hs.ad, ht.ad]
    generalize s (fun x => f (Sum.inl x)) = a
    generalize s (fun x => g (Sum.inl x)) = b
    generalize t (fun x => f (Sum.inr x)) = c
    generalize t (fun x => g (Sum.inr x)) = d
    lib_ring,
   fun c f => by
    unfold sd
    rw [hs.ml, ht.ml]
    generalize s (fun x => f (Sum.inl x)) = a
    generalize t (fun x => f (Sum.inr x)) = b
    lib_ring⟩

/-- two maps side by side -/
def jn {X Y K L : Type} (T : (X → Q) → K → Q) (T' : (Y → Q) → L → Q) (f : Sum X Y → Q) : Sum K L → Q
  | Sum.inl k => T (fun x => f (Sum.inl x)) k
  | Sum.inr l => T' (fun y => f (Sum.inr y)) l

theorem ln_d {X Y K L : Type} {T : (X → Q) → K → Q} {T' : (Y → Q) → L → Q} (h : Ln T) (h' : Ln T') : Ln (jn T T') :=
  ⟨fun f g e k => by
    cases k with
    | inl k => exact h.ex _ _ (fun x => e (Sum.inl x)) k
    | inr l => exact h'.ex _ _ (fun y => e (Sum.inr y)) l,
   fun c f g k => by
    cases k with
    | inl k => exact h.ln c (fun x => f (Sum.inl x)) (fun x => g (Sum.inl x)) k
    | inr l => exact h'.ln c (fun y => f (Sum.inr y)) (fun y => g (Sum.inr y)) l⟩

/-- **side by side** -/
theorem dsum {X Y K L : Type} {s : (X → Q) → Q} {s' : (Y → Q) → Q} {t : (K → Q) → Q} {t' : (L → Q) → Q} {T : (X → Q) → K → Q} {R : (K → Q) → X → Q} {lam : Q}
    {T' : (Y → Q) → L → Q} {R' : (L → Q) → Y → Q} (h : Ob s t T R lam) (h' : Ob s' t' T' R' lam) : Ob (sd s s') (sd t t') (jn T T') (jn R R') lam := by
  refine ⟨ln_d h.lT h'.lT, ln_d h.lR h'.lR, fun c k => ?_, fun g x => ?_, fun g c => ?_⟩
  · cases k with
    | inl k => exact h.tr (fun k => c (Sum.inl k)) k
    | inr l => exact h'.tr (fun l => c (Sum.inr l)) l
  · cases x with
    | inl x => exact h.rt (fun x => g (Sum.inl x)) x
    | inr y => exact h'.rt (fun y => g (Sum.inr y)) y
  · show ratR.add (t (fun k => ratR.mul (T (fun x => g (Sum.inl x)) k) (c (Sum.inl k)))) (t' (fun l => ratR.mul (T' (fun y => g (Sum.inr y)) l) (c (Sum.inr l)))) =
      ratR.mul lam (ratR.add (s (fun x => ratR.mul (g (Sum.inl x)) (R (fun k => c (Sum.inl k)) x))) (s' (fun y => ratR.mul (g (Sum.inr y)) (R' (fun l => c (Sum.inr l)) y))))
    rw [h.dl (fun x => g (Sum.inl x)) (fun k => c (Sum.inl k)), h'.dl (fun y => g (Sum.inr y)) (fun l => c (Sum.inr l))]
    generalize s (fun x => ratR.mul (g (Sum.inl x)) (R (fun k => c (Sum.inl k)) x)) = a
    generalize s' (fun y => ratR.mul (g (Sum.inr y)) (R' (fun l => c (Sum.inr l)) y)) = b
    lib_ring

end OrthSys
#print axioms OrthSys.pars
#print axioms OrthSys.idn
#print axioms OrthSys.comp
#print axioms OrthSys.sm_p
#print axioms OrthSys.prod
#print axioms OrthSys.sm_d
#print axioms OrthSys.ln_d
#print axioms OrthSys.dsum
