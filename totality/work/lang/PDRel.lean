/-
  lang/PDRel — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris induction): relative homology of a pair Y ⊆ X of
  complexes, read through linear functionals on cochains, and the long exact sequence of a triple V ⊆ Y ⊆ X.
  A chain on X is a linear functional on cochains that only sees the values on X (Lin, lang/PDLoc.Loc). The object
  rel X Y m has as cycles the chains F on X whose boundary F ∘ δ is local to Y, and as boundaries the chains F with
  F − G ∘ δ local to Y for a chain G on X. Compared with lang/PDLoc.dualX the functionals are linear and boundaries
  are actual boundaries, so the rows below are exact over every commutative ring, without finiteness. The maps
      inc : rel Y V m → rel X V m,   quo : rel X V m → rel X Y m,   bdy : rel X Y (m+1) → rel Y V m,  F ↦ F ∘ δ
  preserve cycles and boundaries, and the sequence of the triple
      rel X V (m+1) → rel X Y (m+1) → rel Y V m → rel X V m → rel X Y m
  is exact at its three inner places (ex_bdy, ex_inc, ex_quo). With Y = A ∩ B this is the homology row opposite to
  the cochain row of lang/MVRow: the pieces A, B carry homology relative to A ∩ B.
    Lin, lin_add, lin_neg, lin_ext, ll_zero, cob_mul, lin_cob, loc_mono, loc_ext, loc_sub, lin_sub, cob_cob_zero,
    lin_zero, rel, inc, quo, bdy, ex_bdy, ex_inc, ex_quo
  Lean 4 core plus lang/PDLoc; proofs by hand (lib_ring), no axioms.
-/
import lang.PDLoc
import lib.RingTac

namespace PDRel

open DetChain LibRing SimpCob MVGlue MVExact MVConn FiveLemF PDLoc

section
variable {R : Type} (K : CRing R)

/-- linear functionals on cochains. -/
def Lin (F : (List Nat → R) → R) : Prop :=
  (∀ a b : List Nat → R, F (fun σ => K.add (a σ) (b σ)) = K.add (F a) (F b)) ∧
  (∀ (c : R) (a : List Nat → R), F (fun σ => K.mul c (a σ)) = K.mul c (F a))

theorem lin_add (F G : (List Nat → R) → R) (hF : Lin K F) (hG : Lin K G) : Lin K (fun ψ => K.add (F ψ) (G ψ)) :=
  ⟨fun a b => by
    show K.add (F (fun σ => K.add (a σ) (b σ))) (G (fun σ => K.add (a σ) (b σ)))
      = K.add (K.add (F a) (G a)) (K.add (F b) (G b))
    rw [hF.1 a b, hG.1 a b]
    lib_ring,
  fun c a => by
    show K.add (F (fun σ => K.mul c (a σ))) (G (fun σ => K.mul c (a σ))) = K.mul c (K.add (F a) (G a))
    rw [hF.2 c a, hG.2 c a]
    lib_ring⟩

theorem lin_neg (F : (List Nat → R) → R) (hF : Lin K F) : Lin K (fun ψ => K.neg (F ψ)) :=
  ⟨fun a b => by
    show K.neg (F (fun σ => K.add (a σ) (b σ))) = K.add (K.neg (F a)) (K.neg (F b))
    rw [hF.1 a b]
    lib_ring,
  fun c a => by
    show K.neg (F (fun σ => K.mul c (a σ))) = K.mul c (K.neg (F a))
    rw [hF.2 c a]
    lib_ring⟩

theorem lin_ext (F G : (List Nat → R) → R) (h : ∀ ψ, F ψ = G ψ) (hF : Lin K F) : Lin K G :=
  ⟨fun a b => by rw [← h, ← h, ← h]; exact hF.1 a b, fun c a => by rw [← h, ← h]; exact hF.2 c a⟩

/-- a chain vanishes on the zero cochain. -/
theorem ll_zero (X : List Nat → Bool) (F : (List Nat → R) → R) (hF : Lin K F) (hX : Loc X F) :
    F (fun _ => K.zero) = K.zero := by
  rw [hX (fun _ => K.zero) (fun _ => K.mul K.zero K.zero) (fun _ _ => by lib_ring), hF.2 K.zero (fun _ => K.zero)]
  lib_ring

theorem cob_mul (n : Nat) (c : R) (φ : List Nat → R) (τ : List Nat) :
    cob K n (fun σ => K.mul c (φ σ)) τ = K.mul c (cob K n φ τ) := by
  show LibSum.sum (LibSum.toSemi K) (fun i => K.mul (sg K i) (K.mul c (φ (del τ i)))) (LibSum.rng (n + 1))
    = K.mul c (LibSum.sum (LibSum.toSemi K) (fun i => K.mul (sg K i) (φ (del τ i))) (LibSum.rng (n + 1)))
  exact (LibSum.sum_ext (LibSum.toSemi K) _ (fun i => K.mul c (K.mul (sg K i) (φ (del τ i)))) (fun i => by
    show K.mul (sg K i) (K.mul c (φ (del τ i))) = K.mul c (K.mul (sg K i) (φ (del τ i)))
    lib_ring) (LibSum.rng (n + 1))).trans
    (LibSum.mul_sum (LibSum.toSemi K) c (fun i => K.mul (sg K i) (φ (del τ i))) (LibSum.rng (n + 1))).symm

/-- the boundary F ∘ δ of a chain is linear. -/
theorem lin_cob (X : List Nat → Bool) (F : (List Nat → R) → R) (hF : Lin K F) (hX : Loc X F) (n : Nat) :
    Lin K (fun ψ => F (cob K n ψ)) :=
  ⟨fun a b => (hX _ (fun σ => K.add (cob K n a σ) (cob K n b σ)) (fun σ _ => cob_add K n a b σ)).trans (hF.1 _ _),
    fun c a => (hX _ (fun σ => K.mul c (cob K n a σ)) (fun σ _ => cob_mul K n c a σ)).trans (hF.2 c _)⟩

theorem loc_mono (X Y : List Nat → Bool) (h : ∀ σ, Y σ = true → X σ = true) (F : (List Nat → R) → R) (hF : Loc Y F) :
    Loc X F := fun ψ ψ' e => hF ψ ψ' (fun σ hσ => e σ (h σ hσ))

theorem loc_ext (X : List Nat → Bool) (F G : (List Nat → R) → R) (h : ∀ ψ, F ψ = G ψ) (hF : Loc X F) : Loc X G :=
  fun ψ ψ' e => (h ψ).symm.trans ((hF ψ ψ' e).trans (h ψ'))

theorem loc_sub (X : List Nat → Bool) (F G : (List Nat → R) → R) (hF : Loc X F) (hG : Loc X G) :
    Loc X (fun ψ => K.add (F ψ) (K.neg (G ψ))) :=
  loc_add K X F (fun ψ => K.neg (G ψ)) hF (loc_neg K X G hG)

theorem lin_sub (F G : (List Nat → R) → R) (hF : Lin K F) (hG : Lin K G) :
    Lin K (fun ψ => K.add (F ψ) (K.neg (G ψ))) :=
  lin_add K F (fun ψ => K.neg (G ψ)) hF (lin_neg K G hG)

/-- ∂∂ = 0 for chains read as functionals. -/
theorem cob_cob_zero (X : List Nat → Bool) (F : (List Nat → R) → R) (hF : Lin K F) (hX : Loc X F) (n : Nat)
    (ψ : List Nat → R) : F (cob K (n + 1) (cob K n ψ)) = K.zero :=
  (hX _ (fun _ => K.zero) (fun σ _ => LibSimpCobCob.cob_cob K n ψ σ)).trans (ll_zero K X F hF hX)

/-- the zero functional is a chain on every complex. -/
theorem lin_zero : Lin K (fun _ => K.zero) :=
  ⟨fun _ _ => by
    show K.zero = K.add K.zero K.zero
    lib_ring, fun c _ => by
    show K.zero = K.mul c K.zero
    lib_ring⟩

/-- **relative homology of the pair (X, Y).** -/
def rel (X Y : List Nat → Bool) (m : Nat) : SQ K (List Nat → R) where
  Z := fun F => (Lin K F ∧ Loc X F) ∧ Loc Y (fun θ => F (cob K m θ))
  Bd := fun F => (Lin K F ∧ Loc X F) ∧ Exists fun G : (List Nat → R) → R =>
    (Lin K G ∧ Loc X G) ∧ Loc Y (fun ψ => K.add (F ψ) (K.neg (G (cob K (m + 1) ψ))))
  zadd := fun a b ha hb => ⟨⟨lin_add K a b ha.1.1 hb.1.1, loc_add K X a b ha.1.2 hb.1.2⟩,
    loc_add K Y (fun θ => a (cob K m θ)) (fun θ => b (cob K m θ)) ha.2 hb.2⟩
  zneg := fun a ha => ⟨⟨lin_neg K a ha.1.1, loc_neg K X a ha.1.2⟩, loc_neg K Y (fun θ => a (cob K m θ)) ha.2⟩
  badd := fun a b ha hb => by
    obtain ⟨la, G, lG, hG⟩ := ha
    obtain ⟨lb, H, lH, hH⟩ := hb
    exact ⟨⟨lin_add K a b la.1 lb.1, loc_add K X a b la.2 lb.2⟩, fun ψ => K.add (G ψ) (H ψ),
      ⟨lin_add K G H lG.1 lH.1, loc_add K X G H lG.2 lH.2⟩,
      loc_ext Y _ _ (fun ψ => by
        show K.add (K.add (a ψ) (K.neg (G (cob K (m + 1) ψ)))) (K.add (b ψ) (K.neg (H (cob K (m + 1) ψ))))
          = K.add (K.add (a ψ) (b ψ)) (K.neg (K.add (G (cob K (m + 1) ψ)) (H (cob K (m + 1) ψ))))
        lib_ring) (loc_add K Y _ _ hG hH)⟩
  bneg := fun a ha => by
    obtain ⟨la, G, lG, hG⟩ := ha
    exact ⟨⟨lin_neg K a la.1, loc_neg K X a la.2⟩, fun ψ => K.neg (G ψ),
      ⟨lin_neg K G lG.1, loc_neg K X G lG.2⟩,
      loc_ext Y _ _ (fun ψ => by
        show K.neg (K.add (a ψ) (K.neg (G (cob K (m + 1) ψ)))) = K.add (K.neg (a ψ)) (K.neg (K.neg (G (cob K (m + 1) ψ))))
        lib_ring) (loc_neg K Y _ hG)⟩
  bext := fun a b h ha => by
    obtain ⟨la, G, lG, hG⟩ := ha
    exact ⟨⟨lin_ext K a b h la.1, loc_ext X a b h la.2⟩, G, lG, loc_ext Y _ _ (fun ψ => by
      show K.add (a ψ) (K.neg (G (cob K (m + 1) ψ))) = K.add (b ψ) (K.neg (G (cob K (m + 1) ψ)))
      rw [h ψ]) hG⟩

/-- H(Y, V) → H(X, V). -/
def inc (X Y V : List Nat → Bool) (hY : ∀ σ, Y σ = true → X σ = true) (m : Nat) : Hom (rel K Y V m) (rel K X V m) where
  f := fun F => F
  add := fun _ _ _ => rfl
  neg := fun _ _ => rfl
  mz := fun F hF => ⟨⟨hF.1.1, loc_mono X Y hY F hF.1.2⟩, hF.2⟩
  mb := fun F hF => by
    obtain ⟨lF, G, lG, hG⟩ := hF
    exact ⟨⟨lF.1, loc_mono X Y hY F lF.2⟩, G, ⟨lG.1, loc_mono X Y hY G lG.2⟩, hG⟩

/-- H(X, V) → H(X, Y). -/
def quo (X Y V : List Nat → Bool) (hV : ∀ σ, V σ = true → Y σ = true) (m : Nat) : Hom (rel K X V m) (rel K X Y m) where
  f := fun F => F
  add := fun _ _ _ => rfl
  neg := fun _ _ => rfl
  mz := fun _ hF => ⟨hF.1, loc_mono Y V hV _ hF.2⟩
  mb := fun F hF => by
    obtain ⟨lF, G, lG, hG⟩ := hF
    exact ⟨lF, G, lG, loc_mono Y V hV _ hG⟩

/-- the boundary H_(m+1)(X, Y) → H_m(Y, V). -/
def bdy (X Y V : List Nat → Bool) (cY : Closed Y) (m : Nat) : Hom (rel K X Y (m + 1)) (rel K Y V m) where
  f := fun F ψ => F (cob K (m + 1) ψ)
  add := fun _ _ _ => rfl
  neg := fun _ _ => rfl
  mz := fun F hF => ⟨⟨lin_cob K X F hF.1.1 hF.1.2 (m + 1), hF.2⟩, fun a b _ => by
    show F (cob K (m + 1) (cob K m a)) = F (cob K (m + 1) (cob K m b))
    rw [cob_cob_zero K X F hF.1.1 hF.1.2 m a, cob_cob_zero K X F hF.1.1 hF.1.2 m b]⟩
  mb := fun F hF => by
    obtain ⟨lF, G, lG, hG⟩ := hF
    have e : ∀ ψ, K.add (F (cob K (m + 1) ψ)) (K.neg (G (cob K (m + 1 + 1) (cob K (m + 1) ψ)))) = F (cob K (m + 1) ψ) :=
      fun ψ => by
        rw [cob_cob_zero K X G lG.1 lG.2 (m + 1) ψ]
        lib_ring
    have lE : Lin K (fun ψ => K.add (F ψ) (K.neg (G (cob K (m + 1 + 1) ψ)))) :=
      lin_sub K F (fun ψ => G (cob K (m + 1 + 1) ψ)) lF.1 (lin_cob K X G lG.1 lG.2 (m + 1 + 1))
    refine ⟨⟨lin_cob K X F lF.1 lF.2 (m + 1), ?_⟩, fun ψ => K.add (F ψ) (K.neg (G (cob K (m + 1 + 1) ψ))), ⟨lE, hG⟩, ?_⟩
    · intro a b hab
      show F (cob K (m + 1) a) = F (cob K (m + 1) b)
      rw [← e a, ← e b]
      exact hG _ _ (fun σ hσ => cob_on K (m + 1) a b σ (fun i => hab _ (cY σ i hσ)))
    · intro a b _
      show K.add (F (cob K (m + 1) a))
          (K.neg (K.add (F (cob K (m + 1) a)) (K.neg (G (cob K (m + 1 + 1) (cob K (m + 1) a))))))
        = K.add (F (cob K (m + 1) b))
          (K.neg (K.add (F (cob K (m + 1) b)) (K.neg (G (cob K (m + 1 + 1) (cob K (m + 1) b))))))
      rw [e a, e b]
      lib_ring

/-- **exactness at H_(m+1)(X, Y).** -/
theorem ex_bdy (X Y V : List Nat → Bool) (cY : Closed Y) (hY : ∀ σ, Y σ = true → X σ = true)
    (hV : ∀ σ, V σ = true → Y σ = true) (m : Nat) :
    Exact (quo K X Y V hV (m + 1)) (bdy K X Y V cY m) where
  comp := fun F hF => ⟨((bdy K X Y V cY m).mz F ((quo K X Y V hV (m + 1)).mz F hF)).1, fun _ => K.zero,
    ⟨lin_zero K, fun _ _ _ => rfl⟩, loc_ext V _ _ (fun ψ => by
      show F (cob K (m + 1) ψ) = K.add (F (cob K (m + 1) ψ)) (K.neg K.zero)
      lib_ring) hF.2⟩
  ker := fun F hF hb => by
    obtain ⟨_, H, lH, hH⟩ := hb
    have lX : Loc X H := loc_mono X Y hY H lH.2
    refine ⟨fun ψ => K.add (F ψ) (K.neg (H ψ)), ⟨⟨lin_sub K F H hF.1.1 lH.1, loc_sub K X F H hF.1.2 lX⟩, hH⟩, ?_⟩
    have e : ∀ ψ, H ψ = K.add (F ψ) (K.neg (K.add (F ψ) (K.neg (H ψ)))) := fun ψ => by lib_ring
    exact ⟨⟨lin_ext K _ _ e lH.1, loc_ext X _ _ e lX⟩, fun _ => K.zero, ⟨lin_zero K, fun _ _ _ => rfl⟩,
      loc_ext Y _ _ (fun ψ => by
        show H ψ = K.add (K.add (F ψ) (K.neg (K.add (F ψ) (K.neg (H ψ))))) (K.neg K.zero)
        lib_ring) lH.2⟩

/-- **exactness at H_m(Y, V).** -/
theorem ex_inc (X Y V : List Nat → Bool) (cY : Closed Y) (hY : ∀ σ, Y σ = true → X σ = true)
    (hV : ∀ σ, V σ = true → Y σ = true) (m : Nat) :
    Exact (bdy K X Y V cY m) (inc K X Y V hY m) where
  comp := fun F hF => ⟨⟨lin_cob K X F hF.1.1 hF.1.2 (m + 1), loc_mono X Y hY _ hF.2⟩, F, hF.1, fun a b _ => by
    show K.add (F (cob K (m + 1) a)) (K.neg (F (cob K (m + 1) a)))
      = K.add (F (cob K (m + 1) b)) (K.neg (F (cob K (m + 1) b)))
    lib_ring⟩
  ker := fun E hE hb => by
    obtain ⟨_, G, lG, hG⟩ := hb
    have lY : Loc Y (fun ψ => G (cob K (m + 1) ψ)) :=
      loc_ext Y (fun ψ => K.add (E ψ) (K.neg (K.add (E ψ) (K.neg (G (cob K (m + 1) ψ)))))) _ (fun ψ => by
        show K.add (E ψ) (K.neg (K.add (E ψ) (K.neg (G (cob K (m + 1) ψ))))) = G (cob K (m + 1) ψ)
        lib_ring) (loc_sub K Y E _ hE.1.2 (loc_mono Y V hV _ hG))
    refine ⟨G, ⟨lG, lY⟩, ⟨⟨lin_sub K E (fun ψ => G (cob K (m + 1) ψ)) hE.1.1 (lin_cob K X G lG.1 lG.2 (m + 1)),
      loc_sub K Y E (fun ψ => G (cob K (m + 1) ψ)) hE.1.2 lY⟩, fun _ => K.zero, ⟨lin_zero K, fun _ _ _ => rfl⟩,
      loc_ext V _ _ (fun ψ => by
        show K.add (E ψ) (K.neg (G (cob K (m + 1) ψ)))
          = K.add (K.add (E ψ) (K.neg (G (cob K (m + 1) ψ)))) (K.neg K.zero)
        lib_ring) hG⟩⟩

/-- **exactness at H_m(X, V).** -/
theorem ex_quo (X Y V : List Nat → Bool) (hY : ∀ σ, Y σ = true → X σ = true)
    (hV : ∀ σ, V σ = true → Y σ = true) (m : Nat) :
    Exact (inc K X Y V hY m) (quo K X Y V hV m) where
  comp := fun F hF => ⟨⟨hF.1.1, loc_mono X Y hY F hF.1.2⟩, fun _ => K.zero, ⟨lin_zero K, fun _ _ _ => rfl⟩,
    loc_ext Y _ _ (fun ψ => by
      show F ψ = K.add (F ψ) (K.neg K.zero)
      lib_ring) hF.1.2⟩
  ker := fun F hF hb => by
    obtain ⟨_, G, lG, hG⟩ := hb
    have lc : Lin K (fun ψ => G (cob K (m + 1) ψ)) := lin_cob K X G lG.1 lG.2 (m + 1)
    have hz : Loc V (fun θ => K.add (F (cob K m θ)) (K.neg (G (cob K (m + 1) (cob K m θ))))) :=
      loc_ext V (fun θ => F (cob K m θ)) _ (fun θ => by
        show F (cob K m θ) = K.add (F (cob K m θ)) (K.neg (G (cob K (m + 1) (cob K m θ))))
        rw [cob_cob_zero K X G lG.1 lG.2 m θ]
        lib_ring) hF.2
    have e : ∀ ψ, G (cob K (m + 1) ψ) = K.add (F ψ) (K.neg (K.add (F ψ) (K.neg (G (cob K (m + 1) ψ))))) :=
      fun ψ => by lib_ring
    exact ⟨fun ψ => K.add (F ψ) (K.neg (G (cob K (m + 1) ψ))), ⟨⟨lin_sub K F _ hF.1.1 lc, hG⟩, hz⟩,
      ⟨lin_ext K _ _ e lc, loc_ext X _ _ (fun _ => rfl) (loc_sub K X F _ hF.1.2 (loc_mono X Y hY _ hG))⟩,
      G, lG, fun a b _ => by
        show K.add (K.add (F a) (K.neg (K.add (F a) (K.neg (G (cob K (m + 1) a)))))) (K.neg (G (cob K (m + 1) a)))
          = K.add (K.add (F b) (K.neg (K.add (F b) (K.neg (G (cob K (m + 1) b)))))) (K.neg (G (cob K (m + 1) b)))
        lib_ring⟩

end

end PDRel

#print axioms PDRel.Lin
#print axioms PDRel.lin_add
#print axioms PDRel.lin_neg
#print axioms PDRel.lin_ext
#print axioms PDRel.ll_zero
#print axioms PDRel.cob_mul
#print axioms PDRel.lin_cob
#print axioms PDRel.loc_mono
#print axioms PDRel.loc_ext
#print axioms PDRel.loc_sub
#print axioms PDRel.lin_sub
#print axioms PDRel.cob_cob_zero
#print axioms PDRel.lin_zero
#print axioms PDRel.rel
#print axioms PDRel.inc
#print axioms PDRel.quo
#print axioms PDRel.bdy
#print axioms PDRel.ex_bdy
#print axioms PDRel.ex_inc
#print axioms PDRel.ex_quo
