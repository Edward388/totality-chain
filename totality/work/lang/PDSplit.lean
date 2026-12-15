/-
  lang/PDSplit — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris induction): excision for the relative homology
  of lang/PDRel, and the homology row opposite to the Mayer–Vietoris row of cochains. For closed complexes A, B with
  C = A ∩ B and U = A ∪ B a chain F on U is the sum of its part on A and its part off A,
      F = onA F + offA F,   onA F ψ = F (ψ on A, 0 off A),   offA F ψ = F (0 on A, ψ off A)            (split_eq)
  where onA F is a chain on A and offA F a chain on B. A functional local to A and to B is local to A ∩ B
  (loc_inter), so the parts of a cycle relative to C are cycles relative to C, and the same for boundaries: the maps
      splitH : rel U C m → rel A C m ⊕ rel B C m,      joinH : rel A C m ⊕ rel B C m → rel U C m
  are inverse to each other on classes (join_split, split_join), over every commutative ring and without finiteness.
  With the triple sequence of lang/PDRel this gives the row
      rel U V (m+1) → rel A C (m+1) ⊕ rel B C (m+1) → rel C V m → rel U V m → rel A C m ⊕ rel B C m
  exact at its three inner places (row_bdy, row_inc, row_quo).
    compH, exact_post, exact_mid, exact_pre, onA, offA, glue_add, glue_mul, glue_ext, split_eq, z_add, z_mul, lin_on, lin_off,
    loc_on, loc_off, loc_inter, loc_cob, parts, splitH, joinH, local_bd, join_split, split_join, split_x, quoS, bdyS,
    c_u, row_bdy, row_inc, split_mono, row_quo
  Lean 4 core plus lang/PDRel; proofs by hand (lib_ring), no axioms.
-/
import lang.PDRel
import lang.MVRow
import lang.MVKer
import lib.RingTac

namespace PDSplit

open DetChain LibRing SimpCob MVGlue MVExact MVConn FiveLemF PDLoc PDRel

section
variable {R : Type} {K : CRing R}

/-- composition of maps. -/
def compH {D E G : Type} {S : SQ K D} {T : SQ K E} {W : SQ K G} (g : Hom S T) (h : Hom T W)
    (hx : ∀ a b : E → R, (∀ e, a e = b e) → ∀ d, h.f a d = h.f b d) : Hom S W where
  f := fun a => h.f (g.f a)
  add := fun a b d => (hx _ _ (fun e => g.add a b e) d).trans (h.add (g.f a) (g.f b) d)
  neg := fun a d => (hx _ _ (fun e => g.neg a e) d).trans (h.neg (g.f a) d)
  mz := fun a ha => h.mz _ (g.mz a ha)
  mb := fun a ha => h.mb _ (g.mb a ha)

/-- exactness is kept by following the second map by one injective on classes. -/
theorem exact_post {D1 D2 D3 D4 : Type} {S1 : SQ K D1} {S2 : SQ K D2} {S3 : SQ K D3} {S4 : SQ K D4} (g : Hom S1 S2)
    (h : Hom S2 S3) (s : Hom S3 S4) (hx : ∀ a b : D3 → R, (∀ e, a e = b e) → ∀ d, s.f a d = s.f b d)
    (e : Exact g h) (hs : Mono s) : Exact g (compH h s hx) where
  comp := fun x hZ => s.mb _ (e.comp x hZ)
  ker := fun y hy hb => e.ker y hy (hs _ (h.mz y hy) hb)

/-- exactness at a middle object replaced by an isomorphic one. -/
theorem exact_mid {D1 D2 D3 D4 : Type} {S1 : SQ K D1} {S2 : SQ K D2} {S3 : SQ K D3} {S4 : SQ K D4} (g : Hom S1 S2)
    (h : Hom S2 S3) (s : Hom S2 S4) (j : Hom S4 S2) (hxs : ∀ a b : D2 → R, (∀ e, a e = b e) → ∀ d, s.f a d = s.f b d)
    (hxh : ∀ a b : D2 → R, (∀ e, a e = b e) → ∀ d, h.f a d = h.f b d) (e : Exact g h)
    (hjs : ∀ x, S2.Z x → Eqv S2 (j.f (s.f x)) x) (hsj : ∀ y, S4.Z y → Eqv S4 y (s.f (j.f y))) :
    Exact (compH g s hxs) (compH j h hxh) where
  comp := fun x hx => bd_of_eqv S3 _ _ (map_eqv h _ _ (hjs _ (g.mz x hx))) (e.comp x hx)
  ker := fun y hy hb => by
    obtain ⟨x, hx, hq⟩ := e.ker (j.f y) (j.mz y hy) hb
    exact ⟨x, hx, eqv_trans S4 _ _ _ (hsj y hy) (map_eqv s _ _ hq)⟩

/-- exactness is kept by preceding the first map by an isomorphism on classes. -/
theorem exact_pre {D1 D2 D3 D4 : Type} {S1 : SQ K D1} {S2 : SQ K D2} {S3 : SQ K D3} {S4 : SQ K D4} (g : Hom S1 S2)
    (h : Hom S2 S3) (s : Hom S1 S4) (j : Hom S4 S1) (hxg : ∀ a b : D1 → R, (∀ e, a e = b e) → ∀ d, g.f a d = g.f b d)
    (e : Exact g h) (hjs : ∀ x, S1.Z x → Eqv S1 (j.f (s.f x)) x) : Exact (compH j g hxg) h where
  comp := fun x hx => e.comp (j.f x) (j.mz x hx)
  ker := fun y hy hb => by
    obtain ⟨x, hx, hq⟩ := e.ker y hy hb
    exact ⟨s.f x, s.mz x hx, eqv_trans S2 _ _ _ hq (eqv_symm S2 _ _ (map_eqv g _ _ (hjs x hx)))⟩

end

section
variable {R : Type} (K : CRing R)

/-- the part of a chain on A. -/
def onA (A : List Nat → Bool) (F : (List Nat → R) → R) : (List Nat → R) → R :=
  fun ψ => F (glue A ψ (fun _ => K.zero))

/-- the part of a chain off A. -/
def offA (A : List Nat → Bool) (F : (List Nat → R) → R) : (List Nat → R) → R :=
  fun ψ => F (glue A (fun _ => K.zero) ψ)

theorem glue_add (A : List Nat → Bool) (a b c d : List Nat → R) (σ : List Nat) :
    glue A (fun τ => K.add (a τ) (b τ)) (fun τ => K.add (c τ) (d τ)) σ = K.add (glue A a c σ) (glue A b d σ) := by
  show cond (A σ) (K.add (a σ) (b σ)) (K.add (c σ) (d σ)) = K.add (cond (A σ) (a σ) (c σ)) (cond (A σ) (b σ) (d σ))
  cases A σ with
  | true => rfl
  | false => rfl

theorem glue_mul (A : List Nat → Bool) (r : R) (a c : List Nat → R) (σ : List Nat) :
    glue A (fun τ => K.mul r (a τ)) (fun τ => K.mul r (c τ)) σ = K.mul r (glue A a c σ) := by
  show cond (A σ) (K.mul r (a σ)) (K.mul r (c σ)) = K.mul r (cond (A σ) (a σ) (c σ))
  cases A σ with
  | true => rfl
  | false => rfl

theorem glue_ext (A : List Nat → Bool) (a b c d : List Nat → R) (h1 : ∀ σ, a σ = b σ) (h2 : ∀ σ, c σ = d σ)
    (σ : List Nat) : glue A a c σ = glue A b d σ := by
  show cond (A σ) (a σ) (c σ) = cond (A σ) (b σ) (d σ)
  rw [h1 σ, h2 σ]

/-- **a chain is the sum of its parts on A and off A.** -/
theorem split_eq (X A : List Nat → Bool) (F : (List Nat → R) → R) (hF : Lin K F) (hX : Loc X F) (ψ : List Nat → R) :
    F ψ = K.add (onA K A F ψ) (offA K A F ψ) :=
  (hX ψ (fun σ => K.add (glue A ψ (fun _ => K.zero) σ) (glue A (fun _ => K.zero) ψ σ)) (fun σ _ => by
    show ψ σ = K.add (cond (A σ) (ψ σ) K.zero) (cond (A σ) K.zero (ψ σ))
    cases A σ with
    | true =>
      show ψ σ = K.add (ψ σ) K.zero
      lib_ring
    | false =>
      show ψ σ = K.add K.zero (ψ σ)
      lib_ring)).trans (hF.1 (glue A ψ (fun _ => K.zero)) (glue A (fun _ => K.zero) ψ))

theorem z_add : K.zero = K.add K.zero K.zero := by lib_ring

theorem z_mul (c : R) : K.zero = K.mul c K.zero := by lib_ring

theorem lin_on (X A : List Nat → Bool) (F : (List Nat → R) → R) (hF : Lin K F) (hX : Loc X F) : Lin K (onA K A F) :=
  ⟨fun a b => (hX (glue A (fun σ => K.add (a σ) (b σ)) (fun _ => K.zero))
      (fun σ => K.add (glue A a (fun _ => K.zero) σ) (glue A b (fun _ => K.zero) σ)) (fun σ _ =>
      (glue_ext A (fun σ => K.add (a σ) (b σ)) (fun σ => K.add (a σ) (b σ)) (fun _ => K.zero)
        (fun _ => K.add K.zero K.zero) (fun _ => rfl) (fun _ => z_add K) σ).trans
      (glue_add K A a b (fun _ => K.zero) (fun _ => K.zero) σ))).trans
      (hF.1 (glue A a (fun _ => K.zero)) (glue A b (fun _ => K.zero))),
    fun c a => (hX (glue A (fun σ => K.mul c (a σ)) (fun _ => K.zero))
      (fun σ => K.mul c (glue A a (fun _ => K.zero) σ)) (fun σ _ =>
      (glue_ext A (fun σ => K.mul c (a σ)) (fun σ => K.mul c (a σ)) (fun _ => K.zero) (fun _ => K.mul c K.zero)
        (fun _ => rfl) (fun _ => z_mul K c) σ).trans
      (glue_mul K A c a (fun _ => K.zero) σ))).trans (hF.2 c (glue A a (fun _ => K.zero)))⟩

theorem lin_off (X A : List Nat → Bool) (F : (List Nat → R) → R) (hF : Lin K F) (hX : Loc X F) : Lin K (offA K A F) :=
  ⟨fun a b => (hX (glue A (fun _ => K.zero) (fun σ => K.add (a σ) (b σ)))
      (fun σ => K.add (glue A (fun _ => K.zero) a σ) (glue A (fun _ => K.zero) b σ)) (fun σ _ =>
      (glue_ext A (fun _ => K.zero) (fun _ => K.add K.zero K.zero) (fun σ => K.add (a σ) (b σ))
        (fun σ => K.add (a σ) (b σ)) (fun _ => z_add K) (fun _ => rfl) σ).trans
      (glue_add K A (fun _ => K.zero) (fun _ => K.zero) a b σ))).trans
      (hF.1 (glue A (fun _ => K.zero) a) (glue A (fun _ => K.zero) b)),
    fun c a => (hX (glue A (fun _ => K.zero) (fun σ => K.mul c (a σ)))
      (fun σ => K.mul c (glue A (fun _ => K.zero) a σ)) (fun σ _ =>
      (glue_ext A (fun _ => K.zero) (fun _ => K.mul c K.zero) (fun σ => K.mul c (a σ)) (fun σ => K.mul c (a σ))
        (fun _ => z_mul K c) (fun _ => rfl) σ).trans
      (glue_mul K A c (fun _ => K.zero) a σ))).trans (hF.2 c (glue A (fun _ => K.zero) a))⟩

theorem loc_on (X A : List Nat → Bool) (F : (List Nat → R) → R) (hX : Loc X F) : Loc A (onA K A F) :=
  fun a b h => hX _ _ (fun σ _ => by
    show cond (A σ) (a σ) K.zero = cond (A σ) (b σ) K.zero
    cases hA : A σ with
    | true => exact h σ hA
    | false => rfl)

theorem loc_off (A B : List Nat → Bool) (F : (List Nat → R) → R) (hX : Loc (union A B) F) : Loc B (offA K A F) :=
  fun a b h => hX _ _ (fun σ hσ => by
    show cond (A σ) K.zero (a σ) = cond (A σ) K.zero (b σ)
    have h2 : (A σ || B σ) = true := hσ
    cases hA : A σ with
    | true => rfl
    | false =>
      rw [hA] at h2
      exact h σ h2)

/-- **a functional local to A and to B is local to A ∩ B.** -/
theorem loc_inter (A B : List Nat → Bool) (F : (List Nat → R) → R) (hA : Loc A F) (hB : Loc B F) :
    Loc (inter A B) F := fun a b h =>
  (hA a (glue A a b) (fun σ hσ => (glue_left A a b σ hσ).symm)).trans
    (hB (glue A a b) b (fun σ hσ => glue_right A B a b (fun τ ha hb => h τ (and_tt' _ _ ha hb)) σ hσ))

/-- the boundary of a chain on a closed complex stays on it. -/
theorem loc_cob (X : List Nat → Bool) (cX : Closed X) (F : (List Nat → R) → R) (hF : Loc X F) (n : Nat) :
    Loc X (fun ψ => F (cob K n ψ)) := fun a b h =>
  hF _ _ (fun σ hσ => cob_on K n a b σ (fun i => h _ (cX σ i hσ)))

/-- if a chain local to A ∩ B is a sum of chains on A and on B, both are local to A ∩ B. -/
theorem parts (A B : List Nat → Bool) (F P Q : (List Nat → R) → R) (h : ∀ ψ, F ψ = K.add (P ψ) (Q ψ))
    (hF : Loc (inter A B) F) (hP : Loc A P) (hQ : Loc B Q) : Loc (inter A B) P ∧ Loc (inter A B) Q :=
  ⟨loc_inter A B P hP (loc_ext B _ _ (fun ψ => by
      show K.add (F ψ) (K.neg (Q ψ)) = P ψ
      rw [h ψ]
      lib_ring) (loc_sub K B F Q (loc_mono B (inter A B) (fun _ hσ => and_r' _ _ hσ) F hF) hQ)),
    loc_inter A B Q (loc_ext A _ _ (fun ψ => by
      show K.add (F ψ) (K.neg (P ψ)) = Q ψ
      rw [h ψ]
      lib_ring) (loc_sub K A F P (loc_mono A (inter A B) (fun _ hσ => and_l' _ _ hσ) F hF) hP)) hQ⟩

/-- **excision, splitting a relative chain**: H(A ∪ B, A ∩ B) → H(A, A ∩ B) ⊕ H(B, A ∩ B). -/
def splitH (A B : List Nat → Bool) (cA : Closed A) (cB : Closed B) (m : Nat) :
    Hom (rel K (union A B) (inter A B) m) (sqProd (rel K A (inter A B) m) (rel K B (inter A B) m)) where
  f := fun F => sumF (onA K A F) (offA K A F)
  add := fun _ _ x => by
    cases x with
    | inl _ => rfl
    | inr _ => rfl
  neg := fun _ x => by
    cases x with
    | inl _ => rfl
    | inr _ => rfl
  mz := fun F hF => by
    have lA := loc_on K (union A B) A F hF.1.2
    have lB := loc_off K A B F hF.1.2
    have p := parts K A B (fun θ => F (cob K m θ)) (fun θ => onA K A F (cob K m θ)) (fun θ => offA K A F (cob K m θ))
      (fun θ => split_eq K (union A B) A F hF.1.1 hF.1.2 (cob K m θ)) hF.2 (loc_cob K A cA _ lA m)
      (loc_cob K B cB _ lB m)
    exact ⟨⟨⟨lin_on K (union A B) A F hF.1.1 hF.1.2, lA⟩, p.1⟩, ⟨⟨lin_off K (union A B) A F hF.1.1 hF.1.2, lB⟩, p.2⟩⟩
  mb := fun F hF => by
    obtain ⟨lF, G, lG, hG⟩ := hF
    have lA := loc_on K (union A B) A F lF.2
    have lB := loc_off K A B F lF.2
    have gA := loc_on K (union A B) A G lG.2
    have gB := loc_off K A B G lG.2
    have p := parts K A B (fun ψ => K.add (F ψ) (K.neg (G (cob K (m + 1) ψ))))
      (fun ψ => K.add (onA K A F ψ) (K.neg (onA K A G (cob K (m + 1) ψ))))
      (fun ψ => K.add (offA K A F ψ) (K.neg (offA K A G (cob K (m + 1) ψ))))
      (fun ψ => by
        show K.add (F ψ) (K.neg (G (cob K (m + 1) ψ)))
          = K.add (K.add (onA K A F ψ) (K.neg (onA K A G (cob K (m + 1) ψ))))
              (K.add (offA K A F ψ) (K.neg (offA K A G (cob K (m + 1) ψ))))
        rw [split_eq K (union A B) A F lF.1 lF.2 ψ, split_eq K (union A B) A G lG.1 lG.2 (cob K (m + 1) ψ)]
        lib_ring) hG
      (loc_sub K A _ (fun ψ => onA K A G (cob K (m + 1) ψ)) lA (loc_cob K A cA _ gA (m + 1)))
      (loc_sub K B _ (fun ψ => offA K A G (cob K (m + 1) ψ)) lB (loc_cob K B cB _ gB (m + 1)))
    exact ⟨⟨⟨lin_on K (union A B) A F lF.1 lF.2, lA⟩, onA K A G, ⟨lin_on K (union A B) A G lG.1 lG.2, gA⟩, p.1⟩,
      ⟨⟨lin_off K (union A B) A F lF.1 lF.2, lB⟩, offA K A G, ⟨lin_off K (union A B) A G lG.1 lG.2, gB⟩, p.2⟩⟩

/-- **excision, adding relative chains**: H(A, A ∩ B) ⊕ H(B, A ∩ B) → H(A ∪ B, A ∩ B). -/
def joinH (A B : List Nat → Bool) (m : Nat) :
    Hom (sqProd (rel K A (inter A B) m) (rel K B (inter A B) m)) (rel K (union A B) (inter A B) m) where
  f := fun a ψ => K.add (a (Sum.inl ψ)) (a (Sum.inr ψ))
  add := fun a b ψ => by
    show K.add (K.add (a (Sum.inl ψ)) (b (Sum.inl ψ))) (K.add (a (Sum.inr ψ)) (b (Sum.inr ψ)))
      = K.add (K.add (a (Sum.inl ψ)) (a (Sum.inr ψ))) (K.add (b (Sum.inl ψ)) (b (Sum.inr ψ)))
    lib_ring
  neg := fun a ψ => by
    show K.add (K.neg (a (Sum.inl ψ))) (K.neg (a (Sum.inr ψ))) = K.neg (K.add (a (Sum.inl ψ)) (a (Sum.inr ψ)))
    lib_ring
  mz := fun a ha => (rel K (union A B) (inter A B) m).zadd (fun ψ => a (Sum.inl ψ)) (fun ψ => a (Sum.inr ψ))
    ⟨⟨ha.1.1.1, loc_mono (union A B) A (fun _ hσ => MVKer.or_l _ _ hσ) _ ha.1.1.2⟩, ha.1.2⟩
    ⟨⟨ha.2.1.1, loc_mono (union A B) B (fun _ hσ => MVKer.or_r _ _ hσ) _ ha.2.1.2⟩, ha.2.2⟩
  mb := fun a ha => by
    obtain ⟨⟨lF, G, lG, hG⟩, ⟨lF', G', lG', hG'⟩⟩ := ha
    exact (rel K (union A B) (inter A B) m).badd (fun ψ => a (Sum.inl ψ)) (fun ψ => a (Sum.inr ψ))
      ⟨⟨lF.1, loc_mono (union A B) A (fun _ hσ => MVKer.or_l _ _ hσ) _ lF.2⟩, G,
        ⟨lG.1, loc_mono (union A B) A (fun _ hσ => MVKer.or_l _ _ hσ) _ lG.2⟩, hG⟩
      ⟨⟨lF'.1, loc_mono (union A B) B (fun _ hσ => MVKer.or_r _ _ hσ) _ lF'.2⟩, G',
        ⟨lG'.1, loc_mono (union A B) B (fun _ hσ => MVKer.or_r _ _ hσ) _ lG'.2⟩, hG'⟩

/-- a chain on X that is local to Y is a relative boundary. -/
theorem local_bd (X Y : List Nat → Bool) (m : Nat) (F : (List Nat → R) → R) (hF : Lin K F) (hX : Loc X F)
    (hY : Loc Y F) : (rel K X Y m).Bd F :=
  ⟨⟨hF, hX⟩, fun _ => K.zero, ⟨lin_zero K, fun _ _ _ => rfl⟩, loc_ext Y _ _ (fun ψ => by
    show F ψ = K.add (F ψ) (K.neg K.zero)
    lib_ring) hY⟩

/-- **joinH ∘ splitH is the identity on classes.** -/
theorem join_split (A B : List Nat → Bool) (cA : Closed A) (cB : Closed B) (m : Nat) (F : (List Nat → R) → R)
    (hF : (rel K (union A B) (inter A B) m).Z F) :
    Eqv (rel K (union A B) (inter A B) m) ((joinH K A B m).f ((splitH K A B cA cB m).f F)) F := by
  have e : ∀ ψ, K.zero = K.add (K.add (onA K A F ψ) (offA K A F ψ)) (K.neg (F ψ)) := fun ψ => by
    rw [← split_eq K (union A B) A F hF.1.1 hF.1.2 ψ]
    lib_ring
  exact local_bd K (union A B) (inter A B) m (fun ψ => K.add (K.add (onA K A F ψ) (offA K A F ψ)) (K.neg (F ψ)))
    (lin_ext K (fun _ => K.zero) _ e (lin_zero K)) (loc_ext (union A B) (fun _ => K.zero) _ e (fun _ _ _ => rfl))
    (loc_ext (inter A B) (fun _ => K.zero) _ e (fun _ _ _ => rfl))

/-- **splitH ∘ joinH is the identity on classes.** -/
theorem split_join (A B : List Nat → Bool) (cA : Closed A) (cB : Closed B) (m : Nat)
    (a : Sum (List Nat → R) (List Nat → R) → R) (ha : (sqProd (rel K A (inter A B) m) (rel K B (inter A B) m)).Z a) :
    Eqv (sqProd (rel K A (inter A B) m) (rel K B (inter A B) m)) a
      ((splitH K A B cA cB m).f ((joinH K A B m).f a)) := by
  have hj := (joinH K A B m).mz a ha
  have hs := (splitH K A B cA cB m).mz _ hj
  have lP : Loc A (fun ψ => K.add (a (Sum.inl ψ)) (K.neg (onA K A ((joinH K A B m).f a) ψ))) :=
    loc_sub K A (fun ψ => a (Sum.inl ψ)) (onA K A ((joinH K A B m).f a)) ha.1.1.2 hs.1.1.2
  have lQ : Loc B (fun ψ => K.add (a (Sum.inr ψ)) (K.neg (offA K A ((joinH K A B m).f a) ψ))) :=
    loc_sub K B (fun ψ => a (Sum.inr ψ)) (offA K A ((joinH K A B m).f a)) ha.2.1.2 hs.2.1.2
  have p := parts K A B (fun _ => K.zero) (fun ψ => K.add (a (Sum.inl ψ)) (K.neg (onA K A ((joinH K A B m).f a) ψ)))
    (fun ψ => K.add (a (Sum.inr ψ)) (K.neg (offA K A ((joinH K A B m).f a) ψ))) (fun ψ => by
    show K.zero = K.add
      (K.add (a (Sum.inl ψ)) (K.neg (onA K A ((joinH K A B m).f a) ψ)))
      (K.add (a (Sum.inr ψ)) (K.neg (offA K A ((joinH K A B m).f a) ψ)))
    have e : K.add (a (Sum.inl ψ)) (a (Sum.inr ψ))
        = K.add (onA K A ((joinH K A B m).f a) ψ) (offA K A ((joinH K A B m).f a) ψ) :=
      split_eq K (union A B) A ((joinH K A B m).f a) hj.1.1 hj.1.2 ψ
    have e2 : K.add (K.add (a (Sum.inl ψ)) (K.neg (onA K A ((joinH K A B m).f a) ψ)))
        (K.add (a (Sum.inr ψ)) (K.neg (offA K A ((joinH K A B m).f a) ψ)))
        = K.add (K.add (a (Sum.inl ψ)) (a (Sum.inr ψ)))
          (K.neg (K.add (onA K A ((joinH K A B m).f a) ψ) (offA K A ((joinH K A B m).f a) ψ))) := by
      lib_ring
    rw [e2, e]
    lib_ring) (fun _ _ _ => rfl) lP lQ
  exact ⟨local_bd K A (inter A B) m (fun ψ => K.add (a (Sum.inl ψ)) (K.neg (onA K A ((joinH K A B m).f a) ψ)))
      (lin_sub K (fun ψ => a (Sum.inl ψ)) (onA K A ((joinH K A B m).f a)) ha.1.1.1 hs.1.1.1) lP p.1,
    local_bd K B (inter A B) m (fun ψ => K.add (a (Sum.inr ψ)) (K.neg (offA K A ((joinH K A B m).f a) ψ)))
      (lin_sub K (fun ψ => a (Sum.inr ψ)) (offA K A ((joinH K A B m).f a)) ha.2.1.1 hs.2.1.1) lQ p.2⟩

theorem split_x (A B : List Nat → Bool) (cA : Closed A) (cB : Closed B) (m : Nat) (a b : (List Nat → R) → R)
    (h : ∀ e, a e = b e) (d : Sum (List Nat → R) (List Nat → R)) :
    (splitH K A B cA cB m).f a d = (splitH K A B cA cB m).f b d := by
  cases d with
  | inl ψ => exact h (glue A ψ (fun _ => K.zero))
  | inr ψ => exact h (glue A (fun _ => K.zero) ψ)

/-- H(A ∪ B, V) → H(A, A ∩ B) ⊕ H(B, A ∩ B). -/
def quoS (A B V : List Nat → Bool) (cA : Closed A) (cB : Closed B) (hV : ∀ σ, V σ = true → inter A B σ = true)
    (m : Nat) : Hom (rel K (union A B) V m) (sqProd (rel K A (inter A B) m) (rel K B (inter A B) m)) :=
  compH (quo K (union A B) (inter A B) V hV m) (splitH K A B cA cB m) (split_x K A B cA cB m)

/-- H(A, A ∩ B) ⊕ H(B, A ∩ B) → H(A ∩ B, V) in one degree less. -/
def bdyS (A B V : List Nat → Bool) (cA : Closed A) (cB : Closed B) (m : Nat) :
    Hom (sqProd (rel K A (inter A B) (m + 1)) (rel K B (inter A B) (m + 1))) (rel K (inter A B) V m) :=
  compH (joinH K A B (m + 1)) (bdy K (union A B) (inter A B) V (inter_closed A B cA cB) m)
    (fun _ _ h ψ => h (cob K (m + 1) ψ))

theorem c_u (A B : List Nat → Bool) (σ : List Nat) (h : inter A B σ = true) : union A B σ = true :=
  MVKer.or_l _ _ (and_l' _ _ h)

/-- **the dual row is exact at H(A, A ∩ B) ⊕ H(B, A ∩ B).** -/
theorem row_bdy (A B V : List Nat → Bool) (cA : Closed A) (cB : Closed B)
    (hV : ∀ σ, V σ = true → inter A B σ = true) (m : Nat) :
    Exact (quoS K A B V cA cB hV (m + 1)) (bdyS K A B V cA cB m) :=
  exact_mid _ _ (splitH K A B cA cB (m + 1)) (joinH K A B (m + 1)) _ _
    (ex_bdy K (union A B) (inter A B) V (inter_closed A B cA cB) (c_u A B) hV m)
    (join_split K A B cA cB (m + 1)) (split_join K A B cA cB (m + 1))

/-- **the dual row is exact at H(A ∩ B, V).** -/
theorem row_inc (A B V : List Nat → Bool) (cA : Closed A) (cB : Closed B)
    (hV : ∀ σ, V σ = true → inter A B σ = true) (m : Nat) :
    Exact (bdyS K A B V cA cB m) (inc K (union A B) (inter A B) V (c_u A B) m) :=
  exact_pre _ _ (splitH K A B cA cB (m + 1)) (joinH K A B (m + 1)) _
    (ex_inc K (union A B) (inter A B) V (inter_closed A B cA cB) (c_u A B) hV m) (join_split K A B cA cB (m + 1))

/-- **splitH is injective on classes.** -/
theorem split_mono (A B : List Nat → Bool) (cA : Closed A) (cB : Closed B) (m : Nat) :
    Mono (splitH K A B cA cB m) := fun F hF hb =>
  bd_of_eqv (rel K (union A B) (inter A B) m) _ _ (eqv_symm (rel K (union A B) (inter A B) m) _ _ (join_split K A B cA cB m F hF)) ((joinH K A B m).mb _ hb)

/-- **the dual row is exact at H(A ∪ B, V).** -/
theorem row_quo (A B V : List Nat → Bool) (cA : Closed A) (cB : Closed B)
    (hV : ∀ σ, V σ = true → inter A B σ = true) (m : Nat) :
    Exact (inc K (union A B) (inter A B) V (c_u A B) m) (quoS K A B V cA cB hV m) :=
  exact_post _ _ (splitH K A B cA cB m) _ (ex_quo K (union A B) (inter A B) V (c_u A B) hV m)
    (split_mono K A B cA cB m)

end

end PDSplit

#print axioms PDSplit.compH
#print axioms PDSplit.exact_post
#print axioms PDSplit.exact_mid
#print axioms PDSplit.exact_pre
#print axioms PDSplit.onA
#print axioms PDSplit.offA
#print axioms PDSplit.glue_add
#print axioms PDSplit.glue_mul
#print axioms PDSplit.glue_ext
#print axioms PDSplit.split_eq
#print axioms PDSplit.z_add
#print axioms PDSplit.z_mul
#print axioms PDSplit.lin_on
#print axioms PDSplit.lin_off
#print axioms PDSplit.loc_on
#print axioms PDSplit.loc_off
#print axioms PDSplit.loc_inter
#print axioms PDSplit.loc_cob
#print axioms PDSplit.parts
#print axioms PDSplit.splitH
#print axioms PDSplit.joinH
#print axioms PDSplit.local_bd
#print axioms PDSplit.join_split
#print axioms PDSplit.split_join
#print axioms PDSplit.split_x
#print axioms PDSplit.quoS
#print axioms PDSplit.bdyS
#print axioms PDSplit.c_u
#print axioms PDSplit.row_bdy
#print axioms PDSplit.row_inc
#print axioms PDSplit.split_mono
#print axioms PDSplit.row_quo
