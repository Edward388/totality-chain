/-
  lang/MVRow — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris induction): the Mayer–Vietoris sequence of
  simplicial cochains as a row of the pointwise five lemma (lang/FiveLemF). For a complex X and m, the object
  coc X m has the (m+1)-cocycles on X as cocycles and the cochains equal on X to some δθ as coboundaries. For closed
  complexes A, B with C = A ∩ B and U = A ∪ B the maps
      res : H(U) → H(A) ⊕ H(B),   Φ ↦ (Φ, Φ)
      dif : H(A) ⊕ H(B) → H(C),   (φ, ψ) ↦ φ − ψ
      cnt : H^(m+1)(C) → H^(m+2)(U),  χ ↦ conn χ   (lang/MVConn)
  preserve cocycles and coboundaries (conn_on, conn_bd), and the row
      H^(m+1)(A) ⊕ H^(m+1)(B) → H^(m+1)(C) → H^(m+2)(U) → H^(m+2)(A) ⊕ H^(m+2)(B) → H^(m+2)(C)
  is exact at its three inner places (ex_dif from lang/MVExact, ex_cnt from lang/MVConn and lang/MVKer, ex_res from
  lang/MVUnion). Hence duality maps from this row to an exact row, isomorphisms on C, A, B in the two degrees and
  commuting with the row up to coboundaries, give an isomorphism on U (mv_five): the induction step of Poincaré
  duality on the number of simplices, with every exactness hypothesis of lang/PDFive discharged on the cochain side.
    coc, res, dif, cnt, conn_on, conn_bd, sub_eq, ex_dif, ex_cnt, ex_res, mv_five
  Lean 4 core plus lang/FiveLemF and lang/MVUnion; proofs by hand (lib_ring), no axioms.
-/
import lang.FiveLemF
import lang.MVUnion
import lib.RingTac

namespace MVRow

open DetChain LibRing SimpCob MVGlue MVExact MVConn MVKer MVUnion FiveLemF

section
variable {R : Type} (K : CRing R)

/-- (m+1)-cochains on X: cocycles on X, and coboundaries δθ on X. -/
def coc (X : List Nat → Bool) (m : Nat) : FiveLemF.SQ K (List Nat) where
  Z := fun φ => CocOn K X (m + 1) φ
  Bd := fun φ => Exists fun θ : List Nat → R => ∀ τ, X τ = true → φ τ = cob K m θ τ
  zadd := fun a b ha hb τ hτ => by
    rw [cob_add K (m + 1) a b τ, ha τ hτ, hb τ hτ]
    lib_ring
  zneg := fun a ha τ hτ => by
    rw [cob_neg K (m + 1) a τ, ha τ hτ]
    lib_ring
  badd := fun a b ha hb => by
    obtain ⟨θ, hθ⟩ := ha
    obtain ⟨θ', hθ'⟩ := hb
    exact ⟨fun σ => K.add (θ σ) (θ' σ), fun τ hτ => by
      rw [cob_add K m θ θ' τ, ← hθ τ hτ, ← hθ' τ hτ]⟩
  bneg := fun a ha => by
    obtain ⟨θ, hθ⟩ := ha
    exact ⟨fun σ => K.neg (θ σ), fun τ hτ => by
      rw [cob_neg K m θ τ, ← hθ τ hτ]⟩
  bext := fun a b h ha => by
    obtain ⟨θ, hθ⟩ := ha
    exact ⟨θ, fun τ hτ => by
      rw [← h τ]
      exact hθ τ hτ⟩

/-- u − v = c gives u = v + c. -/
theorem sub_eq (u v c : R) (h : K.add u (K.neg v) = c) : u = K.add v c := by
  rw [← h]
  lib_ring

/-- the connecting cochain only depends on χ on A ∩ B. -/
theorem conn_on (A B : List Nat → Bool) (n : Nat) (χ χ' : List Nat → R)
    (h : ∀ σ, A σ = true → B σ = true → χ σ = χ' σ) (τ : List Nat) : conn K A B n χ τ = conn K A B n χ' τ := by
  have he : ∀ σ, ext0 K (inter A B) χ σ = ext0 K (inter A B) χ' σ := fun σ => by
    show cond (inter A B σ) (χ σ) K.zero = cond (inter A B σ) (χ' σ) K.zero
    cases hc : inter A B σ with
    | true => exact h σ (and_l' _ _ hc) (and_r' _ _ hc)
    | false => rfl
  show cond (A τ) (cob K n (ext0 K (inter A B) χ) τ) K.zero = cond (A τ) (cob K n (ext0 K (inter A B) χ') τ) K.zero
  rw [cob_on K n _ _ τ (fun i => he (del τ i))]

/-- the connecting cochain of a coboundary on A ∩ B is a coboundary on A ∪ B. -/
theorem conn_bd (A B : List Nat → Bool) (hA : Closed A) (hB : Closed B) (m : Nat) (χ θ : List Nat → R)
    (hθ : ∀ τ, inter A B τ = true → χ τ = cob K m θ τ) :
    Exists fun Θ : List Nat → R => ∀ τ, union A B τ = true → conn K A B (m + 1) χ τ = cob K (m + 1) Θ τ := by
  have hφ : CocOn K A (m + 1) (cob K m (ext0 K (inter A B) θ)) := fun τ _ => LibSimpCobCob.cob_cob K m _ τ
  have hψ : CocOn K B (m + 1) (fun _ => K.zero) := fun τ _ => cob_zero K (m + 1) τ
  obtain ⟨Θ, hΘ⟩ := conn_exact K A B hA hB (m + 1) _ _ hφ hψ
  refine ⟨Θ, fun τ hτ => ?_⟩
  rw [conn_on K A B (m + 1) χ (fun σ => K.add (cob K m (ext0 K (inter A B) θ) σ) (K.neg K.zero)) (fun σ ha hb => by
      show χ σ = K.add (cob K m (ext0 K (inter A B) θ) σ) (K.neg K.zero)
      rw [cob_ext0 K (inter A B) (inter_closed A B hA hB) m θ σ (and_tt' _ _ ha hb),
        ← hθ σ (and_tt' _ _ ha hb)]
      lib_ring) τ]
  exact hΘ τ hτ

/-- restriction H(A ∪ B) → H(A) ⊕ H(B). -/
def res (A B : List Nat → Bool) (m : Nat) :
    FiveLemF.Hom (coc K (union A B) m) (sqProd (coc K A m) (coc K B m)) where
  f := fun Φ => sumF Φ Φ
  add := fun _ _ x => by
    cases x with
    | inl _ => rfl
    | inr _ => rfl
  neg := fun _ x => by
    cases x with
    | inl _ => rfl
    | inr _ => rfl
  mz := fun _ hΦ => ⟨fun τ hτ => hΦ τ (or_l _ _ hτ), fun τ hτ => hΦ τ (or_r _ _ hτ)⟩
  mb := fun _ hΦ => by
    obtain ⟨θ, hθ⟩ := hΦ
    exact ⟨⟨θ, fun τ hτ => hθ τ (or_l _ _ hτ)⟩, ⟨θ, fun τ hτ => hθ τ (or_r _ _ hτ)⟩⟩

/-- difference H(A) ⊕ H(B) → H(A ∩ B). -/
def dif (A B : List Nat → Bool) (m : Nat) :
    FiveLemF.Hom (sqProd (coc K A m) (coc K B m)) (coc K (inter A B) m) where
  f := fun a σ => K.add (a (Sum.inl σ)) (K.neg (a (Sum.inr σ)))
  add := fun a b σ => by
    show K.add (K.add (a (Sum.inl σ)) (b (Sum.inl σ))) (K.neg (K.add (a (Sum.inr σ)) (b (Sum.inr σ))))
      = K.add (K.add (a (Sum.inl σ)) (K.neg (a (Sum.inr σ)))) (K.add (b (Sum.inl σ)) (K.neg (b (Sum.inr σ))))
    lib_ring
  neg := fun a σ => by
    show K.add (K.neg (a (Sum.inl σ))) (K.neg (K.neg (a (Sum.inr σ))))
      = K.neg (K.add (a (Sum.inl σ)) (K.neg (a (Sum.inr σ))))
    lib_ring
  mz := fun a ha τ hτ => by
    rw [cob_sub K (m + 1) (fun σ => a (Sum.inl σ)) (fun σ => a (Sum.inr σ)) τ, ha.1 τ (and_l' _ _ hτ),
      ha.2 τ (and_r' _ _ hτ)]
    lib_ring
  mb := fun a ha => by
    obtain ⟨θ, hθ⟩ := ha.1
    obtain ⟨θ', hθ'⟩ := ha.2
    exact ⟨fun σ => K.add (θ σ) (K.neg (θ' σ)), fun τ hτ => by
      rw [cob_sub K m θ θ' τ, ← hθ τ (and_l' _ _ hτ), ← hθ' τ (and_r' _ _ hτ)]⟩

/-- connecting map H^(m+1)(A ∩ B) → H^(m+2)(A ∪ B). -/
def cnt (A B : List Nat → Bool) (hA : Closed A) (hB : Closed B) (m : Nat) :
    FiveLemF.Hom (coc K (inter A B) m) (coc K (union A B) (m + 1)) where
  f := fun χ => conn K A B (m + 1) χ
  add := fun a b τ => by
    show cond (A τ) (cob K (m + 1) (ext0 K (inter A B) (fun d => K.add (a d) (b d))) τ) K.zero
      = K.add (cond (A τ) (cob K (m + 1) (ext0 K (inter A B) a) τ) K.zero)
          (cond (A τ) (cob K (m + 1) (ext0 K (inter A B) b) τ) K.zero)
    cases A τ with
    | true =>
      show cob K (m + 1) (ext0 K (inter A B) (fun d => K.add (a d) (b d))) τ
        = K.add (cob K (m + 1) (ext0 K (inter A B) a) τ) (cob K (m + 1) (ext0 K (inter A B) b) τ)
      rw [← cob_add K (m + 1) (ext0 K (inter A B) a) (ext0 K (inter A B) b) τ]
      apply cob_on K (m + 1)
      intro i
      show cond (inter A B (del τ i)) (K.add (a (del τ i)) (b (del τ i))) K.zero
        = K.add (cond (inter A B (del τ i)) (a (del τ i)) K.zero) (cond (inter A B (del τ i)) (b (del τ i)) K.zero)
      cases inter A B (del τ i) with
      | true => rfl
      | false =>
        show K.zero = K.add K.zero K.zero
        lib_ring
    | false =>
      show K.zero = K.add K.zero K.zero
      lib_ring
  neg := fun a τ => by
    show cond (A τ) (cob K (m + 1) (ext0 K (inter A B) (fun d => K.neg (a d))) τ) K.zero
      = K.neg (cond (A τ) (cob K (m + 1) (ext0 K (inter A B) a) τ) K.zero)
    cases A τ with
    | true =>
      show cob K (m + 1) (ext0 K (inter A B) (fun d => K.neg (a d))) τ = K.neg (cob K (m + 1) (ext0 K (inter A B) a) τ)
      rw [← cob_neg K (m + 1) (ext0 K (inter A B) a) τ]
      apply cob_on K (m + 1)
      intro i
      show cond (inter A B (del τ i)) (K.neg (a (del τ i))) K.zero = K.neg (cond (inter A B (del τ i)) (a (del τ i)) K.zero)
      cases inter A B (del τ i) with
      | true => rfl
      | false =>
        show K.zero = K.neg K.zero
        lib_ring
    | false =>
      show K.zero = K.neg K.zero
      lib_ring
  mz := fun χ hχ => conn_cocycle K A B hA hB (m + 1) χ hχ
  mb := fun χ hχ => by
    obtain ⟨θ, hθ⟩ := hχ
    exact conn_bd K A B hA hB m χ θ hθ

/-- **exactness at H(A) ⊕ H(B).** -/
theorem ex_dif (A B : List Nat → Bool) (hA : Closed A) (hB : Closed B) (m : Nat) :
    FiveLemF.Exact (res K A B m) (dif K A B m) where
  comp := fun x _ => ⟨fun _ => K.zero, fun τ _ => by
    show K.add (x τ) (K.neg (x τ)) = cob K m (fun _ => K.zero) τ
    rw [cob_zero K m τ]
    lib_ring⟩
  ker := fun a ha hd => by
    obtain ⟨χ, hχ⟩ := hd
    obtain ⟨Φ, hΦ, hΦA, χ', hΦB⟩ := mv_exact K A B hA hB m (fun σ => a (Sum.inl σ)) (fun σ => a (Sum.inr σ)) χ
      ha.1 ha.2 (fun σ ha' hb' => sub_eq K _ _ _ (hχ σ (and_tt' _ _ ha' hb')))
    refine ⟨Φ, hΦ, ⟨fun _ => K.zero, fun τ hτ => ?_⟩, ⟨fun σ => K.neg (χ' σ), fun τ hτ => ?_⟩⟩
    · show K.add (a (Sum.inl τ)) (K.neg (Φ τ)) = cob K m (fun _ => K.zero) τ
      rw [cob_zero K m τ, hΦA τ hτ]
      show K.add (a (Sum.inl τ)) (K.neg (a (Sum.inl τ))) = K.zero
      lib_ring
    · show K.add (a (Sum.inr τ)) (K.neg (Φ τ)) = cob K m (fun σ => K.neg (χ' σ)) τ
      rw [cob_neg K m χ' τ, hΦB τ hτ]
      show K.add (a (Sum.inr τ)) (K.neg (K.add (a (Sum.inr τ)) (cob K m χ' τ))) = K.neg (cob K m χ' τ)
      lib_ring

/-- **exactness at H(A ∩ B).** -/
theorem ex_cnt (A B : List Nat → Bool) (hA : Closed A) (hB : Closed B) (m : Nat) :
    FiveLemF.Exact (dif K A B m) (cnt K A B hA hB m) where
  comp := fun a ha => conn_exact K A B hA hB (m + 1) (fun σ => a (Sum.inl σ)) (fun σ => a (Sum.inr σ)) ha.1 ha.2
  ker := fun χ hχ hc => by
    obtain ⟨Θ, hΘ⟩ := hc
    obtain ⟨φ, ψ, hφ, hψ, hd⟩ := mv_ker K A B hA hB (m + 1) χ Θ hχ hΘ
    refine ⟨sumF φ ψ, ⟨hφ, hψ⟩, ⟨fun _ => K.zero, fun τ hτ => ?_⟩⟩
    show K.add (χ τ) (K.neg (K.add (φ τ) (K.neg (ψ τ)))) = cob K m (fun _ => K.zero) τ
    rw [cob_zero K m τ, hd τ (and_l' _ _ hτ) (and_r' _ _ hτ)]
    lib_ring

/-- **exactness at H(A ∪ B) in the next degree.** -/
theorem ex_res (A B : List Nat → Bool) (hA : Closed A) (hB : Closed B) (m : Nat) :
    FiveLemF.Exact (cnt K A B hA hB m) (res K A B (m + 1)) where
  comp := fun χ hχ => ⟨⟨ext0 K (inter A B) χ, fun τ hτ => conn_res_A K A B (m + 1) χ τ hτ⟩,
    ⟨fun _ => K.zero, fun τ hτ => by
      show conn K A B (m + 1) χ τ = cob K (m + 1) (fun _ => K.zero) τ
      rw [cob_zero K (m + 1) τ]
      exact conn_res_B K A B hA hB (m + 1) χ hχ τ hτ⟩⟩
  ker := fun ω _ hb => by
    obtain ⟨α, hα⟩ := hb.1
    obtain ⟨β, hβ⟩ := hb.2
    obtain ⟨χ, Θ, hχ, hω⟩ := mv_union K A B hA hB (m + 1) ω α β hα hβ
    refine ⟨χ, hχ, ⟨Θ, fun τ hτ => ?_⟩⟩
    show K.add (ω τ) (K.neg (conn K A B (m + 1) χ τ)) = cob K (m + 1) Θ τ
    rw [hω τ hτ]
    lib_ring

/-- **the Mayer–Vietoris step of Poincaré duality on cochains**: maps from the Mayer–Vietoris row of A, B to an
exact row, commuting up to coboundaries and isomorphisms on classes for A ∩ B, A, B in degrees m+1, m+2 (mono only
in the last place), give an isomorphism on classes for A ∪ B in degree m+2. -/
theorem mv_five (A B : List Nat → Bool) (hA : Closed A) (hB : Closed B) (m : Nat)
    {E1 E2 E3 E4 E5 : Type} {T1 : FiveLemF.SQ K E1} {T2 : FiveLemF.SQ K E2} {T3 : FiveLemF.SQ K E3}
    {T4 : FiveLemF.SQ K E4} {T5 : FiveLemF.SQ K E5}
    (b1 : FiveLemF.Hom T1 T2) (b2 : FiveLemF.Hom T2 T3) (b3 : FiveLemF.Hom T3 T4) (b4 : FiveLemF.Hom T4 T5)
    (eB2 : FiveLemF.Exact b1 b2) (eB3 : FiveLemF.Exact b2 b3) (eB4 : FiveLemF.Exact b3 b4)
    (f1 : FiveLemF.Hom (sqProd (coc K A m) (coc K B m)) T1) (f2 : FiveLemF.Hom (coc K (inter A B) m) T2)
    (f3 : FiveLemF.Hom (coc K (union A B) (m + 1)) T3)
    (f4 : FiveLemF.Hom (sqProd (coc K A (m + 1)) (coc K B (m + 1))) T4)
    (f5 : FiveLemF.Hom (coc K (inter A B) (m + 1)) T5)
    (s1 : FiveLemF.Comm (dif K A B m) f1 f2 b1) (s2 : FiveLemF.Comm (cnt K A B hA hB m) f2 f3 b2)
    (s3 : FiveLemF.Comm (res K A B (m + 1)) f3 f4 b3) (s4 : FiveLemF.Comm (dif K A B (m + 1)) f4 f5 b4)
    (h1 : FiveLemF.Epi f1) (h2 : FiveLemF.Mono f2 ∧ FiveLemF.Epi f2) (h4 : FiveLemF.Mono f4 ∧ FiveLemF.Epi f4)
    (h5 : FiveLemF.Mono f5) : FiveLemF.Mono f3 ∧ FiveLemF.Epi f3 :=
  five_iso (dif K A B m) (cnt K A B hA hB m) (res K A B (m + 1)) (dif K A B (m + 1)) b1 b2 b3 b4 f1 f2 f3 f4 f5
    (ex_cnt K A B hA hB m) (ex_res K A B hA hB m) (ex_dif K A B hA hB (m + 1)) eB2 eB3 eB4 s1 s2 s3 s4 h1 h2 h4 h5

end

end MVRow

#print axioms MVRow.coc
#print axioms MVRow.sub_eq
#print axioms MVRow.conn_on
#print axioms MVRow.conn_bd
#print axioms MVRow.res
#print axioms MVRow.dif
#print axioms MVRow.cnt
#print axioms MVRow.ex_dif
#print axioms MVRow.ex_cnt
#print axioms MVRow.ex_res
#print axioms MVRow.mv_five
