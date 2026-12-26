/-
  lang/SCBEigV — SC_MAP step S11-B5x (strings chosen per vector). lang/SCBAsm.lefB_of_strings and
  lang/SCBSepGen.lefB_of_eig ask for one function w : Nat → H → H giving the eigen-string pieces of every v ∈ H^i.
  Their proofs use w only at the single vector v being inverted, so the pieces may be chosen after v: here the
  hypothesis reads "for every v of degree i there are pieces w_t with ...", which is what the Lefschetz decomposition
  lang/SCBShort.lef_dec_short supplies (an existence statement per v), and no choice function is needed.
    lefB_of_stringsV, lefB_of_eigV
  Lean 4 core plus lang/SCBSepGen; proofs by hand, no axioms.
-/
import lang.SCBSepGen

namespace SCBEigV

open DetChain LibSum SCBDef SCBInv SCBLag SCBSepGen
open SCBEig (others)

section
variable {R : Type} (K : CRing R)

/-- **B(X) from eigenvector decompositions chosen per vector, with separated eigenvalues.** -/
theorem lefB_of_stringsV (C : CorrData R) (hC : AlgClosed (toSemi K) C) (hS : AlgScal (toSemi K) C)
    (hD : DiagAx (toSemi K) C) (hL : LAx (toSemi K) C)
    (G : (Nat → R) → Nat → R) (hG : AlgOp (toSemi K) C G)
    (X : (Nat → R) → Nat → R) (hXa : AlgOp (toSemi K) C X) (hX : Lin1 K X)
    (hstr : ∀ i, i ≤ C.d → Exists fun T : Nat => Exists fun lam : Nat → R => Exists fun l : Nat → List Nat =>
      Exists fun dd : Nat → R => Exists fun c : Nat → R => Exists fun u : Nat → R =>
        (∀ t, t < T → ∀ t', t' < T → t' ≠ t → List.Mem t' (l t)) ∧
        (∀ t, t < T → K.mul (dd t) (prodS K (lam t) lam (l t)) = K.one) ∧
        (∀ t, t < T → K.mul (u t) (c t) = K.one) ∧
        ∀ v, C.Deg i v → Exists fun w : Nat → Nat → R =>
          (∀ t j, X (w t) j = K.mul (lam t) (w t j)) ∧
          (∀ j, v j = sumV K w T j) ∧
          (∀ t j, X (Lpow C (C.d - i) (w t)) j = K.mul (lam t) (Lpow C (C.d - i) (w t) j)) ∧
          (∀ j, Lpow C (C.d - i) v j = sumV K (fun t => Lpow C (C.d - i) (w t)) T j) ∧
          (∀ t, t < T → ∀ k, k < C.n →
            lamPow G (C.d - i) (Lpow C (C.d - i) (w t)) k = K.mul (c t) (w t k))) :
    LefB (toSemi K) C := by
  apply lefB_of_proj (toSemi K) C hC hS hD G hG
  intro i hi
  obtain ⟨T, lam, l, dd, c, u, hl, hd, hu, hv⟩ := hstr i hi
  refine ⟨T, fun t v k => K.mul (dd t) (prodOp K X lam (l t) v k), c, u,
    fun t _ => alg_proj K C hC hS hD X hXa lam (l t) (dd t), hu, fun v hdv => ?_⟩
  obtain ⟨w, hw, hsum, hwL, hsumL, heig⟩ := hv v hdv
  have hp : ∀ t, t < T → ∀ k, K.mul (dd t) (prodOp K X lam (l t) v k) = w t k := fun t ht k =>
    lag_proj K X lam hX w hw T t ht (l t) (hl t ht) (dd t) (hd t ht) v hsum k
  have hpL : ∀ t, t < T → ∀ k, K.mul (dd t) (prodOp K X lam (l t) (Lpow C (C.d - i) v) k) = Lpow C (C.d - i) (w t) k :=
    fun t ht k => lag_proj K X lam hX (fun t => Lpow C (C.d - i) (w t)) hwL T t ht (l t) (hl t ht) (dd t) (hd t ht)
      (Lpow C (C.d - i) v) hsumL k
  have hLr : ∀ t, t < T → ∀ j, j < C.n →
      Lpow C (C.d - i) (fun k => K.mul (dd t) (prodOp K X lam (l t) v k)) j = Lpow C (C.d - i) (w t) j :=
    fun t ht j hj => algOp_resp (toSemi K) C (Lpow C (C.d - i)) (algOp_Lpow (toSemi K) C hC hD hL (C.d - i)) _ _
      (fun k _ => hp t ht k) j hj
  refine ⟨fun k _ => (hsum k).trans (SCBAsm.sumOp_eq K (fun t v k => K.mul (dd t) (prodOp K X lam (l t) v k)) w v k T (fun t ht => hp t ht k)).symm,
    fun t ht j hj => (hpL t ht j).trans (hLr t ht j hj).symm, fun t ht k hk => ?_⟩
  show lamPow G (C.d - i) (Lpow C (C.d - i) (fun k => K.mul (dd t) (prodOp K X lam (l t) v k))) k
    = K.mul (c t) (K.mul (dd t) (prodOp K X lam (l t) v k))
  rw [algOp_resp (toSemi K) C (lamPow G (C.d - i)) (algOp_pow (toSemi K) C hC hD G hG (C.d - i)) _
      (Lpow C (C.d - i) (w t)) (hLr t ht) k hk, heig t ht k hk, hp t ht k]

/-- **B(X) from per-vector eigen-strings of X with eigenvalues μ_t whose differences are invertible.** -/
theorem lefB_of_eigV (C : CorrData R) (hC : AlgClosed (toSemi K) C) (hS : AlgScal (toSemi K) C)
    (hD : DiagAx (toSemi K) C) (hL : LAx (toSemi K) C)
    (G : (Nat → R) → Nat → R) (hG : AlgOp (toSemi K) C G)
    (X : (Nat → R) → Nat → R) (hXa : AlgOp (toSemi K) C X) (hX : Lin1 K X)
    (hstr : ∀ i, i ≤ C.d → Exists fun T : Nat => Exists fun μ : Nat → R => Exists fun dinv : Nat → Nat → R =>
      Exists fun c : Nat → R => Exists fun u : Nat → R =>
        (∀ t t', t ≠ t' → K.mul (dinv t t') (K.add (μ t) (K.neg (μ t'))) = K.one) ∧
        (∀ t, t < T → K.mul (u t) (c t) = K.one) ∧
        ∀ v, C.Deg i v → Exists fun w : Nat → Nat → R =>
          (∀ t j, X (w t) j = K.mul (μ t) (w t j)) ∧
          (∀ j, v j = sumV K w T j) ∧
          (∀ t j, X (Lpow C (C.d - i) (w t)) j = K.mul (μ t) (Lpow C (C.d - i) (w t) j)) ∧
          (∀ j, Lpow C (C.d - i) v j = sumV K (fun t => Lpow C (C.d - i) (w t)) T j) ∧
          (∀ t, t < T → ∀ k, k < C.n →
            lamPow G (C.d - i) (Lpow C (C.d - i) (w t)) k = K.mul (c t) (w t k))) :
    LefB (toSemi K) C :=
  lefB_of_stringsV K C hC hS hD hL G hG X hXa hX (fun i hi =>
    match hstr i hi with
    | ⟨T, μ, dinv, c, u, hd, hu, hv⟩ =>
      ⟨T, μ, fun t => others t T, fun t => prodInvG K dinv t (others t T), c, u,
        fun t _ t' ht' hne => SCBEig.mem_others t T t' ht' hne,
        fun t _ => prodInvG_spec K μ dinv hd t (others t T) (fun t' => SCBEig.others_ne t T t'),
        hu, hv⟩)

end

end SCBEigV

#print axioms SCBEigV.lefB_of_stringsV
#print axioms SCBEigV.lefB_of_eigV
