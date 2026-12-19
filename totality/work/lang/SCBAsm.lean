/-
  lang/SCBAsm — SC_MAP step S11-B5c (B(X) from a string decomposition): the Lagrange projectors of lang/SCBLag fed
  into lang/SCBInv.lefB_of_proj. Over a commutative ring, let X (for instance Λ L) be algebraic and pointwise
  linear, and suppose that in each degree i ≤ d, with s = d − i, every v ∈ H^i splits as v = Σ_(t<T) w_t(v) into
  eigenvectors X w_t = λ_t w_t whose L^s-images split L^s v the same way (X L^s w_t = λ_t L^s w_t), with
      d_t Π_(s′ ∈ l_t) (λ_t − λ_(s′)) = 1   (l_t containing every other index: separated eigenvalues),
      Λ^s L^s w_t = c_t w_t,   u_t c_t = 1   (lang/SCLamPow on each string).
  Then π_t = d_t Π_(s′ ∈ l_t) (X − λ_(s′)) is algebraic (SCBLag.alg_proj), π_t v = w_t(v) and π_t (L^s v) = L^s w_t(v)
  (SCBLag.lag_proj), so the hypotheses of lefB_of_proj hold and B(X) follows                      (lefB_of_strings).
  Only coordinates below n are compared, through algebraic operators (SCBInv.algOp_resp); no function equalities.
    sumOp_eq, lefB_of_strings
  Lean 4 core plus lang/SCBLag; proofs by hand, no axioms.
-/
import lang.SCBLag

namespace SCBAsm

open DetChain LibSum SCBDef SCBInv SCBLag

section
variable {R : Type} (K : CRing R)

theorem sumOp_eq (f : Nat → (Nat → R) → Nat → R) (g : Nat → Nat → R) (v : Nat → R) (k : Nat) :
    ∀ T, (∀ t, t < T → f t v k = g t k) → sumOp (toSemi K) f T v k = sumV K g T k
  | 0, _ => rfl
  | T + 1, h => by
    show K.add (sumOp (toSemi K) f T v k) (f T v k) = K.add (sumV K g T k) (g T k)
    rw [sumOp_eq f g v k T (fun t ht => h t (Nat.lt_succ_of_lt ht)), h T (Nat.lt_succ_self T)]

/-- **B(X) from a decomposition of each H^i into eigenvectors of an algebraic X with separated eigenvalues.** -/
theorem lefB_of_strings (C : CorrData R) (hC : AlgClosed (toSemi K) C) (hS : AlgScal (toSemi K) C)
    (hD : DiagAx (toSemi K) C) (hL : LAx (toSemi K) C)
    (G : (Nat → R) → Nat → R) (hG : AlgOp (toSemi K) C G)
    (X : (Nat → R) → Nat → R) (hXa : AlgOp (toSemi K) C X) (hX : Lin1 K X)
    (hstr : ∀ i, i ≤ C.d → Exists fun T : Nat => Exists fun lam : Nat → R => Exists fun l : Nat → List Nat =>
      Exists fun dd : Nat → R => Exists fun c : Nat → R => Exists fun u : Nat → R =>
      Exists fun w : Nat → (Nat → R) → Nat → R =>
        (∀ t, t < T → ∀ t', t' < T → t' ≠ t → List.Mem t' (l t)) ∧
        (∀ t, t < T → K.mul (dd t) (prodS K (lam t) lam (l t)) = K.one) ∧
        (∀ t, t < T → K.mul (u t) (c t) = K.one) ∧
        ∀ v, C.Deg i v →
          (∀ t j, X (w t v) j = K.mul (lam t) (w t v j)) ∧
          (∀ j, v j = sumV K (fun t => w t v) T j) ∧
          (∀ t j, X (Lpow C (C.d - i) (w t v)) j = K.mul (lam t) (Lpow C (C.d - i) (w t v) j)) ∧
          (∀ j, Lpow C (C.d - i) v j = sumV K (fun t => Lpow C (C.d - i) (w t v)) T j) ∧
          (∀ t, t < T → ∀ k, k < C.n →
            lamPow G (C.d - i) (Lpow C (C.d - i) (w t v)) k = K.mul (c t) (w t v k))) :
    LefB (toSemi K) C := by
  apply lefB_of_proj (toSemi K) C hC hS hD G hG
  intro i hi
  obtain ⟨T, lam, l, dd, c, u, w, hl, hd, hu, hv⟩ := hstr i hi
  refine ⟨T, fun t v k => K.mul (dd t) (prodOp K X lam (l t) v k), c, u,
    fun t _ => alg_proj K C hC hS hD X hXa lam (l t) (dd t), hu, fun v hdv => ?_⟩
  obtain ⟨hw, hsum, hwL, hsumL, heig⟩ := hv v hdv
  have hp : ∀ t, t < T → ∀ k, K.mul (dd t) (prodOp K X lam (l t) v k) = w t v k := fun t ht k =>
    lag_proj K X lam hX (fun t => w t v) hw T t ht (l t) (hl t ht) (dd t) (hd t ht) v hsum k
  have hpL : ∀ t, t < T → ∀ k, K.mul (dd t) (prodOp K X lam (l t) (Lpow C (C.d - i) v) k) = Lpow C (C.d - i) (w t v) k :=
    fun t ht k => lag_proj K X lam hX (fun t => Lpow C (C.d - i) (w t v)) hwL T t ht (l t) (hl t ht) (dd t) (hd t ht)
      (Lpow C (C.d - i) v) hsumL k
  have hLr : ∀ t, t < T → ∀ j, j < C.n →
      Lpow C (C.d - i) (fun k => K.mul (dd t) (prodOp K X lam (l t) v k)) j = Lpow C (C.d - i) (w t v) j :=
    fun t ht j hj => algOp_resp (toSemi K) C (Lpow C (C.d - i)) (algOp_Lpow (toSemi K) C hC hD hL (C.d - i)) _ _
      (fun k _ => hp t ht k) j hj
  refine ⟨fun k _ => (hsum k).trans (sumOp_eq K (fun t v k => K.mul (dd t) (prodOp K X lam (l t) v k)) (fun t => w t v) v k T (fun t ht => hp t ht k)).symm,
    fun t ht j hj => (hpL t ht j).trans (hLr t ht j hj).symm, fun t ht k hk => ?_⟩
  show lamPow G (C.d - i) (Lpow C (C.d - i) (fun k => K.mul (dd t) (prodOp K X lam (l t) v k))) k
    = K.mul (c t) (K.mul (dd t) (prodOp K X lam (l t) v k))
  rw [algOp_resp (toSemi K) C (lamPow G (C.d - i)) (algOp_pow (toSemi K) C hC hD G hG (C.d - i)) _
      (Lpow C (C.d - i) (w t v)) (hLr t ht) k hk, heig t ht k hk, hp t ht k]

end

end SCBAsm

#print axioms SCBAsm.sumOp_eq
#print axioms SCBAsm.lefB_of_strings
