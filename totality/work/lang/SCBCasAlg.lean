/-
  lang/SCBCasAlg — SC_MAP step S11-B5z: the operator X = Λ L + L Λ of lang/SCBHstr needs no separate hypotheses.
  If L and Λ act like algebraic correspondences, so does X (cas_alg: sums and composites, SCBDef.algOp_add and
  algOp_comp), and if L and Λ are pointwise linear, so is X (cas_lin). Hence B(X) follows from the Lefschetz package
  with Λ algebraic alone (lefB_lef2): the remaining hypotheses are the weight grading, the sl2 commutator, hard
  Lefschetz (L^k bijective) and inverses of the positive integers.
    cas_alg, cas_lin, lefB_lef2
  Lean 4 core plus lang/SCBHstr; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBHstr

namespace SCBCasAlg

open DetChain LibRing LibSum SCBDef SCBInv SCBLag SCBStringR SCBCasStr
open SCBEig (ofN)

section
variable {R : Type} (K : CRing R)

/-- **X = Λ L + L Λ acts like an algebraic correspondence when L and Λ do.** -/
theorem cas_alg (C : CorrData R) (hC : AlgClosed (toSemi K) C) (hLA : LAx (toSemi K) C)
    (G : (Nat → R) → Nat → R) (hG : AlgOp (toSemi K) C G) : AlgOp (toSemi K) C (casX K C.L G) :=
  algOp_add (toSemi K) C hC (fun v => G (C.L v)) (fun v => C.L (G v))
    (algOp_comp (toSemi K) C hC C.L G (algOp_L (toSemi K) C hLA) hG)
    (algOp_comp (toSemi K) C hC G C.L hG (algOp_L (toSemi K) C hLA))

/-- **X = Λ L + L Λ is pointwise linear when L and Λ are.** -/
theorem cas_lin (L G : (Nat → R) → Nat → R) (hL : Lin1 K L) (hG : Lin1 K G) : Lin1 K (casX K L G) := by
  refine ⟨fun v w k => ?_, fun c v k => ?_, fun v w h k => ?_⟩
  · show K.add (G (L (fun j => K.add (v j) (w j))) k) (L (G (fun j => K.add (v j) (w j))) k)
      = K.add (K.add (G (L v) k) (L (G v) k)) (K.add (G (L w) k) (L (G w) k))
    rw [(hG.2.2 _ _ (hL.1 v w) k).trans (hG.1 (L v) (L w) k),
      (hL.2.2 _ _ (hG.1 v w) k).trans (hL.1 (G v) (G w) k)]
    lib_ring
  · show K.add (G (L (fun j => K.mul c (v j))) k) (L (G (fun j => K.mul c (v j))) k)
      = K.mul c (K.add (G (L v) k) (L (G v) k))
    rw [(hG.2.2 _ _ (hL.2.1 c v) k).trans (hG.2.1 c (L v) k),
      (hL.2.2 _ _ (hG.2.1 c v) k).trans (hL.2.1 c (G v) k)]
    lib_ring
  · show K.add (G (L v) k) (L (G v) k) = K.add (G (L w) k) (L (G w) k)
    rw [hG.2.2 _ _ (hL.2.2 v w h) k, hL.2.2 _ _ (hG.2.2 v w h) k]

/-- **B(X) from the Lefschetz package with Λ algebraic** (X = Λ L + L Λ is then algebraic and linear). -/
theorem lefB_lef2 (C : CorrData R) (hC : AlgClosed (toSemi K) C) (hS : AlgScal (toSemi K) C)
    (hD : DiagAx (toSemi K) C) (hLA : LAx (toSemi K) C)
    (G : (Nat → R) → Nat → R) (hG : AlgOp (toSemi K) C G)
    (wt : Nat → Nat) (hbd : ∀ j, wt j ≤ C.d + C.d) (hL : Lin1 K C.L) (hΛ : Lin1 K G)
    (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (C.L v))
    (hΛw : ∀ e (v : Nat → R), HomR K wt (e + 2) v → HomR K wt e (G v))
    (hc : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (C.L (G v) i) (K.neg (G (C.L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K C.d))) (v i))
    (surj : ∀ m k, m + k = C.d → ∀ y : Nat → R, HomR K wt (m + k + k) y →
      Exists fun u : Nat → R => HomR K wt m u ∧ ∀ i, itR C.L k u i = y i)
    (inj : ∀ m k, m + k = C.d → ∀ v : Nat → R, HomR K wt m v → (∀ i, itR C.L k v i = K.zero) → ∀ i, v i = K.zero)
    (hΛ0 : ∀ v : Nat → R, HomR K wt 0 v → ∀ i, G v i = K.zero)
    (hΛ1 : ∀ v : Nat → R, HomR K wt 1 v → ∀ i, G v i = K.zero)
    (hDeg : ∀ i v, C.Deg i v → HomR K wt i v)
    (inv : Nat → R) (hinv : ∀ n, K.mul (inv n) (ofN K (n + 1)) = K.one) :
    LefB (toSemi K) C :=
  SCBHstr.lefB_lef K C hC hS hD hLA G hG (cas_alg K C hC hLA G hG) (cas_lin K C.L G hL hΛ) wt hbd hL hΛ hLw hΛw hc
    surj inj hΛ0 hΛ1 hDeg inv hinv

end

end SCBCasAlg

#print axioms SCBCasAlg.cas_alg
#print axioms SCBCasAlg.cas_lin
#print axioms SCBCasAlg.lefB_lef2
