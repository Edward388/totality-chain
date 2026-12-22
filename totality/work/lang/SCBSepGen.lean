/-
  lang/SCBSepGen — SC_MAP step S11-B5l: lang/SCBSep.lefB_of_lam with arbitrary eigenvalues. lefB_of_lam fixes the
  eigenvalues (t + 1)(t + s) of X; for X = Λ L + L Λ (the natural algebraic choice, which acts by the same scalar
  2t(t + s + 1) + s on w_t = L^t p_t and on L^s w_t) the eigenvalues are different. Here the eigenvalues are any
  μ : Nat → R whose differences have inverses given as a function dinv (hd), the product of these inverses over
  the other indices inverts the Lagrange denominator (prodInvG_spec), and B(X) follows from eigen-string data with
  eigenvalues μ (lefB_of_eig).
    prodInvG, prodInvG_spec, lefB_of_eig
  Lean 4 core plus lang/SCBSep; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBSep
import lib.RingTac

namespace SCBSepGen

open DetChain LibRing LibSum SCBDef SCBInv SCBLag
open SCBEig (others)

section
variable {R : Type} (K : CRing R)

/-- the product of the inverses dinv t t' over a list of indices t'. -/
def prodInvG (dinv : Nat → Nat → R) (t : Nat) : List Nat → R
  | [] => K.one
  | t' :: l => K.mul (dinv t t') (prodInvG dinv t l)

/-- **the product of the inverses inverts the Lagrange denominator Π (μ_t − μ_t').** -/
theorem prodInvG_spec (μ : Nat → R) (dinv : Nat → Nat → R)
    (hd : ∀ t t', t ≠ t' → K.mul (dinv t t') (K.add (μ t) (K.neg (μ t'))) = K.one) (t : Nat) :
    ∀ l : List Nat, (∀ t', List.Mem t' l → t' ≠ t) → K.mul (prodInvG K dinv t l) (prodS K (μ t) μ l) = K.one
  | [], _ => by
    show K.mul K.one K.one = K.one
    lib_ring
  | t' :: l, h => by
    show K.mul (K.mul (dinv t t') (prodInvG K dinv t l)) (K.mul (K.add (μ t) (K.neg (μ t'))) (prodS K (μ t) μ l))
      = K.one
    rw [show K.mul (K.mul (dinv t t') (prodInvG K dinv t l)) (K.mul (K.add (μ t) (K.neg (μ t'))) (prodS K (μ t) μ l))
        = K.mul (K.mul (dinv t t') (K.add (μ t) (K.neg (μ t'))))
          (K.mul (prodInvG K dinv t l) (prodS K (μ t) μ l)) from by lib_ring,
      hd t t' (fun e => h t' (List.Mem.head _) e.symm),
      prodInvG_spec μ dinv hd t l (fun u hu => h u (List.Mem.tail _ hu))]
    lib_ring

/-- **B(X) from eigen-strings of X with eigenvalues μ_t (per degree) whose differences are invertible.** -/
theorem lefB_of_eig (C : CorrData R) (hC : AlgClosed (toSemi K) C) (hS : AlgScal (toSemi K) C)
    (hD : DiagAx (toSemi K) C) (hL : LAx (toSemi K) C)
    (G : (Nat → R) → Nat → R) (hG : AlgOp (toSemi K) C G)
    (X : (Nat → R) → Nat → R) (hXa : AlgOp (toSemi K) C X) (hX : Lin1 K X)
    (hstr : ∀ i, i ≤ C.d → Exists fun T : Nat => Exists fun μ : Nat → R => Exists fun dinv : Nat → Nat → R =>
      Exists fun c : Nat → R => Exists fun u : Nat → R =>
      Exists fun w : Nat → (Nat → R) → Nat → R =>
        (∀ t t', t ≠ t' → K.mul (dinv t t') (K.add (μ t) (K.neg (μ t'))) = K.one) ∧
        (∀ t, t < T → K.mul (u t) (c t) = K.one) ∧
        ∀ v, C.Deg i v →
          (∀ t j, X (w t v) j = K.mul (μ t) (w t v j)) ∧
          (∀ j, v j = sumV K (fun t => w t v) T j) ∧
          (∀ t j, X (Lpow C (C.d - i) (w t v)) j = K.mul (μ t) (Lpow C (C.d - i) (w t v) j)) ∧
          (∀ j, Lpow C (C.d - i) v j = sumV K (fun t => Lpow C (C.d - i) (w t v)) T j) ∧
          (∀ t, t < T → ∀ k, k < C.n →
            lamPow G (C.d - i) (Lpow C (C.d - i) (w t v)) k = K.mul (c t) (w t v k))) :
    LefB (toSemi K) C :=
  SCBAsm.lefB_of_strings K C hC hS hD hL G hG X hXa hX (fun i hi =>
    match hstr i hi with
    | ⟨T, μ, dinv, c, u, w, hd, hu, hv⟩ =>
      ⟨T, μ, fun t => others t T, fun t => prodInvG K dinv t (others t T), c, u, w,
        fun t _ t' ht' hne => SCBEig.mem_others t T t' ht' hne,
        fun t _ => prodInvG_spec K μ dinv hd t (others t T) (fun t' => SCBEig.others_ne t T t'),
        hu, hv⟩)

end

end SCBSepGen

#print axioms SCBSepGen.prodInvG
#print axioms SCBSepGen.prodInvG_spec
#print axioms SCBSepGen.lefB_of_eig
