/-
  lang/MVConn — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris induction): the connecting map of the
  Mayer–Vietoris sequence of simplicial cochains. For closed complexes A, B and an n-cochain χ on A ∩ B,
      conn A B n χ = glue A (δ(ext0 χ)) 0      (χ extended by zero off A ∩ B, lang/MVExact.ext0)
  is an (n+1)-cocycle on A ∪ B when χ is a cocycle on A ∩ B (conn_cocycle), and the composite
  H(A) ⊕ H(B) → H(A ∩ B) → H(A ∪ B) vanishes: for cocycles φ on A, ψ on B the connecting cochain of φ − ψ is a
  coboundary on A ∪ B, conn (φ − ψ) = δΘ with Θ = glue A (ext0 (φ − ψ) − φ) (−ψ) (conn_exact).
    cob_zero, cob_neg, cob_sub, conn, conn_cocycle, conn_exact
  Lean 4 core plus lang/MVExact; proofs by hand (lib_ring), no axioms.
-/
import lang.MVExact
import lib.RingTac

namespace MVConn

open DetChain LibRing LibSum SimpCob MVGlue MVExact

section
variable {R : Type} (K : CRing R)

/-- δ0 = 0. -/
theorem cob_zero (n : Nat) (τ : List Nat) : cob K n (fun _ => K.zero) τ = K.zero := by
  show sum (toSemi K) (fun i => K.mul (sg K i) K.zero) (rng (n + 1)) = K.zero
  exact (sum_ext (toSemi K) (fun i => K.mul (sg K i) K.zero) (fun _ => K.zero) (fun i => DetChain.mul_zero K (sg K i)) (rng (n + 1))).trans
    (sum_zero (toSemi K) (rng (n + 1)))

/-- δ(−φ) = −δφ. -/
theorem cob_neg (n : Nat) (φ : List Nat → R) (τ : List Nat) :
    cob K n (fun σ => K.neg (φ σ)) τ = K.neg (cob K n φ τ) := by
  apply DetChain.neg_unique K
  have e := cob_add K n (fun σ => K.neg (φ σ)) φ τ
  rw [← e]
  have e2 : cob K n (fun σ => K.add (K.neg (φ σ)) (φ σ)) τ = cob K n (fun _ => K.zero) τ :=
    cob_on K n _ _ τ (fun i => by
      show K.add (K.neg (φ (del τ i))) (φ (del τ i)) = K.zero
      lib_ring)
  rw [e2]
  exact cob_zero K n τ

/-- δ(φ − ψ) = δφ − δψ. -/
theorem cob_sub (n : Nat) (φ ψ : List Nat → R) (τ : List Nat) :
    cob K n (fun σ => K.add (φ σ) (K.neg (ψ σ))) τ = K.add (cob K n φ τ) (K.neg (cob K n ψ τ)) := by
  rw [cob_add K n φ (fun σ => K.neg (ψ σ)) τ, cob_neg K n ψ τ]

/-- **the connecting cochain.** -/
def conn (A B : List Nat → Bool) (n : Nat) (χ : List Nat → R) : List Nat → R :=
  glue A (cob K n (ext0 K (inter A B) χ)) (fun _ => K.zero)

/-- **the connecting cochain of a cocycle is a cocycle on A ∪ B.** -/
theorem conn_cocycle (A B : List Nat → Bool) (hA : Closed A) (hB : Closed B) (n : Nat) (χ : List Nat → R)
    (hχ : CocOn K (inter A B) n χ) : CocOn K (union A B) (n + 1) (conn K A B n χ) :=
  glue_cocycle K A B hA hB (n + 1) (cob K n (ext0 K (inter A B) χ)) (fun _ => K.zero)
    (fun σ ha hb => by
      rw [cob_ext0 K (inter A B) (inter_closed A B hA hB) n χ σ (and_tt' _ _ ha hb)]
      exact hχ σ (and_tt' _ _ ha hb))
    (fun τ _ => LibSimpCobCob.cob_cob K n _ τ)
    (fun τ _ => cob_zero K (n + 1) τ)

/-- **H(A) ⊕ H(B) → H(A ∩ B) → H(A ∪ B) is zero.** -/
theorem conn_exact (A B : List Nat → Bool) (hA : Closed A) (hB : Closed B) (n : Nat) (φ ψ : List Nat → R)
    (hφ : CocOn K A n φ) (hψ : CocOn K B n ψ) :
    Exists fun Θ : List Nat → R => ∀ τ, union A B τ = true →
      conn K A B n (fun σ => K.add (φ σ) (K.neg (ψ σ))) τ = cob K n Θ τ := by
  have hag : ∀ σ, A σ = true → B σ = true →
      K.add (ext0 K (inter A B) (fun σ => K.add (φ σ) (K.neg (ψ σ))) σ) (K.neg (φ σ)) = K.neg (ψ σ) :=
    fun σ ha hb => by
      rw [ext0_on K (inter A B) _ σ (and_tt' _ _ ha hb)]
      show K.add (K.add (φ σ) (K.neg (ψ σ))) (K.neg (φ σ)) = K.neg (ψ σ)
      lib_ring
  refine ⟨glue A (fun σ => K.add (ext0 K (inter A B) (fun σ => K.add (φ σ) (K.neg (ψ σ))) σ) (K.neg (φ σ)))
    (fun σ => K.neg (ψ σ)), fun τ hτ => ?_⟩
  cases hAt : A τ with
  | true =>
    rw [cob_on K n _ (fun σ => K.add (ext0 K (inter A B) (fun σ => K.add (φ σ) (K.neg (ψ σ))) σ) (K.neg (φ σ))) τ
      (fun i => glue_left A _ _ _ (hA τ i hAt)), cob_sub K n _ φ τ, hφ τ hAt]
    show cond (A τ) _ _ = _
    rw [hAt]
    show cob K n (ext0 K (inter A B) (fun σ => K.add (φ σ) (K.neg (ψ σ)))) τ
      = K.add (cob K n (ext0 K (inter A B) (fun σ => K.add (φ σ) (K.neg (ψ σ)))) τ) (K.neg K.zero)
    lib_ring
  | false =>
    have hBt : B τ = true := by
      have h2 : (A τ || B τ) = true := hτ
      rw [hAt] at h2
      exact h2
    rw [cob_on K n _ (fun σ => K.neg (ψ σ)) τ (fun i => glue_right A B _ _ hag _ (hB τ i hBt)), cob_neg K n ψ τ,
      hψ τ hBt]
    show cond (A τ) _ _ = _
    rw [hAt]
    show K.zero = K.neg K.zero
    lib_ring

end

end MVConn

#print axioms MVConn.cob_zero
#print axioms MVConn.cob_neg
#print axioms MVConn.cob_sub
#print axioms MVConn.conn
#print axioms MVConn.conn_cocycle
#print axioms MVConn.conn_exact
