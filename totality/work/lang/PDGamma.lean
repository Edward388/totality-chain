/-
  lang/PDGamma — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris induction): the chains γ_I, γ_I′ on
  C = A ∩ B in one induction step (lang/PDStepC.pd_step_c) taken from γ_A itself. Scaling a chain by c
  (scl) multiplies every pairing by c (ev_scl, cap_scl) and keeps the simplices, hence the supports of the chain
  and of its boundary (supp_scl, bd_scl). With γ_I = sg(p+1) · ∂γ_A and γ_I′ = sg(p+2) · ∂γ_A the pairing
  hypotheses of pd_step_c hold identically, and the support hypotheses reduce to ∂γ_A ⊆ C and ∂∂γ_A ⊆ V
  (pd_step_g).
    scl, ev_scl, cap_scl, supp_scl, supp_left, supp_right, faces_c, bd_scl, deg_b, pd_step_g
  Lean 4 core plus lang/PDStepC, lib/RingTac (lib_ring), lib/Semi (lib_nat); proofs by hand, no axioms.
-/
import lang.PDStepC
import lib.RingTac
import lib.Semi

namespace PDGamma

open DetChain LibRing LibSum SimpCup SimpCob MVGlue MVExact LibSimpCap MVCap FiveLemF PDLoc PDRel PDSplit PDCapRel

section
variable {R : Type} (K : CRing R)

/-- the chain γ with every coefficient multiplied by c. -/
def scl (c : R) : Chn R → Chn R
  | [] => []
  | e :: γ => (e.1, K.mul c e.2) :: scl c γ

/-- **scaling the chain scales the pairing.** -/
theorem ev_scl (c : R) (φ : List Nat → R) : ∀ γ : Chn R, ev K φ (scl K c γ) = K.mul c (ev K φ γ)
  | [] => by show K.zero = K.mul c K.zero; lib_ring
  | e :: γ => by
    show K.add (K.mul (K.mul c e.2) (φ e.1)) (ev K φ (scl K c γ)) = K.mul c (K.add (K.mul e.2 (φ e.1)) (ev K φ γ))
    rw [ev_scl c φ γ]; lib_ring

/-- **the cap product with a scaled chain, paired with ψ.** -/
theorem cap_scl (c : R) (k : Nat) (φ ψ : List Nat → R) (γ : Chn R) :
    ev K ψ (capc K k φ (scl K c γ)) = K.mul c (ev K ψ (capc K k φ γ)) := by
  rw [ev_cap, ev_cap, ev_scl]

theorem supp_scl (X : List Nat → Bool) (c : R) : ∀ γ : Chn R, SuppIn X γ → SuppIn X (scl K c γ)
  | [], _ => trivial
  | _ :: γ, h => ⟨h.1, supp_scl X c γ h.2⟩

end

theorem supp_left {R : Type} (X : List Nat → Bool) : ∀ (γ γ' : Chn R), SuppIn X (γ ++ γ') → SuppIn X γ
  | [], _, _ => trivial
  | e :: γ, γ', h => by
    have h' : SuppIn X (e :: (γ ++ γ')) := h
    exact ⟨h'.1, supp_left X γ γ' h'.2⟩

theorem supp_right {R : Type} (X : List Nat → Bool) : ∀ (γ γ' : Chn R), SuppIn X (γ ++ γ') → SuppIn X γ'
  | [], _, h => h
  | e :: γ, γ', h => by
    have h' : SuppIn X (e :: (γ ++ γ')) := h
    exact supp_right X γ γ' h'.2

section
variable {R : Type} (K : CRing R)

/-- the support of the signed faces does not depend on the coefficient. -/
theorem faces_c (X : List Nat → Bool) (s : List Nat) (c c' : R) : ∀ is : List Nat,
    SuppIn X (is.map (fun i => (del s i, K.mul (sg K i) c))) → SuppIn X (is.map (fun i => (del s i, K.mul (sg K i) c')))
  | [], _ => trivial
  | i :: is, h => by
    have h' : X (del s i) = true ∧ SuppIn X (is.map (fun i => (del s i, K.mul (sg K i) c))) := h
    show X (del s i) = true ∧ SuppIn X (is.map (fun i => (del s i, K.mul (sg K i) c')))
    exact ⟨h'.1, faces_c X s c c' is h'.2⟩

/-- **the boundary of a scaled chain has the support of the boundary.** -/
theorem bd_scl (X : List Nat → Bool) (c : R) (n : Nat) : ∀ γ : Chn R, SuppIn X (bdc K n γ) → SuppIn X (bdc K n (scl K c γ))
  | [], _ => trivial
  | e :: γ, h => by
    have h' : SuppIn X (faces K n e.1 e.2 ++ bdc K n γ) := h
    show SuppIn X (faces K n e.1 (K.mul c e.2) ++ bdc K n (scl K c γ))
    exact supp_app X _ _ (faces_c K X e.1 e.2 (K.mul c e.2) (rng (n + 1)) (supp_left X _ _ h'))
      (bd_scl X c n γ (supp_right X _ _ h'))

theorem deg_b (p q : Nat) : p + 1 + 1 + (q + 1) = p + 1 + (q + 1 + 1) := by lib_nat

/-- **one Mayer–Vietoris step with γ_I = sg(p+1)·∂γ_A and γ_I′ = sg(p+2)·∂γ_A.** -/
theorem pd_step_g (A B V : List Nat → Bool) (cA : Closed A) (cB : Closed B) (cI : Closed (inter A B))
    (cU : Closed (union A B)) (cV : Closed V) (hV : ∀ σ, V σ = true → inter A B σ = true) (p q : Nat)
    (γA γB : Chn R) (hSA : SuppIn A γA) (hSB : SuppIn B γB) (hSU : SuppIn (union A B) (γA ++ γB))
    (hbA : SuppIn (inter A B) (bdc K (p + 1 + 1 + (q + 1 + 1)) γA))
    (hbB : SuppIn (inter A B) (bdc K (p + 1 + 1 + (q + 1 + 1)) γB))
    (hbb : SuppIn V (bdc K (p + 1 + (q + 1 + 1)) (bdc K (p + 1 + 1 + (q + 1 + 1)) γA)))
    (hbU : SuppIn V (bdc K (p + 1 + 1 + (q + 1 + 1)) (γA ++ γB)))
    (h1A : Epi (capR K A (inter A B) cA cI p (q + 1 + 1) γA hSA (PDStep.cvt K _ γA p q hbA)))
    (h1B : Epi (capR K B (inter A B) cB cI p (q + 1 + 1) γB hSB (PDStep.cvt K _ γB p q hbB)))
    (h2 : ∀ hs hb, Mono (capR K (inter A B) V cI cV p (q + 1) (scl K (sg K (p + 1)) (bdc K (p + 1 + 1 + (q + 1 + 1)) γA)) hs hb) ∧
      Epi (capR K (inter A B) V cI cV p (q + 1) (scl K (sg K (p + 1)) (bdc K (p + 1 + 1 + (q + 1 + 1)) γA)) hs hb))
    (h4A : Mono (capR K A (inter A B) cA cI (p + 1) (q + 1) γA hSA hbA) ∧ Epi (capR K A (inter A B) cA cI (p + 1) (q + 1) γA hSA hbA))
    (h4B : Mono (capR K B (inter A B) cB cI (p + 1) (q + 1) γB hSB hbB) ∧ Epi (capR K B (inter A B) cB cI (p + 1) (q + 1) γB hSB hbB))
    (h5 : ∀ hs hb, Mono (capR K (inter A B) V cI cV (p + 1) q (scl K (sg K (p + 1 + 1)) (bdc K (p + 1 + 1 + (q + 1 + 1)) γA)) hs hb)) :
    Mono (capR K (union A B) V cU cV (p + 1) (q + 1) (γA ++ γB) hSU hbU) ∧
      Epi (capR K (union A B) V cU cV (p + 1) (q + 1) (γA ++ γB) hSU hbU) := by
  have hbb' : SuppIn V (bdc K (p + 1 + 1 + (q + 1)) (bdc K (p + 1 + 1 + (q + 1 + 1)) γA)) := by
    rw [deg_b p q]
    exact hbb
  have hSI := supp_scl K (inter A B) (sg K (p + 1)) _ hbA
  have hSI' := supp_scl K (inter A B) (sg K (p + 1 + 1)) _ hbA
  have hbI := bd_scl K V (sg K (p + 1)) _ _ hbb
  have hbI' := bd_scl K V (sg K (p + 1 + 1)) _ _ hbb'
  exact PDStepC.pd_step_c K A B V cA cB cI cU cV hV p q γA γB _ _ hSA hSB hSI hSI' hSU hbA hbB hbI hbI' hbU
    (fun φ ψ => cap_scl K _ (p + 1) φ ψ _) (fun φ ψ => cap_scl K _ (p + 1 + 1) φ ψ _)
    h1A h1B (h2 hSI hbI) h4A h4B (h5 hSI' hbI')

end

end PDGamma

#print axioms PDGamma.scl
#print axioms PDGamma.ev_scl
#print axioms PDGamma.cap_scl
#print axioms PDGamma.supp_scl
#print axioms PDGamma.supp_left
#print axioms PDGamma.supp_right
#print axioms PDGamma.faces_c
#print axioms PDGamma.bd_scl
#print axioms PDGamma.deg_b
#print axioms PDGamma.pd_step_g
