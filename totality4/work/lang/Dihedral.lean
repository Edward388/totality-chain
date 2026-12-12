/-
  lang/Dihedral — T43, cycle 5 (GL2 over ℚ, CM / dihedral case from GL1 over K).

  G = Gal(L/ℚ), H = Gal(L/K) of index 2 (K imaginary quadratic), σ ∈ G \ H. For a character ψ of H
  (a Hecke character of K, through GL1 over K), the induced representation Ind_H^G ψ has trace
      split p  (Frob_p ∈ H):   ψ(Frob) + ψ(σ Frob σ⁻¹)      = ψ(p) + ψ(p̄)
      inert p  (Frob_p ∉ H):   0
  which is the theta series a(p) of ψ. In the normalisation of FiniteRecChain (Ind = |H| × trace):
    ind_split    x ∈ H  ⇒  ind ψ x = |H| ψ(x) + |H| ψ(σ x σ⁻¹)
    ind_inert    x ∉ H  ⇒  ind ψ x = 0
  Hypotheses: G = H ∪ σH as lists (hsplit), H normal and closed under conjugation, ψ a class
  function on H. Checked first on y² = x³ − x (CM by ℚ(i)): a_p = π + π̄ (π ≡ 1 mod 2+2i) for
  p ≡ 1 (4) and a_p = 0 for p ≡ 3 (4), all p < 400, exactly.

  Lean 4 core only, proofs by hand, no axioms.
-/
import FiniteRecChain

namespace Dihedral

open YMChain FiniteRecChain

variable {R : Type} (Rg : DetChain.CRing R) {G : Type} [DecidableEq G] (K : Grp G)

def conjG (a y : G) : G := K.mul (K.mul a y) (K.inv a)

omit [DecidableEq G] in
theorem sum_const {A : Type} (c : R) (f : A → R) : ∀ l : List A, (∀ a, memL a l → f a = c) →
    sumK Rg f l = Rg.mul (sumK Rg (fun _ => Rg.one) l) c
  | [], _ => (DetChain.zero_mul' Rg c).symm
  | a :: l, h => by
    show Rg.add (f a) (sumK Rg f l) = Rg.mul (Rg.add Rg.one (sumK Rg (fun _ => Rg.one) l)) c
    rw [h a (Or.inl rfl), sum_const c f l (fun b hb => h b (Or.inr hb)), DetChain.right_distrib, Rg.one_mul]

variable (inH : G → Bool)

omit [DecidableEq G] in
/-- **Split primes.** -/
theorem ind_split (els Hl : List G) (σ : G) (ψ : G → R)
    (hsplit : ∀ F : G → R, sumK Rg F els = Rg.add (sumK Rg F Hl) (sumK Rg (fun h => F (K.mul σ h)) Hl))
    (hHl : ∀ h, memL h Hl → inH h = true)
    (hcl : ∀ h y, inH h = true → inH y = true → inH (conjG K h y) = true)
    (hnorm : ∀ y, inH y = true → inH (conjG K σ y) = true)
    (hcls : ∀ h y, inH h = true → inH y = true → ψ (conjG K h y) = ψ y)
    (x : G) (hx : inH x = true) :
    ind Rg K els inH ψ x
      = Rg.add (Rg.mul (sumK Rg (fun _ => Rg.one) Hl) (ψ x))
               (Rg.mul (sumK Rg (fun _ => Rg.one) Hl) (ψ (conjG K σ x))) := by
  unfold ind
  rw [hsplit]
  have e1 : sumK Rg (fun g => ext0 Rg inH ψ (K.mul (K.mul g x) (K.inv g))) Hl
      = Rg.mul (sumK Rg (fun _ => Rg.one) Hl) (ψ x) :=
    sum_const Rg (ψ x) _ Hl (fun h hh => by
      show (if inH (conjG K h x) = true then ψ (conjG K h x) else Rg.zero) = ψ x
      rw [ite_pos' _ _ (hcl h x (hHl h hh) hx)]
      exact hcls h x (hHl h hh) hx)
  have e2 : sumK Rg (fun h => ext0 Rg inH ψ (K.mul (K.mul (K.mul σ h) x) (K.inv (K.mul σ h)))) Hl
      = Rg.mul (sumK Rg (fun _ => Rg.one) Hl) (ψ (conjG K σ x)) :=
    sum_const Rg (ψ (conjG K σ x)) _ Hl (fun h hh => by
      -- (σh) x (σh)⁻¹ = (σ h σ⁻¹) (σ x σ⁻¹) (σ h σ⁻¹)⁻¹
      have hc : K.mul (K.mul (K.mul σ h) x) (K.inv (K.mul σ h)) = conjG K (conjG K σ h) (conjG K σ x) := by
        have cc := conj_conj K (conjG K σ h) σ x
        have e : K.mul (conjG K σ h) σ = K.mul σ h := by
          show K.mul (K.mul (K.mul σ h) (K.inv σ)) σ = K.mul σ h
          rw [K.assoc, K.inv_mul, K.mul_one]
        rw [e] at cc
        exact cc.symm
      show ext0 Rg inH ψ (K.mul (K.mul (K.mul σ h) x) (K.inv (K.mul σ h))) = ψ (conjG K σ x)
      rw [hc]
      have hh' := hnorm h (hHl h hh)
      have hx' := hnorm x hx
      show (if inH (conjG K (conjG K σ h) (conjG K σ x)) = true then ψ (conjG K (conjG K σ h) (conjG K σ x))
        else Rg.zero) = ψ (conjG K σ x)
      rw [ite_pos' _ _ (hcl _ _ hh' hx')]
      exact hcls _ _ hh' hx')
  rw [e1, e2]

omit [DecidableEq G] in
/-- **Inert primes.** -/
theorem ind_inert (els : List G) (ψ : G → R)
    (hout : ∀ g y, inH y = false → inH (conjG K g y) = false) (x : G) (hx : inH x = false) :
    ind Rg K els inH ψ x = Rg.zero := by
  unfold ind
  have : ∀ l : List G, sumK Rg (fun g => ext0 Rg inH ψ (K.mul (K.mul g x) (K.inv g))) l = Rg.zero := by
    intro l
    induction l with
    | nil => rfl
    | cons g l ih =>
      have hf : ¬ inH (conjG K g x) = true := by rw [hout g x hx]; exact Bool.noConfusion
      have hz : ext0 Rg inH ψ (conjG K g x) = Rg.zero := by
        show (if inH (conjG K g x) = true then ψ (conjG K g x) else Rg.zero) = Rg.zero
        rw [ite_neg' _ _ hf]
      show Rg.add (ext0 Rg inH ψ (conjG K g x)) _ = Rg.zero
      rw [hz, ih, Rg.zero_add]
  exact this els

end Dihedral

#print axioms Dihedral.sum_const
#print axioms Dihedral.ind_split
#print axioms Dihedral.ind_inert
