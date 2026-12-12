/-
  ym/Dup — T45, cycle 53 (Lad2, any finite gauge group): duplicated fields.

  Two independent copies of the gauge field = one field with values in G × G. els2 = all pairs.
    pairs, fstL, sndL      the pair list and the two projections of a pair field
    dup_factor             Σ_{y ∈ fields(G×G)} φ(fst y) ψ(snd y) = (Σ_x φ x)(Σ_x ψ x)
    swapL, dup_swap        Σ_y Φ(swap y) = Σ_y Φ(y)                    (the two copies are exchangeable)
    dup_anti               Φ(swap y) = −Φ(y) for all y  ⇒  Σ_y Φ(y) = 0
  With these, ⟨U_pU_q⟩ − ⟨U_p⟩⟨U_q⟩ = ½ ⟨(U_p − U_p')(U_q − U_q')⟩ in the duplicated system, whose polymers that
  do not connect p and q vanish by antisymmetry (next cycles).

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Vanish

namespace Dup

open YMChain LinkFactor MaskSum MeanZero Signed

variable {R : Type} (K : DetChain.CRing R) {G : Type}

def pairs (els : List G) : List (G × G) := joinL (els.map (fun a => els.map (fun b => (a, b))))

def fstL : List (G × G) → List G := List.map Prod.fst
def sndL : List (G × G) → List G := List.map Prod.snd
def swapL : List (G × G) → List (G × G) := List.map (fun p => (p.2, p.1))

theorem sum_pairs (els : List G) (h : G × G → R) :
    sumK K h (pairs els) = sumK K (fun a => sumK K (fun b => h (a, b)) els) els := by
  unfold pairs
  rw [sumK_join, LinkFactor.sumK_map]
  exact sumK_ext K _ _ (fun a => LinkFactor.sumK_map K h _ _) els

/-- **The two copies are independent.** -/
theorem dup_factor (els : List G) : ∀ (L : Nat) (φ ψ : List G → R),
    sumK K (fun y => K.mul (φ (fstL y)) (ψ (sndL y))) (cfgs (pairs els) L)
      = K.mul (sumK K φ (cfgs els L)) (sumK K ψ (cfgs els L))
  | 0, φ, ψ => by
    show K.add (K.mul (φ []) (ψ [])) K.zero = K.mul (K.add (φ []) K.zero) (K.add (ψ []) K.zero)
    rw [DetChain.add_zero', DetChain.add_zero', DetChain.add_zero']
  | L + 1, φ, ψ => by
    rw [split_cfg, split_cfg, split_cfg, sum_pairs]
    show sumK K (fun a => sumK K (fun b => sumK K (fun c =>
        K.mul (φ (a :: fstL c)) (ψ (b :: sndL c))) (cfgs (pairs els) L)) els) els = _
    rw [sumK_ext K _ _ (fun a => sumK_ext K _ _ (fun b => dup_factor els L (fun c => φ (a :: c)) (fun c => ψ (b :: c))) els),
      sumK_mul]
    exact sumK_ext K _ _ (fun a => (mul_sumK K _ _ _).symm) els

/-- **Exchangeability.** -/
theorem dup_swap (els : List G) : ∀ (L : Nat) (Φ : List (G × G) → R),
    sumK K (fun y => Φ (swapL y)) (cfgs (pairs els) L) = sumK K Φ (cfgs (pairs els) L)
  | 0, Φ => rfl
  | L + 1, Φ => by
    rw [split_cfg, split_cfg, sum_pairs, sum_pairs]
    show sumK K (fun a => sumK K (fun b => sumK K (fun c => Φ ((b, a) :: swapL c)) (cfgs (pairs els) L)) els) els = _
    rw [sumK_ext K _ _ (fun a => sumK_ext K _ _ (fun b => dup_swap els L (fun c => Φ ((b, a) :: c))) els), sumK_swap]

theorem two_zero (O : ORing K) (S : R) (h : K.add S S = K.zero) : S = K.zero := by
  cases O.le_total K.zero S with
  | inl hs =>
    have := O.add_le_add _ _ _ _ (O.le_refl S) hs
    rw [DetChain.add_zero', h] at this
    exact O.le_antisymm _ _ this hs
  | inr hs =>
    have := O.add_le_add _ _ _ _ (O.le_refl S) hs
    rw [DetChain.add_zero', h] at this
    exact O.le_antisymm _ _ hs this

/-- **Antisymmetric observables have zero integral in the duplicated system.** -/
theorem dup_anti (O : ORing K) (els : List G) (L : Nat) (Φ : List (G × G) → R) (h : ∀ y, Φ (swapL y) = K.neg (Φ y)) :
    sumK K Φ (cfgs (pairs els) L) = K.zero := by
  have e := dup_swap K els L Φ
  rw [sumK_ext K _ _ h, WilsonBound.sumK_neg] at e
  refine two_zero K O _ ?_
  calc K.add (sumK K Φ (cfgs (pairs els) L)) (sumK K Φ (cfgs (pairs els) L))
      = K.add (sumK K Φ (cfgs (pairs els) L)) (K.neg (sumK K Φ (cfgs (pairs els) L))) := by rw [e]
    _ = K.zero := K.add_neg _

end Dup

#print axioms Dup.sum_pairs
#print axioms Dup.dup_factor
#print axioms Dup.dup_swap
#print axioms Dup.dup_anti
