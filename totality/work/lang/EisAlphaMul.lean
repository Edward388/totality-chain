/-
  lang/EisAlphaMul — T49 (general ℓ): **the global symbol is multiplicative in α**, so Eisenstein's reciprocity
  for primary prime elements of norm p (lang/EisAlphaK1) extends to their products:
    G_sym_mul    G(φ_u(αβ)^M) = G(φ_u(α)^M)·G(φ_u(β)^M)
    prodV        Π of a list of group-ring elements
    G_sym_rec    if each G(φ_u(α_i)^M) = (u^(k_i))^(ℓ−1) then G(φ_u(Π α_i)^M) = (u^(Σ k_i))^(ℓ−1)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.SymB1
import lib.RingTac
import lib.Semi

namespace EisAlphaMul

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

variable {R : Type} (K : CRing R) (n : Nat) (gl : Zp (n + 1)) (hgl : OrdMul.Ord (ring (n + 1)) gl (n + 1))

include hgl in
/-- **G(φ_u(αβ)^M) = G(φ_u(α)^M)·G(φ_u(β)^M)**. -/
theorem G_sym_mul (α β : V Int (n + 1 + 1)) (M : Nat) :
    SymG.G K n gl (pw (CycRing.cyc K (n + 1))
        (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) ((gring LibInt.intR (n + 1)).mul α β)) M)
      = (CycRing.cyc K (n + 1)).mul
          (SymG.G K n gl (pw (CycRing.cyc K (n + 1)) (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) α) M))
          (SymG.G K n gl (pw (CycRing.cyc K (n + 1)) (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) β) M)) := by
  rw [CycEis.phz_mul (CycRing.cyc K (n + 1)) (n + 1) _ (CycUnit.u_ell K (n + 1)), Frobenius.pw_mul, SymG.G_mul K n gl hgl.1]

/-- Π of a list of group-ring elements. -/
def prodV : List (V Int (n + 1 + 1)) → V Int (n + 1 + 1)
  | [] => (gring LibInt.intR (n + 1)).one
  | a :: as => (gring LibInt.intR (n + 1)).mul a (prodV as)

include hgl in
/-- **G(φ_u(Π α_i)^M) = Π_i G(φ_u(α_i)^M)** (as a fold). -/
theorem G_sym_rec (M : Nat) (k : V Int (n + 1 + 1) → Nat) : ∀ αs : List (V Int (n + 1 + 1)),
    (∀ a, a ∈ αs → SymG.G K n gl (pw (CycRing.cyc K (n + 1)) (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) a) M)
      = pw (CycRing.cyc K (n + 1)) (pw (CycRing.cyc K (n + 1)) (CycUnit.u K (n + 1)) (k a)) (n + 1)) →
    SymG.G K n gl (pw (CycRing.cyc K (n + 1)) (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) (prodV n αs)) M)
      = pw (CycRing.cyc K (n + 1)) (pw (CycRing.cyc K (n + 1)) (CycUnit.u K (n + 1)) ((αs.map k).foldr (· + ·) 0)) (n + 1)
  | [], _ => by
    show SymG.G K n gl (pw (CycRing.cyc K (n + 1)) (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1))
        (gring LibInt.intR (n + 1)).one) M) = pw (CycRing.cyc K (n + 1)) (CycRing.cyc K (n + 1)).one (n + 1)
    rw [CycEis.phz_one, SymG.one_pw, SymG.one_pw]
    exact SymB1.G_one K n gl hgl
  | a :: as, h => by
    show SymG.G K n gl (pw (CycRing.cyc K (n + 1))
        (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) ((gring LibInt.intR (n + 1)).mul a (prodV n as))) M)
      = pw (CycRing.cyc K (n + 1)) (pw (CycRing.cyc K (n + 1)) (CycUnit.u K (n + 1)) (k a + (as.map k).foldr (· + ·) 0)) (n + 1)
    rw [G_sym_mul K n gl hgl, h a (List.Mem.head _), G_sym_rec M k as (fun b hb => h b (List.Mem.tail _ hb))]
    rw [SymG.pw_add (CycRing.cyc K (n + 1)) (CycUnit.u K (n + 1)) (k a) ((as.map k).foldr (· + ·) 0),
      Frobenius.pw_mul (CycRing.cyc K (n + 1)) (pw (CycRing.cyc K (n + 1)) (CycUnit.u K (n + 1)) (k a))
        (pw (CycRing.cyc K (n + 1)) (CycUnit.u K (n + 1)) ((as.map k).foldr (· + ·) 0)) (n + 1)]

end EisAlphaMul

#print axioms EisAlphaMul.G_sym_mul
#print axioms EisAlphaMul.G_sym_rec
