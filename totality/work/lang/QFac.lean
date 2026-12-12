/-
  lang/QFac — factoring over ℚ without separability, and characteristic 0 in difference form (LGL P2d-0, T4, Tr21c:
  toward the primitive element).
      f ∈ ℚ[x] monic  ⇒  f = H_1 ⋯ H_r, every H_i monic of positive degree and irreducible;      (fac_all_Q)
      P ∈ ℚ[x] monic, φ : ℚ → L a domain, P^φ(γ) = 0  ⇒  some irreducible monic H has H^φ(γ) = 0;  (irr_root_Q)
      in a good field n·1 = n′·1 ⇒ n = n′ (the hypothesis of PrimC.good_c);                       (char0_diff)
      ring maps send n·1 to n·1.                                                                  (nK_map)
    fac_all_Q, irr_root_Q, nK_nat1, char0_diff, nK_map
  Lean 4 core plus lang/IrrProd and lang/PrimC; proofs by hand (lib_ring), no axioms.
-/
import lang.IrrProd
import lang.PrimC

namespace QFac

open DetChain
open LibRat (Q ratR)
open LibPoly (ev)
open Found.Mot55 (RHom)
open Found.Mot60 (ZTest PolT mk polRing mk_val)
open ResEuclid (FieldT)
open RatFieldT (ratFT)
open MonicD (MonicD)
open IrrProd (prodP)
open PrimC (nK)

/-- **complete factorization over ℚ (no separability needed).** -/
theorem fac_all_Q : ∀ (N : Nat) (f : List Q) (n : Nat), n ≤ N → MonicD ratR f n →
    Exists fun Hs : List (PolT ratR ratFT.Z) =>
      (∀ H, H ∈ Hs → Exists fun e : Nat => MonicD ratR H.1 (e + 1) ∧ LibIrrDomain.Irr (polRing ratR ratFT.Z) H) ∧
      mk ratR ratFT.Z f = prodP ratR ratFT.Z Hs
  | _, f, 0, _, hf => Exists.intro [] (And.intro (fun H h => (IrrProd.nil_false H h).elim) (IrrProd.one_of_monic0 ratR ratFT.Z f hf))
  | 0, _, _ + 1, hn, _ => absurd hn (Nat.not_succ_le_zero _)
  | N + 1, f, n + 1, hn, hf => by
    obtain ⟨D, e', hD, hirr, W, hW⟩ := RatGood.fac_Q' f n hf
    have hW' : mk ratR ratFT.Z f = (polRing ratR ratFT.Z).mul (mk ratR ratFT.Z D.1) W := by
      rw [mk_val ratR ratFT.Z D]
      exact hW
    obtain ⟨q', k, hq', hk, hfq⟩ := IrrProd.cofactor_gen ratR ratFT GaussIrr.q10 f D.1 e' hD W (n + 1) hf hW'
    have hkN : k ≤ N := by
      have e1 : k + e' = n := Nat.succ.inj ((FTAChain.nadd_assoc k e' 1).symm.trans hk)
      exact Nat.le_trans (Nat.le_trans (Nat.le_add_right k e') (Nat.le_of_eq e1)) (Nat.le_of_succ_le_succ hn)
    obtain ⟨Hs, hHs, hprod⟩ := fac_all_Q N q' k hkN hq'
    refine ⟨D :: Hs, fun H hH => ?_, ?_⟩
    · cases hH with
      | head => exact ⟨e', hD, hirr⟩
      | tail _ h2 => exact hHs H h2
    · show mk ratR ratFT.Z f = (polRing ratR ratFT.Z).mul D (prodP ratR ratFT.Z Hs)
      rw [hfq, hprod, mk_val ratR ratFT.Z D]

/-- **a root of a monic rational polynomial is a root of an irreducible monic factor.** -/
theorem irr_root_Q {T : Type} (L : CRing T) (φ : RHom ratR L) (h10 : L.one = L.zero → False) (hL : NoZD L)
    (P : List Q) (n : Nat) (hP : MonicD ratR P n) (γ : T) (h : ev L (P.map φ.f) γ = L.zero) :
    Exists fun H : PolT ratR ratFT.Z => Exists fun e : Nat =>
      MonicD ratR H.1 (e + 1) ∧ LibIrrDomain.Irr (polRing ratR ratFT.Z) H ∧ ev L (H.1.map φ.f) γ = L.zero := by
  obtain ⟨Hs, hHs, hprod⟩ := fac_all_Q n P n (Nat.le_refl n) hP
  have e1 : FactorRoot.EV ratR L φ ratFT.Z γ (prodP ratR ratFT.Z Hs) = L.zero := by
    rw [← hprod, FactorRoot.EV_mk]
    exact h
  obtain ⟨H, hH, hr⟩ := IrrProd.root_of_prod ratR L φ ratFT.Z γ h10 hL Hs e1
  obtain ⟨e, hm, hi⟩ := hHs H hH
  exact ⟨H, e, hm, hi, hr⟩

section
variable {S : Type} (K : CRing S)

theorem nK_nat1 : ∀ n, nK K n = DerivCoef.nat1 K n
  | 0 => rfl
  | n + 1 => by
    show K.add (nK K n) K.one = K.add (DerivCoef.nat1 K n) K.one
    rw [nK_nat1 n]

theorem nK_map {T : Type} (L : CRing T) (φ : RHom K L) : ∀ n, φ.f (nK K n) = nK L n
  | 0 => φ.zero
  | n + 1 => by
    show φ.f (K.add (nK K n) K.one) = L.add (nK L n) L.one
    rw [φ.add, nK_map L φ n, φ.one]

/-- **characteristic 0 in difference form.** -/
theorem char0_diff (F : FieldT K) (hc : GoodField.Char0 K F) :
    ∀ n n' : Nat, K.add (nK K n) (K.neg (nK K n')) = K.zero → n = n'
  | 0, 0, _ => rfl
  | n + 1, 0, h => by
    exfalso
    have e : nK K (n + 1) = K.zero := by
      have e2 : nK K (n + 1) = K.add (nK K (n + 1)) (K.neg (nK K 0)) := by
        show nK K (n + 1) = K.add (nK K (n + 1)) (K.neg K.zero)
        lib_ring
      rw [e2, h]
    have h1 := hc n
    rw [← nK_nat1, e, F.Z.zero] at h1
    exact Bool.noConfusion h1
  | 0, n' + 1, h => by
    exfalso
    have e : nK K (n' + 1) = K.zero := by
      have e2 : nK K (n' + 1) = K.neg (K.add (nK K 0) (K.neg (nK K (n' + 1)))) := by
        show nK K (n' + 1) = K.neg (K.add K.zero (K.neg (nK K (n' + 1))))
        lib_ring
      rw [e2, h]
      lib_ring
    have h1 := hc n'
    rw [← nK_nat1, e, F.Z.zero] at h1
    exact Bool.noConfusion h1
  | n + 1, n' + 1, h => by
    have e : K.add (nK K n) (K.neg (nK K n')) = K.zero := by
      have e2 : K.add (nK K n) (K.neg (nK K n')) = K.add (nK K (n + 1)) (K.neg (nK K (n' + 1))) := by
        show _ = K.add (K.add (nK K n) K.one) (K.neg (K.add (nK K n') K.one))
        lib_ring
      rw [e2, h]
    exact congrArg Nat.succ (char0_diff F hc n n' e)

end

end QFac

#print axioms QFac.fac_all_Q
#print axioms QFac.irr_root_Q
#print axioms QFac.nK_nat1
#print axioms QFac.nK_map
#print axioms QFac.char0_diff
