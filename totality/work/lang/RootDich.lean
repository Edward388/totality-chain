/-
  lang/RootDich — at an approximate root s of H = G b + M e′ one of G(s), b(s) is ℓ-adically small (LGL P2d-0, T4,
  K7c, MG9d-3c-2, toward the roots of the layer polynomial in Tower.galois). In the layer ℤ[y]/(G0) of
  lang/TDichL (G0 = φ^(e′+1) + ℓ F, Dedekind's condition), let x = G(s), β = b(s) with
      x β + ℓ^(M+c) e = ℓ^(M+a) h                                   (H(s) small, M_n = ℓ^(M+c))
  and K + L = M, M + s′ = N + 1. Then
      x = ℓ^K w + ℓ^(N+1) y    or    β = ℓ^L w + ℓ^(N+1) y                                       (root_dich)
  (x β = ℓ^M (ℓ^a h − ℓ^c e) by prod_eq; TDichL.dich_layer; t^((e′+1)K) w = ℓ^K (F′^K w) by TDich.pow_t_l with
  t^(e′+1) = ℓ (−F), te_neg).
    prod_eq, te_neg, root_dich
  Lean 4 core plus lang/TDichL; proofs by hand (lib_ring), no axioms.
-/
import lang.TDichL
import lib.RingTac

namespace RootDich

open DetChain LibRing
open LibInt (intR)
open Found.Mot60 (mk)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open MonicD (MonicD)

section
variable {R : Type} (K : CRing R)

/-- x β + l^(M+c) e = l^(M+a) h ⇒ x β = l^M (l^a h − l^c e). -/
theorem prod_eq (x β l e h : R) (M a c : Nat)
    (hH : K.add (K.mul x β) (K.mul (pw K l (M + c)) e) = K.mul (pw K l (M + a)) h) :
    K.mul x β = K.mul (pw K l M) (K.add (K.mul (pw K l a) h) (K.neg (K.mul (pw K l c) e))) := by
  have e1 : K.mul x β = K.add (K.add (K.mul x β) (K.mul (pw K l (M + c)) e)) (K.neg (K.mul (pw K l (M + c)) e)) := by
    lib_ring
  rw [e1, hH, TVal.pw_add K l M a, TVal.pw_add K l M c]
  lib_ring

/-- t^e + l F = 0 ⇒ t^e = l (−F). -/
theorem te_neg (t l F : R) (e : Nat) (hG : K.add (pw K t e) (K.mul l F) = K.zero) :
    pw K t e = K.mul l (K.neg F) := by
  calc pw K t e = K.add (K.add (pw K t e) (K.mul l F)) (K.neg (K.mul l F)) := by lib_ring
    _ = K.add K.zero (K.neg (K.mul l F)) := by rw [hG]
    _ = K.mul l (K.neg F) := by lib_ring

end

/-- **at an approximate root of H = G b + M e′, G(s) or b(s) is small.** -/
theorem root_dich (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (g p : List Int)
    (hI : ResField.Irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f))
    (f' : Nat) (hφ : MonicD intR (p ++ [intR.one]) (f' + 1)) (e' : Nat) (hdeg : (e' + 1) * (f' + 1) ≤ g.length)
    (F U V W : QT intR intZT g)
    (hG : (qRing intR intZT g).add
      (pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT (p ++ [intR.one]))) (e' + 1))
      ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) F) = (qRing intR intZT g).zero)
    (hB : (qRing intR intZT g).add ((qRing intR intZT g).mul F U)
      ((qRing intR intZT g).mul (qred intR intZT g (mk intR intZT (p ++ [intR.one]))) V)
      = (qRing intR intZT g).add (qRing intR intZT g).one
        ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) W))
    (N M s a c : Nat) (hs : M + s = N + 1) (K1 L1 : Nat) (hKL : K1 + L1 = M) (x β e h : QT intR intZT g)
    (hH : (qRing intR intZT g).add ((qRing intR intZT g).mul x β)
        ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) (M + c)) e)
      = (qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) (M + a)) h) :
    Or (Exists fun w : QT intR intZT g => Exists fun y : QT intR intZT g =>
        x = (qRing intR intZT g).add
          ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) K1) w)
          ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) (N + 1)) y))
      (Exists fun w : QT intR intZT g => Exists fun y : QT intR intZT g =>
        β = (qRing intR intZT g).add
          ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) L1) w)
          ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) (N + 1)) y)) := by
  have hte := te_neg (qRing intR intZT g) _ _ F (e' + 1) hG
  match TDichL.dich_layer j hpr g p hI f' hφ e' hdeg F U V W hG hB N M s hs K1 L1 hKL x β _
      (prod_eq (qRing intR intZT g) x β _ e h M a c hH) with
  | Or.inl ⟨w, y, hx⟩ =>
    refine Or.inl ⟨(qRing intR intZT g).mul (pw (qRing intR intZT g) ((qRing intR intZT g).neg F) K1) w, y, ?_⟩
    rw [hx, TDich.pow_t_l (qRing intR intZT g) _ _ _ w (e' + 1) K1 hte]
  | Or.inr ⟨w, y, hb⟩ =>
    refine Or.inr ⟨(qRing intR intZT g).mul (pw (qRing intR intZT g) ((qRing intR intZT g).neg F) L1) w, y, ?_⟩
    rw [hb, TDich.pow_t_l (qRing intR intZT g) _ _ _ w (e' + 1) L1 hte]

end RootDich

#print axioms RootDich.prod_eq
#print axioms RootDich.te_neg
#print axioms RootDich.root_dich
