/-
  lang/SplitXq — a monic polynomial of degree N with N distinct roots is the product of the linear factors
  (LGL P2d-0, T4, Tr23d-3b: the embedding step of the unramified tower). Over a field L without zero divisors,
      P monic of degree N, Ls distinct of length N, P(c) = 0 for c ∈ Ls  ⇒  P = ∏_{c ∈ Ls} (x − c)   (split_all)
  (P − ∏ has fewer than N coefficients after cutting at N and N distinct roots: LibPoly.allZ_of_roots). The case used:
  X^N − X (N = n + 2) is monic of degree N (xq_monic) with value c^N − c (ev_xq); for a finite field listed by
  lang/ElemList with c^N = c (lang/FpFermat) it gives X^N − X = ∏_{c ∈ F} (x − c).
    coef_firstN_lt, coef_firstN_ge, allZ_coef, ge_cases, split_all, coef_rep_eq, coef_rep_gt, coef2, xq, xq_monic, ev_xq
  Lean 4 core plus lang/FrobDiv and lang/FrobOrbit; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobDiv
import lang.FrobOrbit

namespace SplitXq

open DetChain
open LibPoly (ev AllZ Dist)
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR scal coef_add coef_scal)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val)
open ResEuclid (FieldT)
open MonicD (MonicD firstN)
open SplitField (prodLin)

section
variable {T : Type} (L : CRing T)

theorem coef_firstN_lt : ∀ (e : Nat) (p : List T) (i : Nat), i < e → coef L (firstN L p e) i = coef L p i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | e + 1, p, i + 1, h => (coef_firstN_lt e p.tail i (Nat.lt_of_succ_lt_succ h)).trans (MonicD.coef_tail L p i)

theorem coef_firstN_ge : ∀ (e : Nat) (p : List T) (i : Nat), e ≤ i → coef L (firstN L p e) i = L.zero
  | 0, _, _, _ => rfl
  | _ + 1, _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | e + 1, p, i + 1, h => coef_firstN_ge e p.tail i (Nat.le_of_succ_le_succ h)

theorem allZ_coef : ∀ p : List T, AllZ L p → ∀ i, coef L p i = L.zero
  | [], _, _ => rfl
  | _ :: _, h, 0 => h.1
  | _ :: p, h, i + 1 => allZ_coef p h.2 i

theorem ge_cases {N i : Nat} (h : N ≤ i) : i = N ∨ N < i :=
  match h with
  | Nat.le.refl => Or.inl rfl
  | Nat.le.step h' => Or.inr (Nat.lt_succ_of_le h')

/-- **a monic polynomial of degree N with N distinct roots is ∏ (x − c)**. -/
theorem split_all (FL : FieldT L) (hL : NoZD L) (P : List T) (N : Nat) (hP : MonicD L P N) (Ls : List T)
    (hlen : Ls.length = N) (hd : Dist Ls) (hr : ∀ c, c ∈ Ls → ev L P c = L.zero) :
    mk L FL.Z P = prodLin L FL.Z Ls := by
  have hQ := FrobOrbit.prodLin_monic L FL.Z Ls
  rw [hlen] at hQ
  have hDc : ∀ i, coef L (addR L P (scal L (L.neg L.one) (prodLin L FL.Z Ls).1)) i
      = L.add (coef L P i) (L.mul (L.neg L.one) (coef L (prodLin L FL.Z Ls).1 i)) := fun i => by
    rw [coef_add, coef_scal]
  have hhi : ∀ i, N ≤ i → coef L (addR L P (scal L (L.neg L.one) (prodLin L FL.Z Ls).1)) i = L.zero := fun i hi => by
    rw [hDc]
    cases ge_cases hi with
    | inl e =>
      rw [e, hP.1, hQ.1]
      lib_ring
    | inr hlt =>
      rw [hP.2 i hlt, hQ.2 i hlt]
      lib_ring
  have hE : Ext L (addR L P (scal L (L.neg L.one) (prodLin L FL.Z Ls).1))
      (firstN L (addR L P (scal L (L.neg L.one) (prodLin L FL.Z Ls).1)) N) := fun i => by
    cases Nat.lt_or_ge i N with
    | inl hlt => exact (coef_firstN_lt L N _ i hlt).symm
    | inr hge => exact (hhi i hge).trans (coef_firstN_ge L N _ i hge).symm
  have hev : ∀ c, c ∈ Ls → ev L (firstN L (addR L P (scal L (L.neg L.one) (prodLin L FL.Z Ls).1)) N) c = L.zero :=
    fun c hc => by
      rw [← MonicDiv.ev_ext L c _ _ hE, MonicDiv.ev_addR, MonicDiv.ev_scal, hr c hc, FrobOrbit.ev_prod L FL Ls c hc]
      lib_ring
  have hz := LibPoly.allZ_of_roots L hL Ls _ hd
    (Nat.le_of_eq ((MonicD.len_firstN L N _).trans hlen.symm)) hev
  refine (mk_eq L FL.Z P _ (fun i => ?_)).trans (mk_val L FL.Z _)
  have h0 := (hE i).trans (allZ_coef L _ hz i)
  rw [hDc] at h0
  calc coef L P i = L.add (L.add (coef L P i) (L.mul (L.neg L.one) (coef L (prodLin L FL.Z Ls).1 i)))
        (coef L (prodLin L FL.Z Ls).1 i) := by lib_ring
    _ = coef L (prodLin L FL.Z Ls).1 i := by
        rw [h0]
        lib_ring

theorem coef_rep_eq : ∀ k, coef L (List.replicate k L.zero ++ [L.one]) k = L.one
  | 0 => rfl
  | k + 1 => coef_rep_eq k

theorem coef_rep_gt : ∀ k i, k < i → coef L (List.replicate k L.zero ++ [L.one]) i = L.zero
  | 0, 0, h => absurd h (Nat.lt_irrefl _)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | k + 1, i + 1, h => coef_rep_gt k i (Nat.lt_of_succ_lt_succ h)

theorem coef2 (a b : T) : ∀ i, 1 < i → coef L [a, b] i = L.zero
  | 0, h => absurd h (Nat.not_lt_zero _)
  | 1, h => absurd h (Nat.lt_irrefl _)
  | _ + 2, _ => rfl

/-- X^(n+2) − X as a coefficient list. -/
def xq (n : Nat) : List T := addR L (List.replicate (n + 1 + 1) L.zero ++ [L.one]) [L.zero, L.neg L.one]

theorem xq_monic (n : Nat) : MonicD L (xq L n) (n + 1 + 1) := by
  refine And.intro ?_ (fun i hi => ?_)
  · show coef L (addR L (List.replicate (n + 1 + 1) L.zero ++ [L.one]) [L.zero, L.neg L.one]) (n + 1 + 1) = L.one
    rw [coef_add, coef_rep_eq, coef2 L _ _ (n + 1 + 1) (Nat.succ_lt_succ (Nat.zero_lt_succ n))]
    lib_ring
  · show coef L (addR L (List.replicate (n + 1 + 1) L.zero ++ [L.one]) [L.zero, L.neg L.one]) i = L.zero
    rw [coef_add, coef_rep_gt L _ i hi,
      coef2 L _ _ i (Nat.lt_trans (Nat.succ_lt_succ (Nat.zero_lt_succ n)) hi)]
    lib_ring

theorem ev_xq (n : Nat) (c : T) : ev L (xq L n) c = L.add (Frobenius.pw L c (n + 1 + 1)) (L.neg c) := by
  show ev L (addR L (List.replicate (n + 1 + 1) L.zero ++ [L.one]) [L.zero, L.neg L.one]) c = _
  rw [MonicDiv.ev_addR, FixFp.ev_rep]
  show L.add (Frobenius.pw L c (n + 1 + 1)) (L.add L.zero (L.mul c (L.add (L.neg L.one) (L.mul c L.zero)))) = _
  lib_ring

end

end SplitXq

#print axioms SplitXq.coef_firstN_lt
#print axioms SplitXq.coef_firstN_ge
#print axioms SplitXq.allZ_coef
#print axioms SplitXq.ge_cases
#print axioms SplitXq.split_all
#print axioms SplitXq.coef_rep_eq
#print axioms SplitXq.coef_rep_gt
#print axioms SplitXq.coef2
#print axioms SplitXq.xq
#print axioms SplitXq.xq_monic
#print axioms SplitXq.ev_xq
