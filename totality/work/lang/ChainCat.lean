/-
  lang/ChainCat — chains of linear factors of several blocks, joined into one chain for the product
  (LGL P2d-0, T4, the roots of the shifted norm). Over a commutative ring with a zero test let, for k < n,
  Q_(k,0) = X_k, Q_(k,j) = (x − β_(k,j)) Q_(k,j+1) (j ≤ d) and Q_(k,d+1) = 1 (coefficientwise). Then
      R_a = Q_(k,j) · X_(k+1) ⋯ X_(n−1)   for a = (d+1)k + j   (flatQ)
  is a chain for the roots flat β (lang/Flatten) of the product X_0 ⋯ X_(n−1):
      R_a = (x − flat β a) R_(a+1)  (a < (d+1)n),   R_((d+1)n) = 1,   R_0 = X_0 ⋯ X_(n−1).          (flat_chain)
    lin_mul2, lin_mulR, lin_congr, flatQ, flat_chain
  Lean 4 core plus lang/Flatten; proofs by hand, no axioms.
-/
import lang.Flatten

namespace ChainCat

open DetChain
open Found.Mot57 (Ext ext_refl ext_symm ext_trans)
open Found.Mot58 (addR scal mulR add_congr scal_congr cons_congr mul_congr_l mul_congr_r)
open Found.Mot59 (one_mul mul_assoc')
open Found.Mot60 (ZTest PolT mk polRing ext_mk)
open LinFacM (lin)
open NormProd (prodT)
open MonicD (dsum)
open Flatten (cat cat_lt cat_ge le_ex add_lt_cancel flat)

section
variable {R : Type} (K : CRing R)

/-- (x − r) q as the product [−r, 1] · q. -/
theorem lin_mul2 (r : R) (q : List R) : Ext K (lin K r q) (mulR K [K.neg r, K.one] q) :=
  ext_trans K _ _ _ (Found.Mot60.comm_add K _ _)
    (add_congr K _ _ _ _ (ext_refl K _) (cons_congr K _ _ _ _ rfl (ext_symm K _ _ (one_mul K q))))

/-- (x − r)(q P) = ((x − r) q) P. -/
theorem lin_mulR (r : R) (q P : List R) : Ext K (lin K r (mulR K q P)) (mulR K (lin K r q) P) :=
  ext_trans K _ _ _ (lin_mul2 K r (mulR K q P))
    (ext_trans K _ _ _ (ext_symm K _ _ (mul_assoc' K q P [K.neg r, K.one]))
      (mul_congr_l K P _ _ (ext_symm K _ _ (lin_mul2 K r q))))

theorem lin_congr (r : R) (q q' : List R) (h : Ext K q q') : Ext K (lin K r q) (lin K r q') :=
  add_congr K _ _ _ _ (cons_congr K _ _ _ _ rfl h) (scal_congr K _ _ _ _ rfl h)

variable (Z : ZTest K)

/-- the joined chain. -/
def flatQ (d : Nat) : Nat → (Nat → Nat → List R) → (Nat → PolT K Z) → Nat → List R
  | 0, _, _, _ => [K.one]
  | n + 1, Q, X, a => cat (fun j => mulR K (Q 0 j) (prodT (polRing K Z) n (fun k => X (k + 1))).1)
      (flatQ d n (fun k => Q (k + 1)) (fun k => X (k + 1))) (d + 1) a

/-- **the joined chain is a chain for the product.** -/
theorem flat_chain (d : Nat) : ∀ (n : Nat) (β : Nat → Nat → R) (Q : Nat → Nat → List R) (X : Nat → PolT K Z),
    (∀ k, k < n → ∀ j, j < d + 1 → Ext K (lin K (β k j) (Q k (j + 1))) (Q k j)) →
    (∀ k, k < n → Ext K (Q k (d + 1)) [K.one]) →
    (∀ k, k < n → Ext K (Q k 0) (X k).1) →
    (∀ a, a < dsum (d + 1) n →
      Ext K (lin K (flat β (d + 1) n a) (flatQ K Z d n Q X (a + 1))) (flatQ K Z d n Q X a))
    ∧ Ext K (flatQ K Z d n Q X (dsum (d + 1) n)) [K.one]
    ∧ Ext K (flatQ K Z d n Q X 0) (prodT (polRing K Z) n X).1
  | 0, _, _, _, _, _, _ =>
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), ext_refl K _, ext_symm K _ _ (ext_mk K Z [K.one])⟩
  | n + 1, β, Q, X, hc, he, h0 => by
    have ih := flat_chain d n (fun k => β (k + 1)) (fun k => Q (k + 1)) (fun k => X (k + 1))
      (fun k hk => hc (k + 1) (Nat.succ_lt_succ hk)) (fun k hk => he (k + 1) (Nat.succ_lt_succ hk))
      (fun k hk => h0 (k + 1) (Nat.succ_lt_succ hk))
    have hn : 0 < n + 1 := Nat.zero_lt_succ n
    refine ⟨fun a ha => ?_, ?_, ?_⟩
    · cases Nat.lt_or_ge a (d + 1) with
      | inl hl =>
        have eb : flat β (d + 1) (n + 1) a = β 0 a := cat_lt (d + 1) (β 0) _ a hl
        have ea : flatQ K Z d (n + 1) Q X a
            = mulR K (Q 0 a) (prodT (polRing K Z) n (fun k => X (k + 1))).1 := cat_lt (d + 1) _ _ a hl
        rw [eb, ea]
        cases Nat.lt_or_ge a d with
        | inl hl2 =>
          have ea1 : flatQ K Z d (n + 1) Q X (a + 1)
              = mulR K (Q 0 (a + 1)) (prodT (polRing K Z) n (fun k => X (k + 1))).1 :=
            cat_lt (d + 1) _ _ (a + 1) (Nat.succ_lt_succ hl2)
          rw [ea1]
          exact ext_trans K _ _ _ (lin_mulR K _ _ _) (mul_congr_l K _ _ _ (hc 0 hn a hl))
        | inr hg =>
          cases le_ex d a hg with
          | intro a' ha' =>
            cases a' with
            | succ a'' =>
              have hx : d + (a'' + 1) < d + 1 := by
                rw [← ha']
                exact hl
              exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right d a''))
                (Nat.le_of_succ_le_succ hx)) (Nat.lt_irrefl d)
            | zero =>
              have had : d = a := ha'.symm
              subst had
              have ea1 : flatQ K Z d (n + 1) Q X (d + 1) = flatQ K Z d n (fun k => Q (k + 1))
                  (fun k => X (k + 1)) 0 := cat_ge (d + 1) _ _ 0
              rw [ea1]
              exact ext_trans K _ _ _ (lin_congr K _ _ _ (ih.2.2))
                (ext_trans K _ _ _ (lin_congr K _ _ _ (ext_symm K _ _ (one_mul K _)))
                  (ext_trans K _ _ _ (lin_congr K _ _ _ (mul_congr_l K _ _ _ (ext_symm K _ _ (he 0 hn))))
                    (ext_trans K _ _ _ (lin_mulR K _ _ _) (mul_congr_l K _ _ _ (hc 0 hn d hl)))))
      | inr hg =>
        cases le_ex (d + 1) a hg with
        | intro a' ha' =>
          subst ha'
          have hlt : a' < dsum (d + 1) n := add_lt_cancel (d + 1) a' (dsum (d + 1) n) ha
          have eb : flat β (d + 1) (n + 1) (d + 1 + a') = flat (fun k => β (k + 1)) (d + 1) n a' :=
            cat_ge (d + 1) (β 0) _ a'
          have ea : flatQ K Z d (n + 1) Q X (d + 1 + a')
              = flatQ K Z d n (fun k => Q (k + 1)) (fun k => X (k + 1)) a' := cat_ge (d + 1) _ _ a'
          have ea1 : flatQ K Z d (n + 1) Q X (d + 1 + a' + 1)
              = flatQ K Z d n (fun k => Q (k + 1)) (fun k => X (k + 1)) (a' + 1) := cat_ge (d + 1) _ _ (a' + 1)
          rw [eb, ea, ea1]
          exact ih.1 a' hlt
    · have e : flatQ K Z d (n + 1) Q X (dsum (d + 1) (n + 1))
          = flatQ K Z d n (fun k => Q (k + 1)) (fun k => X (k + 1)) (dsum (d + 1) n) :=
        cat_ge (d + 1) _ _ (dsum (d + 1) n)
      rw [e]
      exact ih.2.1
    · show Ext K (mulR K (Q 0 0) (prodT (polRing K Z) n (fun k => X (k + 1))).1)
        (mk K Z (mulR K (X 0).1 (prodT (polRing K Z) n (fun k => X (k + 1))).1)).1
      exact ext_trans K _ _ _ (mul_congr_l K _ _ _ (h0 0 hn)) (ext_symm K _ _ (ext_mk K Z _))
end

end ChainCat

#print axioms ChainCat.lin_mul2
#print axioms ChainCat.lin_mulR
#print axioms ChainCat.lin_congr
#print axioms ChainCat.flatQ
#print axioms ChainCat.flat_chain
