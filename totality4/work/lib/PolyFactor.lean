/-
  lib/PolyFactor.lean — T46 shared library, cycle 13: factor theorem in general degree.

  On lib/Poly (coefficient lists, lowest degree first), over an integral domain K:
    lead p                 leading coefficient (last element of the list, 0 if [])
    lead_quot              if p has at least two coefficients, the leading coefficient of the quotient = that of p
    prodX l x              Π_{r ∈ l} (x − r)
    factor_all             p monic (lead p = 1), |p| = |l| + 1, l distinct roots
                           ⇒ ev p x = Π_{r∈l} (x − r) for all x
    monic_eq_of_roots      two monic polynomials of the same degree with the same (degree-many) distinct roots have equal values
  General form of Vieta3.factor3. Ring computations by lib_ring.

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Poly

namespace LibPolyFactor
open DetChain LibRing LibPoly

variable {R : Type} (K : CRing R)

def lead : List R → R
  | [] => K.zero
  | [c] => c
  | _ :: d :: p => lead (d :: p)

def prodX (x : R) : List R → R
  | [] => K.one
  | r :: l => K.mul (sub K x r) (prodX x l)

theorem lead_quot (a c d : R) : ∀ p : List R, lead K (divLin K a (c :: d :: p)).1 = lead K (d :: p)
  | [] => rfl
  | e :: p => by
    show lead K ((divLin K a (d :: e :: p)).2 :: (divLin K a (d :: e :: p)).1) = lead K (e :: p)
    have ih := lead_quot a d e p
    -- the quotient (d :: e :: p) is nonempty
    have hne : ∃ x q, (divLin K a (d :: e :: p)).1 = x :: q :=
      ⟨(divLin K a (e :: p)).2, (divLin K a (e :: p)).1, rfl⟩
    obtain ⟨x, q, hq⟩ := hne
    rw [hq] at ih ⊢
    exact ih

theorem len_zero_nil {p : List R} (h : p.length = 0) : p = [] := by
  cases p with
  | nil => rfl
  | cons _ _ => exact Nat.noConfusion h

/-- **Factorization.** -/
theorem factor_all (hK : NoZD K) : ∀ (l p : List R), Dist l → p.length = l.length + 1 → lead K p = K.one →
    (∀ r, r ∈ l → ev K p r = K.zero) → ∀ x, ev K p x = prodX K x l
  | [], p, _, hl, hm, _, x => by
    cases p with
    | nil => exact Nat.noConfusion hl
    | cons c p' => cases p' with
      | nil =>
        have : c = K.one := hm
        show K.add c (K.mul x K.zero) = K.one
        rw [this]; lib_ring
      | cons d p'' => exact Nat.noConfusion (Nat.succ.inj hl)
  | a :: l, p, hd, hl, hm, hr, x => by
    cases p with
    | nil => exact Nat.noConfusion hl
    | cons c p' => cases p' with
      | nil => exact Nat.noConfusion (Nat.succ.inj hl)
      | cons d p'' =>
        have ha : ev K (c :: d :: p'') a = K.zero := hr a (.head l)
        rw [factor K a x _ ha]
        show K.mul (sub K x a) _ = K.mul (sub K x a) (prodX K x l)
        rw [factor_all hK l (divLin K a (c :: d :: p'')).1 hd.2
          (by rw [len_quot']; exact Nat.succ.inj hl) (by rw [lead_quot]; exact hm) (fun b hb => by
            have e := factor K a b (c :: d :: p'') ha
            rw [hr b (.tail a hb)] at e
            cases hK _ _ e.symm with
            | inl h0 =>
              have hba : b = a := by
                have : b = K.add (sub K b a) a := by lib_ring
                rw [this, h0, K.zero_add]
              exact absurd hba (hd.1 b hb)
            | inr h1 => exact h1) x]

/-- Two monic polynomials of the same degree with the same distinct roots (degree-many) have equal values. -/
theorem monic_eq_of_roots (hK : NoZD K) (l p q : List R) (hd : Dist l)
    (hp : p.length = l.length + 1) (hq : q.length = l.length + 1)
    (mp : lead K p = K.one) (mq : lead K q = K.one)
    (rp : ∀ r, r ∈ l → ev K p r = K.zero) (rq : ∀ r, r ∈ l → ev K q r = K.zero) (x : R) :
    ev K p x = ev K q x := by
  rw [factor_all K hK l p hd hp mp rp x, factor_all K hK l q hd hq mq rq x]

/-- Test: x² − 1 = (x − 1)(x + 1), roots 1, −1 (in an integral domain with 1 ≠ −1). -/
example (hK : NoZD K) (h : K.one ≠ K.neg K.one) (x : R) :
    ev K [K.neg K.one, K.zero, K.one] x = prodX K x [K.one, K.neg K.one] := by
  have hd : Dist [K.one, K.neg K.one] := by
    refine And.intro (fun b hb => ?_) (And.intro (fun _ hb => nomatch hb) trivial)
    cases hb with
    | head => exact fun e => h e.symm
    | tail _ hb' => exact nomatch hb'
  apply factor_all K hK [K.one, K.neg K.one] _ hd rfl rfl
  intro r hr
  cases hr with
  | head =>
    show K.add (K.neg K.one) (K.mul K.one (K.add K.zero (K.mul K.one (K.add K.one (K.mul K.one K.zero))))) = K.zero
    lib_ring
  | tail _ hr' => cases hr' with
    | head =>
      show K.add (K.neg K.one) (K.mul (K.neg K.one) (K.add K.zero (K.mul (K.neg K.one) (K.add K.one (K.mul (K.neg K.one) K.zero))))) = K.zero
      lib_ring
    | tail _ h'' => exact nomatch h''

end LibPolyFactor

#print axioms LibPolyFactor.lead_quot
#print axioms LibPolyFactor.factor_all
#print axioms LibPolyFactor.monic_eq_of_roots

#print axioms LibPolyFactor.len_zero_nil
