/-
  lang/ShiftProd — a good shift parameter for many pairs at once (LGL P2d-0, T4, good shift). Let S be a field
  with a zero test and no zero divisors, 1 ≠ 0, N a norm-down for φ : S → T (lang/NormDown), u(k,k′) units of T
  for k ≠ k′ < n and δ(k,j,k′,j′) any elements. There is a bound M such that every list of more than M pairwise
  distinct elements of S contains an x with
      u(k,k′) + φ(x) δ(k,j,k′,j′)   a unit for all k ≠ k′ < n, j, j′ < d.                        (shift_good)
  Proof: the product E(t) of the linear lists [u, δ] over the pairs has E(0) = Π u a unit (lang/GoodT).
    prodR, ev_prodR, prodT_unit, unit_of_prodT, facD, ev_facD0, facD_ne, ev_lin2, EP, shift_good
  Lean 4 core plus lang/GoodT and lang/NormProd; proofs by hand (lib_ring), no axioms.
-/
import lang.GoodT
import lang.NormProd

namespace ShiftProd

open DetChain DetN
open LibPoly (ev Dist)
open Found.Mot55 (RHom)
open Found.Mot58 (mulR)
open ResEuclid (FieldT)
open SplitUnit (Unit unit_mul unit_mul_l)
open NormDown (ND)
open NormProd (prodT)

section prod
variable {T : Type} (L : CRing T)

/-- the product of the lists f 0, …, f (t−1). -/
def prodR : Nat → (Nat → List T) → List T
  | 0, _ => [L.one]
  | t + 1, f => mulR L (f 0) (prodR t (fun i => f (i + 1)))

theorem ev_prodR (x : T) : ∀ (t : Nat) (f : Nat → List T), ev L (prodR L t f) x = prodT L t (fun i => ev L (f i) x)
  | 0, _ => by
    show L.add L.one (L.mul x L.zero) = L.one
    rw [mul_zero L, L.add_comm, L.zero_add]
  | t + 1, f => by
    show ev L (mulR L (f 0) (prodR L t (fun i => f (i + 1)))) x = L.mul (ev L (f 0) x) (prodT L t (fun i => ev L (f (i + 1)) x))
    rw [RootScale.ev_mulR, ev_prodR x t]

theorem prodT_unit : ∀ (t : Nat) (c : Nat → T), (∀ i, i < t → Unit L (c i)) → Unit L (prodT L t c)
  | 0, _, _ => ⟨L.one, L.one_mul _⟩
  | t + 1, c, h => unit_mul L _ _ (h 0 (Nat.zero_lt_succ t))
      (prodT_unit t (fun i => c (i + 1)) (fun i hi => h (i + 1) (Nat.succ_lt_succ hi)))

theorem unit_of_prodT : ∀ (t : Nat) (c : Nat → T), Unit L (prodT L t c) → ∀ i, i < t → Unit L (c i)
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | t + 1, c, h, 0, _ => unit_mul_l L _ _ h
  | t + 1, c, h, i + 1, hi => by
    have h2 : Unit L (prodT L t (fun i => c (i + 1))) := by
      cases h with
      | intro w hw =>
        refine ⟨L.mul (c 0) w, ?_⟩
        rw [← hw]
        show _ = L.mul (L.mul (c 0) (prodT L t (fun i => c (i + 1)))) w
        lib_ring
    exact unit_of_prodT t (fun i => c (i + 1)) h2 i (Nat.lt_of_succ_lt_succ hi)

/-- the factor of a pair: [1] when k = k′, the linear list [u, δ] otherwise. -/
def facD (u δ : T) (k k' : Nat) : Decidable (k = k') → List T
  | isTrue _ => [L.one]
  | isFalse _ => [u, δ]

theorem ev_lin2 (u δ x : T) : ev L [u, δ] x = L.add u (L.mul x δ) := by
  show L.add u (L.mul x (L.add δ (L.mul x L.zero))) = L.add u (L.mul x δ)
  rw [mul_zero L, L.add_comm δ L.zero, L.zero_add]

theorem ev_facD0 (u δ : T) (k k' : Nat) (hu : k ≠ k' → Unit L u) :
    ∀ dd : Decidable (k = k'), Unit L (ev L (facD L u δ k k' dd) L.zero)
  | isTrue _ => ⟨L.one, by
      show L.mul (L.add L.one (L.mul L.zero L.zero)) L.one = L.one
      rw [mul_zero L, L.add_comm, L.zero_add, L.one_mul]⟩
  | isFalse hne => by
    show Unit L (ev L [u, δ] L.zero)
    rw [ev_lin2, zero_mul' L, L.add_comm, L.zero_add]
    exact hu hne

theorem facD_ne (u δ : T) (k k' : Nat) (hne : k ≠ k') : ∀ dd : Decidable (k = k'), facD L u δ k k' dd = [u, δ]
  | isTrue e => absurd e hne
  | isFalse _ => rfl
end prod

/-- the product over all pairs. -/
def EP {T : Type} (L : CRing T) (n d : Nat) (u : Nat → Nat → T) (δ : Nat → Nat → Nat → Nat → T) : List T :=
  prodR L n (fun k => prodR L n (fun k' => prodR L d (fun j => prodR L d (fun j' =>
    facD L (u k k') (δ k j k' j') k k' (Nat.decEq k k')))))

/-- **a good shift parameter**. -/
theorem shift_good {S T : Type} (KS : CRing S) (F : FieldT KS) (hK : NoZD KS) (h10 : KS.one = KS.zero → False)
    (L : CRing T) (φ : RHom KS L) (N : ND KS L φ) (n d : Nat) (u : Nat → Nat → T) (δ : Nat → Nat → Nat → Nat → T)
    (hu : ∀ k k', k < n → k' < n → k ≠ k' → Unit L (u k k')) :
    Exists fun M : Nat => ∀ l : List S, Dist l → M < l.length →
      Exists fun x => x ∈ l ∧ ∀ k k' j j', k < n → k' < n → j < d → j' < d → k ≠ k' →
        Unit L (L.add (u k k') (L.mul (φ.f x) (δ k j k' j'))) := by
  have h0 : Unit L (ev L (EP L n d u δ) (φ.f KS.zero)) := by
    rw [φ.zero]
    show Unit L (ev L (prodR L n _) L.zero)
    rw [ev_prodR]
    exact prodT_unit L n _ (fun k hk => by
      show Unit L (ev L (prodR L n _) L.zero)
      rw [ev_prodR]
      exact prodT_unit L n _ (fun k' hk' => by
        show Unit L (ev L (prodR L d _) L.zero)
        rw [ev_prodR]
        exact prodT_unit L d _ (fun j _ => by
          show Unit L (ev L (prodR L d _) L.zero)
          rw [ev_prodR]
          exact prodT_unit L d _ (fun j' _ =>
            ev_facD0 L (u k k') (δ k j k' j') k k' (hu k k' hk hk') (Nat.decEq k k')))))
  cases GoodT.good_t KS F hK h10 L φ N (EP L n d u δ) h0 with
  | intro M hM => exact ⟨M, fun l hd hl => by
      cases hM l hd hl with
      | intro x hx => exact ⟨x, hx.1, fun k k' j j' hk hk' hj hj' hne => by
          have e := hx.2
          rw [show ev L (EP L n d u δ) (φ.f x) = prodT L n (fun k => ev L (prodR L n (fun k' => prodR L d
              (fun j => prodR L d (fun j' => facD L (u k k') (δ k j k' j') k k' (Nat.decEq k k'))))) (φ.f x))
            from ev_prodR L (φ.f x) n _] at e
          have e1 := unit_of_prodT L n _ e k hk
          rw [ev_prodR] at e1
          have e2 := unit_of_prodT L n _ e1 k' hk'
          rw [ev_prodR] at e2
          have e3 := unit_of_prodT L d _ e2 j hj
          rw [ev_prodR] at e3
          have e4 := unit_of_prodT L d _ e3 j' hj'
          rw [facD_ne L (u k k') (δ k j k' j') k k' hne, ev_lin2] at e4
          exact e4⟩⟩

end ShiftProd

#print axioms ShiftProd.prodR
#print axioms ShiftProd.ev_prodR
#print axioms ShiftProd.prodT_unit
#print axioms ShiftProd.unit_of_prodT
#print axioms ShiftProd.facD
#print axioms ShiftProd.ev_lin2
#print axioms ShiftProd.ev_facD0
#print axioms ShiftProd.facD_ne
#print axioms ShiftProd.EP
#print axioms ShiftProd.shift_good
