/-
  lang/NormModN — T55 (repair of the T49 norm hypothesis, layer 1): **Σ_b z^b = 0 at the Teichmüller points**.
  The corrected hypothesis nrm(α) ≡ p·1 (mod N) is read at z through PhzModN.phz_modn, which needs Σ_b z^b = 0.
    sum_gs       z^ℓ = 1 ⇒ Σ_(b ∈ ℤ/ℓ) z^b = Σ_(i<ℓ) z^i
    gs_zero_pk   in ℤ/p^k: z^ℓ = 1 and red(z) ≠ 1 ⇒ Σ_(i<ℓ) z^i = 0   ((z − 1) is a unit, (z − 1)Σ = z^ℓ − 1)
    sum_zero_pk  the same for Σ_(b ∈ ℤ/ℓ) z^b
    red_pw       red(x^r) = red(x)^r
    ord_small    x of order ℓ, 0 < r < ℓ ⇒ x^r ≠ 1
    sum_teich    z^ℓ = 1, red(z) of order ℓ, 0 < r < ℓ ⇒ Σ_b (z^r)^b = 0;  sum_teich1 the case r = 1
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.PhzModN
import lang.UnitPk
import lang.RedP2
import lang.NormPk
import lang.SymProdZ
import lib.RingTac

namespace NormModN

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing

theorem sum_gs {S : Type} (E : CRing S) (m : Nat) (x : S) (hx : pw E x (m + 1) = E.one) :
    sumK E (fun b : Zp m => pw E x b.val) (L m) = CycChar.gs E x (m + 1) := by
  show sumK E (fun b : Zp m => pw E x b.val) (CMInert.allZ m (m + 1)) = _
  rw [CycUnit.sum_allZ m E _ (m + 1)]
  have e1 : sumK E (fun i => pw E x (md m i)) (CycUnit.rng (m + 1)) = sumK E (fun i => pw E x i) (CycUnit.rng (m + 1)) :=
    sumK_ext E _ _ (fun i => GEval.pw_md E m x hx i) (CycUnit.rng (m + 1))
  exact e1.trans (PhzModN.rng_gs E x (m + 1))

theorem gs_zero_pk (J M k' n : Nat) (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1)
    (hk : M + 1 = (J + 1 + 1) * k') (hPn : pw (ring M) (ExactP2.P J M) n = (ring M).zero)
    (m : Nat) (x : Zp M) (hx : pw (ring M) x (m + 1) = (ring M).one)
    (hr : RedP2.red J M x ≠ (ring (J + 1)).one) : CycChar.gs (ring M) x (m + 1) = (ring M).zero := by
  have hr1 : RedP2.red J M ((ring M).add x ((ring M).neg (ring M).one)) ≠ (ring (J + 1)).zero := fun e => by
    rw [RedP2.red_add J M k' hk, NormPk.red_neg_k J M k' hk, RedP2.red_one J M k' hk] at e
    exact hr (by
      calc RedP2.red J M x = (ring (J + 1)).add ((ring (J + 1)).add (RedP2.red J M x) ((ring (J + 1)).neg (ring (J + 1)).one))
            (ring (J + 1)).one := by lib_ring
        _ = (ring (J + 1)).one := by rw [e]; lib_ring)
  obtain ⟨w, hw⟩ := UnitPk.unit_pk J M k' n hpr hk hPn _ hr1
  have hg := CycEis.gs_mul (ring M) x (m + 1)
  rw [hx] at hg
  calc CycChar.gs (ring M) x (m + 1)
      = (ring M).mul ((ring M).mul ((ring M).add x ((ring M).neg (ring M).one)) w) (CycChar.gs (ring M) x (m + 1)) := by
        rw [hw]; lib_ring
    _ = (ring M).mul w ((ring M).mul ((ring M).add x ((ring M).neg (ring M).one)) (CycChar.gs (ring M) x (m + 1))) := by
        lib_ring
    _ = (ring M).zero := by rw [hg]; lib_ring

theorem sum_zero_pk (J M k' n : Nat) (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1)
    (hk : M + 1 = (J + 1 + 1) * k') (hPn : pw (ring M) (ExactP2.P J M) n = (ring M).zero)
    (m : Nat) (x : Zp M) (hx : pw (ring M) x (m + 1) = (ring M).one)
    (hr : RedP2.red J M x ≠ (ring (J + 1)).one) :
    sumK (ring M) (fun b : Zp m => pw (ring M) x b.val) (L m) = (ring M).zero :=
  (sum_gs (ring M) m x hx).trans (gs_zero_pk J M k' n hpr hk hPn m x hx hr)

theorem red_pw (J M k' : Nat) (hk : M + 1 = (J + 1 + 1) * k') (x : Zp M) :
    ∀ r, RedP2.red J M (pw (ring M) x r) = pw (ring (J + 1)) (RedP2.red J M x) r
  | 0 => RedP2.red_one J M k' hk
  | r + 1 => by
    show RedP2.red J M ((ring M).mul (pw (ring M) x r) x) = (ring (J + 1)).mul (pw (ring (J + 1)) (RedP2.red J M x) r) (RedP2.red J M x)
    rw [RedP2.red_mul J M k' hk, red_pw J M k' hk x r]

theorem ord_small {R : Type} (K : CRing R) (x : R) (l r : Nat) (ho : OrdMul.Ord K x l) (h0 : 0 < r) (hr : r < l) :
    pw K x r ≠ K.one := fun e =>
  match ho.2 r e with
  | ⟨0, hc⟩ => Nat.lt_irrefl 0 (by rw [hc] at h0; exact h0)
  | ⟨c + 1, hc⟩ => Nat.lt_irrefl r (Nat.lt_of_lt_of_le hr (by rw [hc]; exact Nat.le_add_left l (l * c)))

theorem sum_teich (J M k' n : Nat) (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1)
    (hk : M + 1 = (J + 1 + 1) * k') (hPn : pw (ring M) (ExactP2.P J M) n = (ring M).zero)
    (m : Nat) (x : Zp M) (hx : pw (ring M) x (m + 1) = (ring M).one)
    (ho : OrdMul.Ord (ring (J + 1)) (RedP2.red J M x) (m + 1)) (r : Nat) (h0 : 0 < r) (hr : r < m + 1) :
    sumK (ring M) (fun b : Zp m => pw (ring M) (pw (ring M) x r) b.val) (L m) = (ring M).zero := by
  have hxr : pw (ring M) (pw (ring M) x r) (m + 1) = (ring M).one := by
    rw [SymProdZ.pw_pw]
    exact SymProdW.pw_mulE (ring M) x (m + 1) hx r
  exact sum_zero_pk J M k' n hpr hk hPn m _ hxr (fun e =>
    ord_small (ring (J + 1)) _ (m + 1) r ho h0 hr ((red_pw J M k' hk x r).symm.trans e))

theorem sum_teich1 (J M k' n : Nat) (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1)
    (hk : M + 1 = (J + 1 + 1) * k') (hPn : pw (ring M) (ExactP2.P J M) n = (ring M).zero)
    (m : Nat) (x : Zp M) (hx : pw (ring M) x (m + 1 + 1) = (ring M).one)
    (ho : OrdMul.Ord (ring (J + 1)) (RedP2.red J M x) (m + 1 + 1)) :
    sumK (ring M) (fun b : Zp (m + 1) => pw (ring M) x b.val) (L (m + 1)) = (ring M).zero := by
  have h := sum_teich J M k' n hpr hk hPn (m + 1) x hx ho 1 (Nat.zero_lt_succ 0) (Nat.succ_lt_succ (Nat.zero_lt_succ m))
  have e : pw (ring M) x 1 = x := by
    show (ring M).mul (ring M).one x = x
    lib_ring
  rw [e] at h
  exact h

end NormModN

#print axioms NormModN.sum_gs
#print axioms NormModN.gs_zero_pk
#print axioms NormModN.sum_zero_pk
#print axioms NormModN.red_pw
#print axioms NormModN.ord_small
#print axioms NormModN.sum_teich
#print axioms NormModN.sum_teich1
