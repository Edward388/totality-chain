/-
  lang/SymY — T49 (from A to α, step 5): **the symbol value Y = φ_u(α)^M is an ℓ-th root of unity in E**
  (E = 𝔽_q[C_ℓ]/(N), q^f = ℓM + 1), once φ_u(α) is a unit:
    unit_pow      x v = 1, x^(LM+1) = x ⇒ (x^M)^L = 1
    iota_nsm      ι(n·1) = n·1
    nsm_inv       p·1 ≠ 0 in 𝔽_q ⇒ p·1 is a unit in E
    unit_of_mul   x·R = p·1 (p·1 ≠ 0 in 𝔽_q) ⇒ x is a unit in E
    Y_ell         x a unit in E ⇒ (x^M)^ℓ = 1                (Frobenius x^(q^f) = x, lang/CycFrob)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.CycFrob
import lang.NthEis
import lib.RingTac
import lib.Semi

namespace SymY

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

theorem unit_pow {S : Type} (E : CRing S) (x v : S) (hv : E.mul x v = E.one) (L M : Nat)
    (h : pw E x (L * M + 1) = x) : pw E (pw E x M) L = E.one := by
  have h1 : E.mul (pw E x (L * M)) x = x := h
  have h2 : pw E x (L * M) = E.one :=
    calc pw E x (L * M) = E.mul (pw E x (L * M)) (E.mul x v) := by rw [hv]; lib_ring
      _ = E.mul (E.mul (pw E x (L * M)) x) v := by lib_ring
      _ = E.mul x v := by rw [h1]
      _ = E.one := hv
  rw [TwoPower.pwpow, show M * L = L * M by lib_nat, h2]

variable {R : Type} (K : CRing R) (m : Nat)

theorem iota_nsm : ∀ n, CycUnit.iota K m (nsm K n K.one) = nsm (CycRing.cyc K m) n (CycRing.cyc K m).one
  | 0 => CycUnit.iota_zero K m
  | n + 1 => by
    show CycUnit.iota K m (K.add (nsm K n K.one) K.one) = (CycRing.cyc K m).add (nsm (CycRing.cyc K m) n (CycRing.cyc K m).one) (CycRing.cyc K m).one
    rw [CycUnit.iota_add, iota_nsm n, CycUnit.iota_one]

/-- **p·1 is a unit in E = 𝔽_q[C_ℓ]/(N)** when p ≢ 0 (mod q). -/
theorem nsm_inv (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (p : Nat)
    (hp : nsm (ring (k' + 1)) p (ring (k' + 1)).one ≠ (ring (k' + 1)).zero) :
    (CycRing.cyc (ring (k' + 1)) m).mul (nsm (CycRing.cyc (ring (k' + 1)) m) p (CycRing.cyc (ring (k' + 1)) m).one)
      (CycUnit.iota (ring (k' + 1)) m (pw (ring (k' + 1)) (nsm (ring (k' + 1)) p (ring (k' + 1)).one) k'))
      = (CycRing.cyc (ring (k' + 1)) m).one := by
  rw [← iota_nsm, ← CycUnit.iota_mul]
  have hf := NthEis.fermat_unit k' hq _ hp
  have h2 : (ring (k' + 1)).mul (nsm (ring (k' + 1)) p (ring (k' + 1)).one)
      (pw (ring (k' + 1)) (nsm (ring (k' + 1)) p (ring (k' + 1)).one) k')
      = pw (ring (k' + 1)) (nsm (ring (k' + 1)) p (ring (k' + 1)).one) (k' + 1) := by
    show _ = (ring (k' + 1)).mul (pw (ring (k' + 1)) (nsm (ring (k' + 1)) p (ring (k' + 1)).one) k')
      (nsm (ring (k' + 1)) p (ring (k' + 1)).one)
    lib_ring
  have e : (ring (k' + 1)).mul (nsm (ring (k' + 1)) p (ring (k' + 1)).one)
      (pw (ring (k' + 1)) (nsm (ring (k' + 1)) p (ring (k' + 1)).one) k') = (ring (k' + 1)).one := h2.trans hf
  rw [e, CycUnit.iota_one]

/-- **x·R = p·1 ⇒ x is a unit**. -/
theorem unit_of_mul (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (p : Nat)
    (hp : nsm (ring (k' + 1)) p (ring (k' + 1)).one ≠ (ring (k' + 1)).zero) (x Rr : CycRing.C (ring (k' + 1)) m)
    (h : (CycRing.cyc (ring (k' + 1)) m).mul x Rr = nsm (CycRing.cyc (ring (k' + 1)) m) p (CycRing.cyc (ring (k' + 1)) m).one) :
    ∃ v, (CycRing.cyc (ring (k' + 1)) m).mul x v = (CycRing.cyc (ring (k' + 1)) m).one := by
  refine ⟨(CycRing.cyc (ring (k' + 1)) m).mul Rr
    (CycUnit.iota (ring (k' + 1)) m (pw (ring (k' + 1)) (nsm (ring (k' + 1)) p (ring (k' + 1)).one) k')), ?_⟩
  rw [← nsm_inv m k' hq p hp, ← h]
  lib_ring

/-- **Y = x^M satisfies Y^ℓ = 1** for a unit x of E (q^f = ℓM + 1). -/
theorem Y_ell (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (c d : Zp m)
    (hcd : (ring m).mul c d = (ring m).one) (hc : c = nsm (ring m) (k' + 1 + 1) (ring m).one) (f : Nat)
    (hf : pw (ring m) c f = (ring m).one) (M : Nat) (hqM : (k' + 1 + 1) ^ f = (m + 1) * M + 1)
    (x : CycRing.C (ring (k' + 1)) m) (hx : ∃ v, (CycRing.cyc (ring (k' + 1)) m).mul x v = (CycRing.cyc (ring (k' + 1)) m).one) :
    pw (CycRing.cyc (ring (k' + 1)) m) (pw (CycRing.cyc (ring (k' + 1)) m) x M) (m + 1) = (CycRing.cyc (ring (k' + 1)) m).one := by
  obtain ⟨v, hv⟩ := hx
  have h := CycFrob.frob_fix m k' hq c d hcd hc f hf x
  rw [hqM] at h
  exact unit_pow _ x v hv (m + 1) M h

end SymY

#print axioms SymY.unit_pow
#print axioms SymY.iota_nsm
#print axioms SymY.nsm_inv
#print axioms SymY.unit_of_mul
#print axioms SymY.Y_ell
