/-
  lang/Euc5F4 — T49 (ℓ = 5, symbols step 13, u4): **primary primes of norm p⁴ are real**.
  If π | p and N π = p⁴ then p = π ε with N ε = 1; for primary π with λ ∤ π, ev_D(p) = (p, 0) forces ε primary
  (lang/Euc5DCj), so ε is real (lang/Euc5PUnit.prim_real), and so is ε⁻¹; hence π = p ε⁻¹ satisfies cj π = π and
  lang/Euc5Cj.rho_real5 applies to π.
    cj_zI, evD_zI2, f4_real
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Euc5F2

namespace Euc5F4

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob
open Euc5Ev Euc5Cj Euc5PUnit Euc5F2
open Euc5Form Euc5Bal Euc5Gcd Euc5Dvd Euc5Fact Euc5Rat

theorem cj_zI (k : Int) : cj (zI k) = zI k := by
  show (k + -0, -0, 0 + -0, 0 + -0) = (k, 0, 0, 0)
  exact Euc5Norm.tup4 (by lib_int) (by lib_int) (by lib_int) (by lib_int)

/-- the π-part of ev_D(k) is 0 for an integer k. -/
theorem evD_zI2 (k : Int) : (evD (zI k)).2 = (ring 4).zero := by
  have h := Euc5DCj.evD_cj (zI k)
  rw [cj_zI] at h
  have h2 : (evD (zI k)).2 = (ring 4).neg (evD (zI k)).2 := congrArg Prod.snd h
  have h5 : nsm (ring 4) 2 (evD (zI k)).2 = (ring 4).zero := by
    show (ring 4).add ((ring 4).add (ring 4).zero (evD (zI k)).2) (evD (zI k)).2 = (ring 4).zero
    calc (ring 4).add ((ring 4).add (ring 4).zero (evD (zI k)).2) (evD (zI k)).2
        = (ring 4).add ((ring 4).add (ring 4).zero (evD (zI k)).2) ((ring 4).neg (evD (zI k)).2) := by rw [← h2]
      _ = (ring 4).zero := by lib_ring
  -- 2 is invertible mod 5: 3·2 = 1
  calc (evD (zI k)).2 = (ring 4).mul (nsm (ring 4) 3 (ring 4).one) (nsm (ring 4) 2 (evD (zI k)).2) := by
        show _ = (ring 4).mul (mk 4 3) ((ring 4).add ((ring 4).add (ring 4).zero (evD (zI k)).2) (evD (zI k)).2)
        have e6 : (ring 4).mul (mk 4 3) ((ring 4).add (ring 4).one (ring 4).one) = (ring 4).one := rfl
        calc (evD (zI k)).2 = (ring 4).mul ((ring 4).mul (mk 4 3) ((ring 4).add (ring 4).one (ring 4).one)) (evD (zI k)).2 := by
              rw [e6]; lib_ring
          _ = _ := by lib_ring
    _ = (ring 4).zero := by rw [h5]; lib_ring

/-- **u4 (f = 4): a primary prime π with π | p, N π = p⁴ and λ ∤ π is real.** -/
theorem f4_real (p : Nat) (π : Int × Int × Int × Int) (hp0 : Int.ofNat p ≠ 0)
    (hdp : Dvd' π (zI (Int.ofNat p))) (hN : Nq π = Int.ofNat p * Int.ofNat p * Int.ofNat p * Int.ofNat p)
    (hP : PrimAlpha1.Prim 3 (lift π)) (hlam : (evD π).1 ≠ (ring 4).zero) : cj π = π :=
  match hdp with
  | ⟨ε, he⟩ => by
    have hπ : Nq π ≠ 0 := fun h0 => by
      rw [hN] at h0
      match LibInt.int_noZD (Int.ofNat p * Int.ofNat p * Int.ofNat p) (Int.ofNat p) h0 with
      | Or.inr h1 => exact hp0 h1
      | Or.inl h1 => match LibInt.int_noZD (Int.ofNat p * Int.ofNat p) (Int.ofNat p) h1 with
        | Or.inr h2 => exact hp0 h2
        | Or.inl h2 => match LibInt.int_noZD (Int.ofNat p) (Int.ofNat p) h2 with
          | Or.inl h3 => exact hp0 h3
          | Or.inr h3 => exact hp0 h3
    have hNε : Nq ε = 1 := by
      have h1 := congrArg Nq he
      rw [nq_zI, Euc5Box.nq_mul, ← hN] at h1
      exact IntCancel.int_cancel (Nq π) _ _ hπ (by rw [← h1]; lib_int)
    have h2 : (evD π).2 = (ring 4).zero := by
      have h' : (CycEis.phz (PrimAlpha1.D 3) 4 (PrimAlpha1.z 3) (lift π)).2 = (ring 4).zero := hP
      rw [phz_lift (PrimAlpha1.D 3) (PrimAlpha1.z 3) Euc5Prim.phi_D] at h'
      exact h'
    have hε2 : (evD ε).2 = (ring 4).zero := by
      have h3 := congrArg (fun t => (evD t).2) he
      have h6 : (evD (zI (Int.ofNat p))).2
          = (ring 4).add ((ring 4).mul (evD π).1 (evD ε).2) ((ring 4).mul (evD π).2 (evD ε).1) := by
        have h7 : (evD (zI (Int.ofNat p))).2 = (evD ((Cyclo5.cyc5 LibInt.intR).mul π ε)).2 := h3
        rw [evD_mul] at h7
        exact h7
      rw [evD_zI2, h2] at h6
      have h4 : (ring 4).mul (evD π).1 (evD ε).2 = (ring 4).zero := by
        calc (ring 4).mul (evD π).1 (evD ε).2
            = (ring 4).add ((ring 4).mul (evD π).1 (evD ε).2) ((ring 4).mul (ring 4).zero (evD ε).1) := by lib_ring
          _ = (ring 4).zero := h6.symm
      exact zp4_ne _ _ hlam h4
    have hrε : cj ε = ε := prim_real ε hNε (Euc5Prim.prim_of ε hε2)
    -- ε⁻¹ = cst ε is real
    have hinv := Euc5Prime.unit_inv ε hNε
    have hri : cj (cst ε) = cst ε := by
      apply cancel ε _ _ (by rw [hNε]; exact fun h => Int.noConfusion h (fun h' => Nat.noConfusion h'))
      calc (Cyclo5.cyc5 LibInt.intR).mul ε (cj (cst ε)) = (Cyclo5.cyc5 LibInt.intR).mul (cj ε) (cj (cst ε)) := by rw [hrε]
        _ = cj ((Cyclo5.cyc5 LibInt.intR).mul ε (cst ε)) := (cj_mul _ _).symm
        _ = cj (Cyclo5.cyc5 LibInt.intR).one := by rw [hinv]
        _ = (Cyclo5.cyc5 LibInt.intR).one := by
          show (1 + -0, -0, 0 + -0, 0 + -0) = ((1 : Int), (0 : Int), (0 : Int), (0 : Int))
          exact Euc5Norm.tup4 (by lib_int) (by lib_int) (by lib_int) (by lib_int)
        _ = (Cyclo5.cyc5 LibInt.intR).mul ε (cst ε) := hinv.symm
    have hπe : π = (Cyclo5.cyc5 LibInt.intR).mul (zI (Int.ofNat p)) (cst ε) := by
      rw [he]
      calc π = (Cyclo5.cyc5 LibInt.intR).mul π (Cyclo5.cyc5 LibInt.intR).one := by lib_ring
        _ = (Cyclo5.cyc5 LibInt.intR).mul π ((Cyclo5.cyc5 LibInt.intR).mul ε (cst ε)) := by rw [hinv]
        _ = _ := by lib_ring
    rw [hπe, cj_mul, cj_zI, hri]

end Euc5F4

#print axioms Euc5F4.cj_zI
#print axioms Euc5F4.evD_zI2
#print axioms Euc5F4.f4_real
