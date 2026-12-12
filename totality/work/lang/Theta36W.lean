/-
  lang/Theta36W — T47/T50, cycle 622: **the theta series of W36 is the sum over S**: for n prime to 6,
    cw3 W36 n = Σ_{α ≡ 1 (3), N(α) = n} W36(α) = Σ_{β ∈ S, N(β) = n} β,
  since α ↦ W36(α) is a bijection from the primary elements of norm n onto S ∩ {N = n} (inverse: the primary associate).
    JS            the indicator of S ∩ {N = n}
    w36_S         PD3 n z ⇒ W36 z ∈ S, N(W36 z) = n, W36 z = v z for a unit v
    key36         Σ_z [PD3 n z] δ(β, W36 z) = JS n β
    cw3_w36       the identity
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.W36Mul

namespace Theta36W

open FTAChain DetChain LibInt LibGcd YMChain FiniteRecChain Frobenius EisEuclid EisPrim EisUnique3 EisPrime3 HeckeMult3 W36Mul

def JS (n : Nat) (β : Int × Int) : Int × Int := if InS β ∧ en β = Int.ofNat n then (Cyclo3.cyc3 LibInt.intR).one else (Cyclo3.cyc3 LibInt.intR).zero

theorem w36_S (n : Nat) (hodd : ∃ k, Int.ofNat n = 2 * k + 1) (h3 : C3 (Int.ofNat n)) (z : Int × Int) (hz : PD3 n z) :
    ∃ v, en v = 1 ∧ InS ((Cyclo3.cyc3 LibInt.intR).mul v z) ∧ W36 z = (Cyclo3.cyc3 LibInt.intR).mul v z ∧ en (W36 z) = Int.ofNat n := by
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨v, hv, iv⟩ := ins_exists z ⟨k, by rw [hz.1, hk]⟩ (by rw [hz.1]; exact h3)
  have e := w36_eq z v hv iv
  exact ⟨v, hv, iv, e, by rw [e, en_mul, hv, hz.1]; lib_int⟩

theorem key36 (n : Nat) (hodd : ∃ k, Int.ofNat n = 2 * k + 1) (h3 : C3 (Int.ofNat n)) (β : Int × Int) :
    sumK (Cyclo3.cyc3 LibInt.intR) (fun z => (Cyclo3.cyc3 LibInt.intR).mul (I3 n z) (delta (Cyclo3.cyc3 LibInt.intR) β (W36 z))) (box3 n) = JS n β := by
  unfold JS
  by_cases h : InS β ∧ en β = Int.ofNat n
  · rw [ite_pos' _ _ h]
    obtain ⟨_, hc⟩ := ins_norm β h.1
    obtain ⟨u, hu, pu⟩ := normalize3 β hc
    have hcu : (Cyclo3.cyc3 LibInt.intR).mul (cj u) u = (Cyclo3.cyc3 LibInt.intR).one := by rw [(Cyclo3.cyc3 LibInt.intR).mul_comm, mul_cj, hu]; rfl
    generalize hz0 : (Cyclo3.cyc3 LibInt.intR).mul u β = z0 at pu
    have hβ : β = (Cyclo3.cyc3 LibInt.intR).mul (cj u) z0 := by
      rw [← hz0, show (Cyclo3.cyc3 LibInt.intR).mul (cj u) ((Cyclo3.cyc3 LibInt.intR).mul u β) = (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (cj u) u) β by lib_ring, hcu]; lib_ring
    have hn0 : en z0 = Int.ofNat n := by rw [← hz0, en_mul, hu, h.2]; lib_int
    have pd0 : PD3 n z0 := ⟨hn0, pu⟩
    have w0 : W36 z0 = β := by
      rw [w36_eq z0 (cj u) (by rw [en_cj]; exact hu) (by rw [← hβ]; exact h.1), ← hβ]
    rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun z => delta (Cyclo3.cyc3 LibInt.intR) z z0) (fun z => by
      by_cases hz : PD3 n z
      · rw [I3_pos _ _ hz]
        by_cases e : z = z0
        · rw [e, w0]; unfold delta; rw [ite_pos' _ _ rfl, ite_pos' _ _ rfl]; lib_ring
        · unfold delta
          rw [ite_neg' _ _ e]
          obtain ⟨v, hv, _, ev, _⟩ := w36_S n hodd h3 z hz
          rw [ite_neg' _ _ (fun hb => e (by
            -- β = v z, β = ū z0 ⇒ z = (v̄ ū) z0
            have hcv : (Cyclo3.cyc3 LibInt.intR).mul (cj v) v = (Cyclo3.cyc3 LibInt.intR).one := by rw [(Cyclo3.cyc3 LibInt.intR).mul_comm, mul_cj, hv]; rfl
            have hz' : z = (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (cj v) (cj u)) z0 := by
              calc z = (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (cj v) v) z := by rw [hcv]; lib_ring
                _ = (Cyclo3.cyc3 LibInt.intR).mul (cj v) ((Cyclo3.cyc3 LibInt.intR).mul v z) := by lib_ring
                _ = (Cyclo3.cyc3 LibInt.intR).mul (cj v) β := by rw [← ev, ← hb]
                _ = _ := by rw [hβ]; lib_ring
            have w1 := unit_one3 ((Cyclo3.cyc3 LibInt.intR).mul (cj v) (cj u)) z0 (by rw [en_mul, en_cj, en_cj, hv, hu]; rfl) pu (by rw [← hz']; exact hz.2)
            rw [hz', w1]; lib_ring))]
          lib_ring
      · rw [I3_neg _ _ hz]; unfold delta
        rw [ite_neg' _ _ (fun (e : z = z0) => hz (by rw [e]; exact pd0))]; lib_ring)]
    have hb := abs_le3 z0 n hn0
    exact HeckeMult.count_box (Cyclo3.cyc3 LibInt.intR) z0 _ hb.1 hb.2
  · rw [ite_neg' _ _ h]
    rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun _ => (Cyclo3.cyc3 LibInt.intR).zero) (fun z => by
      by_cases hz : PD3 n z
      · rw [I3_pos _ _ hz]
        obtain ⟨v, _, iv, ev, nv⟩ := w36_S n hodd h3 z hz
        unfold delta
        rw [ite_neg' _ _ (fun e => h ⟨by rw [e, ev]; exact iv, by rw [e]; exact nv⟩)]; lib_ring
      · rw [I3_neg _ _ hz]; lib_ring)]
    exact zsum3 _

/-- **cw3 W36 n = Σ_{β ∈ S, N(β) = n} β** for n prime to 6. -/
theorem cw3_w36 (n : Nat) (hodd : ∃ k, Int.ofNat n = 2 * k + 1) (h3 : C3 (Int.ofNat n)) :
    cw3 W36 n = sumK (Cyclo3.cyc3 LibInt.intR) (fun β => (Cyclo3.cyc3 LibInt.intR).mul (JS n β) β) (box3 n) := by
  unfold cw3
  have e1 : ∀ z, (Cyclo3.cyc3 LibInt.intR).mul (I3 n z) (W36 z) =
      sumK (Cyclo3.cyc3 LibInt.intR) (fun β => (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (I3 n z) (delta (Cyclo3.cyc3 LibInt.intR) β (W36 z))) β) (box3 n) := fun z => by
    by_cases hz : PD3 n z
    · obtain ⟨_, _, _, _, nv⟩ := w36_S n hodd h3 z hz
      have hb := abs_le3 _ n nv
      rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun β => (Cyclo3.cyc3 LibInt.intR).mul (I3 n z) ((Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) β (W36 z)) β)) (fun β => by lib_ring),
        ← mul_sumK, HeckeMult.pick_box (Cyclo3.cyc3 LibInt.intR) (fun β => β) (W36 z) _ hb.1 hb.2]
    · rw [I3_neg _ _ hz]
      rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun _ => (Cyclo3.cyc3 LibInt.intR).zero) (fun β => by lib_ring), zsum3]; lib_ring
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ e1, sumK_swap]
  refine sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun β => ?_) _
  rw [← key36 n hodd h3 β, sumK_mul]

end Theta36W

#print axioms Theta36W.w36_S
#print axioms Theta36W.key36
#print axioms Theta36W.cw3_w36
