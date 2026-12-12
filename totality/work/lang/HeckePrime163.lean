/-
  lang/HeckePrime163 — T48/T50, T48: **ℚ(√−163)'s Hecke character at split prime powers**: π ∈ H163 of prime norm p, W multiplicative:
  c_W(p^k) = Σ_{j+l=k} W(π)^j W(π̄)^l and the Hecke recursion.  (Port of HeckePrime3.)
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Prime163
import lang.HeckePrimeW

namespace HeckePrime163

open FTAChain DetChain LibInt LibGcd YMChain FiniteRecChain Frobenius Euc163 Prim163 Uniq163 Prime163 HeckeMult163

variable (P : Nat)

theorem pow_ne0 : ∀ j, (P + 1 + 1) ^ j ≠ 0
  | 0 => fun e => Nat.noConfusion e
  | j + 1 => fun e => by
    cases nat_mul_zero _ _ e with
    | inl h => exact pow_ne0 j h
    | inr h => exact Nat.noConfusion h

theorem nrm_pw (z : Int × Int) : ∀ j, nrm (pw (Ring163.ring163 LibInt.intR) z j) = nrm z ^ j
  | 0 => rfl
  | j + 1 => by
    show nrm ((Ring163.ring163 LibInt.intR).mul (pw (Ring163.ring163 LibInt.intR) z j) z) = nrm z ^ j * nrm z
    rw [nrm_mul, nrm_pw z j]

theorem npow_add (x : Nat) (a : Nat) : ∀ b, x ^ a * x ^ b = x ^ (a + b)
  | 0 => Nat.mul_one _
  | b + 1 => by
    show x ^ a * (x ^ b * x) = x ^ (a + b) * x
    rw [← npow_add x a b]; lib_nat

theorem en_ne (z : Int × Int) (N : Nat) (h : nrm z = N) (hN : N ≠ 0) : en z ≠ 0 := fun e => by
  apply hN; rw [← h]; unfold nrm; rw [e]; rfl

theorem cancel_pw3 (z : Int × Int) (hz : nrm z = P + 1 + 1) (j : Nat) (A B : Int × Int)
    (h : (Ring163.ring163 LibInt.intR).mul (pw (Ring163.ring163 LibInt.intR) z j) A = (Ring163.ring163 LibInt.intR).mul (pw (Ring163.ring163 LibInt.intR) z j) B) : A = B := by
  have h0 : (Ring163.ring163 LibInt.intR).mul (pw (Ring163.ring163 LibInt.intR) z j) ((Ring163.ring163 LibInt.intR).add A ((Ring163.ring163 LibInt.intR).neg B)) = (Ring163.ring163 LibInt.intR).zero := by
    rw [show (Ring163.ring163 LibInt.intR).mul (pw (Ring163.ring163 LibInt.intR) z j) ((Ring163.ring163 LibInt.intR).add A ((Ring163.ring163 LibInt.intR).neg B)) = (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).mul (pw (Ring163.ring163 LibInt.intR) z j) A) ((Ring163.ring163 LibInt.intR).neg ((Ring163.ring163 LibInt.intR).mul (pw (Ring163.ring163 LibInt.intR) z j) B)) by lib_ring, h]; lib_ring
  have := Cop163.cancel_left _ _ (en_ne _ _ (by rw [nrm_pw, hz]) (pow_ne0 P j)) h0
  calc A = (Ring163.ring163 LibInt.intR).add ((Ring163.ring163 LibInt.intR).add A ((Ring163.ring163 LibInt.intR).neg B)) B := by lib_ring
    _ = B := by rw [this]; lib_ring

theorem no_assoc3 (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim163 π)
    (h : Dvd' π (cj π)) : False := by
  obtain ⟨c, hc⟩ := h
  have nc : nrm c = 1 := by
    have e : (P + 1 + 1) * nrm c = (P + 1 + 1) * 1 := by rw [← hπ, ← nrm_mul, ← hc, nrm_cj]; lib_nat
    exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ _) e
  have c1 := unit_one c π (nrm_one_eq c nc) pπ (by rw [(Ring163.ring163 LibInt.intR).mul_comm, ← hc]; exact prim_cj π pπ)
  rw [c1] at hc
  have hc2 : cj π = π := by rw [hc]; lib_ring
  obtain ⟨a, b⟩ := π
  have hb2 : -b = b := congrArg Prod.snd hc2
  have hb0 : b = 0 := QChar.int_two_zero b (by rw [show b + b = b + -(-b) by lib_int, hb2]; lib_int)
  have hen : en (a, b) = Int.ofNat (P + 1 + 1) := by rw [← nrm_cast, hπ]
  have hsq : Int.natAbs a * Int.natAbs a = P + 1 + 1 := Int.ofNat.inj (by
    rw [GaussEuclid.nas, ← hen]; show a * a = a * a + a * b + 41 * (b * b); rw [hb0]; lib_int)
  cases hp (Int.natAbs a) ⟨Int.natAbs a, hsq.symm⟩ with
  | inl h1' => rw [h1'] at hsq; exact Nat.noConfusion (Nat.succ.inj hsq).symm
  | inr h1' =>
    rw [h1'] at hsq
    have : (P + 1 + 1) * (P + 1 + 1) = (P + 1 + 1) * 1 := hsq.trans (Nat.mul_one _).symm
    have := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ _) this
    exact Nat.noConfusion (Nat.succ.inj this)

theorem no_div3 (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim163 π) :
    ∀ d, Dvd' π (pw (Ring163.ring163 LibInt.intR) (cj π) d) → False
  | 0, ⟨c, hc⟩ => by
    have : (P + 1 + 1) * nrm c = 1 := by rw [← hπ, ← nrm_mul, ← hc]; rfl
    cases h' : nrm c with
    | zero => rw [h'] at this; exact Nat.noConfusion this
    | succ b => rw [h', show (P + 1 + 1) * (b + 1) = (P + 1 + 1) * b + P + 1 + 1 by lib_nat] at this; exact Nat.noConfusion (Nat.succ.inj this)
  | d + 1, h => by
    cases eprime_div P hp π hπ _ _ h with
    | inl h1 => exact no_div3 hp π hπ pπ d h1
    | inr h1 => exact no_assoc3 P hp π hπ pπ h1

theorem distinct_lt3 (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim163 π) (j d l' : Nat)
    (h : (Ring163.ring163 LibInt.intR).mul (pw (Ring163.ring163 LibInt.intR) π j) (pw (Ring163.ring163 LibInt.intR) (cj π) (l' + 1 + d)) = (Ring163.ring163 LibInt.intR).mul (pw (Ring163.ring163 LibInt.intR) π (j + 1 + d)) (pw (Ring163.ring163 LibInt.intR) (cj π) l')) : False := by
  rw [show l' + 1 + d = l' + (1 + d) by lib_nat, HasseCM.pw_add' (Ring163.ring163 LibInt.intR) (cj π) l' (1 + d),
    show j + 1 + d = j + (1 + d) by lib_nat, HasseCM.pw_add' (Ring163.ring163 LibInt.intR) π j (1 + d)] at h
  have h' : (Ring163.ring163 LibInt.intR).mul (pw (Ring163.ring163 LibInt.intR) π j) ((Ring163.ring163 LibInt.intR).mul (pw (Ring163.ring163 LibInt.intR) (cj π) l') (pw (Ring163.ring163 LibInt.intR) (cj π) (1 + d)))
      = (Ring163.ring163 LibInt.intR).mul (pw (Ring163.ring163 LibInt.intR) π j) ((Ring163.ring163 LibInt.intR).mul (pw (Ring163.ring163 LibInt.intR) (cj π) l') (pw (Ring163.ring163 LibInt.intR) π (1 + d))) := by
    calc _ = (Ring163.ring163 LibInt.intR).mul ((Ring163.ring163 LibInt.intR).mul (pw (Ring163.ring163 LibInt.intR) π j) (pw (Ring163.ring163 LibInt.intR) π (1 + d))) (pw (Ring163.ring163 LibInt.intR) (cj π) l') := h
      _ = _ := by lib_ring
  have h1 := cancel_pw3 P π hπ j _ _ h'
  have h2 := cancel_pw3 P (cj π) (by rw [nrm_cj, hπ]) l' _ _ h1
  apply no_div3 P hp π hπ pπ (1 + d)
  refine ⟨pw (Ring163.ring163 LibInt.intR) π d, ?_⟩
  rw [h2, show 1 + d = d + 1 by lib_nat]; show (Ring163.ring163 LibInt.intR).mul (pw (Ring163.ring163 LibInt.intR) π d) π = _; lib_ring

/-- **π^j π̄^l are distinct.** -/
theorem distinct3 (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim163 π) (j l j' l' : Nat) (hs : j + l = j' + l')
    (he : (Ring163.ring163 LibInt.intR).mul (pw (Ring163.ring163 LibInt.intR) π j) (pw (Ring163.ring163 LibInt.intR) (cj π) l) = (Ring163.ring163 LibInt.intR).mul (pw (Ring163.ring163 LibInt.intR) π j') (pw (Ring163.ring163 LibInt.intR) (cj π) l')) : j = j' ∧ l = l' := by
  cases Nat.lt_or_ge j j' with
  | inl hlt =>
    exfalso
    match le_dest hlt with
    | ⟨d, hd⟩ =>
      have hl : l = l' + 1 + d := LibInt.nadd_right_cancel j (by rw [show l + j = j + l by lib_nat, hs, hd]; lib_nat)
      rw [hd, hl] at he
      exact distinct_lt3 P hp π hπ pπ j d l' he
  | inr hge =>
    cases Nat.lt_or_ge j' j with
    | inl hlt =>
      exfalso
      match le_dest hlt with
      | ⟨d, hd⟩ =>
        have hl : l' = l + 1 + d := LibInt.nadd_right_cancel j' (by rw [show l' + j' = j' + l' by lib_nat, ← hs, hd]; lib_nat)
        rw [hd, hl] at he
        exact distinct_lt3 P hp π hπ pπ j' d l he.symm
    | inr hle =>
      have e : j = j' := Nat.le_antisymm hle hge
      exact ⟨e, LibInt.nadd_right_cancel j (by rw [show l + j = j + l by lib_nat, hs, e]; lib_nat)⟩

def w3 (π : Int × Int) (x : Nat × Nat) : Int × Int := (Ring163.ring163 LibInt.intR).mul (pw (Ring163.ring163 LibInt.intR) π x.1) (pw (Ring163.ring163 LibInt.intR) (cj π) x.2)

theorem w3_PD (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim163 π) (k : Nat) (x : Nat × Nat) (hx : x.1 + x.2 = k) :
    PD163 ((P + 1 + 1) ^ k) (w3 π x) := by
  refine ⟨?_, ?_⟩
  · rw [← nrm_cast]; unfold w3
    rw [nrm_mul, nrm_pw, nrm_pw, nrm_cj, hπ, npow_add, hx]
  · exact prim_mul _ _ (prim163_pow π pπ _) (prim163_pow (cj π) (prim_cj π pπ) _)

/-- **c_W(p^k) = Σ_{j+l=k} W(π^j π̄^l).** -/
theorem cw3_pk (W : Int × Int → Int × Int) (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int)
    (hπ : nrm π = P + 1 + 1) (pπ : Prim163 π) (k : Nat) :
    cw163 W ((P + 1 + 1) ^ k) = sumK (Ring163.ring163 LibInt.intR) (fun x => W (w3 π x)) (HeckePrime.Wl k) := by
  have hI : ∀ z, I163 ((P + 1 + 1) ^ k) z = sumK (Ring163.ring163 LibInt.intR) (fun x => delta (Ring163.ring163 LibInt.intR) z (w3 π x)) (HeckePrime.Wl k) := fun z => by
    by_cases hz : PD163 ((P + 1 + 1) ^ k) z
    · rw [I163_pos _ _ hz]
      have hN : nrm z = (P + 1 + 1) ^ k := by unfold nrm; rw [hz.1]; rfl
      match primary_only3 P hp π hπ pπ k z hN hz.2 with
      | ⟨j, l, hjl, hx⟩ =>
        have hz' : z = w3 π (j, l) := hx
        rw [HeckePrime.sumK_ext_all (Ring163.ring163 LibInt.intR) k _ (fun x => delta (Ring163.ring163 LibInt.intR) x (j, l)) (fun x hxk => by
          unfold delta
          by_cases hxe : x = (j, l)
          · rw [ite_pos' _ _ hxe, ite_pos' _ _ (by rw [hz', hxe])]
          · rw [ite_neg' _ _ hxe, ite_neg' _ _ (fun e => hxe (by
              have d := distinct3 P hp π hπ pπ j l x.1 x.2 (hjl.trans hxk.symm) (hz'.symm.trans e)
              exact Prod.ext d.1.symm d.2.symm))]) _ (HeckePrime.allk_Wl k),
          HeckePrime.count_Wl (Ring163.ring163 LibInt.intR) k j l hjl]
    · rw [I163_neg _ _ hz]
      rw [HeckePrime.sumK_ext_all (Ring163.ring163 LibInt.intR) k _ (fun _ => (Ring163.ring163 LibInt.intR).zero) (fun x hxk => by
        unfold delta; rw [ite_neg' _ _ (fun e => hz (by rw [e]; exact w3_PD P π hπ pπ k x hxk))]) _ (HeckePrime.allk_Wl k)]
      exact (HeckePrime.zsumR (Ring163.ring163 LibInt.intR) _).symm
  unfold cw163
  rw [sumK_ext (Ring163.ring163 LibInt.intR) _ _ (fun z => by rw [hI z, sumK_mul])]
  rw [sumK_swap]
  refine HeckePrime.sumK_ext_all (Ring163.ring163 LibInt.intR) k _ _ (fun x hxk => ?_) _ (HeckePrime.allk_Wl k)
  have hb := abs_le163 (w3 π x) _ (w3_PD P π hπ pπ k x hxk).1
  exact HeckeMult.pick_box (Ring163.ring163 LibInt.intR) (fun z => W z) (w3 π x) _ hb.1 hb.2

theorem W_pow3 (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Ring163.ring163 LibInt.intR).mul α β) = (Ring163.ring163 LibInt.intR).mul (W α) (W β))
    (hW1 : W (Ring163.ring163 LibInt.intR).one = (Ring163.ring163 LibInt.intR).one) (z : Int × Int) :
    ∀ j, W (pw (Ring163.ring163 LibInt.intR) z j) = pw (Ring163.ring163 LibInt.intR) (W z) j
  | 0 => hW1
  | j + 1 => by
    show W ((Ring163.ring163 LibInt.intR).mul (pw (Ring163.ring163 LibInt.intR) z j) z) = (Ring163.ring163 LibInt.intR).mul (pw (Ring163.ring163 LibInt.intR) (W z) j) (W z)
    rw [hW, W_pow3 W hW hW1 z j]

theorem cw3_pk' (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Ring163.ring163 LibInt.intR).mul α β) = (Ring163.ring163 LibInt.intR).mul (W α) (W β))
    (hW1 : W (Ring163.ring163 LibInt.intR).one = (Ring163.ring163 LibInt.intR).one)
    (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim163 π) (k : Nat) :
    cw163 W ((P + 1 + 1) ^ k) = HeckePrime.Tg (Ring163.ring163 LibInt.intR) (W π) (W (cj π)) k := by
  rw [cw3_pk P W hp π hπ pπ k]
  exact sumK_ext _ _ _ (fun x => by unfold w3; rw [hW, W_pow3 W hW hW1, W_pow3 W hW hW1]) _

/-- **The Hecke recursion for every multiplicative weight on ℤ[ω].** -/
theorem cw3_rec (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Ring163.ring163 LibInt.intR).mul α β) = (Ring163.ring163 LibInt.intR).mul (W α) (W β))
    (hW1 : W (Ring163.ring163 LibInt.intR).one = (Ring163.ring163 LibInt.intR).one)
    (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim163 π) (k : Nat) :
    cw163 W ((P + 1 + 1) ^ (k + 2)) = (Ring163.ring163 LibInt.intR).add
      ((Ring163.ring163 LibInt.intR).mul ((Ring163.ring163 LibInt.intR).add (W π) (W (cj π))) (cw163 W ((P + 1 + 1) ^ (k + 1))))
      ((Ring163.ring163 LibInt.intR).neg ((Ring163.ring163 LibInt.intR).mul ((Ring163.ring163 LibInt.intR).mul (W π) (W (cj π))) (cw163 W ((P + 1 + 1) ^ k)))) := by
  rw [cw3_pk' P W hW hW1 hp π hπ pπ, cw3_pk' P W hW hW1 hp π hπ pπ, cw3_pk' P W hW hW1 hp π hπ pπ, HeckePrime.Tg_rec]

end HeckePrime163

#print axioms HeckePrime163.pow_ne0
#print axioms HeckePrime163.nrm_pw
#print axioms HeckePrime163.npow_add
#print axioms HeckePrime163.en_ne
#print axioms HeckePrime163.cancel_pw3
#print axioms HeckePrime163.no_assoc3
#print axioms HeckePrime163.no_div3
#print axioms HeckePrime163.distinct_lt3
#print axioms HeckePrime163.distinct3
#print axioms HeckePrime163.w3_PD
#print axioms HeckePrime163.cw3_pk
#print axioms HeckePrime163.W_pow3
#print axioms HeckePrime163.cw3_pk'
#print axioms HeckePrime163.cw3_rec
