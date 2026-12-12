/-
  lang/HeckePrime19 — T48/T50, cycle 664: **361a's Hecke character at split prime powers**: π ∈ H19 of prime norm p, W multiplicative:
  c_W(p^k) = Σ_{j+l=k} W(π)^j W(π̄)^l and the Hecke recursion.  (Port of HeckePrime3.)
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Prime19
import lang.HeckePrimeW

namespace HeckePrime19

open FTAChain DetChain LibInt LibGcd YMChain FiniteRecChain Frobenius Euc19 Prim19 Uniq19 Prime19 HeckeMult19

variable (P : Nat)

theorem pow_ne0 : ∀ j, (P + 1 + 1) ^ j ≠ 0
  | 0 => fun e => Nat.noConfusion e
  | j + 1 => fun e => by
    cases nat_mul_zero _ _ e with
    | inl h => exact pow_ne0 j h
    | inr h => exact Nat.noConfusion h

theorem nrm_pw (z : Int × Int) : ∀ j, nrm (pw (Ring19.ring19 LibInt.intR) z j) = nrm z ^ j
  | 0 => rfl
  | j + 1 => by
    show nrm ((Ring19.ring19 LibInt.intR).mul (pw (Ring19.ring19 LibInt.intR) z j) z) = nrm z ^ j * nrm z
    rw [nrm_mul, nrm_pw z j]

theorem npow_add (x : Nat) (a : Nat) : ∀ b, x ^ a * x ^ b = x ^ (a + b)
  | 0 => Nat.mul_one _
  | b + 1 => by
    show x ^ a * (x ^ b * x) = x ^ (a + b) * x
    rw [← npow_add x a b]; lib_nat

theorem en_ne (z : Int × Int) (N : Nat) (h : nrm z = N) (hN : N ≠ 0) : en z ≠ 0 := fun e => by
  apply hN; rw [← h]; unfold nrm; rw [e]; rfl

theorem cancel_pw3 (z : Int × Int) (hz : nrm z = P + 1 + 1) (j : Nat) (A B : Int × Int)
    (h : (Ring19.ring19 LibInt.intR).mul (pw (Ring19.ring19 LibInt.intR) z j) A = (Ring19.ring19 LibInt.intR).mul (pw (Ring19.ring19 LibInt.intR) z j) B) : A = B := by
  have h0 : (Ring19.ring19 LibInt.intR).mul (pw (Ring19.ring19 LibInt.intR) z j) ((Ring19.ring19 LibInt.intR).add A ((Ring19.ring19 LibInt.intR).neg B)) = (Ring19.ring19 LibInt.intR).zero := by
    rw [show (Ring19.ring19 LibInt.intR).mul (pw (Ring19.ring19 LibInt.intR) z j) ((Ring19.ring19 LibInt.intR).add A ((Ring19.ring19 LibInt.intR).neg B)) = (Ring19.ring19 LibInt.intR).add ((Ring19.ring19 LibInt.intR).mul (pw (Ring19.ring19 LibInt.intR) z j) A) ((Ring19.ring19 LibInt.intR).neg ((Ring19.ring19 LibInt.intR).mul (pw (Ring19.ring19 LibInt.intR) z j) B)) by lib_ring, h]; lib_ring
  have := Cop19.cancel_left _ _ (en_ne _ _ (by rw [nrm_pw, hz]) (pow_ne0 P j)) h0
  calc A = (Ring19.ring19 LibInt.intR).add ((Ring19.ring19 LibInt.intR).add A ((Ring19.ring19 LibInt.intR).neg B)) B := by lib_ring
    _ = B := by rw [this]; lib_ring

theorem no_assoc3 (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim19 π)
    (h : Dvd' π (cj π)) : False := by
  obtain ⟨c, hc⟩ := h
  have nc : nrm c = 1 := by
    have e : (P + 1 + 1) * nrm c = (P + 1 + 1) * 1 := by rw [← hπ, ← nrm_mul, ← hc, nrm_cj]; lib_nat
    exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ _) e
  have c1 := unit_one c π (nrm_one_eq c nc) pπ (by rw [(Ring19.ring19 LibInt.intR).mul_comm, ← hc]; exact prim_cj π pπ)
  rw [c1] at hc
  have hc2 : cj π = π := by rw [hc]; lib_ring
  obtain ⟨a, b⟩ := π
  have hb2 : -b = b := congrArg Prod.snd hc2
  have hb0 : b = 0 := QChar.int_two_zero b (by rw [show b + b = b + -(-b) by lib_int, hb2]; lib_int)
  have hen : en (a, b) = Int.ofNat (P + 1 + 1) := by rw [← nrm_cast, hπ]
  have hsq : Int.natAbs a * Int.natAbs a = P + 1 + 1 := Int.ofNat.inj (by
    rw [GaussEuclid.nas, ← hen]; show a * a = a * a + a * b + 5 * (b * b); rw [hb0]; lib_int)
  cases hp (Int.natAbs a) ⟨Int.natAbs a, hsq.symm⟩ with
  | inl h1' => rw [h1'] at hsq; exact Nat.noConfusion (Nat.succ.inj hsq).symm
  | inr h1' =>
    rw [h1'] at hsq
    have : (P + 1 + 1) * (P + 1 + 1) = (P + 1 + 1) * 1 := hsq.trans (Nat.mul_one _).symm
    have := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ _) this
    exact Nat.noConfusion (Nat.succ.inj this)

theorem no_div3 (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim19 π) :
    ∀ d, Dvd' π (pw (Ring19.ring19 LibInt.intR) (cj π) d) → False
  | 0, ⟨c, hc⟩ => by
    have : (P + 1 + 1) * nrm c = 1 := by rw [← hπ, ← nrm_mul, ← hc]; rfl
    cases h' : nrm c with
    | zero => rw [h'] at this; exact Nat.noConfusion this
    | succ b => rw [h', show (P + 1 + 1) * (b + 1) = (P + 1 + 1) * b + P + 1 + 1 by lib_nat] at this; exact Nat.noConfusion (Nat.succ.inj this)
  | d + 1, h => by
    cases eprime_div P hp π hπ _ _ h with
    | inl h1 => exact no_div3 hp π hπ pπ d h1
    | inr h1 => exact no_assoc3 P hp π hπ pπ h1

theorem distinct_lt3 (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim19 π) (j d l' : Nat)
    (h : (Ring19.ring19 LibInt.intR).mul (pw (Ring19.ring19 LibInt.intR) π j) (pw (Ring19.ring19 LibInt.intR) (cj π) (l' + 1 + d)) = (Ring19.ring19 LibInt.intR).mul (pw (Ring19.ring19 LibInt.intR) π (j + 1 + d)) (pw (Ring19.ring19 LibInt.intR) (cj π) l')) : False := by
  rw [show l' + 1 + d = l' + (1 + d) by lib_nat, HasseCM.pw_add' (Ring19.ring19 LibInt.intR) (cj π) l' (1 + d),
    show j + 1 + d = j + (1 + d) by lib_nat, HasseCM.pw_add' (Ring19.ring19 LibInt.intR) π j (1 + d)] at h
  have h' : (Ring19.ring19 LibInt.intR).mul (pw (Ring19.ring19 LibInt.intR) π j) ((Ring19.ring19 LibInt.intR).mul (pw (Ring19.ring19 LibInt.intR) (cj π) l') (pw (Ring19.ring19 LibInt.intR) (cj π) (1 + d)))
      = (Ring19.ring19 LibInt.intR).mul (pw (Ring19.ring19 LibInt.intR) π j) ((Ring19.ring19 LibInt.intR).mul (pw (Ring19.ring19 LibInt.intR) (cj π) l') (pw (Ring19.ring19 LibInt.intR) π (1 + d))) := by
    calc _ = (Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).mul (pw (Ring19.ring19 LibInt.intR) π j) (pw (Ring19.ring19 LibInt.intR) π (1 + d))) (pw (Ring19.ring19 LibInt.intR) (cj π) l') := h
      _ = _ := by lib_ring
  have h1 := cancel_pw3 P π hπ j _ _ h'
  have h2 := cancel_pw3 P (cj π) (by rw [nrm_cj, hπ]) l' _ _ h1
  apply no_div3 P hp π hπ pπ (1 + d)
  refine ⟨pw (Ring19.ring19 LibInt.intR) π d, ?_⟩
  rw [h2, show 1 + d = d + 1 by lib_nat]; show (Ring19.ring19 LibInt.intR).mul (pw (Ring19.ring19 LibInt.intR) π d) π = _; lib_ring

/-- **π^j π̄^l are distinct.** -/
theorem distinct3 (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim19 π) (j l j' l' : Nat) (hs : j + l = j' + l')
    (he : (Ring19.ring19 LibInt.intR).mul (pw (Ring19.ring19 LibInt.intR) π j) (pw (Ring19.ring19 LibInt.intR) (cj π) l) = (Ring19.ring19 LibInt.intR).mul (pw (Ring19.ring19 LibInt.intR) π j') (pw (Ring19.ring19 LibInt.intR) (cj π) l')) : j = j' ∧ l = l' := by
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

def w3 (π : Int × Int) (x : Nat × Nat) : Int × Int := (Ring19.ring19 LibInt.intR).mul (pw (Ring19.ring19 LibInt.intR) π x.1) (pw (Ring19.ring19 LibInt.intR) (cj π) x.2)

theorem w3_PD (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim19 π) (k : Nat) (x : Nat × Nat) (hx : x.1 + x.2 = k) :
    PD19 ((P + 1 + 1) ^ k) (w3 π x) := by
  refine ⟨?_, ?_⟩
  · rw [← nrm_cast]; unfold w3
    rw [nrm_mul, nrm_pw, nrm_pw, nrm_cj, hπ, npow_add, hx]
  · exact prim_mul _ _ (prim19_pow π pπ _) (prim19_pow (cj π) (prim_cj π pπ) _)

/-- **c_W(p^k) = Σ_{j+l=k} W(π^j π̄^l).** -/
theorem cw3_pk (W : Int × Int → Int × Int) (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int)
    (hπ : nrm π = P + 1 + 1) (pπ : Prim19 π) (k : Nat) :
    cw19 W ((P + 1 + 1) ^ k) = sumK (Ring19.ring19 LibInt.intR) (fun x => W (w3 π x)) (HeckePrime.Wl k) := by
  have hI : ∀ z, I19 ((P + 1 + 1) ^ k) z = sumK (Ring19.ring19 LibInt.intR) (fun x => delta (Ring19.ring19 LibInt.intR) z (w3 π x)) (HeckePrime.Wl k) := fun z => by
    by_cases hz : PD19 ((P + 1 + 1) ^ k) z
    · rw [I19_pos _ _ hz]
      have hN : nrm z = (P + 1 + 1) ^ k := by unfold nrm; rw [hz.1]; rfl
      match primary_only3 P hp π hπ pπ k z hN hz.2 with
      | ⟨j, l, hjl, hx⟩ =>
        have hz' : z = w3 π (j, l) := hx
        rw [HeckePrime.sumK_ext_all (Ring19.ring19 LibInt.intR) k _ (fun x => delta (Ring19.ring19 LibInt.intR) x (j, l)) (fun x hxk => by
          unfold delta
          by_cases hxe : x = (j, l)
          · rw [ite_pos' _ _ hxe, ite_pos' _ _ (by rw [hz', hxe])]
          · rw [ite_neg' _ _ hxe, ite_neg' _ _ (fun e => hxe (by
              have d := distinct3 P hp π hπ pπ j l x.1 x.2 (hjl.trans hxk.symm) (hz'.symm.trans e)
              exact Prod.ext d.1.symm d.2.symm))]) _ (HeckePrime.allk_Wl k),
          HeckePrime.count_Wl (Ring19.ring19 LibInt.intR) k j l hjl]
    · rw [I19_neg _ _ hz]
      rw [HeckePrime.sumK_ext_all (Ring19.ring19 LibInt.intR) k _ (fun _ => (Ring19.ring19 LibInt.intR).zero) (fun x hxk => by
        unfold delta; rw [ite_neg' _ _ (fun e => hz (by rw [e]; exact w3_PD P π hπ pπ k x hxk))]) _ (HeckePrime.allk_Wl k)]
      exact (HeckePrime.zsumR (Ring19.ring19 LibInt.intR) _).symm
  unfold cw19
  rw [sumK_ext (Ring19.ring19 LibInt.intR) _ _ (fun z => by rw [hI z, sumK_mul])]
  rw [sumK_swap]
  refine HeckePrime.sumK_ext_all (Ring19.ring19 LibInt.intR) k _ _ (fun x hxk => ?_) _ (HeckePrime.allk_Wl k)
  have hb := abs_le19 (w3 π x) _ (w3_PD P π hπ pπ k x hxk).1
  exact HeckeMult.pick_box (Ring19.ring19 LibInt.intR) (fun z => W z) (w3 π x) _ hb.1 hb.2

theorem W_pow3 (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Ring19.ring19 LibInt.intR).mul α β) = (Ring19.ring19 LibInt.intR).mul (W α) (W β))
    (hW1 : W (Ring19.ring19 LibInt.intR).one = (Ring19.ring19 LibInt.intR).one) (z : Int × Int) :
    ∀ j, W (pw (Ring19.ring19 LibInt.intR) z j) = pw (Ring19.ring19 LibInt.intR) (W z) j
  | 0 => hW1
  | j + 1 => by
    show W ((Ring19.ring19 LibInt.intR).mul (pw (Ring19.ring19 LibInt.intR) z j) z) = (Ring19.ring19 LibInt.intR).mul (pw (Ring19.ring19 LibInt.intR) (W z) j) (W z)
    rw [hW, W_pow3 W hW hW1 z j]

theorem cw3_pk' (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Ring19.ring19 LibInt.intR).mul α β) = (Ring19.ring19 LibInt.intR).mul (W α) (W β))
    (hW1 : W (Ring19.ring19 LibInt.intR).one = (Ring19.ring19 LibInt.intR).one)
    (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim19 π) (k : Nat) :
    cw19 W ((P + 1 + 1) ^ k) = HeckePrime.Tg (Ring19.ring19 LibInt.intR) (W π) (W (cj π)) k := by
  rw [cw3_pk P W hp π hπ pπ k]
  exact sumK_ext _ _ _ (fun x => by unfold w3; rw [hW, W_pow3 W hW hW1, W_pow3 W hW hW1]) _

/-- **The Hecke recursion for every multiplicative weight on ℤ[ω].** -/
theorem cw3_rec (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Ring19.ring19 LibInt.intR).mul α β) = (Ring19.ring19 LibInt.intR).mul (W α) (W β))
    (hW1 : W (Ring19.ring19 LibInt.intR).one = (Ring19.ring19 LibInt.intR).one)
    (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim19 π) (k : Nat) :
    cw19 W ((P + 1 + 1) ^ (k + 2)) = (Ring19.ring19 LibInt.intR).add
      ((Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).add (W π) (W (cj π))) (cw19 W ((P + 1 + 1) ^ (k + 1))))
      ((Ring19.ring19 LibInt.intR).neg ((Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).mul (W π) (W (cj π))) (cw19 W ((P + 1 + 1) ^ k)))) := by
  rw [cw3_pk' P W hW hW1 hp π hπ pπ, cw3_pk' P W hW hW1 hp π hπ pπ, cw3_pk' P W hW hW1 hp π hπ pπ, HeckePrime.Tg_rec]

end HeckePrime19

#print axioms HeckePrime19.pow_ne0
#print axioms HeckePrime19.nrm_pw
#print axioms HeckePrime19.npow_add
#print axioms HeckePrime19.en_ne
#print axioms HeckePrime19.cancel_pw3
#print axioms HeckePrime19.no_assoc3
#print axioms HeckePrime19.no_div3
#print axioms HeckePrime19.distinct_lt3
#print axioms HeckePrime19.distinct3
#print axioms HeckePrime19.w3_PD
#print axioms HeckePrime19.cw3_pk
#print axioms HeckePrime19.W_pow3
#print axioms HeckePrime19.cw3_pk'
#print axioms HeckePrime19.cw3_rec
