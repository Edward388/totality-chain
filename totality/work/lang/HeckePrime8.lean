/-
  lang/HeckePrime8 — T48/T50, cycle 634: **256a's Hecke character at split prime powers**: p = a² + 2b² prime, π ∈ H8 of norm p,
  W multiplicative with W(1) = 1:  c_W(p^k) = Σ_{j+l=k} W(π)^j W(π̄)^l  and the Hecke recursion
    c_W(p^(k+2)) = (W(π) + W(π̄)) c_W(p^(k+1)) − W(π)W(π̄) c_W(p^k).        (Port of HeckePrime3.)
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Sq2Prime8
import lang.HeckePrimeW

namespace HeckePrime8

open FTAChain DetChain LibInt LibGcd YMChain FiniteRecChain Frobenius Sq2Euclid Sq2Prim8 Sq2Unique8 Sq2Prime8 HeckeMult8

variable (P : Nat)

theorem pow_ne0 : ∀ j, (P + 1 + 1) ^ j ≠ 0
  | 0 => fun e => Nat.noConfusion e
  | j + 1 => fun e => by
    cases nat_mul_zero _ _ e with
    | inl h => exact pow_ne0 j h
    | inr h => exact Nat.noConfusion h

theorem nrm_pw (z : Int × Int) : ∀ j, nrm (pw (Quad.quad LibInt.intR (-2)) z j) = nrm z ^ j
  | 0 => rfl
  | j + 1 => by
    show nrm ((Quad.quad LibInt.intR (-2)).mul (pw (Quad.quad LibInt.intR (-2)) z j) z) = nrm z ^ j * nrm z
    rw [nrm_mul, nrm_pw z j]

theorem npow_add (x : Nat) (a : Nat) : ∀ b, x ^ a * x ^ b = x ^ (a + b)
  | 0 => Nat.mul_one _
  | b + 1 => by
    show x ^ a * (x ^ b * x) = x ^ (a + b) * x
    rw [← npow_add x a b]; lib_nat

theorem en_ne (z : Int × Int) (N : Nat) (h : nrm z = N) (hN : N ≠ 0) : en z ≠ 0 := fun e => by
  apply hN; rw [← h]; exact Int.ofNat.inj (by rw [nrm_cast, e]; rfl)

theorem cancel_pw3 (z : Int × Int) (hz : nrm z = P + 1 + 1) (j : Nat) (A B : Int × Int)
    (h : (Quad.quad LibInt.intR (-2)).mul (pw (Quad.quad LibInt.intR (-2)) z j) A = (Quad.quad LibInt.intR (-2)).mul (pw (Quad.quad LibInt.intR (-2)) z j) B) : A = B := by
  have h0 : (Quad.quad LibInt.intR (-2)).mul (pw (Quad.quad LibInt.intR (-2)) z j) ((Quad.quad LibInt.intR (-2)).add A ((Quad.quad LibInt.intR (-2)).neg B)) = (Quad.quad LibInt.intR (-2)).zero := by
    rw [show (Quad.quad LibInt.intR (-2)).mul (pw (Quad.quad LibInt.intR (-2)) z j) ((Quad.quad LibInt.intR (-2)).add A ((Quad.quad LibInt.intR (-2)).neg B)) = (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).mul (pw (Quad.quad LibInt.intR (-2)) z j) A) ((Quad.quad LibInt.intR (-2)).neg ((Quad.quad LibInt.intR (-2)).mul (pw (Quad.quad LibInt.intR (-2)) z j) B)) by lib_ring, h]; lib_ring
  have := Sq2Coprime.cancel_left _ _ (en_ne _ _ (by rw [nrm_pw, hz]) (pow_ne0 P j)) h0
  calc A = (Quad.quad LibInt.intR (-2)).add ((Quad.quad LibInt.intR (-2)).add A ((Quad.quad LibInt.intR (-2)).neg B)) B := by lib_ring
    _ = B := by rw [this]; lib_ring

theorem no_assoc3 (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim8 π)
    (h : Dvd' π (cj π)) : False := by
  obtain ⟨c, hc⟩ := h
  have nc : nrm c = 1 := by
    have e : (P + 1 + 1) * nrm c = (P + 1 + 1) * 1 := by rw [← hπ, ← nrm_mul, ← hc, nrm_cj]; lib_nat
    exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ _) e
  have c1 := unit_one8 c π (nrm_one_eq c nc) pπ (by rw [(Quad.quad LibInt.intR (-2)).mul_comm, ← hc]; exact prim8_cj π pπ)
  rw [c1] at hc
  have hc2 : cj π = π := by rw [hc]; lib_ring
  obtain ⟨a, b⟩ := π
  have hb2 : -b = b := congrArg Prod.snd hc2
  have hb0 : b = 0 := QChar.int_two_zero b (by rw [show b + b = b + -(-b) by lib_int, hb2]; lib_int)
  have hen : en (a, b) = Int.ofNat (P + 1 + 1) := by rw [← nrm_cast, hπ]
  have hsq : Int.natAbs a * Int.natAbs a = P + 1 + 1 := Int.ofNat.inj (by
    rw [GaussEuclid.nas, ← hen]; show a * a = a * a + 2 * (b * b); rw [hb0]; lib_int)
  cases hp (Int.natAbs a) ⟨Int.natAbs a, hsq.symm⟩ with
  | inl h1' => rw [h1'] at hsq; exact Nat.noConfusion (Nat.succ.inj hsq).symm
  | inr h1' =>
    rw [h1'] at hsq
    have : (P + 1 + 1) * (P + 1 + 1) = (P + 1 + 1) * 1 := hsq.trans (Nat.mul_one _).symm
    have := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ _) this
    exact Nat.noConfusion (Nat.succ.inj this)

theorem no_div3 (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim8 π) :
    ∀ d, Dvd' π (pw (Quad.quad LibInt.intR (-2)) (cj π) d) → False
  | 0, ⟨c, hc⟩ => by
    have : (P + 1 + 1) * nrm c = 1 := by rw [← hπ, ← nrm_mul, ← hc]; rfl
    cases h' : nrm c with
    | zero => rw [h'] at this; exact Nat.noConfusion this
    | succ b => rw [h', show (P + 1 + 1) * (b + 1) = (P + 1 + 1) * b + P + 1 + 1 by lib_nat] at this; exact Nat.noConfusion (Nat.succ.inj this)
  | d + 1, h => by
    cases eprime_div P hp π hπ _ _ h with
    | inl h1 => exact no_div3 hp π hπ pπ d h1
    | inr h1 => exact no_assoc3 P hp π hπ pπ h1

theorem distinct_lt3 (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim8 π) (j d l' : Nat)
    (h : (Quad.quad LibInt.intR (-2)).mul (pw (Quad.quad LibInt.intR (-2)) π j) (pw (Quad.quad LibInt.intR (-2)) (cj π) (l' + 1 + d)) = (Quad.quad LibInt.intR (-2)).mul (pw (Quad.quad LibInt.intR (-2)) π (j + 1 + d)) (pw (Quad.quad LibInt.intR (-2)) (cj π) l')) : False := by
  rw [show l' + 1 + d = l' + (1 + d) by lib_nat, HasseCM.pw_add' (Quad.quad LibInt.intR (-2)) (cj π) l' (1 + d),
    show j + 1 + d = j + (1 + d) by lib_nat, HasseCM.pw_add' (Quad.quad LibInt.intR (-2)) π j (1 + d)] at h
  have h' : (Quad.quad LibInt.intR (-2)).mul (pw (Quad.quad LibInt.intR (-2)) π j) ((Quad.quad LibInt.intR (-2)).mul (pw (Quad.quad LibInt.intR (-2)) (cj π) l') (pw (Quad.quad LibInt.intR (-2)) (cj π) (1 + d)))
      = (Quad.quad LibInt.intR (-2)).mul (pw (Quad.quad LibInt.intR (-2)) π j) ((Quad.quad LibInt.intR (-2)).mul (pw (Quad.quad LibInt.intR (-2)) (cj π) l') (pw (Quad.quad LibInt.intR (-2)) π (1 + d))) := by
    calc _ = (Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (pw (Quad.quad LibInt.intR (-2)) π j) (pw (Quad.quad LibInt.intR (-2)) π (1 + d))) (pw (Quad.quad LibInt.intR (-2)) (cj π) l') := h
      _ = _ := by lib_ring
  have h1 := cancel_pw3 P π hπ j _ _ h'
  have h2 := cancel_pw3 P (cj π) (by rw [nrm_cj, hπ]) l' _ _ h1
  apply no_div3 P hp π hπ pπ (1 + d)
  refine ⟨pw (Quad.quad LibInt.intR (-2)) π d, ?_⟩
  rw [h2, show 1 + d = d + 1 by lib_nat]; show (Quad.quad LibInt.intR (-2)).mul (pw (Quad.quad LibInt.intR (-2)) π d) π = _; lib_ring

/-- **π^j π̄^l are distinct.** -/
theorem distinct3 (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim8 π) (j l j' l' : Nat) (hs : j + l = j' + l')
    (he : (Quad.quad LibInt.intR (-2)).mul (pw (Quad.quad LibInt.intR (-2)) π j) (pw (Quad.quad LibInt.intR (-2)) (cj π) l) = (Quad.quad LibInt.intR (-2)).mul (pw (Quad.quad LibInt.intR (-2)) π j') (pw (Quad.quad LibInt.intR (-2)) (cj π) l')) : j = j' ∧ l = l' := by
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

def w3 (π : Int × Int) (x : Nat × Nat) : Int × Int := (Quad.quad LibInt.intR (-2)).mul (pw (Quad.quad LibInt.intR (-2)) π x.1) (pw (Quad.quad LibInt.intR (-2)) (cj π) x.2)

theorem w3_PD (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim8 π) (k : Nat) (x : Nat × Nat) (hx : x.1 + x.2 = k) :
    PD8 ((P + 1 + 1) ^ k) (w3 π x) := by
  refine ⟨?_, ?_⟩
  · rw [← nrm_cast]; unfold w3
    rw [nrm_mul, nrm_pw, nrm_pw, nrm_cj, hπ, npow_add, hx]
  · exact prim8_mul _ _ (prim8_pow π pπ _) (prim8_pow (cj π) (prim8_cj π pπ) _)

/-- **c_W(p^k) = Σ_{j+l=k} W(π^j π̄^l).** -/
theorem cw3_pk (W : Int × Int → Int × Int) (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int)
    (hπ : nrm π = P + 1 + 1) (pπ : Prim8 π) (k : Nat) :
    cw8 W ((P + 1 + 1) ^ k) = sumK (Quad.quad LibInt.intR (-2)) (fun x => W (w3 π x)) (HeckePrime.Wl k) := by
  have hI : ∀ z, I8 ((P + 1 + 1) ^ k) z = sumK (Quad.quad LibInt.intR (-2)) (fun x => delta (Quad.quad LibInt.intR (-2)) z (w3 π x)) (HeckePrime.Wl k) := fun z => by
    by_cases hz : PD8 ((P + 1 + 1) ^ k) z
    · rw [I8_pos _ _ hz]
      have hN : nrm z = (P + 1 + 1) ^ k := Int.ofNat.inj (by rw [nrm_cast, hz.1])
      match primary_only3 P hp π hπ pπ k z hN hz.2 with
      | ⟨j, l, hjl, hx⟩ =>
        have hz' : z = w3 π (j, l) := hx
        rw [HeckePrime.sumK_ext_all (Quad.quad LibInt.intR (-2)) k _ (fun x => delta (Quad.quad LibInt.intR (-2)) x (j, l)) (fun x hxk => by
          unfold delta
          by_cases hxe : x = (j, l)
          · rw [ite_pos' _ _ hxe, ite_pos' _ _ (by rw [hz', hxe])]
          · rw [ite_neg' _ _ hxe, ite_neg' _ _ (fun e => hxe (by
              have d := distinct3 P hp π hπ pπ j l x.1 x.2 (hjl.trans hxk.symm) (hz'.symm.trans e)
              exact Prod.ext d.1.symm d.2.symm))]) _ (HeckePrime.allk_Wl k),
          HeckePrime.count_Wl (Quad.quad LibInt.intR (-2)) k j l hjl]
    · rw [I8_neg _ _ hz]
      rw [HeckePrime.sumK_ext_all (Quad.quad LibInt.intR (-2)) k _ (fun _ => (Quad.quad LibInt.intR (-2)).zero) (fun x hxk => by
        unfold delta; rw [ite_neg' _ _ (fun e => hz (by rw [e]; exact w3_PD P π hπ pπ k x hxk))]) _ (HeckePrime.allk_Wl k)]
      exact (HeckePrime.zsumR (Quad.quad LibInt.intR (-2)) _).symm
  unfold cw8
  rw [sumK_ext (Quad.quad LibInt.intR (-2)) _ _ (fun z => by rw [hI z, sumK_mul])]
  rw [sumK_swap]
  refine HeckePrime.sumK_ext_all (Quad.quad LibInt.intR (-2)) k _ _ (fun x hxk => ?_) _ (HeckePrime.allk_Wl k)
  have hb := abs_le8 (w3 π x) _ (w3_PD P π hπ pπ k x hxk).1
  exact HeckeMult.pick_box (Quad.quad LibInt.intR (-2)) (fun z => W z) (w3 π x) _ hb.1 hb.2

theorem W_pow3 (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Quad.quad LibInt.intR (-2)).mul α β) = (Quad.quad LibInt.intR (-2)).mul (W α) (W β))
    (hW1 : W (Quad.quad LibInt.intR (-2)).one = (Quad.quad LibInt.intR (-2)).one) (z : Int × Int) :
    ∀ j, W (pw (Quad.quad LibInt.intR (-2)) z j) = pw (Quad.quad LibInt.intR (-2)) (W z) j
  | 0 => hW1
  | j + 1 => by
    show W ((Quad.quad LibInt.intR (-2)).mul (pw (Quad.quad LibInt.intR (-2)) z j) z) = (Quad.quad LibInt.intR (-2)).mul (pw (Quad.quad LibInt.intR (-2)) (W z) j) (W z)
    rw [hW, W_pow3 W hW hW1 z j]

theorem cw3_pk' (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Quad.quad LibInt.intR (-2)).mul α β) = (Quad.quad LibInt.intR (-2)).mul (W α) (W β))
    (hW1 : W (Quad.quad LibInt.intR (-2)).one = (Quad.quad LibInt.intR (-2)).one)
    (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim8 π) (k : Nat) :
    cw8 W ((P + 1 + 1) ^ k) = HeckePrime.Tg (Quad.quad LibInt.intR (-2)) (W π) (W (cj π)) k := by
  rw [cw3_pk P W hp π hπ pπ k]
  exact sumK_ext _ _ _ (fun x => by unfold w3; rw [hW, W_pow3 W hW hW1, W_pow3 W hW hW1]) _

/-- **The Hecke recursion for every multiplicative weight on ℤ[ω].** -/
theorem cw3_rec (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Quad.quad LibInt.intR (-2)).mul α β) = (Quad.quad LibInt.intR (-2)).mul (W α) (W β))
    (hW1 : W (Quad.quad LibInt.intR (-2)).one = (Quad.quad LibInt.intR (-2)).one)
    (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (π : Int × Int) (hπ : nrm π = P + 1 + 1) (pπ : Prim8 π) (k : Nat) :
    cw8 W ((P + 1 + 1) ^ (k + 2)) = (Quad.quad LibInt.intR (-2)).add
      ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).add (W π) (W (cj π))) (cw8 W ((P + 1 + 1) ^ (k + 1))))
      ((Quad.quad LibInt.intR (-2)).neg ((Quad.quad LibInt.intR (-2)).mul ((Quad.quad LibInt.intR (-2)).mul (W π) (W (cj π))) (cw8 W ((P + 1 + 1) ^ k)))) := by
  rw [cw3_pk' P W hW hW1 hp π hπ pπ, cw3_pk' P W hW hW1 hp π hπ pπ, cw3_pk' P W hW hW1 hp π hπ pπ, HeckePrime.Tg_rec]

end HeckePrime8

#print axioms HeckePrime8.pow_ne0
#print axioms HeckePrime8.nrm_pw
#print axioms HeckePrime8.npow_add
#print axioms HeckePrime8.en_ne
#print axioms HeckePrime8.cancel_pw3
#print axioms HeckePrime8.no_assoc3
#print axioms HeckePrime8.no_div3
#print axioms HeckePrime8.distinct_lt3
#print axioms HeckePrime8.distinct3
#print axioms HeckePrime8.w3_PD
#print axioms HeckePrime8.cw3_pk
#print axioms HeckePrime8.W_pow3
#print axioms HeckePrime8.cw3_pk'
#print axioms HeckePrime8.cw3_rec
