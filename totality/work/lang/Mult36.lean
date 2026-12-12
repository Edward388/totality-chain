/-
  lang/Mult36 — T47/T50, cycle 623: **the coefficients of η(6z)⁴ (36a) are multiplicative**:
    c3(mn) = c3(m) c3(n)   for coprime m, n prime to 6,
  where c3 n = Σ_{x ≡ 1 (3), x² + 3y² = n} x = etaC36 n (Theta36, Eta36All).
    sum_pair     a sum in ℤ[ω] is the pair of the coordinate sums
    js_phi       for n odd: [β = (x + y, 2y) ∈ S, N β = n] = [x ≡ 1 (3), x² + 3y² = n]
    sumS         Σ_{β ∈ S, N β = n} β = (c3 n, 0)                     (β ↔ (x, y); Theta36.c3_xy, g3_zero)
    cw3_c3       cw3 W36 n = (c3 n, 0) for n prime to 6                 (Theta36W.cw3_w36)
    c3_mult      c3 multiplicative (HeckeMult3.hecke_mult3 with W36Mul.w36_mul)
    eta36_mult   the η(6z)⁴ coefficients are multiplicative
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Theta36W
import lang.Eta36All

namespace Mult36

open FTAChain DetChain LibInt LibGcd YMChain FiniteRecChain Frobenius EisEuclid EisPrim HeckeMult3 W36Mul Theta36W Theta36

theorem sum_pair {A : Type} (f : A → Int × Int) : ∀ l : List A,
    sumK (Cyclo3.cyc3 LibInt.intR) f l = (sumK LibInt.intR (fun a => (f a).1) l, sumK LibInt.intR (fun a => (f a).2) l)
  | [] => rfl
  | a :: l => by
    show (Cyclo3.cyc3 LibInt.intR).add (f a) (sumK (Cyclo3.cyc3 LibInt.intR) f l) = _
    rw [sum_pair f l]; rfl

def phi (p : Int × Int) : Int × Int := (p.1 + p.2, 2 * p.2)

theorem en_phi (x y : Int) : en (phi (x, y)) = x * x + 3 * (y * y) := by
  show (x + y) * (x + y) + -((x + y) * (2 * y)) + 2 * y * (2 * y) = _; lib_int

theorem js_phi (n : Nat) (hodd : ∃ k, Int.ofNat n = 2 * k + 1) (x y : Int) :
    JS n (phi (x, y)) = if P3 n (x, y) then (Cyclo3.cyc3 LibInt.intR).one else (Cyclo3.cyc3 LibInt.intR).zero := by
  unfold JS
  by_cases h : P3 n (x, y)
  · rw [ite_pos' _ _ h]
    obtain ⟨hn0, c, hc⟩ := h
    have hn : x * x + 3 * (y * y) = Int.ofNat n := hn0
    have hc' : x - 1 = 3 * c := hc
    have hxy : ∃ r, x + y - 1 = 2 * r := by
      obtain ⟨K, hK⟩ := hodd
      rcases GaussInt.int_even_odd x with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases GaussInt.int_even_odd y with ⟨b, hb⟩ | ⟨b, hb⟩
      · exact (GaussInt.int_odd_ne_even K (2 * a * a + 6 * b * b) (by rw [← hK, ← hn, ha, hb]; lib_int)).elim
      · exact ⟨a + b, by rw [ha, hb]; lib_int⟩
      · exact ⟨a + b, by rw [ha, hb]; lib_int⟩
      · exact (GaussInt.int_odd_ne_even K (2 * a * a + 2 * a + 6 * b * b + 6 * b + 2) (by rw [← hK, ← hn, ha, hb]; lib_int)).elim
    obtain ⟨r, hr⟩ := hxy
    rw [ite_pos' _ _ ⟨⟨⟨y, rfl⟩, ⟨r, hr⟩, ⟨2 * c, by show 2 * (x + y) - 2 * y - 2 = _; rw [show 2 * (x + y) - 2 * y - 2 = 2 * (x - 1) by lib_int, hc']; lib_int⟩⟩, by rw [en_phi, hn]⟩]
  · rw [ite_neg' _ _ h]
    rw [ite_neg' _ _ (fun hs => h ⟨by rw [← en_phi]; exact hs.2, by
      obtain ⟨_, _, ⟨c, hc⟩⟩ := hs.1
      have hc' : 2 * (x + y) - 2 * y - 2 = 3 * c := hc
      exact ⟨2 * c + -(x - 1), by
        calc x - 1 = 4 * (x - 1) + -(3 * (x - 1)) := by lib_int
          _ = 2 * (2 * (x + y) - 2 * y - 2) + -(3 * (x - 1)) := by lib_int
          _ = _ := by rw [hc']; lib_int⟩⟩)]

theorem natsq_le (a : Int) (b : Int) (n : Nat) (h : a * a + 3 * (b * b) = Int.ofNat n) : Int.natAbs a ≤ n ∧ Int.natAbs b ≤ n := by
  have h' : Int.natAbs a * Int.natAbs a + 3 * (Int.natAbs b * Int.natAbs b) = n := Int.ofNat.inj (by
    show Int.ofNat (Int.natAbs a * Int.natAbs a) + 3 * Int.ofNat (Int.natAbs b * Int.natAbs b) = _
    rw [GaussEuclid.nas, GaussEuclid.nas, h])
  constructor
  · exact Nat.le_trans (HeckeMult.le_sq _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h'))
  · exact Nat.le_trans (HeckeMult.le_sq _) (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.le_succ_of_le (Nat.le_succ 1)))) (Nat.le_add_left _ _)) (Nat.le_of_eq h'))

/-- **Σ_{β ∈ S, N β = n} β = (c3 n, 0)** for odd n. -/
theorem sumS (n : Nat) (hodd : ∃ k, Int.ofNat n = 2 * k + 1) :
    sumK (Cyclo3.cyc3 LibInt.intR) (fun β => (Cyclo3.cyc3 LibInt.intR).mul (JS n β) β) (box3 n) = (c3 n, 0) := by
  -- step 1: insert Σ_p δ(φ p, β)
  have st1 : ∀ β, (Cyclo3.cyc3 LibInt.intR).mul (JS n β) β =
      sumK (Cyclo3.cyc3 LibInt.intR) (fun p => (Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) β (phi p)) ((Cyclo3.cyc3 LibInt.intR).mul (JS n β) β)) (HeckeMult.box n) := fun β => by
    unfold JS
    by_cases h : InS β ∧ en β = Int.ofNat n
    · rw [ite_pos' _ _ h, ← sumK_mul]
      obtain ⟨⟨s, hs⟩, _, _⟩ := h.1
      have hs' : β.2 = 2 * s := hs
      have hq : (β.1 - s) * (β.1 - s) + 3 * (s * s) = Int.ofNat n := by
        rw [← h.2]; show _ = β.1 * β.1 + -(β.1 * β.2) + β.2 * β.2; rw [hs']; lib_int
      have hb := natsq_le _ _ n hq
      rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun p => delta (Cyclo3.cyc3 LibInt.intR) p (β.1 - s, s)) (fun p => by
        unfold delta
        by_cases e : p = (β.1 - s, s)
        · rw [ite_pos' _ _ e, ite_pos' _ _ (by rw [e]; exact Prod.ext (show β.1 = β.1 - s + s by lib_int) (show β.2 = 2 * s from hs'))]
        · rw [ite_neg' _ _ e, ite_neg' _ _ (fun (e' : β = phi p) => e (by
            obtain ⟨p1, p2⟩ := p
            have e1 : β.1 = p1 + p2 := congrArg Prod.fst e'
            have e2 : β.2 = 2 * p2 := congrArg Prod.snd e'
            have hp2 : p2 = s := two_cancel_int p2 s (by rw [← e2, hs'])
            exact Prod.ext (show p1 = β.1 - s by rw [e1, hp2]; lib_int) hp2))]),
        HeckeMult.count_box (Cyclo3.cyc3 LibInt.intR) (β.1 - s, s) n hb.1 hb.2]
      lib_ring
    · rw [ite_neg' _ _ h]
      rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun _ => (Cyclo3.cyc3 LibInt.intR).zero) (fun p => by lib_ring), zsum3]; lib_ring
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ st1, sumK_swap]
  -- step 2: Σ_β δ(β, φ p) JS β β = JS(φ p) φ p
  have st2 : ∀ p, sumK (Cyclo3.cyc3 LibInt.intR) (fun β => (Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) β (phi p)) ((Cyclo3.cyc3 LibInt.intR).mul (JS n β) β)) (box3 n) =
      (Cyclo3.cyc3 LibInt.intR).mul (JS n (phi p)) (phi p) := fun p => by
    by_cases h : InS (phi p) ∧ en (phi p) = Int.ofNat n
    · have hb := abs_le3 _ n h.2
      exact HeckeMult.pick_box (Cyclo3.cyc3 LibInt.intR) (fun β => (Cyclo3.cyc3 LibInt.intR).mul (JS n β) β) (phi p) _ hb.1 hb.2
    · have hz : JS n (phi p) = (Cyclo3.cyc3 LibInt.intR).zero := ite_neg' _ _ h
      rw [hz, sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun _ => (Cyclo3.cyc3 LibInt.intR).zero) (fun β => by
        unfold delta
        by_cases e : β = phi p
        · rw [ite_pos' _ _ e, e, hz]; lib_ring
        · rw [ite_neg' _ _ e]; lib_ring), zsum3]; lib_ring
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ st2]
  unfold HeckeMult.box; rw [HeckeMult.sumK_pairs]
  -- step 3: coordinates
  have st3 : ∀ x y, (Cyclo3.cyc3 LibInt.intR).mul (JS n (phi (x, y))) (phi (x, y)) = (H3 n (x, y), 2 * G3 n (x, y)) := fun x y => by
    rw [js_phi n hodd x y]; unfold H3 G3
    by_cases h : P3 n (x, y)
    · rw [ite_pos' _ _ h, ite_pos' _ _ h, ite_pos' _ _ h]
      apply Prod.ext
      · show 1 * (x + y) + -(0 * (2 * y)) = x + y; lib_int
      · show 1 * (2 * y) + 0 * (x + y) + -(0 * (2 * y)) = 2 * y; lib_int
    · rw [ite_neg' _ _ h, ite_neg' _ _ h, ite_neg' _ _ h]
      apply Prod.ext
      · show 0 * (x + y) + -(0 * (2 * y)) = 0; lib_int
      · show 0 * (2 * y) + 0 * (x + y) + -(0 * (2 * y)) = 2 * 0; lib_int
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun x => sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun y => st3 x y) _)]
  rw [sum_pair]
  rw [sumK_ext LibInt.intR _ _ (fun x => congrArg Prod.fst (sum_pair (fun y => (H3 n (x, y), 2 * G3 n (x, y))) (HeckeMult.zl n))),
    sumK_ext LibInt.intR (fun x => (sumK (Cyclo3.cyc3 LibInt.intR) (fun y => (H3 n (x, y), 2 * G3 n (x, y))) (HeckeMult.zl n)).2) _
      (fun x => congrArg Prod.snd (sum_pair (fun y => (H3 n (x, y), 2 * G3 n (x, y))) (HeckeMult.zl n)))]
  apply Prod.ext
  · exact (c3_xy n).symm
  · show sumK LibInt.intR (fun x => sumK LibInt.intR (fun y => 2 * G3 n (x, y)) (HeckeMult.zl n)) (HeckeMult.zl n) = 0
    rw [sumK_ext LibInt.intR _ (fun x => LibInt.intR.mul 2 (sumK LibInt.intR (fun y => G3 n (x, y)) (HeckeMult.zl n))) (fun x => by rw [mul_sumK]; rfl),
      ← mul_sumK, g3_zero]
    show (2 : Int) * 0 = 0; rfl

theorem cw3_c3 (n : Nat) (hodd : ∃ k, Int.ofNat n = 2 * k + 1) (h3 : C3 (Int.ofNat n)) : cw3 W36 n = (c3 n, 0) := by
  rw [cw3_w36 n hodd h3, sumS n hodd]

theorem odd_mul (a b : Int) (ha : ∃ k, a = 2 * k + 1) (hb : ∃ k, b = 2 * k + 1) : ∃ k, a * b = 2 * k + 1 := by
  obtain ⟨k, hk⟩ := ha; obtain ⟨l, hl⟩ := hb
  exact ⟨2 * k * l + k + l, by rw [hk, hl]; lib_int⟩

theorem c3_mul (a b : Int) (ha : C3 a) (hb : C3 b) : C3 (a * b) := by
  obtain ⟨k, hk | hk⟩ := ha <;> obtain ⟨l, hl | hl⟩ := hb
  · exact ⟨3 * k * l + k + l, Or.inl (by rw [hk, hl]; lib_int)⟩
  · exact ⟨3 * k * l + 2 * k + l, Or.inr (by rw [hk, hl]; lib_int)⟩
  · exact ⟨3 * k * l + k + 2 * l, Or.inr (by rw [hk, hl]; lib_int)⟩
  · exact ⟨3 * k * l + 2 * k + 2 * l + 1, Or.inl (by rw [hk, hl]; lib_int)⟩

/-- **c3(mn) = c3(m) c3(n)** for coprime m, n prime to 6. -/
theorem c3_mult (m n : Nat) (s t : Int) (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1)
    (om : ∃ k, Int.ofNat (m + 1) = 2 * k + 1) (on : ∃ k, Int.ofNat (n + 1) = 2 * k + 1)
    (hm : C3 (Int.ofNat (m + 1))) (hn : C3 (Int.ofNat (n + 1))) :
    c3 ((m + 1) * (n + 1)) = c3 (m + 1) * c3 (n + 1) := by
  have h := hecke_mult3 W36 w36_mul m n s t hst hm hn
  rw [cw3_c3 _ om hm, cw3_c3 _ on hn, cw3_c3 _ (odd_mul _ _ om on) (c3_mul _ _ hm hn)] at h
  have h1 : c3 ((m + 1) * (n + 1)) = c3 (m + 1) * c3 (n + 1) + -(0 * 0) := congrArg Prod.fst h
  rw [h1]; lib_int

/-- **The coefficients of η(6z)⁴ are multiplicative** (coprime arguments prime to 6). -/
theorem eta36_mult (m n : Nat) (s t : Int) (hst : s * Int.ofNat (m + 1) + t * Int.ofNat (n + 1) = 1)
    (om : ∃ k, Int.ofNat (m + 1) = 2 * k + 1) (on : ∃ k, Int.ofNat (n + 1) = 2 * k + 1)
    (hm : C3 (Int.ofNat (m + 1))) (hn : C3 (Int.ofNat (n + 1))) :
    Hecke36.etaC36 ((m + 1) * (n + 1)) = Hecke36.etaC36 (m + 1) * Hecke36.etaC36 (n + 1) := by
  rw [Theta36.eta36_all, Theta36.eta36_all, Theta36.eta36_all]
  exact c3_mult m n s t hst om on hm hn

end Mult36

#print axioms Mult36.sum_pair
#print axioms Mult36.en_phi
#print axioms Mult36.js_phi
#print axioms Mult36.natsq_le
#print axioms Mult36.sumS
#print axioms Mult36.cw3_c3
#print axioms Mult36.odd_mul
#print axioms Mult36.c3_mul
#print axioms Mult36.c3_mult
#print axioms Mult36.eta36_mult
