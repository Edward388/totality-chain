/-
  lang/PhiInv — T43, cycle 483: the invariant of the squarefree induction (step I1, the base case).

  Inv(n, y, F) :⇔ for every prime r and k ≥ 1:  r^k | F  ⇔  (y has order n in ℤ/r  ∧  r^k | gN(y, n)).
    dv_base     r^(k+1) | X ⇒ r | X
    ord_prime   q prime, q | y, r | gN(y, q) ⇒ y has order q in ℤ/r
    inv_base    q prime, q | y ⇒ Inv(q, y, gN(y, q))
    step_dv     I2: Inv(n, y, F₀), Inv(n, y^q, F₁), q ∤ n, q | y ⇒ F₀ | F₁
    step_inv    I3: F₁ = F₀·F ⇒ Inv(n·q, y, F)   (n ≥ 2)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.PhiS
import lang.OrdQ
import lang.ValGeo

namespace PhiInv

open FTAChain ZMod Cheb TwoPrime

def Inv (n y F : Nat) : Prop :=
  ∀ l k, (∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1) →
    (Dv ((l + 1 + 1) ^ (k + 1)) F ↔
      (OrdQ.IsOrd (ring (l + 1)) (emb (ring (l + 1)) y) n ∧ Dv ((l + 1 + 1) ^ (k + 1)) (gN y n)))

theorem dv_base (r k X : Nat) (h : Dv (r ^ (k + 1)) X) : Dv r X := dv_trans _ _ _ ⟨r ^ k, rfl⟩ h

theorem ord_prime (j l y : Nat) (hq : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (hy : Dv (j + 1 + 1) y)
    (h : Dv (l + 1 + 1) (gN y (j + 1 + 1))) : OrdQ.IsOrd (ring (l + 1)) (emb (ring (l + 1)) y) (j + 1 + 1) := by
  have g1 := emb_dv (l + 1) _ h
  rw [emb_gN] at g1
  have p1 := PhiS.pw_of_geo (ring (l + 1)) _ _ g1
  obtain ⟨d, hd, hmin⟩ := Order.ord_exists (ring (l + 1)) _ (j + 1) p1
  have hO : OrdQ.IsOrd (ring (l + 1)) (emb (ring (l + 1)) y) (d + 1) :=
    ⟨hd, fun f hf => Order.ord_dvd (ring (l + 1)) _ d hd hmin f hf⟩
  rcases hq _ (hO.2 _ p1) with e | e
  · exfalso
    have hd0 : d = 0 := Nat.succ.inj e
    rw [hd0] at hd
    have hz : emb (ring (l + 1)) y = (ring (l + 1)).one := by
      calc emb (ring (l + 1)) y = (ring (l + 1)).mul (ring (l + 1)).one (emb (ring (l + 1)) y) := by lib_ring
        _ = _ := hd
    rw [hz, PhiS.geo_one] at g1
    have hlq := dv_of_emb (l + 1) _ g1
    rcases hq _ hlq with e1 | e1
    · exact Nat.noConfusion (Nat.succ.inj e1)
    · rw [← e1] at hy
      have hz0 := emb_dv (l + 1) y hy
      rw [hz] at hz0
      apply dv_one_absurd l
      apply dv_of_emb (l + 1) 1
      show (ring (l + 1)).add (ring (l + 1)).zero (ring (l + 1)).one = _
      rw [hz0]; lib_ring
  · rw [e] at hO; exact hO

theorem inv_base (j y : Nat) (hq : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (hy : Dv (j + 1 + 1) y) :
    Inv (j + 1 + 1) y (gN y (j + 1 + 1)) := fun l k _ =>
  ⟨fun h => ⟨ord_prime j l y hq hy (dv_base _ k _ h), h⟩, fun h => h.2⟩

/-- r | gN(y, q) is impossible when y has order n in ℤ/r and q ∤ n (q prime, q | y). -/
theorem ndv_gNq (j l y n : Nat) (hq : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (hy : Dv (j + 1 + 1) y)
    (hqn : Dv (j + 1 + 1) n → False) (hO : OrdQ.IsOrd (ring (l + 1)) (emb (ring (l + 1)) y) n) :
    Dv (l + 1 + 1) (gN y (j + 1 + 1)) → False := fun h =>
  hqn ((ord_prime j l y hq hy h).2 _ hO.1)

theorem gN_swap (y n q : Nat) : gN y (n * q) = gN y q * gN (y ^ q) n := by
  rw [Nat.mul_comm n q, gN_split]

/-- **I2**: Inv(n, y^q, F₁), Inv(n, y, F₀), q ∤ n ⇒ F₀ | F₁. -/
theorem step_dv (j n y F0 F1 : Nat) (hq : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (hy : Dv (j + 1 + 1) y)
    (hqn : Dv (j + 1 + 1) n → False) (hn : 1 ≤ n) (hF0 : 1 ≤ F0)
    (I0 : Inv n y F0) (I1 : Inv n (y ^ (j + 1 + 1)) F1) : Dv F0 F1 := by
  refine Val.dv_of_local F0 F0 F1 (Nat.le_refl F0) hF0 (fun l k hr hk => ?_)
  match k, hk with
  | 0, _ => exact ⟨F1, (Nat.mul_one F1).symm⟩
  | k + 1, hk =>
    obtain ⟨hO, hg⟩ := (I0 l k hr).1 hk
    have hO1 : OrdQ.IsOrd (ring (l + 1)) (emb (ring (l + 1)) (y ^ (j + 1 + 1))) n := by
      rw [← ValGeo.pw_emb]; exact OrdQ.ord_pow _ _ n j hO hn hq hqn
    have hg2 : Dv ((l + 1 + 1) ^ (k + 1)) (gN y (j + 1 + 1) * gN (y ^ (j + 1 + 1)) n) := by
      rw [← gN_swap, gN_split]
      exact dv_trans _ _ _ hg ⟨gN (y ^ n) (j + 1 + 1), Nat.mul_comm _ _⟩
    have hg3 := Val.ppow_cancel l _ hr (ndv_gNq j l y n hq hy hqn hO) (k + 1) _ hg2
    exact (I1 l k hr).2 ⟨hO1, hg3⟩

theorem no_one (c a : Nat) (h : 1 = c * (a + 1 + 1)) : False := by
  match c, h with
  | 0, h => exact Nat.noConfusion (h.trans (Nat.zero_mul _))
  | c + 1, h =>
    have e : 0 = c * (a + 1 + 1) + a + 1 := Nat.succ.inj (h.trans (by lib_nat))
    exact Nat.noConfusion e

/-- If r | y then y has no finite order n ≥ 1 in ℤ/r. -/
theorem ndv_of_ord (l y n : Nat) (hn : 1 ≤ n) (hO : OrdQ.IsOrd (ring (l + 1)) (emb (ring (l + 1)) y) n)
    (hy : Dv (l + 1 + 1) y) : False := by
  obtain ⟨n', hn'⟩ := Cheb.le_dest2 1 n hn
  have h := hO.1
  rw [← hn', emb_dv (l + 1) y hy] at h
  have h0 : Frobenius.pw (ring (l + 1)) (ring (l + 1)).zero (n' + 1) = (ring (l + 1)).zero := by
    show (ring (l + 1)).mul (Frobenius.pw (ring (l + 1)) (ring (l + 1)).zero n') (ring (l + 1)).zero = _
    generalize Frobenius.pw (ring (l + 1)) (ring (l + 1)).zero n' = P; lib_ring
  rw [h0] at h
  apply dv_one_absurd l
  apply dv_of_emb (l + 1) 1
  show (ring (l + 1)).add (ring (l + 1)).zero (ring (l + 1)).one = _
  rw [← h]; lib_ring

/-- r^(v+1) | r^v · m ⇒ r | m. -/
theorem ppow_strip (r' m : Nat) : ∀ v, Dv ((r' + 1 + 1) ^ (v + 1)) ((r' + 1 + 1) ^ v * m) → Dv (r' + 1 + 1) m
  | 0, h => by
    obtain ⟨c, hc⟩ := h
    exact ⟨c, by rw [show m = (r' + 1 + 1) ^ 0 * m by show m = 1 * m; lib_nat, hc]; show c * (1 * (r' + 1 + 1)) = _; lib_nat⟩
  | v + 1, h => by
    apply ppow_strip r' m v
    apply Val.dv_cancel r' (v + 1)
    rw [show (r' + 1 + 1) * ((r' + 1 + 1) ^ v * m) = (r' + 1 + 1) ^ (v + 1) * m by
      show _ = (r' + 1 + 1) ^ v * (r' + 1 + 1) * m; generalize (r' + 1 + 1) ^ v = P; lib_nat]
    exact h

/-- **I3**: with F₁ = F₀ · F, the quotient F satisfies Inv(n·q, y, F). -/
theorem step_inv (j n' y F0 F1 F : Nat) (hq : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (hy : Dv (j + 1 + 1) y)
    (hF0 : 1 ≤ F0) (I0 : Inv (n' + 1 + 1) y F0) (I1 : Inv (n' + 1 + 1) (y ^ (j + 1 + 1)) F1) (hF : F1 = F0 * F) :
    Inv ((n' + 1 + 1) * (j + 1 + 1)) y F := by
  intro l k hr
  have hn1 : 1 ≤ n' + 1 + 1 := Nat.le_add_left 1 (n' + 1)
  have hpe : ∀ e, Frobenius.pw (ring (l + 1)) (emb (ring (l + 1)) y) e = emb (ring (l + 1)) (y ^ e) := ValGeo.pw_emb l y
  constructor
  · intro hk
    have hk1 : Dv ((l + 1 + 1) ^ (k + 1)) F1 := by rw [hF]; exact dv_mul_left F0 _ F hk
    obtain ⟨hO1, hg1⟩ := (I1 l k hr).1 hk1
    rw [← hpe] at hO1
    rcases OrdQ.ord_of_pow _ _ _ j hO1 hn1 hq with hO | hO
    · exfalso
      obtain ⟨v, m, hvm, hm⟩ := Val.split l F0 F0 (Nat.le_refl F0) hF0
      have hrq : Dv (l + 1 + 1) (j + 1 + 1) → False := fun hd => by
        rcases hq _ hd with e | e
        · exact Nat.noConfusion (Nat.succ.inj e)
        · rw [← e] at hy; exact ndv_of_ord l y _ hn1 hO hy
      obtain ⟨c, hc⟩ := hk
      have hv1 : Dv ((l + 1 + 1) ^ (v + 1)) F1 := ⟨m * c * (l + 1 + 1) ^ k, by
        rw [hF, hvm, hc]
        show (l + 1 + 1) ^ v * m * (c * ((l + 1 + 1) ^ k * (l + 1 + 1))) = m * c * (l + 1 + 1) ^ k * ((l + 1 + 1) ^ v * (l + 1 + 1))
        generalize (l + 1 + 1) ^ v = A; generalize (l + 1 + 1) ^ k = B; lib_nat⟩
      obtain ⟨_, hgv⟩ := (I1 l v hr).1 hv1
      have hg2 : Dv ((l + 1 + 1) ^ (v + 1)) (gN y ((n' + 1 + 1) * (j + 1 + 1)) * 1) := by
        rw [Nat.mul_one, gN_swap]; exact dv_mul_left _ _ _ hgv
      have hg3 := (ValGeo.gN_rpart l y (n' + 1 + 1) (j + 1 + 1) (v + 1) 1 hr hO.1 hrq).1 hg2
      rw [Nat.mul_one] at hg3
      have hF0v := (I0 l v hr).2 ⟨hO, hg3⟩
      rw [hvm] at hF0v
      exact hm (ppow_strip l m v hF0v)
    · refine ⟨hO, ?_⟩
      rw [gN_swap]
      exact dv_mul_left _ _ _ hg1
  · intro ⟨hO, hg⟩
    have hnd : Dv (l + 1 + 1) (gN y (j + 1 + 1)) → False := fun h => by
      obtain ⟨c, hc⟩ := hO.2 _ (ord_prime j l y hq hy h).1
      exact no_one c n' (mul_cancel (j + 1) 1 (c * (n' + 1 + 1)) (by
        show (j + 1 + 1) * 1 = _
        calc (j + 1 + 1) * 1 = c * ((n' + 1 + 1) * (j + 1 + 1)) := by rw [← hc]; lib_nat
          _ = _ := by lib_nat))
    rw [gN_swap] at hg
    have hg2 := Val.ppow_cancel l _ hr hnd (k + 1) _ hg
    have hO1 : OrdQ.IsOrd (ring (l + 1)) (emb (ring (l + 1)) (y ^ (j + 1 + 1))) (n' + 1 + 1) := by
      rw [← hpe]
      refine ⟨?_, fun f hf => ?_⟩
      · rw [OrdQ.pw_pw, Nat.mul_comm]; exact hO.1
      · rw [OrdQ.pw_pw] at hf
        obtain ⟨c, hc⟩ := hO.2 _ hf
        exact ⟨c, mul_cancel (j + 1) _ _ (hc.trans (by lib_nat))⟩
    have hF1 := (I1 l k hr).2 ⟨hO1, hg2⟩
    have hnF0 : Dv (l + 1 + 1) F0 → False := fun h => by
      have h' : Dv ((l + 1 + 1) ^ (0 + 1)) F0 := by rw [show (l + 1 + 1) ^ (0 + 1) = l + 1 + 1 from Val.pow1 _]; exact h
      obtain ⟨hOn, _⟩ := (I0 l 0 hr).1 h'
      obtain ⟨c, hc⟩ := hO.2 _ hOn.1
      exact no_one c j (mul_cancel (n' + 1) 1 (c * (j + 1 + 1)) (by
        calc (n' + 1 + 1) * 1 = c * ((n' + 1 + 1) * (j + 1 + 1)) := by rw [← hc]; lib_nat
          _ = _ := by lib_nat))
    rw [hF] at hF1
    exact Val.ppow_cancel l F0 hr hnF0 (k + 1) F hF1

end PhiInv

#print axioms PhiInv.dv_base
#print axioms PhiInv.ord_prime
#print axioms PhiInv.inv_base
#print axioms PhiInv.ndv_gNq
#print axioms PhiInv.gN_swap
#print axioms PhiInv.step_dv
#print axioms PhiInv.no_one
#print axioms PhiInv.ndv_of_ord
#print axioms PhiInv.ppow_strip
#print axioms PhiInv.step_inv
