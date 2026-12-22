/-
  ym/LocBox — T45C-g5 step g5-9d: an arbitrary local observable in two periodic boxes.  F₀ lives on a finite list of
  links with coordinates below the half size K + 1, and the observable F₀′ of the box of half size K + 1 + d has the
  value of F₀ at the induced evaluation (ym/PlaqMap.ρE).  Then the translates S^a F₀ and the mirror images θ S^a F₀
  (ym/FamObs.O) in the two boxes correspond in the same way: S moves the link (t, c, μ) to (t + 1, c, μ), θ moves it
  to the mirror link (with a conjugation for time-like links), and both commute with the map of the boxes.
    coord_dec    every number below 2N² is a matrix coordinate
    ev_of_links  a polynomial on given links depends only on the link matrices there
    itS, ev_itS, sPow_itS   the iterated translation of evaluations
    val_two      the shifted observables in two boxes, from the link matrices
    lo_same, hi_same   **the translate and the mirror image are the same observable in both boxes**
  Lean 4 core only, no axioms.
-/
import ym.LatQuad
import ym.LinkShift

namespace LocBox

open YMChain (memL)
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem PlaqAlg PlaqEv HaarGenP ThetaDep TorusRefl LatEv
  LatPlaq TorusSh TimeShift TransW ThetaShiftP LinkShift BoxMap PlaqMap LatQuad

/-- **matrix coordinates** -/
theorem coord_dec (N r : Nat) (hr : r < 2 * N * N) :
    ∃ i j, i < N ∧ j < N ∧ (r = 2 * (i * N + j) ∨ r = 2 * (i * N + j) + 1) := by
  obtain ⟨m0, e0⟩ := dm_spec 2 (Nat.succ_pos 1) r
  have l0 : (dm 2 r).1 < N * N := LatSides.quot_lt (R := 2) e0 (by
    rw [show N * N * 2 = 2 * N * N by lib_nat]
    exact hr)
  have hN : 0 < N := by
    cases N with
    | zero => exact absurd l0 (by rw [Nat.zero_mul]; exact Nat.not_lt_zero _)
    | succ n => exact Nat.succ_pos n
  obtain ⟨m1, e1⟩ := dm_spec N hN (dm 2 r).1
  have l1 := LatSides.quot_lt e1 l0
  refine ⟨(dm N (dm 2 r).1).1, (dm N (dm 2 r).1).2, l1, m1, ?_⟩
  rw [← e1]
  cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ m0) with
  | inl g =>
    have z : (dm 2 r).2 = 0 := Nat.le_antisymm (Nat.le_of_lt_succ g) (Nat.zero_le _)
    rw [z] at e0
    exact Or.inl (e0.trans (Nat.mul_comm _ 2))
  | inr g =>
    rw [g] at e0
    exact Or.inr (e0.trans (congrArg (fun t => t + 1) (Nat.mul_comm _ 2)))

/-- **a polynomial on the links of P depends only on the link matrices there** -/
theorem ev_of_links (N H : Nat) (P : Lnk → Prop) (σ σ' : Nat → Q)
    (e : ∀ t c1 c2 c3 μ, P (t, c1, c2, c3, μ) → t < 2 * H → c1 < 2 * H → c2 < 2 * H → c3 < 2 * H → μ < 4 →
      ∀ i j, i < N → j < N → evCM σ (LM N H t c1 c2 c3 μ) i j = evCM σ' (LM N H t c1 c2 c3 μ) i j)
    (F : MP) (hF : VarsIn (LinkP N H P) F) : evP σ F = evP σ' F :=
  BlockDep.evP_on F (fun t ht v hv => by
    obtain ⟨t0, c1, c2, c3, μ, r, hp, h0, h1, h2, h3, hμ, hr, ev⟩ := hF t ht v hv
    obtain ⟨i, j, hi, hj, hc⟩ := coord_dec N r hr
    have m := e t0 c1 c2 c3 μ hp h0 h1 h2 h3 hμ i j hi hj
    unfold LatPlaq.LM at m
    rw [MatEval.ev_cmVar, MatEval.ev_cmVar] at m
    rw [ev]
    cases hc with
    | inl hc => rw [hc]; exact congrArg Prod.fst m
    | inr hc => rw [hc]; exact congrArg Prod.snd m)

/-! ## the iterated translation -/

def itS (N K : Nat) : Nat → (Nat → Q) → (Nat → Q)
  | 0, ρ => ρ
  | k + 1, ρ => itS N K k (ρS N K ρ)

theorem sPow_itS (N K : Nat) (F : MP) : ∀ (k : Nat) (ρ : Nat → Q), evP ρ (sPow N K k F) = evP (itS N K k ρ) F
  | 0, _ => rfl
  | k + 1, ρ => by
    show evP ρ (subst (ZShift.sS N K) (sPow N K k F)) = evP (itS N K k (ρS N K ρ)) F
    rw [evP_subst, ← sPow_itS N K F k (ρS N K ρ)]
    rfl

theorem ev_itS (N K c1 c2 c3 μ : Nat) (h1 : c1 < 2 * (K + 1)) (h2 : c2 < 2 * (K + 1)) (h3 : c3 < 2 * (K + 1))
    (hμ : μ < 4) (t i j : Nat) (hi : i < N) (hj : j < N) : ∀ (k : Nat) (ρ : Nat → Q), t + k < 2 * K + 2 →
    evCM (itS N K k ρ) (LM N (K + 1) t c1 c2 c3 μ) i j = evCM ρ (LM N (K + 1) (t + k) c1 c2 c3 μ) i j
  | 0, _, _ => rfl
  | k + 1, ρ, hk => by
    have hk' : t + k + 1 < 2 * K + 2 := hk
    show evCM (itS N K k (ρS N K ρ)) _ i j = _
    rw [ev_itS N K c1 c2 c3 μ h1 h2 h3 hμ t i j hi hj k (ρS N K ρ) (Nat.lt_of_succ_lt hk'),
      ev_sh N K ρ (t + k) c1 c2 c3 μ h1 h2 h3 hμ i j hi hj, ThetaShift.rho_succ (2 * K + 1) (t + k) (Nat.lt_of_succ_lt_succ hk')]
    rfl

/-! ## two boxes -/

/-- the links of F₀: times at most m, spatial coordinates below w -/
structure LB (m w : Nat) (Lk : List Lnk) : Prop where
  tm : ∀ l, memL l Lk → l.1 ≤ m
  sp : ∀ l, memL l Lk → l.2.1 < w ∧ l.2.2.1 < w ∧ l.2.2.2.1 < w

/-- **the shifted observables in two boxes**: equal values follow from equal link matrices -/
theorem val_two (N K K' d m a : Nat) (Lk : List Lnk) (e : K' + 1 = K + 1 + d) (lb : LB m (K + 1) Lk)
    (ham : m + a < K + 1) (F F' : MP) (hF : VarsIn (LinkP N (K + 1) (shP (fun x => memL x Lk) 0)) F)
    (hs : ∀ ρ, evP ρ F' = evP (ρE N (K + 1) d ρ) F) (σ σ' : Nat → Q)
    (hσ : ∀ t c1 c2 c3 μ, t ≤ m → c1 < K + 1 → c2 < K + 1 → c3 < K + 1 → μ < 4 → ∀ i j, i < N → j < N →
      evCM σ' (LM N (K' + 1) (t + a) c1 c2 c3 μ) i j = evCM σ (LM N (K + 1) (t + a) c1 c2 c3 μ) i j) :
    evP σ' (sPow N K' a F') = evP σ (sPow N K a F) := by
  have hKK : K + 1 ≤ K' + 1 := by rw [e]; exact Nat.le_add_right _ _
  have h2K : ∀ X : Nat, X + 1 ≤ 2 * X + 2 := fun X => Nat.le.intro (show X + 1 + (X + 1) = 2 * X + 2 by lib_nat)
  rw [sPow_itS, sPow_itS, hs]
  refine ev_of_links N (K + 1) _ _ _ (fun t c1 c2 c3 μ hp h0 h1 h2 h3 hμ i j hi hj => ?_) F hF
  obtain ⟨t0, hm, et⟩ := hp
  have et' : t = t0 := et
  have htm : t ≤ m := by rw [et']; exact lb.tm _ hm
  have hc := lb.sp _ hm
  have k1 : c1 < K + 1 := hc.1
  have k2 : c2 < K + 1 := hc.2.1
  have k3 : c3 < K + 1 := hc.2.2
  have hta : t + a < K + 1 := Nat.lt_of_le_of_lt (Nat.add_le_add_right htm a) ham
  have ht : t < K + 1 := Nat.lt_of_le_of_lt (Nat.le_add_right t a) hta
  have up : ∀ {c : Nat}, c < K + 1 → c < 2 * (K' + 1) := fun hc =>
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hc hKK) (le_two (K' + 1))
  rw [ev_emb N (K + 1) d _ t c1 c2 c3 μ h1 h2 h3 hμ i j hi hj, emb_lo (K + 1) d t ht, emb_lo (K + 1) d c1 k1,
    emb_lo (K + 1) d c2 k2, emb_lo (K + 1) d c3 k3, ← e,
    ev_itS N K' c1 c2 c3 μ (up k1) (up k2) (up k3) hμ t i j hi hj a σ'
      (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hta hKK) (h2K K')),
    ev_itS N K c1 c2 c3 μ h1 h2 h3 hμ t i j hi hj a σ (Nat.lt_of_lt_of_le hta (h2K K))]
  exact hσ t c1 c2 c3 μ htm k1 k2 k3 hμ i j hi hj

/-- **the translates correspond** -/
theorem lo_same (N K K' d m a : Nat) (Lk : List Lnk) (e : K' + 1 = K + 1 + d) (lb : LB m (K + 1) Lk)
    (ham : m + a < K + 1) (F F' : MP) (hF : VarsIn (LinkP N (K + 1) (shP (fun x => memL x Lk) 0)) F)
    (hs : ∀ ρ, evP ρ F' = evP (ρE N (K + 1) d ρ) F) (ρ : Nat → Q) :
    evP ρ (sPow N K' a F') = evP (ρE N (K + 1) d ρ) (sPow N K a F) := by
  refine val_two N K K' d m a Lk e lb ham F F' hF hs (ρE N (K + 1) d ρ) ρ
    (fun t c1 c2 c3 μ ht h1 h2 h3 hμ i j hi hj => ?_)
  have hta : t + a < K + 1 := Nat.lt_of_le_of_lt (Nat.add_le_add_right ht a) ham
  have up : ∀ {c : Nat}, c < K + 1 → c < 2 * (K + 1) := fun hc => Nat.lt_of_lt_of_le hc (le_two (K + 1))
  rw [ev_emb N (K + 1) d ρ (t + a) c1 c2 c3 μ (up h1) (up h2) (up h3) hμ i j hi hj, emb_lo (K + 1) d _ hta,
    emb_lo (K + 1) d c1 h1, emb_lo (K + 1) d c2 h2, emb_lo (K + 1) d c3 h3, ← e]

/-- the mirror times of the two boxes correspond -/
theorem hi_emb (K K' d s : Nat) (e : K' + 1 = K + 1 + d) (hs : s + 1 ≤ K + 1) :
    emb (K + 1) d (hi s (K + 1)) = hi s (K' + 1) := by
  rw [emb_hi (K + 1) d _ (hi_ge s (K + 1) hs), e]
  refine (hi_uniq s (K + 1 + d) _ ?_).symm
  rw [two_add, ← hi_add s (K + 1) hs]
  lib_nat

theorem hi_sum (s H : Nat) (hs : s + 1 ≤ H) : s + hi s H + 1 = 2 * H := by
  rw [← hi_add s H hs]
  lib_nat

/-- **the mirror images correspond** -/
theorem hi_same (N K K' d m a : Nat) (Lk : List Lnk) (e : K' + 1 = K + 1 + d) (lb : LB m (K + 1) Lk)
    (ham : m + a < K + 1) (ha0 : 0 < a) (F F' : MP) (hF : VarsIn (LinkP N (K + 1) (shP (fun x => memL x Lk) 0)) F)
    (hs : ∀ ρ, evP ρ F' = evP (ρE N (K + 1) d ρ) F) (ρ : Nat → Q) :
    evP ρ (subst (LatLim.sθL N (K' + 1)) (sPow N K' a F')) =
      evP (ρE N (K + 1) d ρ) (subst (LatLim.sθL N (K + 1)) (sPow N K a F)) := by
  rw [LatLim.ev_θ, LatLim.ev_θ]
  have hKK : K + 1 ≤ K' + 1 := by rw [e]; exact Nat.le_add_right _ _
  refine val_two N K K' d m a Lk e lb ham F F' hF hs _ _ (fun t c1 c2 c3 μ ht h1 h2 h3 hμ i j hi' hj => ?_)
  have hta : t + a < K + 1 := Nat.lt_of_le_of_lt (Nat.add_le_add_right ht a) ham
  have hta' : t + a < K' + 1 := Nat.lt_of_lt_of_le hta hKK
  have h0 : 0 < t + a := Nat.lt_of_lt_of_le ha0 (Nat.le_add_left a t)
  have up : ∀ {c : Nat}, c < K + 1 → c < 2 * (K + 1) := fun hc => Nat.lt_of_lt_of_le hc (le_two (K + 1))
  have up' : ∀ {c : Nat}, c < K + 1 → c < 2 * (K' + 1) := fun hc =>
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hc hKK) (le_two (K' + 1))
  -- a mirrored link of the two boxes at the mirror time of s
  have mir : ∀ s, s + 1 ≤ K + 1 → ∀ i j, i < N → j < N →
      evCM (ρE N (K + 1) d ρ) (LM N (K + 1) (hi s (K + 1)) c1 c2 c3 μ) i j =
        evCM ρ (LM N (K' + 1) (hi s (K' + 1)) c1 c2 c3 μ) i j := fun s hs' i j hi' hj => by
    rw [ev_emb N (K + 1) d ρ _ c1 c2 c3 μ (up h1) (up h2) (up h3) hμ i j hi' hj, hi_emb K K' d s e hs',
      emb_lo (K + 1) d c1 h1, emb_lo (K + 1) d c2 h2, emb_lo (K + 1) d c3 h3, ← e]
  generalize t + a = s at hta hta' h0
  cases Nat.decEq μ 0 with
  | isTrue z =>
    have mir' := mir s hta
    rw [z] at mir'
    have l := ev_time N (K + 1) (ρE N (K + 1) d ρ) s (hi s (K + 1)) c1 c2 c3 hta (hi_sum s _ hta) (up h1) (up h2) (up h3) i j hi' hj
    have l' := ev_time N (K' + 1) ρ s (hi s (K' + 1)) c1 c2 c3 hta' (hi_sum s _ hta') (up' h1) (up' h2) (up' h3) i j hi' hj
    rw [z]
    refine l'.trans (Eq.trans ?_ l.symm)
    exact congrArg (fun p : Q × Q => (p.1, ratR.neg p.2)) (mir' j i hj hi').symm
  | isFalse nz =>
    cases s with
    | zero => exact absurd h0 (Nat.lt_irrefl 0)
    | succ s =>
      have hs1 : s + 1 ≤ K + 1 := Nat.le_of_lt hta
      have hs2 : s + 1 ≤ K' + 1 := Nat.le_of_lt hta'
      have e1 : s + 1 + hi s (K + 1) = 2 * (K + 1) := by rw [← hi_sum s (K + 1) hs1]; lib_nat
      have e2 : s + 1 + hi s (K' + 1) = 2 * (K' + 1) := by rw [← hi_sum s (K' + 1) hs2]; lib_nat
      have l := ev_space N (K + 1) (ρE N (K + 1) d ρ) (s + 1) (hi s (K + 1)) c1 c2 c3 μ h0 hta e1 nz hμ (up h1) (up h2) (up h3) i j hi' hj
      have l' := ev_space N (K' + 1) ρ (s + 1) (hi s (K' + 1)) c1 c2 c3 μ h0 hta' e2 nz hμ (up' h1) (up' h2) (up' h3) i j hi' hj
      exact l'.trans ((mir s hs1 i j hi' hj).symm.trans l.symm)

end LocBox

#print axioms LocBox.coord_dec
#print axioms LocBox.ev_of_links
#print axioms LocBox.sPow_itS
#print axioms LocBox.ev_itS
#print axioms LocBox.val_two
#print axioms LocBox.lo_same
#print axioms LocBox.hi_same
