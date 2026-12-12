/-
  ym/HeatAsmG — T45, G78m 6d(c) for every truncation length: the heat-product formula of HeatAsm/HeatAsmO without
  the condition L ≥ n + 1 (Nat subtraction in the ranges; short diagonals are empty):
    cgc_evenG   4q²c_{2p}(L)   = Σ_{c≤p} μ_{2c}   Σ_{t < L − (p+c)}   wgt(2p+2+2t, 2c)
    cgc_oddG    4q²c_{2p+1}(L) = Σ_{c≤p} μ_{2c+1} Σ_{t < L − (p+c+1)} wgt(2p+3+2t, 2c+1)
  Tools: win_short (a diagonal shorter than its parity offset is empty), sub_le_add (a − b ≤ e ⇒ a ≤ b + e),
  diag_evenG / diag_oddG (one diagonal at any length), stab (a sum whose terms vanish past N or past L).
  Lean 4 core only, no axioms.
-/
import ym.HeatAsmO

namespace HeatAsmG

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSplit CgCorr HeatR HeatCg HeatWin HeatAsm MigdalCone

variable {R : Type} (K : DetChain.CRing R)

theorem win_short (D e m : Nat) (w : Nat → R) (hm : m ≤ e) :
    QBinom.sumN K (fun i => K.mul (cN K (lp (D + 2 * e) (i + (i + D)))) (w i)) m = K.zero := by
  rw [ThetaDup3.sumN_ext_lt K _ (fun _ => K.zero) m
    (fun i hi => by rw [lp_even_lo D e i (Nat.lt_of_lt_of_le hi hm)]; show K.mul K.zero (w i) = K.zero; lib_ring),
    ThetaDup2.sumN_zero]

theorem sub_le_add (a b e : Nat) (h : a - b ≤ e) : a ≤ b + e := by
  cases Nat.le_total b a with
  | inl hb =>
    have := LibNatSub.add_sub_of_le hb
    rw [← this]
    exact Nat.add_le_add_left h b
  | inr hb => exact Nat.le_trans hb (Nat.le_add_right b e)

/-- one diagonal of the lp-window at any length m: the tail of w from e, of length m − e -/
theorem win_any (D e m : Nat) (w : Nat → R) :
    QBinom.sumN K (fun i => K.mul (cN K (lp (D + 2 * e) (i + (i + D)))) (w i)) m
      = QBinom.sumN K (fun t => w (e + t)) (m - e) := by
  cases Nat.le_total e m with
  | inl h =>
    obtain ⟨k, hk⟩ := LibNatSub.le_ex h
    subst hk
    rw [win_even K D e k w, LibNatSub.add_sub_l]
  | inr h =>
    rw [win_short K D e m w h, LibNatSub.sub_eq_zero h]
    try rfl

/-- an even diagonal D = 2c of c_{2(c+e)} at any length L -/
theorem diag_evenG (Q : R) (c e L : Nat) :
    QBinom.sumN K (fun i => cgw K Q (2 * (c + e)) (2 * c) i) (L - 2 * c)
      = QBinom.sumN K (fun t => wgt K Q (2 * (c + e) + 2 + 2 * t) (2 * c)) (L - (c + e + c)) := by
  rw [QBinom.sumN_ext K _ (fun i => K.mul (cN K (lp (2 * c + 2 * e) (i + (i + 2 * c))))
      (wgt K Q (i + (i + 2 * c) + 2) (2 * c))) (fun i => by
        show K.mul (cN K (Fusion.cg i (i + 2 * c) (2 * (c + e)))) _ = _
        rw [cg_near i (2 * c) (2 * (c + e)) (le2 c e), show 2 * (c + e) = 2 * c + 2 * e by lib_nat]) _,
    win_any K (2 * c) e (L - 2 * c) (fun i => wgt K Q (i + (i + 2 * c) + 2) (2 * c)),
    LibNatSub.sub_sub', show 2 * c + e = c + e + c by lib_nat]
  exact QBinom.sumN_ext K _ _ (fun t => by
    show wgt K Q (e + t + (e + t + 2 * c) + 2) (2 * c) = _
    rw [show e + t + (e + t + 2 * c) + 2 = 2 * (c + e) + 2 + 2 * t by lib_nat]) _

/-- an odd diagonal D = 2c+1 of c_{2(c+e)+1} at any length L -/
theorem diag_oddG (Q : R) (c e L : Nat) :
    QBinom.sumN K (fun i => cgw K Q (2 * (c + e) + 1) (2 * c + 1) i) (L - (2 * c + 1))
      = QBinom.sumN K (fun t => wgt K Q (2 * (c + e) + 3 + 2 * t) (2 * c + 1)) (L - (c + e + c + 1)) := by
  have hle : 2 * c + 1 ≤ 2 * (c + e) + 1 := Nat.succ_le_succ (le2 c e)
  rw [QBinom.sumN_ext K _ (fun i => K.mul (cN K (lp (2 * c + 1 + 2 * e) (i + (i + (2 * c + 1)))))
      (wgt K Q (i + (i + (2 * c + 1)) + 2) (2 * c + 1))) (fun i => by
        show K.mul (cN K (Fusion.cg i (i + (2 * c + 1)) (2 * (c + e) + 1))) _ = _
        rw [cg_near i (2 * c + 1) _ hle, show 2 * (c + e) + 1 = 2 * c + 1 + 2 * e by lib_nat]) _,
    win_any K (2 * c + 1) e (L - (2 * c + 1)) (fun i => wgt K Q (i + (i + (2 * c + 1)) + 2) (2 * c + 1)),
    LibNatSub.sub_sub', show 2 * c + 1 + e = c + e + c + 1 by lib_nat]
  exact QBinom.sumN_ext K _ _ (fun t => by
    show wgt K Q (e + t + (e + t + (2 * c + 1)) + 2) (2 * c + 1) = _
    rw [show e + t + (e + t + (2 * c + 1)) + 2 = 2 * (c + e) + 3 + 2 * t by lib_nat]) _

/-- a sum whose terms vanish from N on and from L on has the same value up to L and up to N -/
theorem stab (F : Nat → R) (N L : Nat) (h : ∀ D, N ≤ D ∨ L ≤ D → F D = K.zero) :
    QBinom.sumN K F L = QBinom.sumN K F N := by
  cases Nat.le_total L N with
  | inl hl =>
    obtain ⟨k, hk⟩ := LibNatSub.le_ex hl
    subst hk
    rw [ThetaDup4.sumN_split K F L k, sumN_zero_fn K _ (fun i => h (L + i) (Or.inr (Nat.le_add_right L i))) k,
      DetChain.add_zero']
  | inr hl =>
    obtain ⟨k, hk⟩ := LibNatSub.le_ex hl
    subst hk
    rw [ThetaDup4.sumN_split K F N k, sumN_zero_fn K _ (fun i => h (N + i) (Or.inl (Nat.le_add_right N i))) k,
      DetChain.add_zero']

/-- **even n, every length** -/
theorem cgc_evenG (Q : R) (p L : Nat) :
    K.mul (cN K 4) (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * p)) (pwR K (K.mul Q Q) 2))
      = QBinom.sumN K (fun c => mulS K (2 * c)
          (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) (L - (p + c)))) (p + 1) := by
  rw [cgc_heat]
  have hz : ∀ D, 2 * p + 1 ≤ D ∨ L ≤ D →
      mulS K D (QBinom.sumN K (fun i => cgw K Q (2 * p) D i) (L - D)) = K.zero := by
    intro D hD
    cases hD with
    | inl h =>
      rw [sumN_zero_fn K _ (fun j => by
        show K.mul (cN K (Fusion.cg j (j + D) (2 * p))) _ = K.zero
        rw [cg_far j _ _ h]
        show K.mul K.zero _ = K.zero
        lib_ring), mulS_zero]
    | inr h => rw [LibNatSub.sub_eq_zero h]; exact mulS_zero K D
  rw [stab K (fun D => mulS K D (QBinom.sumN K (fun i => cgw K Q (2 * p) D i) (L - D))) (2 * p + 1) L hz]
  rw [sumN_succ K _ (2 * p), sumN_eo, sumN_succ K _ p]
  have ho : QBinom.sumN K (fun c => mulS K (2 * c + 1)
      (QBinom.sumN K (fun j => cgw K Q (2 * p) (2 * c + 1) j) (L - (2 * c + 1)))) p = K.zero := by
    rw [ThetaDup3.sumN_ext_lt K _ (fun _ => K.zero) p (fun c hc => by
      match le_ex _ _ hc with
      | ⟨e, he⟩ =>
        show mulS K (2 * c + 1) (QBinom.sumN K (fun j => cgw K Q (2 * p) (2 * c + 1) j) (L - (2 * c + 1))) = K.zero
        rw [he, diag_odd, mulS_zero]), ThetaDup2.sumN_zero]
  have hev : ∀ c, c ≤ p → mulS K (2 * c) (QBinom.sumN K (fun j => cgw K Q (2 * p) (2 * c) j) (L - 2 * c))
      = mulS K (2 * c) (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) (L - (p + c))) := by
    intro c hc
    match le_ex _ _ hc with
    | ⟨e, he⟩ => rw [he, diag_evenG]
  rw [ho, ThetaDup3.sumN_ext_lt K _ (fun c => mulS K (2 * c)
      (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) (L - (p + c)))) p
      (fun c hc => hev c (Nat.le_of_lt hc))]
  rw [hev p (Nat.le_refl p)]
  generalize QBinom.sumN K (fun c => mulS K (2 * c)
      (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) (L - (p + c)))) p = S
  lib_ring

/-- **odd n, every length** -/
theorem cgc_oddG (Q : R) (p L : Nat) :
    K.mul (cN K 4) (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * p + 1)) (pwR K (K.mul Q Q) 2))
      = QBinom.sumN K (fun c => mulS K (2 * c + 1)
          (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) (L - (p + c + 1)))) (p + 1) := by
  rw [cgc_heat]
  have hz : ∀ D, 2 * (p + 1) ≤ D ∨ L ≤ D →
      mulS K D (QBinom.sumN K (fun i => cgw K Q (2 * p + 1) D i) (L - D)) = K.zero := by
    intro D hD
    cases hD with
    | inl h =>
      have h' : 2 * p + 1 < D :=
        Nat.lt_of_lt_of_le (by rw [show 2 * (p + 1) = 2 * p + 1 + 1 by lib_nat]; exact Nat.lt_succ_self _) h
      rw [sumN_zero_fn K _ (fun j => by
        show K.mul (cN K (Fusion.cg j (j + D) (2 * p + 1))) _ = K.zero
        rw [cg_far j _ _ h']
        show K.mul K.zero _ = K.zero
        lib_ring), mulS_zero]
    | inr h => rw [LibNatSub.sub_eq_zero h]; exact mulS_zero K D
  rw [stab K (fun D => mulS K D (QBinom.sumN K (fun i => cgw K Q (2 * p + 1) D i) (L - D))) (2 * (p + 1)) L hz]
  rw [sumN_eo]
  have he0 : QBinom.sumN K (fun c => mulS K (2 * c)
      (QBinom.sumN K (fun j => cgw K Q (2 * p + 1) (2 * c) j) (L - 2 * c))) (p + 1) = K.zero := by
    rw [ThetaDup3.sumN_ext_lt K _ (fun _ => K.zero) (p + 1) (fun c hc => by
      match le_ex _ _ (Nat.le_of_lt_succ hc) with
      | ⟨e, he⟩ =>
        show mulS K (2 * c) (QBinom.sumN K (fun j => cgw K Q (2 * p + 1) (2 * c) j) (L - 2 * c)) = K.zero
        rw [he, HeatAsmO.diag_evenO, mulS_zero]), ThetaDup2.sumN_zero]
  have hod : ∀ c, c ≤ p → mulS K (2 * c + 1)
      (QBinom.sumN K (fun j => cgw K Q (2 * p + 1) (2 * c + 1) j) (L - (2 * c + 1)))
      = mulS K (2 * c + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) (L - (p + c + 1))) := by
    intro c hc
    match le_ex _ _ hc with
    | ⟨e, he⟩ => rw [he, diag_oddG]
  rw [he0, K.zero_add]
  exact ThetaDup3.sumN_ext_lt K _ _ (p + 1) (fun c hc => hod c (Nat.le_of_lt_succ hc))

end HeatAsmG

#print axioms HeatAsmG.win_short
#print axioms HeatAsmG.sub_le_add
#print axioms HeatAsmG.win_any
#print axioms HeatAsmG.diag_evenG
#print axioms HeatAsmG.diag_oddG
#print axioms HeatAsmG.stab
#print axioms HeatAsmG.cgc_evenG
#print axioms HeatAsmG.cgc_oddG
