/-
  ym/TailBigM — T45, G56e-4b5 [T1] route (P): TailBig from a general index m. If −ΔG is nonnegative and
  nonincreasing from index m on, the first m terms of Alt(ΔG) are kept exactly and the rest costs at most ΔG_m:
      alt_add   Alt_{m+n}(H) = Alt_m(H) + (−1)^m Alt_n(H(m + ·))
      tj0_m     Alt_m(ΔG) + ΔG_m ≤ T_σ,m+n(φ_S)
      tj0_m_odd m odd:  Alt_m(ΔG) ≤ T_σ,m+n(φ_S)
  Lean 4 core only, no axioms.
-/
import ym.TailBig
import ym.AltAbs

namespace TailBigM

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem alt_add (H : Nat → R) (m : Nat) : ∀ n,
    BooleAlt.alt K H (m + n) = K.add (BooleAlt.alt K H m) (K.mul (AltSplit.sgn K m) (BooleAlt.alt K (fun i => H (m + i)) n))
  | 0 => by
    show BooleAlt.alt K H m = K.add (BooleAlt.alt K H m) (K.mul (AltSplit.sgn K m) K.zero)
    lib_ring
  | n + 1 => by
    have ih := alt_add H m n
    show K.add (BooleAlt.alt K H (m + n)) (K.mul (AltSplit.sgn K (m + n)) (H (m + n)))
      = K.add (BooleAlt.alt K H m) (K.mul (AltSplit.sgn K m)
          (K.add (BooleAlt.alt K (fun i => H (m + i)) n) (K.mul (AltSplit.sgn K n) (H (m + n)))))
    rw [ih, AltSplit.sgn_add]
    generalize BooleAlt.alt K (fun i => H (m + i)) n = A
    generalize BooleAlt.alt K H m = B
    generalize AltSplit.sgn K m = t
    generalize AltSplit.sgn K n = u
    lib_ring

theorem tj0_m (h : Nat → R) (σ m : Nat)
    (hnn : ∀ i, O.le K.zero (K.neg (BooleAlt.dlt K (TailJ0.Gj K h σ) (m + i))))
    (hdec : ∀ i, O.le (K.neg (BooleAlt.dlt K (TailJ0.Gj K h σ) (m + (i + 1))))
      (K.neg (BooleAlt.dlt K (TailJ0.Gj K h σ) (m + i)))) (n : Nat) :
    O.le (K.add (BooleAlt.alt K (BooleAlt.dlt K (TailJ0.Gj K h σ)) m) (BooleAlt.dlt K (TailJ0.Gj K h σ) m))
      (AltSplit.Tl K (TailLin.phi K h (cN K (σ + 1))) σ (m + n)) := by
  rw [TailJ0.tl_dlt, alt_add]
  have b : O.le K.zero (K.neg (BooleAlt.alt K (fun i => BooleAlt.dlt K (TailJ0.Gj K h σ) (m + i)) n)) ∧ O.le (K.neg (BooleAlt.alt K (fun i => BooleAlt.dlt K (TailJ0.Gj K h σ) (m + i)) n)) (K.neg (BooleAlt.dlt K (TailJ0.Gj K h σ) m)) := by
    have b0 := BooleBnd.alt_bnd K O (fun i => K.neg (BooleAlt.dlt K (TailJ0.Gj K h σ) (m + i))) hdec hnn n
    rw [TailBig.alt_neg] at b0
    exact b0
  have h0 : O.le K.zero (K.neg (BooleAlt.dlt K (TailJ0.Gj K h σ) m)) := hnn 0
  generalize (BooleAlt.alt K (fun i => BooleAlt.dlt K (TailJ0.Gj K h σ) (m + i)) n) = B at b ⊢
  generalize BooleAlt.alt K (BooleAlt.dlt K (TailJ0.Gj K h σ)) m = A
  generalize BooleAlt.dlt K (TailJ0.Gj K h σ) m = d at b h0 ⊢
  -- b : 0 ≤ −B ≤ −d,  h0 : 0 ≤ −d
  apply O.add_le_add _ _ _ _ (O.le_refl A)
  cases AltAbs.sgn_cases K m with
  | inl hs =>
    rw [hs, K.one_mul]
    -- d ≤ B  from  −B ≤ −d
    apply DiagCIg.le_of_sub K O
    refine O.le_trans _ _ _ (BDom.subNN K O _ _ b.2) (N0Close.le_eq K O _ _ ?_)
    lib_ring
  | inr hs =>
    rw [hs]
    -- d ≤ 0 ≤ −B
    refine O.le_trans _ _ _ (DiagCIg.le_of_sub K O _ _ (O.le_trans _ _ _ h0 (N0Close.le_eq K O _ _ ?_)))
      (O.le_trans _ _ _ b.1 (N0Close.le_eq K O _ _ ?_))
    · lib_ring
    · lib_ring

/-- odd m: no loss, Alt_m(ΔG) ≤ T_σ,m+n(φ_S) -/
theorem tj0_m_odd (h : Nat → R) (σ m : Nat) (hs : AltSplit.sgn K m = K.neg K.one)
    (hnn : ∀ i, O.le K.zero (K.neg (BooleAlt.dlt K (TailJ0.Gj K h σ) (m + i))))
    (hdec : ∀ i, O.le (K.neg (BooleAlt.dlt K (TailJ0.Gj K h σ) (m + (i + 1))))
      (K.neg (BooleAlt.dlt K (TailJ0.Gj K h σ) (m + i)))) (n : Nat) :
    O.le (BooleAlt.alt K (BooleAlt.dlt K (TailJ0.Gj K h σ)) m)
      (AltSplit.Tl K (TailLin.phi K h (cN K (σ + 1))) σ (m + n)) := by
  rw [TailJ0.tl_dlt, alt_add, hs]
  have b : O.le K.zero (K.neg (BooleAlt.alt K (fun i => BooleAlt.dlt K (TailJ0.Gj K h σ) (m + i)) n)) := by
    have b0 := (BooleBnd.alt_bnd K O (fun i => K.neg (BooleAlt.dlt K (TailJ0.Gj K h σ) (m + i))) hdec hnn n).1
    rw [TailBig.alt_neg] at b0
    exact b0
  generalize (BooleAlt.alt K (fun i => BooleAlt.dlt K (TailJ0.Gj K h σ) (m + i)) n) = B at b ⊢
  exact BTail3.le_add_nn K O _ _ _ rfl (O.le_trans _ _ _ b (N0Close.le_eq K O _ _ (by lib_ring)))

end TailBigM

#print axioms TailBigM.alt_add
#print axioms TailBigM.tj0_m
#print axioms TailBigM.tj0_m_odd
