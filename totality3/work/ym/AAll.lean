/-
  ym/AAll — T45, G69: (A) at every index n for every v-good list of every length:
    (n+2)^2 c_n c_{n+2} <= (n+1)(n+3) c_{n+1}^2.
  n = 2Q+1: CBMKern.a_odd; n = 2Q+2: CBMOdd.a_even; n = 0: CB-M at N = 1,
    c_1^2 - c_0 c_2 - Mt(0,1)^2 = 2 box(-1,1) + (Mt(0,0) Mt(1,0) - Mt(0,1)^2)
  (the chain from g = -1 with one box, kernel CBMOdd.k0 0 >= 0, and Lagrange). Lean 4 core only, no axioms.
-/
import ym.CBMOdd

namespace AAll

open YMChain SU2Haar SU2Char Fusion MigdalCone CgSplit HeatPair QBinom

variable {R : Type} (K : DetChain.CRing R)

section
variable (X : List R)

/-- <y, x> = 2 Mt(0,1) -/
theorem ip_y00 (NN : Nat) (h : X.length + 1 ≤ NN) :
    CauchyBinet2.ip K (VGoodPair.yv K X) (CBMEven.wtm K X 0 0) NN
      = K.add (ReduceCBM.Mt K 0 1 X) (ReduceCBM.Mt K 0 1 X) := by
  obtain ⟨d, hd⟩ := CBMEven.le_dest _ _ h
  rw [hd, show X.length + 1 + d = X.length + d + 1 + 0 by lib_nat, CBMEven.ip_tm]
  rw [sumN_ext K _ (fun i => K.add (K.mul (VGoodTail.cm K X i) (co K X (i + 0 + 0)))
      (K.mul (co K X (i + 0)) (co K X (i + 0 + 1))))
    (fun i => by
      try dsimp only
      rw [VGoodTail.yv_eq]
      show K.mul (K.add (VGoodTail.cm K X i) (co K X (i + 1))) (co K X i)
        = K.add (K.mul (VGoodTail.cm K X i) (co K X i)) (K.mul (co K X i) (co K X (i + 1)))
      lib_ring), sumN_add K]
  have a1 : sumN K (fun i => K.mul (co K X (i + 0)) (co K X (i + 0 + 1))) (X.length + d + 1) = ReduceCBM.Mt K 0 1 X :=
    CBMEven.sum_mt K X 0 1 _ (Nat.le_succ_of_le (Nat.le_add_right _ _)) _ (fun _ => rfl)
  have a0 : sumN K (fun i => K.mul (VGoodTail.cm K X i) (co K X (i + 0 + 0))) (X.length + d + 1) = ReduceCBM.Mt K 0 1 X := by
    rw [sumN_shift K]
    show K.add (K.mul K.zero _) (sumN K (fun i => K.mul (co K X i) (co K X (i + 1 + 0 + 0))) (X.length + d)) = _
    have s0 := CBMEven.sum_mt K X 0 1 (X.length + d) (Nat.le_add_right _ _)
      (fun i => K.mul (co K X i) (co K X (i + 1 + 0 + 0))) (fun _ => rfl)
    rw [s0]
    lib_ring
  rw [a0, a1]

/-- CB-M at N = 1 as an identity -/
theorem one_id :
    LibRing.sub K (K.mul (cgc K X X 1) (cgc K X X 1)) (K.mul (cgc K X X 0) (cgc K X X 2))
      = K.add (K.mul (ReduceCBM.Mt K 0 1 X) (ReduceCBM.Mt K 0 1 X))
          (K.add (K.add (CBMOdd.cbox0 K X (X.length + 1) 1) (CBMOdd.cbox0 K X (X.length + 1) 1))
            (K.add (K.mul (ReduceCBM.Mt K 0 0 X) (ReduceCBM.Mt K 1 0 X))
              (K.neg (K.mul (ReduceCBM.Mt K 0 1 X) (ReduceCBM.Mt K 0 1 X))))) := by
  have c1 : cgc K X X 1 = K.add (CBMEven.sg K X 1 1) (CBMEven.sg K X 1 1) := CBMEven.c_odd K X 0
  have c0 : cgc K X X 0 = K.add (CBMEven.sg K X 2 0) (CBMEven.sg K X 0 1) := CBMEven.c_even K X 0
  have c2 : cgc K X X 2 = K.add (CBMEven.sg K X 2 1) (CBMEven.sg K X 0 2) := CBMEven.c_even K X 1
  rw [c1, c0, c2]
  unfold CBMOdd.cbox0
  have hN : X.length + 1 ≤ X.length + 1 := Nat.le_refl _
  have x1 : CauchyBinet2.ip K (co K X) (CBMEven.whw K X 1 1) (X.length + 1) = CBMEven.sg K X 1 1 :=
    CBMEven.hw_x K X 1 1 _ hN
  have x0 : CauchyBinet2.ip K (co K X) (CBMEven.whw K X 0 1) (X.length + 1) = CBMEven.sg K X 0 1 :=
    CBMEven.hw_x K X 1 0 _ hN
  have y1 : CauchyBinet2.ip K (VGoodPair.yv K X) (CBMEven.whw K X 1 1) (X.length + 1)
      = K.add (CBMEven.sg K X 2 0) (CBMEven.sg K X 0 2) := CBMEven.hw_y K X 0 0 _ hN
  have y0 : CauchyBinet2.ip K (VGoodPair.yv K X) (CBMEven.whw K X 0 1) (X.length + 1)
      = K.add (ReduceCBM.Mt K 0 1 X) (ReduceCBM.Mt K 0 1 X) := by
    have e3 : CauchyBinet2.ip K (VGoodPair.yv K X) (CBMEven.whw K X 0 1) (X.length + 1)
        = K.add (CauchyBinet2.ip K (VGoodPair.yv K X) (fun _ => K.zero) (X.length + 1))
            (CauchyBinet2.ip K (VGoodPair.yv K X) (CBMEven.wtm K X 0 0) (X.length + 1)) :=
      CBMEven.ip_add K (VGoodPair.yv K X) (fun _ => K.zero) (CBMEven.wtm K X 0 0) _
    rw [e3, CBMEven.ip_zero, ip_y00 K X _ hN]
    lib_ring
  rw [x1, x0, y1, y0]
  have g11 : CBMEven.sg K X 1 1 = K.add K.zero (ReduceCBM.Mt K 0 1 X) := rfl
  have g20 : CBMEven.sg K X 2 0 = K.zero := rfl
  have g01 : CBMEven.sg K X 0 1 = K.add K.zero (ReduceCBM.Mt K 0 0 X) := rfl
  have g21 : CBMEven.sg K X 2 1 = K.add K.zero (ReduceCBM.Mt K 0 2 X) := rfl
  have g02 : CBMEven.sg K X 0 2 = K.add (K.add K.zero (ReduceCBM.Mt K 0 2 X)) (ReduceCBM.Mt K 1 0 X) := rfl
  rw [g11, g20, g01, g21, g02]
  unfold LibRing.sub
  lib_ring

end

variable (O : ORing K)

theorem lag0 (X : List R) :
    O.le K.zero (K.add (K.mul (ReduceCBM.Mt K 0 0 X) (ReduceCBM.Mt K 1 0 X))
      (K.neg (K.mul (ReduceCBM.Mt K 0 1 X) (ReduceCBM.Mt K 0 1 X)))) := by
  rw [CBLib.mt_sum K 0 0 X X.length (Nat.le_refl _), CBLib.mt_sum K 1 0 X X.length (Nat.le_refl _),
    CBLib.mt_sum K 0 1 X X.length (Nat.le_refl _)]
  have L := Lagrange.lagrange K (fun i => co K X (i + 0)) (fun i => co K X (i + 1)) X.length
  have hm : O.le K.zero (Lagrange.msq K (fun i => co K X (i + 0)) (fun i => co K X (i + 1)) X.length) :=
    CauchyBinet2.sum_nn K O _ (fun j => CauchyBinet2.sum_nn K O _ (fun i => CBLib.sq_nn K O _) j) _
  exact O.le_trans _ _ _ hm (TripleE.le_of_eq' K O _ _ L.symm)

theorem cbm_one (X : List R) (hg : L1Full.Good K O X) :
    O.le (K.mul (ReduceCBM.Mt K 0 1 X) (ReduceCBM.Mt K 0 1 X))
      (LibRing.sub K (K.mul (cgc K X X 1) (cgc K X X 1)) (K.mul (cgc K X X 0) (cgc K X X 2))) := by
  rw [one_id K X]
  have pb' : O.le K.zero (K.add (CBMEven.cbsum K X (X.length + 1) 0 0) (CBMOdd.cbox0 K X (X.length + 1) (0 + 1))) := by
    rw [CBMOdd.chain0_dbl K X]
    exact CBMOdd.dbl_nn K O X hg _ (fun i m => CBMOdd.k0_nn K O X hg 0 i m) _
  have pb : O.le K.zero (CBMOdd.cbox0 K X (X.length + 1) 1) := by
    refine O.le_trans _ _ _ pb' (TripleE.le_of_eq' K O _ _ ?_)
    show K.add K.zero (CBMOdd.cbox0 K X (X.length + 1) 1) = _
    lib_ring
  have s := TopLC.add_nn K O _ _ (TopLC.add_nn K O _ _ pb pb) (lag0 K O X)
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.add_le_add _ _ _ _ (O.le_refl _) s)
  lib_ring

theorem par : ∀ n : Nat, n = 0 ∨ (∃ Q, n = Q + Q + 1) ∨ (∃ Q, n = Q + Q + 2)
  | 0 => Or.inl rfl
  | 1 => Or.inr (Or.inl ⟨0, rfl⟩)
  | n + 2 => by
    cases par n with
    | inl h => exact Or.inr (Or.inr ⟨0, by subst h; rfl⟩)
    | inr h =>
      cases h with
      | inl h => obtain ⟨Q, hQ⟩ := h; exact Or.inr (Or.inl ⟨Q + 1, by subst hQ; lib_nat⟩)
      | inr h => obtain ⟨Q, hQ⟩ := h; exact Or.inr (Or.inr ⟨Q + 1, by subst hQ; lib_nat⟩)

/-- **(A) at every index n for every v-good list of every length** -/
theorem a_all (X : List R) (hg : L1Full.Good K O X) (n : Nat) :
    O.le (K.mul (LibRing.castN K ((n + 2) * (n + 2))) (K.mul (cgc K X X n) (cgc K X X (n + 2))))
      (K.mul (LibRing.castN K ((n + 1) * (n + 3))) (K.mul (cgc K X X (n + 1)) (cgc K X X (n + 1)))) := by
  cases par n with
  | inl h =>
    subst h
    exact ReduceCBM.a_of_cbm K O X hg 0 0 1 (by decide) rfl (cbm_one K O X hg)
  | inr h =>
    cases h with
    | inl h => obtain ⟨Q, hQ⟩ := h; subst hQ; exact CBMKern.a_odd K O X hg Q
    | inr h => obtain ⟨Q, hQ⟩ := h; subst hQ; exact CBMOdd.a_even K O X hg Q

end AAll

#print axioms AAll.ip_y00
#print axioms AAll.one_id
#print axioms AAll.lag0
#print axioms AAll.cbm_one
#print axioms AAll.par
#print axioms AAll.a_all
