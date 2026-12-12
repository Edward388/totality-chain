/-
  ym/GenA7 — T45, G54: part of the generated proof of (A) (GenA7 split by cert/A/gen/split_gen.py).
  Lean 4 core only, no axioms.
-/
import ym.GenA7S00
import ym.GenA7S01
import ym.GenA7S02
import ym.GenA7S03
import ym.GenA7S04
import ym.GenA7S05
import ym.GenA7S06
import ym.GenA7S07
import ym.GenA7S08
import ym.GenA7S09
import ym.GenA7S10
import ym.GenA7S11
import ym.GenA7S12
import ym.GenA7S13
import ym.GenA7S14
import ym.GenA7S15
import ym.GenA7S16
import ym.GenA7S17
import ym.GenA7S18
import ym.GenA7S19
import ym.GenA7S20
import ym.GenA7S21
import ym.GenA7S22
import ym.GenA7S23
import ym.GenA7S24
import ym.GenA7S25
import ym.GenA7S26
import ym.GenA7S27
import ym.GenA7S28
import ym.GenA7S29
import ym.GenA7S30
import ym.GenA7S31
import ym.GenA7S32
import ym.GenA7S33
import ym.GenA7S34
import ym.GenA7S35
import ym.GenA7S36
import ym.GenA7S37
import ym.GenA7S38
import ym.GenA7S39
import ym.GenA7S40
import ym.GenA7S41
import ym.GenA7S42
import ym.GenA7S43
import ym.GenA7S44
import ym.GenA7S45
import ym.GenA7S46
import ym.GenA7S47
import ym.GenA7S48
import ym.GenA7S49
import ym.GenA7S50
import ym.GenA7S51
import ym.GenA7S52

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0

namespace GenA7

open YMChain QBinom CgWindow A1Ip A2Ip MigdalCone HeatPair

variable {R : Type} (K : DetChain.CRing R)

section final

variable (O : ORing K)

/-- **(A) at n = 7 for every length** (generated): a v-good X gives 81 c_7 c_9 ≤ 80 c_8² -/
theorem prod_lc (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X) (M : Nat) (hX : X.length = M + 2) :
    O.le (K.mul (LibRing.castN K 1215) (K.mul (cgc K X X 7) (cgc K X X 9)))
      (K.mul (LibRing.castN K 1200) (K.mul (cgc K X X 8) (cgc K X X 8))) := by
  have ⟨hb, hpos, hv, h0⟩ := hXg
  let x := co K X
  have hzY : ∀ t, M + 3 ≤ t → Zs K x t = K.zero := fun t ht => by
    cases t with
    | zero => exact absurd ht (Nat.not_succ_le_zero _)
    | succ t => exact HeatLR.co_out K X t (by rw [hX]; exact Nat.le_of_succ_le_succ ht)
  have hY : ∀ j, O.le K.zero (Zs K x j) := fun j => by cases j with
    | zero => exact O.le_refl _
    | succ j => exact hb j
  have hD : ∀ a k, O.le K.zero (Window.Dl K (Zs K x) a (a + k)) := fun a k =>
    Window.dl_nn_t K O F (Zs K x) hY (M + 3)
      (fun j hj => hpos j (by rw [hX]; exact Nat.lt_of_succ_lt_succ hj))
      hzY (CgWindow.VV_Zs K O x hv h0) a k
  have hT : ∀ a w, O.le K.zero (K.add (K.mul (Zs K x (a + 1)) (Zs K x (a + w))) (K.neg (K.mul (Zs K x a) (Zs K x (a + w + 1))))) := by
    intro a w
    rw [← Lagrange.tail_minor K (Zs K x) (M + 3) hzY a w (M + 3) (by lib_nat_le)]
    exact CauchyBinet2.sum_nn K O _ (fun i => by rw [show a + w + i = a + i + w by lib_nat]; exact hD (a + i) w) _
  have hxz : ∀ t, M + 1 + 1 ≤ t → x t = K.zero := A1C.hzX K X (M + 1) hX
  have cb0 := CauchyBinet2.cb_nonneg K O (Zs K (Zs K (Zs K (Zs K (Zs K (Zs K (Zs K x))))))) (Zs K (Zs K (Zs K (Zs K (Zs K (Zs K x)))))) (fun i => x (i + 1)) (fun i => x (i + 2)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg0 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg1 K O x hb hT hD h1 h10 i w))))
  have cn0 := SU2CharExp.cN_nn K O h1 42
  have cb1 := CauchyBinet2.cb_nonneg K O (Zs K (Zs K (Zs K (Zs K (Zs K (Zs K (Zs K x))))))) (fun i => x (i + 7)) x (fun i => x (i + 2)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg2 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg3 K O x hb hT hD h1 h10 i w))))
  have cn1 := SU2CharExp.cN_nn K O h1 16
  have cb2 := CauchyBinet2.cb_nonneg K O (Zs K (Zs K (Zs K (Zs K (Zs K (Zs K (Zs K x))))))) (Zs K (pv5 K x)) (fun i => x (i + 1)) (fun i => x (i + 2)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg4 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg1 K O x hb hT hD h1 h10 i w))))
  have cn2 := SU2CharExp.cN_nn K O h1 84
  have cb3 := CauchyBinet2.cb_nonneg K O (Zs K (Zs K (Zs K (Zs K (Zs K (Zs K (Zs K x))))))) (pv6 K x) (fun i => x (i + 1)) (fun i => x (i + 2)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg5 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg1 K O x hb hT hD h1 h10 i w))))
  have cn3 := SU2CharExp.cN_nn K O h1 120
  have cb4 := CauchyBinet2.cb_nonneg K O (Zs K (Zs K (Zs K (Zs K (Zs K (Zs K x)))))) (fun i => x (i + 5)) (fun i => x (i + 2)) (fun i => x (i + 3)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg6 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg7 K O x hb hT hD h1 h10 i w))))
  have cn4 := SU2CharExp.cN_nn K O h1 18
  have cb5 := CauchyBinet2.cb_nonneg K O (Zs K (Zs K (Zs K (Zs K (Zs K (Zs K x)))))) (fun i => x (i + 7)) x (fun i => x (i + 3)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg8 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg9 K O x hb hT hD h1 h10 i w))))
  have cn5 := SU2CharExp.cN_nn K O h1 44
  have cb6 := CauchyBinet2.cb_nonneg K O (Zs K (Zs K (Zs K (Zs K (Zs K x))))) (Zs K (pv3 K x)) (fun i => x (i + 3)) (fun i => x (i + 4)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg10 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg11 K O x hb hT hD h1 h10 i w))))
  have cn6 := SU2CharExp.cN_nn K O h1 92
  have cb7 := CauchyBinet2.cb_nonneg K O (Zs K (Zs K (Zs K x))) (Zs K (c1v K x)) (fun i => x (i + 5)) (fun i => x (i + 6)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg12 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg13 K O x hb hT hD h1 h10 i w))))
  have cn7 := SU2CharExp.cN_nn K O h1 102
  have cb8 := CauchyBinet2.cb_nonneg K O (Zs K x) x (Zs K (pv8 K x)) (Zs K (pv7 K x)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg14 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg15 K O x hb hT hD h1 h10 i w))))
  have cn8 := SU2CharExp.cN_nn K O h1 250
  have cb9 := CauchyBinet2.cb_nonneg K O (Zs K x) (fun i => x (i + 4)) (fun i => x (i + 5)) (fun i => x (i + 6)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg16 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg13 K O x hb hT hD h1 h10 i w))))
  have cn9 := SU2CharExp.cN_nn K O h1 44
  have cb10 := CauchyBinet2.cb_nonneg K O (Zs K x) (Zs K (c1v K x)) (fun i => x (i + 7)) (fun i => x (i + 6)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => O.mul_nonneg _ _ (sg17 K O x hb hT hD h1 h10 i w) (sg18 K O x hb hT hD h1 h10 i w)))
  have cn10 := SU2CharExp.cN_nn K O h1 18
  have cb11 := CauchyBinet2.cb_nonneg K O x (fun i => x (i + 2)) (Zs K (pv4 K (fun i => x (i + 2)))) (fun i => x (i + 7)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg3 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg19 K O x hb hT hD h1 h10 i w))))
  have cn11 := SU2CharExp.cN_nn K O h1 6
  have cb12 := CauchyBinet2.cb_nonneg K O x (fun i => x (i + 2)) (Zs K (pv4 K (fun i => x (i + 3)))) (Zs K (pv2 K (fun i => x (i + 3)))) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg3 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg20 K O x hb hT hD h1 h10 i w))))
  have cn12 := SU2CharExp.cN_nn K O h1 30
  have cb13 := CauchyBinet2.cb_nonneg K O x (fun i => x (i + 3)) (pv4 K (fun i => x (i + 3))) (fun i => x (i + 6)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg9 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg21 K O x hb hT hD h1 h10 i w))))
  have cn13 := SU2CharExp.cN_nn K O h1 22
  have cb14 := CauchyBinet2.cb_nonneg K O x (fun i => x (i + 3)) (Zs K (pv3 K (fun i => x (i + 2)))) (fun i => x (i + 7)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg9 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg22 K O x hb hT hD h1 h10 i w))))
  have cn14 := SU2CharExp.cN_nn K O h1 28
  have cb15 := CauchyBinet2.cb_nonneg K O (fun i => x (i + 1)) (fun i => x (i + 3)) (Zs K (pv2 K (fun i => x (i + 3)))) (fun i => x (i + 6)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg23 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg24 K O x hb hT hD h1 h10 i w))))
  have cn15 := SU2CharExp.cN_nn K O h1 12
  have cb16 := CauchyBinet2.cb_nonneg K O (fun i => x (i + 1)) (fun i => x (i + 3)) (Zs K (pv3 K (fun i => x (i + 1)))) (fun i => x (i + 7)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg23 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg25 K O x hb hT hD h1 h10 i w))))
  have cn16 := SU2CharExp.cN_nn K O h1 42
  have cb17 := CauchyBinet2.cb_nonneg K O (fun i => x (i + 1)) (fun i => x (i + 4)) (Zs K (pv2 K (fun i => x (i + 3)))) (fun i => x (i + 5)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg26 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg27 K O x hb hT hD h1 h10 i w))))
  have cn17 := SU2CharExp.cN_nn K O h1 10
  have cb18 := CauchyBinet2.cb_nonneg K O (fun i => x (i + 1)) (fun i => x (i + 4)) (Zs K (pv3 K (fun i => x (i + 1)))) (fun i => x (i + 6)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg26 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg28 K O x hb hT hD h1 h10 i w))))
  have cn18 := SU2CharExp.cN_nn K O h1 18
  have cb19 := CauchyBinet2.cb_nonneg K O (fun i => x (i + 1)) (fun i => x (i + 4)) (pv3 K (fun i => x (i + 2))) (fun i => x (i + 6)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg26 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg29 K O x hb hT hD h1 h10 i w))))
  have cn19 := SU2CharExp.cN_nn K O h1 6
  have cb20 := CauchyBinet2.cb_nonneg K O (fun i => x (i + 1)) (fun i => x (i + 4)) (Zs K (pv1 K (fun i => x (i + 3)))) (fun i => x (i + 6)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg26 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg30 K O x hb hT hD h1 h10 i w))))
  have cn20 := SU2CharExp.cN_nn K O h1 34
  have cb21 := CauchyBinet2.cb_nonneg K O (fun i => x (i + 1)) (fun i => x (i + 4)) (pv2 K (fun i => x (i + 3))) (fun i => x (i + 6)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg26 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg31 K O x hb hT hD h1 h10 i w))))
  have cn21 := SU2CharExp.cN_nn K O h1 12
  have cb22 := CauchyBinet2.cb_nonneg K O (fun i => x (i + 2)) (fun i => x (i + 3)) (Zs K (pv3 K (fun i => x (i + 1)))) (fun i => x (i + 6)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg7 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg28 K O x hb hT hD h1 h10 i w))))
  have cn22 := SU2CharExp.cN_nn K O h1 42
  have cb23 := CauchyBinet2.cb_nonneg K O (fun i => x (i + 2)) (fun i => x (i + 3)) (Zs K (pv5 K x)) (Zs K (pv4 K x)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg7 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg32 K O x hb hT hD h1 h10 i w))))
  have cn23 := SU2CharExp.cN_nn K O h1 708
  have cb24 := CauchyBinet2.cb_nonneg K O (fun i => x (i + 2)) (fun i => x (i + 4)) (fun i => x (i + 4)) (fun i => x (i + 6)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg33 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg34 K O x hb hT hD h1 h10 i w))))
  have cn24 := SU2CharExp.cN_nn K O h1 12
  have cb25 := CauchyBinet2.cb_nonneg K O (fun i => x (i + 2)) (fun i => x (i + 4)) (Zs K (pv2 K (fun i => x (i + 3)))) (fun i => x (i + 4)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg33 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg35 K O x hb hT hD h1 h10 i w))))
  have cn25 := SU2CharExp.cN_nn K O h1 80
  have cb26 := CauchyBinet2.cb_nonneg K O (fun i => x (i + 2)) (fun i => x (i + 4)) (Zs K (pv1 K (fun i => x (i + 3)))) (fun i => x (i + 5)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg33 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg36 K O x hb hT hD h1 h10 i w))))
  have cn26 := SU2CharExp.cN_nn K O h1 64
  have cb27 := CauchyBinet2.cb_nonneg K O (fun i => x (i + 2)) (fun i => x (i + 5)) (fun i => x (i + 4)) (fun i => x (i + 5)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg37 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg38 K O x hb hT hD h1 h10 i w))))
  have cn27 := SU2CharExp.cN_nn K O h1 28
  have cb28 := CauchyBinet2.cb_nonneg K O (fun i => x (i + 2)) (fun i => x (i + 5)) (pv3 K (fun i => x (i + 1))) (fun i => x (i + 5)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg37 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg39 K O x hb hT hD h1 h10 i w))))
  have cn28 := SU2CharExp.cN_nn K O h1 18
  have cb29 := CauchyBinet2.cb_nonneg K O (fun i => x (i + 2)) (fun i => x (i + 5)) (pv2 K (fun i => x (i + 2))) (fun i => x (i + 5)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg37 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg40 K O x hb hT hD h1 h10 i w))))
  have cn29 := SU2CharExp.cN_nn K O h1 12
  have cb30 := CauchyBinet2.cb_nonneg K O (fun i => x (i + 3)) (fun i => x (i + 4)) (fun i => x (i + 4)) (fun i => x (i + 5)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg11 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg38 K O x hb hT hD h1 h10 i w))))
  have cn30 := SU2CharExp.cN_nn K O h1 986
  have cb31 := CauchyBinet2.cb_nonneg K O (fun i => x (i + 3)) (fun i => x (i + 4)) (Zs K (pv2 K (fun i => x (i + 2)))) (fun i => x (i + 4)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg11 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg41 K O x hb hT hD h1 h10 i w))))
  have cn31 := SU2CharExp.cN_nn K O h1 12
  have cb32 := CauchyBinet2.cb_nonneg K O (fun i => x (i + 3)) (fun i => x (i + 4)) (pv1 K (fun i => x (i + 3))) (fun i => x (i + 5)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg11 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg42 K O x hb hT hD h1 h10 i w))))
  have cn32 := SU2CharExp.cN_nn K O h1 60
  have cb33 := CauchyBinet2.cb_nonneg K O (fun i => x (i + 3)) (fun i => x (i + 4)) (Zs K (pv4 K x)) (Zs K (pv3 K x)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg11 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg43 K O x hb hT hD h1 h10 i w))))
  have cn33 := SU2CharExp.cN_nn K O h1 2190
  have cb34 := CauchyBinet2.cb_nonneg K O (fun i => x (i + 3)) (fun i => x (i + 4)) (Zs K (pv4 K x)) (pv4 K x) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg11 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg44 K O x hb hT hD h1 h10 i w))))
  have cn34 := SU2CharExp.cN_nn K O h1 120
  have cb35 := CauchyBinet2.cb_nonneg K O (fun i => x (i + 3)) (fun i => x (i + 5)) (pv1 K (fun i => x (i + 3))) (fun i => x (i + 4)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg45 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg46 K O x hb hT hD h1 h10 i w))))
  have cn35 := SU2CharExp.cN_nn K O h1 160
  have cb36 := CauchyBinet2.cb_nonneg K O (fun i => x (i + 3)) (fun i => x (i + 6)) (pv1 K (fun i => x (i + 3))) (fun i => x (i + 3)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg47 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg48 K O x hb hT hD h1 h10 i w))))
  have cn36 := SU2CharExp.cN_nn K O h1 10
  have cb37 := CauchyBinet2.cb_nonneg K O (fun i => x (i + 4)) (fun i => x (i + 5)) (pv2 K x) (fun i => x (i + 5)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg38 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg49 K O x hb hT hD h1 h10 i w))))
  have cn37 := SU2CharExp.cN_nn K O h1 22
  have cb38 := CauchyBinet2.cb_nonneg K O (fun i => x (i + 4)) (fun i => x (i + 5)) (Zs K (pv3 K x)) (Zs K (pv2 K x)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg38 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg50 K O x hb hT hD h1 h10 i w))))
  have cn38 := SU2CharExp.cN_nn K O h1 810
  have cb39 := CauchyBinet2.cb_nonneg K O (fun i => x (i + 4)) (fun i => x (i + 5)) (Zs K (pv3 K x)) (pv3 K x) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg38 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg51 K O x hb hT hD h1 h10 i w))))
  have cn39 := SU2CharExp.cN_nn K O h1 14
  have cb40 := CauchyBinet2.cb_nonneg K O (fun i => x (i + 4)) (fun i => x (i + 6)) (pv1 K (fun i => x (i + 1))) (fun i => x (i + 4)) (M + 1 + 1 + 12) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg34 K O x hb hT hD h1 h10 i w)) (A1.nn_neg K O _ (sg52 K O x hb hT hD h1 h10 i w))))
  have cn40 := SU2CharExp.cN_nn K O h1 34
  have tot := (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn0 cb0) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn1 cb1) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn2 cb2) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn3 cb3) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn4 cb4) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn5 cb5) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn6 cb6) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn7 cb7) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn8 cb8) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn9 cb9) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn10 cb10) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn11 cb11) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn12 cb12) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn13 cb13) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn14 cb14) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn15 cb15) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn16 cb16) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn17 cb17) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn18 cb18) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn19 cb19) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn20 cb20) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn21 cb21) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn22 cb22) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn23 cb23) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn24 cb24) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn25 cb25) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn26 cb26) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn27 cb27) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn28 cb28) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn29 cb29) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn30 cb30) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn31 cb31) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn32 cb32) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn33 cb33) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn34 cb34) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn35 cb35) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn36 cb36) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn37 cb37) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn38 cb38) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn39 cb39) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn40 cb40) (O.le_refl K.zero))))))))))))))))))))))))))))))))))))))))))
  have id := ident K x (M + 1 + 1) hxz
  apply A1.le_of_sub_nn K O
  rw [A1C.cgc_ip K X (M + 1) 7 hX (pv7 K (co K X)) (psi7 K X) 12]
  rw [A1C.cgc_ip K X (M + 1) 8 hX (pv8 K (co K X)) (psi8 K X) 12]
  rw [A1C.cgc_ip K X (M + 1) 9 hX (pv9 K (co K X)) (psi9 K X) 12]
  show O.le K.zero _
  rw [id]; exact tot

end final

end GenA7

#print axioms GenA7.ident
#print axioms GenA7.prod_lc
