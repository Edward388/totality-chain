/-
  lib/PowList.lean — T46 shared library (G2066): convolution powers on integer lists, evaluated by the kernel, with
  soundness against LibCvPowLC.cpow (A^{⋆(m+1)}).

    powL T a m       a^{m+1} truncated to T coefficients (repeated LibConvList.mulT)
    cpow_low_ext     A = A' below T ⇒ cpow A m = cpow A' m below T
    powL_sound       t < T ⇒ nthD (powL T a m) t = cpow intR (nthD a) m t
    powG_sound       the same for the m+1-st power of a LibEtaQuotL.prodG product: computed from the list product
    demo             (1 − q)^{⋆3} = 1 − 3q + 3q² − q³ up to q⁵ by `decide +kernel`
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EtaQuotL
import lib.CvPowLC

namespace LibPowList
open DetChain LibRing LibConvAnti LibConvList LibConvBridge LibEtaQuotL LibConvEuler

def powL (T : Nat) (a : List Int) : Nat → List Int
  | 0 => a
  | m + 1 => mulT T a (powL T a m)

theorem cpow_low_ext (T : Nat) (A A' : Nat → Int) (h : ∀ j, j < T → A j = A' j) :
    ∀ m t, t < T → LibCvPowLC.cpow LibInt.intR A m t = LibCvPowLC.cpow LibInt.intR A' m t
  | 0, t, ht => h t ht
  | m + 1, t, ht => by
    show LibNewton.cv LibInt.intR A (LibCvPowLC.cpow LibInt.intR A m) t = LibNewton.cv LibInt.intR A' (LibCvPowLC.cpow LibInt.intR A' m) t
    rw [cv_conv LibInt.intR t A, cv_conv LibInt.intR t A',
      conv_low_ext LibInt.intR _ t A A' (fun j hj => h j (Nat.lt_of_le_of_lt hj ht))]
    exact conv_low_ext_r _ _ _ t (fun k hk => cpow_low_ext T A A' h m k (Nat.lt_of_le_of_lt hk ht))

/-- **Soundness of list powers.** -/
theorem powL_sound (T : Nat) (a : List Int) : ∀ m t, t < T → nthD (powL T a m) t = LibCvPowLC.cpow LibInt.intR (nthD a) m t
  | 0, _, _ => rfl
  | m + 1, t, ht => by
    show nthD (mulT T a (powL T a m)) t = LibNewton.cv LibInt.intR (nthD a) (LibCvPowLC.cpow LibInt.intR (nthD a) m) t
    rw [mulT_sound T a _ t ht, cv_conv LibInt.intR t]
    exact conv_low_ext_r _ _ _ t (fun k hk => powL_sound T a m k (Nat.lt_of_le_of_lt hk ht))

/-- **Powers of a list-computed product.** -/
theorem powG_sound (T : Nat) (L : List Fac) (m t : Nat) (ht : t < T) :
    nthD (powL T (prodGL T [1] L) m) t = LibCvPowLC.cpow LibInt.intR (prodG (nthD [1]) L) m t := by
  rw [powL_sound T _ m t ht]
  exact cpow_low_ext T _ _ (fun j hj => prodGL_sound T L [1] (nthD [1]) (fun _ _ => rfl) j hj) m t ht

theorem demo : powL 6 [1, -1] 2 = [1, -3, 3, -1, 0, 0] := by decide +kernel

end LibPowList

#print axioms LibPowList.cpow_low_ext
#print axioms LibPowList.powL_sound
#print axioms LibPowList.powG_sound
#print axioms LibPowList.demo
