/-
  lang/DvdZero — a multiple of a monic g is zero in ℚ[y]/(g) (tool P1b'): the converse of ZPRed3.zero_dvd. With
  p = q' g and p = reduce g p + q g, the remainder r = (q' − q) g vanishes from index deg g on, and a multiple of a
  monic g with that property is 0 (PlaceQ.all_mod_s with modulus 0).
    cf_wg       (q' − q) g = q' g − q g, coefficientwise
    dvd_zero    (∀ i, p_i = (q' g)_i) ⇒ ZeroIn g p
  Lean 4 core plus lang/PlaceQ; proofs by hand, no axioms.
-/
import lang.PlaceQ

namespace DvdZero

open NumField ZPDeg ZPRed ZPRed2 ZPRed3 ZPMod GalFin

theorem cf_wg (q' q g : ZP) (i : Nat) :
    cf (mulZ (addZ q' (scZ (-1) q)) g) i = cf (mulZ q' g) i - cf (mulZ q g) i := by
  rw [cf_mul_addZ, mul_sc_left]
  lib_int

/-- **a multiple of a monic g is 0 in ℚ[y]/(g)**. -/
theorem dvd_zero (g p : ZP) (hg : Monic g) (q' : ZP) (h : ∀ i, cf p i = cf (mulZ q' g) i) : ZeroIn g p :=
  match ZPRed2.reduce_congr g hg p with
  | ⟨q, hq⟩ =>
    have hr : ∀ i, cf (reduce g p) i = cf (mulZ (addZ q' (scZ (-1) q)) g) i := fun i => by
      rw [cf_wg, ← h i, hq i]
      lib_int
    have hW : ∀ i, Exists fun t : Int => cf (mulZ (addZ q' (scZ (-1) q)) g) (i + degZ g) = 0 * t := fun i =>
      ⟨0, by rw [← hr, reduce_small]; lib_int⟩
    have hall := PlaceQ.all_mod_s 0 g hg 0 (degZ g) (zadd _).symm _ hW _ (ConstMod.van_len 0 _)
    fun i => match ZPMod.mod_zero_mul 0 g _ hall i with
      | ⟨t, ht⟩ => by
        rw [hr i, ht, cf_nil]
        lib_int

end DvdZero

#print axioms DvdZero.cf_wg
#print axioms DvdZero.dvd_zero
