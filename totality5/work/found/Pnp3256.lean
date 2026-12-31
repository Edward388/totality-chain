/-
  T330 piece 3256. found/Pnp3256 -- H67 route (i), UniSeed step U3a: a bounded for-all check is a test under NPinP.
  For a BF test V on enc x w and a polynomial bound b, the check allW x (every w of length at most pe b |x| passes V)
  is the negation of an NP_RM language (some w fails V), so under NPinP it is a BF (bf_allW). The seed goodness test
  of UniSeed (at most one listed circuit agrees with the table on the chosen points) is such a check.
    * exW, exW_iff, np_exW, allW, allW_iff, bf_allW.
  CIC dependence: none.
-/
import found.Pnp3253
namespace Found.Pnp3256
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp3 (PE pe)
open Found.Owf219 (CompF)
open Found.Pnp267 (T)
open Found.Pnp1010 (BF)
open Found.Pnp8 (InL)
open Found.Owf7 (anyL anyL_of anyL_true)
open Found.Pnp977 (upTo upTo_mem upTo_len)

section
variable (V : List Bool -> Bool) (b : PE)

/-- some short w fails V. -/
def exW (x : List Bool) : Bool := anyL (fun w => !(V (enc x w))) (upTo (pe b x.length))

theorem exW_iff (x : List Bool) :
    exW V b x = true <-> Exists fun w : List Bool => w.length <= pe b x.length /\ (!(V (enc x w))) = true := by
  constructor
  · intro h
    have ⟨w, hin, hw⟩ := anyL_true _ _ h
    exact ⟨w, upTo_len _ w hin, hw⟩
  · intro ⟨w, hl, hw⟩
    exact anyL_of _ w hw _ (upTo_mem _ w hl)

theorem np_exW (hV : BF T V) : Found.Owf4.InNPrm (exW V b) :=
  ⟨fun z => !(V z), b, Found.Pnp1062.inP_bf _ (Found.Pnp1010.bf_not T V hV), exW_iff V b⟩

/-- every short w passes V. -/
def allW (x : List Bool) : Bool := !(exW V b x)

theorem not_true {a : Bool} (h : (!a) = true) : a = false := by
  cases a with
  | true => exact Bool.noConfusion h
  | false => rfl

theorem allW_iff (x : List Bool) :
    allW V b x = true <-> forall w : List Bool, w.length <= pe b x.length -> V (enc x w) = true := by
  constructor
  · intro h w hl
    cases hv : V (enc x w) with
    | true => rfl
    | false =>
      have he : exW V b x = true := (exW_iff V b x).mpr ⟨w, hl, by rw [hv]; rfl⟩
      have h2 : exW V b x = false := not_true h
      exact absurd (he.symm.trans h2) (fun e => Bool.noConfusion e)
  · intro h
    cases he : exW V b x with
    | false =>
      show (!(exW V b x)) = true
      rw [he]
      rfl
    | true =>
      have ⟨w, hl, hw⟩ := (exW_iff V b x).mp he
      have h1 := h w hl
      rw [h1] at hw
      exact Bool.noConfusion hw

/-- **under NPinP the bounded for-all check is a test.** -/
theorem bf_allW (hp : Found.Pnp3035.NPinP) (hV : BF T V) : BF T (allW V b) := by
  have ⟨D, e, hD⟩ := hp (exW V b) (np_exW V b hV)
  exact Found.Pnp1010.bf_not T _ (Found.Pnp1062.bf_dec (exW V b) D e hD (fun z => z) (Found.Owf219.cf_id T))

end

end Found.Pnp3256

#print axioms Found.Pnp3256.exW_iff
#print axioms Found.Pnp3256.np_exW
#print axioms Found.Pnp3256.not_true
#print axioms Found.Pnp3256.allW_iff
#print axioms Found.Pnp3256.bf_allW
