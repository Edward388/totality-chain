/-
  T330 piece 1377. found/Pnp1377 -- the cells a readout reads lie in the segment of lo (route (a)-2,
  step (viii), PNP_MAP note 91 progress 68): when the readout count F1 is the distance from the
  segment start segI sz lo * sz to lo (cnt_hlo, Pnp1375), every cell segI sz lo * sz + e with e < F1
  is in segment segI sz lo (hseg_of, from Pnp713.segI_eq and Pnp707.segI_spec); this is the
  hypothesis hseg of hsrc_of (Pnp1376)).

  hseg_of.
    * hseg_of.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1376

namespace Found.Pnp1377

open Found.Pnp707 (segI segI_spec)

/-- The cells before lo in its segment are in that segment. -/
theorem hseg_of (sz : Nat) (hb : 1 <= sz) (lo F1 : Nat) (h : segI sz lo * sz + F1 = lo) :
    forall e, e < F1 -> segI sz (segI sz lo * sz + e) = segI sz lo := fun e he =>
  Found.Pnp713.segI_eq sz hb _ _ (Nat.le_add_right _ e)
    (Nat.lt_trans (Nat.add_lt_add_left he _) (by rw [h]; exact (segI_spec sz hb lo).2))

end Found.Pnp1377

#print axioms Found.Pnp1377.hseg_of
