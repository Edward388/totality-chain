/-
  T330 piece 2180. found/Pnp2180 -- the search language of a checked witness is in NP_RM (4th cell, the
  hNo step: the bit language of the advice decoding, window 4 AccLBitAdv). anyS c ws: some w in ws passes
  c. For a check c u w, a witness length wl u bounded by a polynomial b, and a computable V whose output
  bit on enc u w is c u w for witnesses of length wl u and false otherwise, the language
  u |-> anyS (c u) (allBits (wl u)) is in NP_RM (np_search). Window 4 supplies the check as a function on
  bit strings (chkLBb); the computability of V is the remaining part of this window.

  anyS, any_of, of_any, np_search.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp262

namespace Found.Pnp2180

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp8 (allBits InL allBits_complete allBits_len)
open Found.Owf4 (InNPrm outBit)
open Found.Owf185 (Comp)

def anyS (c : List Bool -> Bool) : List (List Bool) -> Bool
  | [] => false
  | w :: ws => c w || anyS c ws

theorem any_of (c : List Bool -> Bool) (w : List Bool) (hc : c w = true) : forall ws, InL w ws -> anyS c ws = true
  | [], h => nomatch h
  | v :: vs, h => by
    show (c v || anyS c vs) = true
    cases h with
    | inl e => rw [<- e, hc]; rfl
    | inr h2 => rw [any_of c w hc vs h2]; cases c v <;> rfl

theorem of_any (c : List Bool -> Bool) : forall ws, anyS c ws = true -> Exists fun w => InL w ws /\ c w = true
  | [], h => nomatch h
  | v :: vs, h => by
    have h' : (c v || anyS c vs) = true := h
    cases hv : c v with
    | true => exact ⟨v, Or.inl rfl, hv⟩
    | false =>
      rw [hv] at h'
      obtain ⟨w, hw, hc⟩ := of_any c vs h'
      exact ⟨w, Or.inr hw, hc⟩

theorem np_search (c : List Bool -> List Bool -> Bool) (wl : List Bool -> Nat) (b : PE) (hb : forall u, wl u <= pe b u.length)
    (V : List Bool -> List Bool) (hV : Comp V)
    (hVy : forall u w, w.length = wl u -> outBit (V (enc u w)) = c u w)
    (hVn : forall u w, outBit (V (enc u w)) = true -> w.length = wl u) :
    InNPrm (fun u => anyS (c u) (allBits (wl u))) :=
  ⟨fun x => outBit (V x), b, Found.Pnp262.inP_of_comp V hV, fun u =>
    ⟨fun h => match of_any (c u) _ h with
      | ⟨w, hw, hc⟩ =>
        have hl : w.length = wl u := allBits_len (wl u) w hw
        ⟨w, by rw [hl]; exact hb u, (show outBit (V (enc u w)) = true by rw [hVy u w hl]; exact hc)⟩,
     fun h => match h with
      | ⟨w, _, hv⟩ =>
        have hl : w.length = wl u := hVn u w hv
        have hc : c u w = true := by rw [<- hVy u w hl]; exact hv
        any_of (c u) w hc _ (by rw [<- hl]; exact allBits_complete w)⟩⟩

end Found.Pnp2180

#print axioms Found.Pnp2180.anyS
#print axioms Found.Pnp2180.any_of
#print axioms Found.Pnp2180.of_any
#print axioms Found.Pnp2180.np_search
