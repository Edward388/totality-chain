/-
  T330 piece 1041. found/Pnp1041 -- the Karp--Lipton walk needs the oracle only at one input length
  (route (a)-3: the greedy walk of Pnp1035 started at a prefix p with r bits to go only asks c
  about prefixes q with |q| + r' = |p| + r; so an oracle that agrees with ext V on the strings of
  total length R, which a single circuit of input length R can provide, already finds an accepted
  string of length R whenever one exists).

  gr_okL: agreement on total length R suffices. kl_coreL: an accepted string of length R exists
  exactly when V accepts gr c R [], for c agreeing with ext V on total length R.
    * len_snoc, gr_okL, kl_coreL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1035

namespace Found.Pnp1041

open Found.Pnp1035 (ext gr ext_complete gr_len)

theorem len_snoc (p : List Bool) (b : Bool) (r : Nat) : (p ++ [b]).length + r = p.length + (r + 1) := by
  rw [Found.Pnp763.len_app']
  exact Nat.succ_add p.length r

theorem gr_okL (V : List Bool -> Bool) (c : Nat -> List Bool -> Bool) (R : Nat)
    (hc : forall r p, p.length + r = R -> c r p = ext V r p) :
    forall (r : Nat) (p : List Bool), p.length + r = R -> ext V r p = true -> V (gr c r p) = true
  | 0, _, _, h => h
  | r + 1, p, hl, h => by
    show V (match c r (p ++ [true]) with
      | true => gr c r (p ++ [true])
      | false => gr c r (p ++ [false])) = true
    have lt : (p ++ [true]).length + r = R := by rw [len_snoc]; exact hl
    have lf : (p ++ [false]).length + r = R := by rw [len_snoc]; exact hl
    cases hct : c r (p ++ [true]) with
    | true =>
      show V (gr c r (p ++ [true])) = true
      exact gr_okL V c R hc r _ lt (by rw [← hc r _ lt]; exact hct)
    | false =>
      show V (gr c r (p ++ [false])) = true
      have ht : ext V r (p ++ [true]) = false := by rw [← hc r _ lt]; exact hct
      have h' : (ext V r (p ++ [true]) || ext V r (p ++ [false])) = true := h
      rw [ht] at h'
      exact gr_okL V c R hc r _ lf h'

theorem kl_coreL (V : List Bool -> Bool) (c : Nat -> List Bool -> Bool) (R : Nat)
    (hc : forall r p, p.length + r = R -> c r p = ext V r p) :
    ((Exists fun z : List Bool => z.length = R /\ V z = true) -> V (gr c R []) = true) /\
    (V (gr c R []) = true -> Exists fun z : List Bool => z.length = R /\ V z = true) :=
  ⟨fun ⟨z, hz, hv⟩ => gr_okL V c R hc R [] (Nat.zero_add R) (by rw [← hz]; exact ext_complete V z [] hv),
    fun h => ⟨gr c R [], by rw [gr_len]; exact Nat.zero_add R, h⟩⟩

end Found.Pnp1041

#print axioms Found.Pnp1041.len_snoc
#print axioms Found.Pnp1041.gr_okL
#print axioms Found.Pnp1041.kl_coreL
