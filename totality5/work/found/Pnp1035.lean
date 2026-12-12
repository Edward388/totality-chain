/-
  T330 piece 1035. found/Pnp1035 -- the logical core of Karp--Lipton (route (a)-3: the step from the
  Sigma3 bound of Pnp1032 to the second level; a witness search against any prefix oracle c: if
  c answers, for every remaining length r and prefix p, whether p extends to an accepted string
  by r more bits, then the greedy bit-by-bit walk driven by c finds an accepted string whenever
  one exists; the walk never needs to check c, only its result).

  ext V r p: some z of length r has V (p ++ z). gr c r p: the greedy walk. ext_sound,
  ext_complete: ext is the existence. gr_len, gr_ok. kl_core: with c = ext V, an accepted string
  of length r exists exactly when V accepts gr c r [].
    * ext, gr; ext_sound, ext_complete, gr_len, gr_ok, kl_core.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf140
import found.Pnp763
import found.Pnp785

namespace Found.Pnp1035

open Found.Owf140 (app_assoc')

def ext (V : List Bool -> Bool) : Nat -> List Bool -> Bool
  | 0, p => V p
  | r + 1, p => ext V r (p ++ [true]) || ext V r (p ++ [false])

def gr (c : Nat -> List Bool -> Bool) : Nat -> List Bool -> List Bool
  | 0, p => p
  | r + 1, p => match c r (p ++ [true]) with
    | true => gr c r (p ++ [true])
    | false => gr c r (p ++ [false])

theorem ext_sound (V : List Bool -> Bool) : forall (r : Nat) (p : List Bool), ext V r p = true ->
    Exists fun z : List Bool => z.length = r /\ V (p ++ z) = true
  | 0, p, h => ⟨[], rfl, by rw [Found.Pnp785.app_nil']; exact h⟩
  | r + 1, p, h => by
    cases ht : ext V r (p ++ [true]) with
    | true =>
      obtain ⟨z, hz, hv⟩ := ext_sound V r _ ht
      exact ⟨true :: z, congrArg Nat.succ hz, by rw [app_assoc' p [true] z] at hv; exact hv⟩
    | false =>
      have hf : ext V r (p ++ [false]) = true := by
        have h' : (ext V r (p ++ [true]) || ext V r (p ++ [false])) = true := h
        rw [ht] at h'
        exact h'
      obtain ⟨z, hz, hv⟩ := ext_sound V r _ hf
      exact ⟨false :: z, congrArg Nat.succ hz, by rw [app_assoc' p [false] z] at hv; exact hv⟩

theorem ext_complete (V : List Bool -> Bool) : forall (z p : List Bool), V (p ++ z) = true -> ext V z.length p = true
  | [], p, h => by rw [Found.Pnp785.app_nil'] at h; exact h
  | b :: z, p, h => by
    have h' : V ((p ++ [b]) ++ z) = true := by rw [app_assoc']; exact h
    have e := ext_complete V z (p ++ [b]) h'
    cases b with
    | true =>
      show (ext V z.length (p ++ [true]) || ext V z.length (p ++ [false])) = true
      rw [e]; rfl
    | false =>
      show (ext V z.length (p ++ [true]) || ext V z.length (p ++ [false])) = true
      rw [e]
      cases ext V z.length (p ++ [true]) with
      | true => rfl
      | false => rfl

theorem gr_len (c : Nat -> List Bool -> Bool) : forall (r : Nat) (p : List Bool), (gr c r p).length = p.length + r
  | 0, _ => rfl
  | r + 1, p => by
    show (match c r (p ++ [true]) with
      | true => gr c r (p ++ [true])
      | false => gr c r (p ++ [false])).length = p.length + (r + 1)
    cases c r (p ++ [true]) with
    | true =>
      show (gr c r (p ++ [true])).length = _
      rw [gr_len c r, Found.Pnp763.len_app']
      exact Nat.succ_add p.length r
    | false =>
      show (gr c r (p ++ [false])).length = _
      rw [gr_len c r, Found.Pnp763.len_app']
      exact Nat.succ_add p.length r

theorem gr_ok (V : List Bool -> Bool) (c : Nat -> List Bool -> Bool) (hc : forall r p, c r p = ext V r p) :
    forall (r : Nat) (p : List Bool), ext V r p = true -> V (gr c r p) = true
  | 0, _, h => h
  | r + 1, p, h => by
    show V (match c r (p ++ [true]) with
      | true => gr c r (p ++ [true])
      | false => gr c r (p ++ [false])) = true
    cases hct : c r (p ++ [true]) with
    | true =>
      show V (gr c r (p ++ [true])) = true
      exact gr_ok V c hc r _ (by rw [← hc]; exact hct)
    | false =>
      show V (gr c r (p ++ [false])) = true
      have ht : ext V r (p ++ [true]) = false := by rw [← hc]; exact hct
      have h' : (ext V r (p ++ [true]) || ext V r (p ++ [false])) = true := h
      rw [ht] at h'
      exact gr_ok V c hc r _ h'

theorem kl_core (V : List Bool -> Bool) (c : Nat -> List Bool -> Bool) (hc : forall r p, c r p = ext V r p) (r : Nat) :
    ((Exists fun z : List Bool => z.length = r /\ V z = true) -> V (gr c r []) = true) /\
    (V (gr c r []) = true -> Exists fun z : List Bool => z.length = r /\ V z = true) :=
  ⟨fun ⟨z, hz, hv⟩ => gr_ok V c hc r [] (by rw [← hz]; exact ext_complete V z [] hv),
    fun h => ⟨gr c r [], by rw [gr_len]; exact Nat.zero_add r, h⟩⟩

end Found.Pnp1035

#print axioms Found.Pnp1035.ext_sound
#print axioms Found.Pnp1035.ext_complete
#print axioms Found.Pnp1035.gr_len
#print axioms Found.Pnp1035.gr_ok
#print axioms Found.Pnp1035.kl_core
