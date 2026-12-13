/-
  T330 piece 1050. found/Pnp1050 -- quantifiers over strings of bounded length as quantifiers over
  strings of one exact length (route (a)-3, Karp--Lipton: the walk of Pnp1049 needs one input
  length; a string z with |z| <= R is written as padF z k = zs k ++ true :: z with |z| + k = R,
  of length exactly R + 1, and every string q of length R + 1 is read back by pU (Pnp1047) as a
  string of length at most R; so bounded quantifiers become exact-length quantifiers).

  len_unpad, len_pU: reading back shortens a nonempty string. pU_pad: pU (padF z k) = z.
  ex_pad: (some z with |z| <= R and V z) iff (some q with |q| = R + 1 and V (pU q)). all_pad: the
  same for every.
    * len_unpad, len_pU, pU_pad, ex_pad, all_pad.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1047

namespace Found.Pnp1050

open Found.Pnp1044 (padF unpad unpad_pad len_padF)
open Found.Pnp1047 (pU rU unpad_eq)

theorem len_unpad : forall (t : List Bool) (b : Bool), (unpad (b :: t)).2.length <= t.length
  | t, true => Nat.le_refl _
  | [], false => Nat.le_refl _
  | b' :: t', false => by
    show (unpad (b' :: t')).2.length <= (b' :: t').length
    exact Nat.le_trans (len_unpad t' b') (Nat.le_succ _)

theorem pU_unpad (q : List Bool) : pU q = (unpad q).2 := by
  rw [unpad_eq]

theorem len_pU (b : Bool) (t : List Bool) : (pU (b :: t)).length <= t.length := by
  rw [pU_unpad]
  exact len_unpad t b

theorem pU_pad (z : List Bool) (k : Nat) : pU (padF z k) = z := by
  rw [pU_unpad, unpad_pad]

theorem len_le_of_succ (q : List Bool) (R : Nat) (hq : q.length = R + 1) : (pU q).length <= R :=
  match q, hq with
  | b :: t, hq => by
    have ht : t.length = R := Nat.succ.inj hq
    rw [← ht]
    exact len_pU b t

theorem ex_pad (V : List Bool -> Bool) (R : Nat) :
    (Exists fun z : List Bool => z.length <= R /\ V z = true) <->
      (Exists fun q : List Bool => q.length = R + 1 /\ V (pU q) = true) := by
  refine ⟨fun ⟨z, hz, hv⟩ => ?_, fun ⟨q, hq, hv⟩ => ⟨pU q, len_le_of_succ q R hq, hv⟩⟩
  obtain ⟨k, hk⟩ := Found.Pnp765.le_ex _ _ hz
  refine ⟨padF z k, ?_, ?_⟩
  · rw [len_padF, hk]
  · rw [pU_pad]; exact hv

theorem all_pad (Pr : List Bool -> Prop) (R : Nat) :
    (forall z : List Bool, z.length <= R -> Pr z) <-> (forall q : List Bool, q.length = R + 1 -> Pr (pU q)) := by
  refine ⟨fun h q hq => h (pU q) (len_le_of_succ q R hq), fun h z hz => ?_⟩
  obtain ⟨k, hk⟩ := Found.Pnp765.le_ex _ _ hz
  have e := h (padF z k) (by rw [len_padF, hk])
  rw [pU_pad] at e
  exact e

end Found.Pnp1050

#print axioms Found.Pnp1050.len_unpad
#print axioms Found.Pnp1050.pU_unpad
#print axioms Found.Pnp1050.len_pU
#print axioms Found.Pnp1050.pU_pad
#print axioms Found.Pnp1050.len_le_of_succ
#print axioms Found.Pnp1050.ex_pad
#print axioms Found.Pnp1050.all_pad
