/-
  T330 piece 1053. found/Pnp1053 -- the Karp--Lipton swap with one small circuit (route (a)-3: with
  a circuit C that computes ExtL V (Pnp1044) on the strings of length m + R + 1, the greedy walk
  started at any prefix v of length m finds an extension z of length R with V (v ++ z) whenever one
  exists; and when every NP_RM language has circuits of encoding length pe e n (SmallE e, Pnp1038),
  ExtL V is one of them for V in P_RM (Pnp1047), so "for every v of length m there is z of length R"
  becomes "there is a circuit of encoding length at most pe e (m + R + 1) such that for every v the
  walk is accepted").

  gr_pre: the walk extends its start. cOf_ext: a correct circuit answers ext V. kl_pre: one
  circuit decides the extension for every prefix of length m. kl_swapE: the quantifier swap under
  SmallE e.
    * gr_pre, cOf_ext, kl_pre, kl_swapE.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1049
import found.Pnp1041
import found.Pnp1038

namespace Found.Pnp1053

open Found.Pnp3 (PE pe)
open Found.Owf140 (app_assoc')
open Found.Pnp1035 (ext gr gr_len ext_complete)
open Found.Pnp1044 (padF unpad unpad_pad len_padF ExtL cOf)
open Found.Pnp1049 (gr_step)

theorem gr_pre (c : Nat -> List Bool -> Bool) : forall (r : Nat) (p : List Bool),
    Exists fun z : List Bool => z.length = r /\ gr c r p = p ++ z
  | 0, p => ⟨[], rfl, (Found.Pnp785.app_nil' p).symm⟩
  | r + 1, p => by
    obtain ⟨z, hz, hg⟩ := gr_pre c r (p ++ [c r (p ++ [true])])
    refine ⟨[c r (p ++ [true])] ++ z, ?_, ?_⟩
    · show (c r (p ++ [true]) :: z).length = r + 1
      rw [List.length_cons, hz]
    · rw [gr_step, hg, app_assoc']

theorem cOf_ext (V : List Bool -> Bool) (C : Found.Pnp679.Circ) (o n : Nat)
    (hC : forall q : List Bool, q.length = n + 1 ->
      Found.Pnp679.rdW (Found.Pnp679.evalC (Found.Pnp191.asg q) C) o = ExtL V q) :
    forall r p, p.length + r = n -> cOf C o r p = ext V r p := fun r p hl => by
  show Found.Pnp679.rdW (Found.Pnp679.evalC (Found.Pnp191.asg (padF p r)) C) o = ext V r p
  rw [hC (padF p r) (by rw [len_padF, hl])]
  show ext V (unpad (padF p r)).1 (unpad (padF p r)).2 = ext V r p
  rw [unpad_pad]

theorem kl_pre (V : List Bool -> Bool) (C : Found.Pnp679.Circ) (o m R : Nat)
    (hC : forall q : List Bool, q.length = m + R + 1 ->
      Found.Pnp679.rdW (Found.Pnp679.evalC (Found.Pnp191.asg q) C) o = ExtL V q)
    (v : List Bool) (hv : v.length = m) :
    (Exists fun z : List Bool => z.length = R /\ V (v ++ z) = true) <-> V (gr (cOf C o) R v) = true := by
  refine ⟨fun ⟨z, hz, h⟩ => ?_, fun h => ?_⟩
  · have e := ext_complete V z v h
    rw [hz] at e
    exact Found.Pnp1041.gr_okL V (cOf C o) (m + R) (cOf_ext V C o (m + R) hC) R v (by rw [hv]) e
  · obtain ⟨z, hz, hg⟩ := gr_pre (cOf C o) R v
    rw [hg] at h
    exact ⟨z, hz, h⟩

theorem kl_swapE (e : PE) (hS : forall L, Found.Owf4.InNPrm L -> Found.Pnp1038.SmallE e L)
    (V : List Bool -> Bool) (hV : Found.Owf4.InPrm V) (m R : Nat) :
    (forall v : List Bool, v.length = m -> Exists fun z : List Bool => z.length = R /\ V (v ++ z) = true) <->
      Exists fun C : Found.Pnp679.Circ => Exists fun o : Nat =>
        (Found.Pnp760.encD C o).length <= pe e (m + R + 1) /\
        forall v : List Bool, v.length = m -> V (gr (cOf C o) R v) = true := by
  refine ⟨fun h => ?_, fun ⟨C, o, _, h⟩ v hv => ?_⟩
  · obtain ⟨C, o, hl, hc⟩ := hS (ExtL V) (Found.Pnp1047.ext_np V hV) (m + R + 1)
    exact ⟨C, o, hl, fun v hv => (kl_pre V C o m R hc v hv).1 (h v hv)⟩
  · obtain ⟨z, hz, hg⟩ := gr_pre (cOf C o) R v
    have h' := h v hv
    rw [hg] at h'
    exact ⟨z, hz, h'⟩

end Found.Pnp1053

#print axioms Found.Pnp1053.gr_pre
#print axioms Found.Pnp1053.cOf_ext
#print axioms Found.Pnp1053.kl_pre
#print axioms Found.Pnp1053.kl_swapE
