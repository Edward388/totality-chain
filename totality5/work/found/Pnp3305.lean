/-
  T330 piece 3305. found/Pnp3305 -- H67 route (i), MagU piece U3c-5e-5: a guarded test on every input. If G0 is a
  Boolean program on a domain R, the guard b is a Boolean program on all inputs with b z = true -> R z, and d lies in R,
  then Gd z = b z && G0 (bsel (b z) z d) is a Boolean program on all inputs (bf_guard), and it is G0 z where the guard
  holds and false elsewhere (guard_true, guard_false). So the seed search cf_find (Pnp3254) can use the goodness test
  of the round loop on the layouts the guard accepts (find_guard).
    * Gd, bf_guard, guard_true, guard_false, find_guard.
  CIC dependence: none.
-/
import found.Pnp3281
import found.Pnp3254
namespace Found.Pnp3305
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp3 (PE pe)
open Found.Owf219 (CompF)
open Found.Pnp1010 (BF)
open Found.Pnp3281 (bsel)

/-- the guarded test. -/
def Gd (b G0 : List Bool -> Bool) (d : List Bool) (z : List Bool) : Bool := b z && G0 (bsel (b z) z d)

/-- **the guarded test is a Boolean program on every input.** -/
theorem bf_guard (R : List Bool -> Prop) (b G0 : List Bool -> Bool) (d : List Bool)
    (cb : BF Found.Pnp267.T b) (cG : BF R G0) (hb : forall z, b z = true -> R z) (hd : R d) :
    BF Found.Pnp267.T (Gd b G0 d) :=
  Found.Pnp1010.bf_and Found.Pnp267.T b (fun z => G0 (bsel (b z) z d)) cb
    (Found.Pnp3281.cf_total Found.Pnp267.T R b (fun w => [G0 w]) d cb cG (fun z _ h => hb z h) hd)

theorem guard_true (b G0 : List Bool -> Bool) (d z : List Bool) (h : b z = true) : Gd b G0 d z = G0 z := by
  unfold Gd; rw [h]; rfl

theorem guard_false (b G0 : List Bool -> Bool) (d z : List Bool) (h : b z = false) : Gd b G0 d z = false := by
  unfold Gd; rw [h]; rfl

/-- **under NPinP the seed search on the guarded test finds a passing seed whenever the guard holds at some seed of
the right length and the test passes there.** -/
theorem find_guard (hp : Found.Pnp3035.NPinP) (R : List Bool -> Prop) (b G0 : List Bool -> Bool) (d : List Bool)
    (cb : BF Found.Pnp267.T b) (cG : BF R G0) (hb : forall z, b z = true -> R z) (hd : R d)
    (m : List Bool -> Nat) (cm : CompF Found.Pnp267.T (fun x => tr (m x))) (B : PE)
    (hm : forall w : List Bool, m (Found.Pnp261.fET w) <= pe B w.length) (hmx : forall x : List Bool, m x <= pe B x.length) :
    CompF Found.Pnp267.T (Found.Pnp3254.findS (Gd b G0 d) m) /\
    forall x, (Exists fun s : List Bool => s.length = m x /\ b (enc x s) = true /\ G0 (enc x s) = true) ->
      (Found.Pnp3254.findS (Gd b G0 d) m x).length = m x /\
      b (enc x (Found.Pnp3254.findS (Gd b G0 d) m x)) = true /\ G0 (enc x (Found.Pnp3254.findS (Gd b G0 d) m x)) = true := by
  refine ⟨Found.Pnp3254.cf_find (Gd b G0 d) m hp (bf_guard R b G0 d cb cG hb hd) cm B hm hmx, fun x hex => ?_⟩
  have ⟨s, hs, hbs, hgs⟩ := hex
  have ⟨hl, hf⟩ := Found.Pnp3254.find_ok (Gd b G0 d) m x ⟨s, hs, (guard_true b G0 d _ hbs).trans hgs⟩
  cases e : b (enc x (Found.Pnp3254.findS (Gd b G0 d) m x)) with
  | false => rw [guard_false b G0 d _ e] at hf; exact absurd hf (fun h => nomatch h)
  | true => exact ⟨hl, rfl, (guard_true b G0 d _ e).symm.trans hf⟩

end Found.Pnp3305

#print axioms Found.Pnp3305.bf_guard
#print axioms Found.Pnp3305.guard_true
#print axioms Found.Pnp3305.guard_false
#print axioms Found.Pnp3305.find_guard
