/-
  T330 piece 3403. found/Pnp3403 -- H67 route (i), near-linear decider, step (c4g-12): a small computation between rounds.
  callAt z is the body block of Pnp3391 with the bit false whose final jump goes to the next address eB z m s F + 11.
  Inside any program that contains it, it replaces the state v in S by h (false :: v), where h is computed by the
  register program F (CompRMD of Pnp3352) within the clock m, and stops at eB z m s F + 11 within the body bound plus one
  step (call_at; body_run of Pnp3362 and one jump). Between rounds it turns the global state into the next scan start
  state and the final scan state back into the global state.
    * callAt, call_at.
  CIC dependence: none.
-/
import found.Pnp3391
import found.Pnp2869
namespace Found.Pnp3403
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp21 (Runs runs_seq)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub)
open Found.Owf170 (callB)
open Found.Pnp3352 (CompRMD)
open Found.Pnp3362 (eB)
open Found.Pnp3391 (bodyL body_of_sub)

/-- **the call block at z: the body block with the bit false, jumping on to the next address.** -/
def callAt (z s S T C Tc U m : Nat) (F : List Ins) : List Ins := bodyL (eB z m s F + 11) z s S T C Tc U m F false

/-- **the call block replaces v by h (false :: v).** -/
theorem call_at (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
    (prog : List Ins) (z s S T C Tc U m : Nat) (hsub : Sub prog z (callAt z s S T C Tc U m F))
    (hSs : S < s) (hTs : T < s) (hCs : C < s) (hTcs : Tc < s) (hUs : U < s)
    (hST : Nat.beq S T = false) (hSC : Nat.beq S C = false) (hSTc : Nat.beq S Tc = false) (hSU : Nat.beq S U = false)
    (hTC : Nat.beq T C = false) (hTTc : Nat.beq T Tc = false) (hTU : Nat.beq T U = false)
    (hCTc : Nat.beq C Tc = false) (hCU : Nat.beq C U = false) (hTcU : Nat.beq Tc U = false)
    (v : List Bool) (hy : P (false :: v)) (hm : pe e (false :: v).length <= m)
    (x : Nat -> List Bool) (xS : x S = v) (xT : x T = []) (xC : x C = []) (xTc : x Tc = []) (xU : x U = [])
    (xs : forall d, x (d + s) = []) :
    Exists fun N => Exists fun R2 =>
      N <= ((3 * v.length + 1) + (3 * v.length + 1) + 1 + m) + callB (false :: v).length m (maxR F + 17) +
        ((3 * (h (false :: v)).length + 1) + (3 * (h (false :: v)).length + 1)) + 1 /\
      Runs prog N z x (eB z m s F + 11) R2 /\
      R2 S = h (false :: v) /\ R2 T = [] /\ R2 C = [] /\ R2 Tc = [] /\ R2 U = [] /\ (forall d, R2 (d + s) = []) /\
      (forall i, i < s -> Nat.beq i S = false -> Nat.beq i T = false -> Nat.beq i C = false -> Nat.beq i Tc = false ->
        Nat.beq i U = false -> R2 i = x i) := by
  have ⟨⟨f1, f2, f3, f4, hb, hm1, hm2, hc, f5, f6⟩, hj⟩ := body_of_sub prog _ z s S T C Tc U m F false hsub
  have ⟨N, R2, hN, hR, r1, r2, r3, r4, r5, r6, r7⟩ := Found.Pnp3362.body_run P F e h hF prog z s S T C Tc U m false
    hSs hTs hCs hTcs hUs hST hSC hSTc hSU hTC hTTc hTU hCTc hCU hTcU f1 f2 f3 f4 hb hm1 hm2 hc f5 f6 v hy hm x xS xT xC
    xTc xU xs
  exact ⟨N + 1, R2, Nat.add_le_add_right hN 1,
    runs_seq prog N 1 z (eB z m s F + 10) (eB z m s F + 11) x R2 R2 hR (Found.Pnp2869.run1_jmp prog _ _ hj R2),
    r1, r2, r3, r4, r5, r6, r7⟩

end Found.Pnp3403

#print axioms Found.Pnp3403.call_at
