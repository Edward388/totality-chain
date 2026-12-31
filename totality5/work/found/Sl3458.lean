/-
  T330 generated piece Sl3458 (gen_seedless.py from found/Pnp3458, seedless count of Pnp3613/Pnp3614). found/Sl3458 -- H67 route (i), near-linear decider, step (c4g-14c-8e-2): the loop program.
  loopProg puts at address 0 the counter pop (exit to ex, else on to 1), at 1 the copy-and-round block roundBlk, right
  after it (at exA 18 s m F, by len_roundBlk) the update call callAt, and right after that (at eB ... + 11, by
  len_callAt) the jump back to 0. It meets the four layout hypotheses hsub, hsub2, hp, hj of the phase loop
  loop_boundB with o = 0 (lp_sub, lp_sub2, lp_pop, lp_jmp).
    * loopProg, lp_tail, lp_sub, lp_call0, lp_sub2, lp_pop, lp_jmp.
  CIC dependence: none.
-/
import found.Sl3457
import found.Pnp410
import found.Pnp3614
namespace Found.Sl3458
set_option autoImplicit false
open Found.Pnp20 (Ins nthI)
open Found.Owf129 (Sub sub_app_l sub_app_r)
open Found.Pnp3362 (eB)
open Found.Pnp3400 (exA)
open Found.Pnp3401 (roundBlk)
open Found.Pnp3403 (callAt)

/-- **the loop program.** -/
def loopProg (Tsrc T1 T2 s S T C Tc U Tb m m2 K ex : Nat) (F F2 : List Ins) : List Ins :=
  [.pop K ex 1 1] ++ (roundBlk 1 Tsrc T1 T2 s S T C Tc U Tb m F ++
    (callAt (exA (1 + 17) s m F) s S T C Tc U m2 F2 ++ [.jmp 0]))

section
variable (Tsrc T1 T2 s S T C Tc U Tb m m2 K ex : Nat) (F F2 : List Ins)

theorem lp_tail : Sub (loopProg Tsrc T1 T2 s S T C Tc U Tb m m2 K ex F F2) (0 + 1)
    (roundBlk 1 Tsrc T1 T2 s S T C Tc U Tb m F ++ (callAt (exA (1 + 17) s m F) s S T C Tc U m2 F2 ++ [.jmp 0])) :=
  sub_app_r _ 0 [.pop K ex 1 1] _ (Found.Pnp410.sub_self _)

/-- **the round block sits at 1.** -/
theorem lp_sub : Sub (loopProg Tsrc T1 T2 s S T C Tc U Tb m m2 K ex F F2) (0 + 1)
    (roundBlk (0 + 1) Tsrc T1 T2 s S T C Tc U Tb m F) :=
  sub_app_l _ _ _ _ (lp_tail Tsrc T1 T2 s S T C Tc U Tb m m2 K ex F F2)

theorem lp_call0 : Sub (loopProg Tsrc T1 T2 s S T C Tc U Tb m m2 K ex F F2) (exA (0 + 1 + 17) s m F)
    (callAt (exA (1 + 17) s m F) s S T C Tc U m2 F2 ++ [.jmp 0]) := by
  have h := sub_app_r _ _ _ _ (lp_tail Tsrc T1 T2 s S T C Tc U Tb m m2 K ex F F2)
  have e : 0 + 1 + (roundBlk 1 Tsrc T1 T2 s S T C Tc U Tb m F).length = exA (0 + 1 + 17) s m F :=
    Found.Sl3457.len_roundBlk 1 Tsrc T1 T2 s S T C Tc U Tb m F
  rw [e] at h
  exact h

/-- **the update call sits right after the round block.** -/
theorem lp_sub2 : Sub (loopProg Tsrc T1 T2 s S T C Tc U Tb m m2 K ex F F2) (exA (0 + 1 + 17) s m F)
    (callAt (exA (0 + 1 + 17) s m F) s S T C Tc U m2 F2) :=
  sub_app_l _ _ _ _ (lp_call0 Tsrc T1 T2 s S T C Tc U Tb m m2 K ex F F2)

/-- **the counter pop sits at 0.** -/
theorem lp_pop : nthI (loopProg Tsrc T1 T2 s S T C Tc U Tb m m2 K ex F F2) 0 = some (.pop K ex (0 + 1) (0 + 1)) := rfl

/-- **the jump back sits right after the update call.** -/
theorem lp_jmp : nthI (loopProg Tsrc T1 T2 s S T C Tc U Tb m m2 K ex F F2) (eB (exA (0 + 1 + 17) s m F) m2 s F2 + 11) =
    some (.jmp 0) := by
  have h := sub_app_r _ _ _ _ (lp_call0 Tsrc T1 T2 s S T C Tc U Tb m m2 K ex F F2)
  have e : exA (0 + 1 + 17) s m F + (callAt (exA (1 + 17) s m F) s S T C Tc U m2 F2).length =
      eB (exA (0 + 1 + 17) s m F) m2 s F2 + 11 :=
    Found.Sl3457.len_callAt (exA (1 + 17) s m F) s S T C Tc U m2 F2
  rw [e] at h
  exact h 0 (.jmp 0) rfl
end

end Found.Sl3458

#print axioms Found.Sl3458.lp_tail
#print axioms Found.Sl3458.lp_sub
#print axioms Found.Sl3458.lp_call0
#print axioms Found.Sl3458.lp_sub2
#print axioms Found.Sl3458.lp_pop
#print axioms Found.Sl3458.lp_jmp
