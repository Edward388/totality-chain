/-
  T330 piece 3391. found/Pnp3391 -- H67 route (i), near-linear decider, step (c4g-6): one body block written out.
  bodyL o z ... b lists, at their absolute addresses from z, the fragments of one body of the table scan (Pnp3366.Body):
  two moves and the bit push preparing the call, the clock emit, the clocked block of the relocated program F, the moves
  of the answer, the clearing of the call registers, the two moves back to S, and a jump back to the pop at o. If this list
  sits at z in a program (Sub), then the program has the Body for the bit b at z and the jump to o at eB z m s F + 10
  (body_of_sub), and the block ends at eB z m s F + 11 (bodyL_len).
    * sub_at, len5, bodyL, arith, len_em, len_clr, bodyL_len, body_of_sub.
  CIC dependence: none.
-/
import found.Pnp3366
import found.Pnp3088
import found.Pnp2467
import lib.Semi
namespace Found.Pnp3391
set_option autoImplicit false
open Found.Pnp20 (Ins move)
open Found.Pnp21 (Frag emit shift)
open Found.Pnp67 (relocP)
open Found.Owf126 (onesC)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf162 (blkF)
open Found.Owf169 (clrA rng)
open Found.Owf170 (e1)
open Found.Pnp3362 (eB)
open Found.Pnp3366 (Body)

theorem sub_at (prog : List Ins) (a b : Nat) (P : List Ins) (h : Sub prog a P) (e : a = b) : Sub prog b P := by
  cases e
  exact h

theorem len5 (z r t : Nat) : ((move r t).map (shift z)).length = 5 := Found.Pnp3088.map_len _ _

/-- one body block at z for the bit b, jumping back to o. -/
def bodyL (o z s S T C Tc U m : Nat) (F : List Ins) (b : Bool) : List Ins :=
  (move S T).map (shift z) ++ ((move T (13 + s)).map (shift (z + 5)) ++ ([.push (13 + s) b] ++
  ((emit C (onesC m)).map (shift (z + 11)) ++
  (blkF (z + 11 + m) C (relocP s F).length (e1 (z + 11 + m) s F + 10) 0 (relocP s F) ++
  ((move (16 + s) Tc).map (shift (e1 (z + 11 + m) s F)) ++ ((move Tc U).map (shift (e1 (z + 11 + m) s F + 5)) ++
  (clrA (e1 (z + 11 + m) s F + 10) (C :: rng s (maxR F + 17)) ++
  ((move U T).map (shift (eB z m s F)) ++ ((move T S).map (shift (eB z m s F + 5)) ++ [.jmp o])))))))))

theorem arith (z m L K : Nat) : z + (5 + (5 + (1 + (m + (L + L + 2 + (5 + (5 + (K + 1 + (5 + (5 + 1)))))))))) =
    z + 11 + m + (L + L) + 2 + 10 + (K + 1) + 11 := by lib_nat

theorem len_em (z C m : Nat) : ((emit C (onesC m)).map (shift (z + 11))).length = m := by
  rw [Found.Pnp3088.map_len, Found.Pnp24.len_emit, Found.Owf127.ones_len]

theorem len_clr (o C s K : Nat) : (clrA o (C :: rng s K)).length = K + 1 := by
  rw [Found.Owf169.clrA_len]
  exact congrArg Nat.succ (Found.Owf169.rng_len s K)

theorem bodyL_len (o z s S T C Tc U m : Nat) (F : List Ins) (b : Bool) :
    z + (bodyL o z s S T C Tc U m F b).length = eB z m s F + 11 := by
  unfold bodyL
  rw [Found.Pnp2467.len_app, len5, Found.Pnp2467.len_app, len5, Found.Pnp2467.len_app, Found.Pnp2467.len_app, len_em,
    Found.Pnp2467.len_app, Found.Owf162.blkF_len, Found.Pnp2467.len_app, len5, Found.Pnp2467.len_app, len5,
    Found.Pnp2467.len_app, len_clr, Found.Pnp2467.len_app, len5, Found.Pnp2467.len_app, len5]
  show z + (5 + (5 + (1 + (m + ((relocP s F).length + (relocP s F).length + 2 + (5 + (5 + (maxR F + 17 + 1 +
    (5 + (5 + 1)))))))))) = z + 11 + m + ((relocP s F).length + (relocP s F).length) + 2 + 10 + (maxR F + 17 + 1) + 11
  exact arith z m ((relocP s F).length) (maxR F + 17)

/-- **a written-out body block gives the Body of round_run and its jump back.** -/
theorem body_of_sub (prog : List Ins) (o z s S T C Tc U m : Nat) (F : List Ins) (b : Bool)
    (h : Sub prog z (bodyL o z s S T C Tc U m F b)) :
    Body prog z s S T C Tc U m F b /\ Found.Pnp20.nthI prog (eB z m s F + 10) = some (.jmp o) := by
  unfold bodyL at h
  have h1 := sub_app_r prog z _ _ h
  rw [len5] at h1
  have h2 := sub_app_r prog _ _ _ h1
  rw [len5] at h2
  have h3 := sub_app_r prog _ _ _ h2
  have h4 := sub_app_r prog _ _ _ h3
  rw [len_em] at h4
  have h5 := sub_app_r prog _ _ _ h4
  rw [Found.Owf162.blkF_len] at h5
  have h6 := sub_app_r prog _ _ _ h5
  rw [len5] at h6
  have h7 := sub_app_r prog _ _ _ h6
  rw [len5] at h7
  have h8 := sub_app_r prog _ _ _ h7
  rw [len_clr] at h8
  have h9 := sub_app_r prog _ _ _ h8
  rw [len5] at h9
  have h10 := sub_app_r prog _ _ _ h9
  rw [len5] at h10
  have hp : Found.Pnp20.nthI prog (z + 5 + 5 + 0) = some (.push (13 + s) b) := sub_app_l prog _ _ _ h2 0 _ rfl
  have hj : Found.Pnp20.nthI prog (eB z m s F + 5 + 5 + 0) = some (.jmp o) := h10 0 _ rfl
  exact ⟨⟨sub_frag prog z _ (sub_app_l prog z _ _ h),
    sub_frag prog (z + 5) _ (sub_app_l prog _ _ _ h1),
    hp,
    sub_frag prog (z + 11) _ (sub_at prog _ _ _ (sub_app_l prog _ _ _ h3) rfl),
    sub_at prog _ _ _ (sub_app_l prog _ _ _ h4) rfl,
    sub_frag prog _ _ (sub_at prog _ _ _ (sub_app_l prog _ _ _ h5) rfl),
    sub_frag prog _ _ (sub_at prog _ _ _ (sub_app_l prog _ _ _ h6) rfl),
    sub_at prog _ _ _ (sub_app_l prog _ _ _ h7) rfl,
    sub_frag prog _ _ (sub_at prog _ _ _ (sub_app_l prog _ _ _ h8) rfl),
    sub_frag prog _ _ (sub_at prog _ _ _ (sub_app_l prog _ _ _ h9) rfl)⟩, hj⟩

end Found.Pnp3391

#print axioms Found.Pnp3391.sub_at
#print axioms Found.Pnp3391.len5
#print axioms Found.Pnp3391.arith
#print axioms Found.Pnp3391.len_em
#print axioms Found.Pnp3391.len_clr
#print axioms Found.Pnp3391.bodyL_len
#print axioms Found.Pnp3391.body_of_sub
