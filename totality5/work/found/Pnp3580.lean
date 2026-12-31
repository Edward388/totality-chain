/-
  T330 piece 3580. found/Pnp3580 -- H67 route (i), step 8f-6d: the body and call blocks with no clock written out.
  bodyLD o z s S T C Tc U F b lists, at their absolute addresses from z, the fragments of one body with no clock
  (Pnp3579.BodyD): the two moves and the push preparing the call, the relocated program F at z + 11, the moves of the
  answer, the clearing of the call registers, the two moves back to S at eD z F, and a jump to o. If it sits at z in a
  program, the program has the BodyD for b at z and the jump at eD z F + 10 (bodyD_of_sub); the block ends at eD z F + 11
  (bodyLD_len). callAtD z ... F = bodyLD (eD z F + 11) z ... F false is one call that replaces the state v in S by
  h (false :: v) and goes on at eD z F + 11 (callD_at).
    * arithD, len_rel, bodyLD, bodyLD_len, bodyD_of_sub, callAtD, callD_at.
  CIC dependence: none.
-/
import found.Pnp3579
import found.Pnp3391
import lib.Semi
namespace Found.Pnp3580
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins move)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp67 (relocP)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf169 (clrA rng)
open Found.Pnp3352 (CompRMD)
open Found.Pnp3391 (sub_at len5 len_clr)
open Found.Pnp3577 (callD)
open Found.Pnp3578 (eD)
open Found.Pnp3579 (BodyD)

theorem arithD (z L K : Nat) : z + (5 + (5 + (1 + (L + (5 + (5 + (K + 1 + (5 + (5 + 1))))))))) =
    z + 11 + L + 10 + (K + 1) + 11 := by lib_nat

theorem len_rel (z s : Nat) (F : List Ins) : ((relocP s F).map (shift z)).length = F.length := by
  rw [Found.Pnp3088.map_len, Found.Pnp69.relocP_len]

/-- one body block with no clock at z for the bit b, jumping back to o. -/
def bodyLD (o z s S T C Tc U : Nat) (F : List Ins) (b : Bool) : List Ins :=
  (move S T).map (shift z) ++ ((move T (13 + s)).map (shift (z + 5)) ++ ([.push (13 + s) b] ++
  ((relocP s F).map (shift (z + 11)) ++
  ((move (16 + s) Tc).map (shift (z + 11 + F.length)) ++ ((move Tc U).map (shift (z + 11 + F.length + 5)) ++
  (clrA (z + 11 + F.length + 10) (C :: rng s (maxR F + 17)) ++
  ((move U T).map (shift (eD z F)) ++ ((move T S).map (shift (eD z F + 5)) ++ [.jmp o]))))))))

theorem bodyLD_len (o z s S T C Tc U : Nat) (F : List Ins) (b : Bool) :
    z + (bodyLD o z s S T C Tc U F b).length = eD z F + 11 := by
  unfold bodyLD
  rw [Found.Pnp2467.len_app, len5, Found.Pnp2467.len_app, len5, Found.Pnp2467.len_app, Found.Pnp2467.len_app, len_rel,
    Found.Pnp2467.len_app, len5, Found.Pnp2467.len_app, len5,
    Found.Pnp2467.len_app, len_clr, Found.Pnp2467.len_app, len5, Found.Pnp2467.len_app, len5]
  show z + (5 + (5 + (1 + (F.length + (5 + (5 + (maxR F + 17 + 1 + (5 + (5 + 1))))))))) =
    z + 11 + F.length + 10 + (maxR F + 17 + 1) + 11
  exact arithD z F.length (maxR F + 17)

/-- **a written-out body block with no clock gives BodyD and its jump back.** -/
theorem bodyD_of_sub (prog : List Ins) (o z s S T C Tc U : Nat) (F : List Ins) (b : Bool)
    (h : Sub prog z (bodyLD o z s S T C Tc U F b)) :
    BodyD prog z s S T C Tc U F b /\ Found.Pnp20.nthI prog (eD z F + 10) = some (.jmp o) := by
  unfold bodyLD at h
  have h1 := sub_app_r prog z _ _ h
  rw [len5] at h1
  have h2 := sub_app_r prog _ _ _ h1
  rw [len5] at h2
  have h3 := sub_app_r prog _ _ _ h2
  have h4 := sub_app_r prog _ _ _ h3
  rw [len_rel] at h4
  have h6 := sub_app_r prog _ _ _ h4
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
  have hj : Found.Pnp20.nthI prog (eD z F + 5 + 5 + 0) = some (.jmp o) := h10 0 _ rfl
  exact ⟨⟨sub_frag prog z _ (sub_app_l prog z _ _ h),
    sub_frag prog (z + 5) _ (sub_app_l prog _ _ _ h1),
    hp,
    sub_frag prog (z + 11) _ (sub_at prog _ _ _ (sub_app_l prog _ _ _ h3) rfl),
    sub_frag prog _ _ (sub_at prog _ _ _ (sub_app_l prog _ _ _ h4) rfl),
    sub_frag prog _ _ (sub_at prog _ _ _ (sub_app_l prog _ _ _ h6) rfl),
    sub_at prog _ _ _ (sub_app_l prog _ _ _ h7) rfl,
    sub_frag prog _ _ (sub_at prog _ _ _ (sub_app_l prog _ _ _ h8) rfl),
    sub_frag prog _ _ (sub_at prog _ _ _ (sub_app_l prog _ _ _ h9) rfl)⟩, hj⟩

/-- one call block with no clock at z: a body for the bit 0 that jumps to its own end. -/
def callAtD (z s S T C Tc U : Nat) (F : List Ins) : List Ins := bodyLD (eD z F + 11) z s S T C Tc U F false

/-- **the call block with no clock replaces v by h (false :: v).** -/
theorem callD_at (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
    (prog : List Ins) (z s S T C Tc U : Nat) (hsub : Sub prog z (callAtD z s S T C Tc U F))
    (hSs : S < s) (hTs : T < s) (hCs : C < s) (hTcs : Tc < s) (hUs : U < s)
    (hST : Nat.beq S T = false) (hSC : Nat.beq S C = false) (hSTc : Nat.beq S Tc = false) (hSU : Nat.beq S U = false)
    (hTC : Nat.beq T C = false) (hTTc : Nat.beq T Tc = false) (hTU : Nat.beq T U = false)
    (hCTc : Nat.beq C Tc = false) (hCU : Nat.beq C U = false) (hTcU : Nat.beq Tc U = false)
    (v : List Bool) (hy : P (false :: v))
    (x : Nat -> List Bool) (xS : x S = v) (xT : x T = []) (xC : x C = []) (xTc : x Tc = []) (xU : x U = [])
    (xs : forall d, x (d + s) = []) :
    Exists fun N => Exists fun R2 =>
      N <= ((3 * v.length + 1) + (3 * v.length + 1) + 1) + callD (false :: v).length (pe e (false :: v).length) (maxR F + 17) +
        ((3 * (h (false :: v)).length + 1) + (3 * (h (false :: v)).length + 1)) + 1 /\
      Runs prog N z x (eD z F + 11) R2 /\
      R2 S = h (false :: v) /\ R2 T = [] /\ R2 C = [] /\ R2 Tc = [] /\ R2 U = [] /\ (forall d, R2 (d + s) = []) /\
      (forall i, i < s -> Nat.beq i S = false -> Nat.beq i T = false -> Nat.beq i C = false -> Nat.beq i Tc = false ->
        Nat.beq i U = false -> R2 i = x i) := by
  have ⟨⟨f1, f2, f3, hb, hm1, hm2, hc, f5, f6⟩, hj⟩ := bodyD_of_sub prog _ z s S T C Tc U F false hsub
  have ⟨N, R2, hN, hR, r1, r2, r3, r4, r5, r6, r7⟩ := Found.Pnp3578.bodyD_run P F e h hF prog z s S T C Tc U false
    hSs hTs hCs hTcs hUs hST hSC hSTc hSU hTC hTTc hTU hCTc hCU hTcU f1 f2 f3 hb hm1 hm2 hc f5 f6 v hy x xS xT xC
    xTc xU xs
  exact ⟨N + 1, R2, Nat.add_le_add_right hN 1,
    runs_seq prog N 1 z (eD z F + 10) (eD z F + 11) x R2 R2 hR (Found.Pnp2869.run1_jmp prog _ _ hj R2),
    r1, r2, r3, r4, r5, r6, r7⟩

end Found.Pnp3580

#print axioms Found.Pnp3580.arithD
#print axioms Found.Pnp3580.len_rel
#print axioms Found.Pnp3580.bodyLD_len
#print axioms Found.Pnp3580.bodyD_of_sub
#print axioms Found.Pnp3580.callD_at
