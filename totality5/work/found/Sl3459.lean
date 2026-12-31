/-
  T330 generated piece Sl3459 (gen_seedless.py from found/Pnp3459, seedless count of Pnp3613/Pnp3614). found/Sl3459 -- H67 route (i), near-linear decider, step (c4g-14c-8e-3): the loop with fixed registers.
  With the registers S = 1, T = 2, C = 3, Tc = 4, U = 5, Tb = 6, Tsrc = 7, T1 = 8, T2 = 9, K = 10 and the scratch base
  s = 11, all distinctness and range hypotheses of the phase loop hold by computation (oK, msR), and the loop program
  loopProg (Pnp3458) meets its layout hypotheses. So the decider round loop runs N phases of loopProg from address 0
  in at most N (cB + 2) + 1 steps, ending in the state of round N; the only hypotheses left are that the round program
  and the update are register programs (F, e and F2, e2), the clocks m and m2, and the start state (loop_decP).
    * oK, msR, loop_decP.
  CIC dependence: none.
-/
import found.Sl3455
import found.Sl3458
import found.Pnp3614
namespace Found.Sl3459
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins upd nthI)
open Found.Pnp21 (Runs runs_seq)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub)
open Found.Owf170 (callB)
open Found.Pnp3352 (CompRMD)
open Found.Pnp3362 (eB)
open Found.Pnp3366 (GoodF foldS bodyB)
open Found.Pnp3400 (exA)
open Found.Pnp3401 (roundBlk)
open Found.Pnp3403 (callAt)
open Found.Pnp2346 (memN)
open Found.Pnp3410 (totC)
open Found.Pnp3415 (itG OutR cP)
open Found.Pnp3424 (cB cP_le QL)
open Found.Sl3436 (stepH6 StIn6)
open Found.Sl3440 (h2)
open Found.Sl3455 (srcF v0F LmF)
open Found.Sl3458 (loopProg)

theorem oK : OutR 11 1 2 3 4 5 6 7 8 9 10 := ⟨(Nat.le_add_left 11 0 : 10 < 11), rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem msR (d : Nat) : memN (d + 11) [7, 6, 8, 9] = false := by
  show (Nat.beq (d + 11) 7 || (Nat.beq (d + 11) 6 || (Nat.beq (d + 11) 8 || (Nat.beq (d + 11) 9 || false)))) = false
  rw [Found.Pnp3362.ne_reg d 11 7 (Nat.le_add_left 8 3 : 7 < 11), Found.Pnp3362.ne_reg d 11 6 (Nat.le_add_left 7 4 : 6 < 11), Found.Pnp3362.ne_reg d 11 8 (Nat.le_add_left 9 2 : 8 < 11),
    Found.Pnp3362.ne_reg d 11 9 (Nat.le_add_left 10 1 : 9 < 11)]
  rfl

/-- **the decider round loop of loopProg with fixed registers.** -/
theorem loop_decP (n Lq l M hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (k : Nat)
    (P0 : List (Prod (List Bool) Bool)) (h0 : forall p, List.Mem p P0 -> p.1.length <= k)
    (F : List Ins) (e : PE) (hF : CompRMD StIn6 F e stepH6)
    (F2 : List Ins) (e2 : PE) (hF2 : CompRMD (fun _ => True) F2 e2 h2)
    (m m2 ex N : Nat) (hm : pe e (LmF n Lq l M hh g k P0.length N + 1) <= m) (hm2 : pe e2 (LmF n Lq l M hh g k P0.length N + 1) <= m2)
    (x0 x : Nat -> List Bool)
    (hq : QL 11 1 2 3 4 5 6 7 8 9 10 stepH6 h2 (srcF k f) (v0F n Lq l M hh g k P0) x0 0 x)
    (hxK : x 10 = List.replicate N false) :
    Exists fun nn => Exists fun y => nn <= N * (cB (srcF k f).length (LmF n Lq l M hh g k P0.length N) (LmF n Lq l M hh g k P0.length N) F F2 m (LmF n Lq l M hh g k P0.length N) m2 + 2) + 1 /\
      Runs (loopProg 7 8 9 11 1 2 3 4 5 6 m m2 10 ex F F2) nn 0 x ex y /\
      QL 11 1 2 3 4 5 6 7 8 9 10 stepH6 h2 (srcF k f) (v0F n Lq l M hh g k P0) x0 N y :=
  Found.Sl3455.loop_dec n Lq l M hh g f k P0 h0 F e hF F2 e2 hF2 (Found.Sl3458.loopProg 7 8 9 11 1 2 3 4 5 6 m m2 10 ex F F2) 0 7 8 9 11 1 2 3 4 5 6 m m2 10 ex (Found.Sl3458.lp_sub 7 8 9 11 1 2 3 4 5 6 m m2 10 ex F F2) (Found.Sl3458.lp_sub2 7 8 9 11 1 2 3 4 5 6 m m2 10 ex F F2) (Nat.le_add_left 2 9 : 1 < 11) (Nat.le_add_left 3 8 : 2 < 11) (Nat.le_add_left 4 7 : 3 < 11) (Nat.le_add_left 5 6 : 4 < 11) (Nat.le_add_left 6 5 : 5 < 11) (Nat.le_add_left 7 4 : 6 < 11) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl msR rfl rfl rfl rfl rfl (Nat.le_add_left 8 3 : 7 < 11) (Nat.le_add_left 9 2 : 8 < 11) (Nat.le_add_left 10 1 : 9 < 11) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (Found.Sl3458.lp_pop 7 8 9 11 1 2 3 4 5 6 m m2 10 ex F F2) (Found.Sl3458.lp_jmp 7 8 9 11 1 2 3 4 5 6 m m2 10 ex F F2) oK N hm hm2 x0 x hq hxK

end Found.Sl3459

#print axioms Found.Sl3459.oK
#print axioms Found.Sl3459.msR
#print axioms Found.Sl3459.loop_decP
