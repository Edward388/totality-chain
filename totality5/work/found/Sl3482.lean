/-
  T330 generated piece Sl3482 (gen_seedless.py from found/Pnp3482, seedless count of Pnp3613/Pnp3614). found/Sl3482 -- H67 route (i), near-linear decider, step (c4g-14c-8f-4a): the round loop at any
  address.
  loopProgO o puts the loop program of Pnp3458 at base address o: the counter pop at o (exit to ex, else on to o + 1),
  the copy-and-round block at o + 1, the update call right after it (at exA (o + 18) s m F, len_roundBlk) and the jump
  back to o right after that (at eB ... + 11, len_callAt). Whenever a host program contains loopProgO o at o (Sub), the
  four layout hypotheses of the phase loop hold at base o (lpo_layout), so the decider round loop runs N phases from
  address o inside the host program (loop_decO): the head block (Pnp3476) and the output block (Pnp3480) can be put
  before and after it in one program.
    * loopProgO, lpo_layout, loop_decO.
  CIC dependence: none.
-/
import found.Sl3459
import found.Pnp3614
namespace Found.Sl3482
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins nthI)
open Found.Pnp21 (Runs)
open Found.Owf129 (Sub sub_app_l sub_app_r)
open Found.Pnp3352 (CompRMD)
open Found.Pnp3362 (eB)
open Found.Pnp3400 (exA)
open Found.Pnp3401 (roundBlk)
open Found.Pnp3403 (callAt)
open Found.Pnp3424 (QL)
open Found.Sl3455 (srcF v0F LmF)
open Found.Sl3436 (StIn6 stepH6)
open Found.Pnp3424 (cB)
open Found.Sl3440 (h2)

/-- **the loop program at base address o.** -/
def loopProgO (o Tsrc T1 T2 s S T C Tc U Tb m m2 K ex : Nat) (F F2 : List Ins) : List Ins :=
  [.pop K ex (o + 1) (o + 1)] ++ (roundBlk (o + 1) Tsrc T1 T2 s S T C Tc U Tb m F ++
    (callAt (exA (o + 1 + 17) s m F) s S T C Tc U m2 F2 ++ [.jmp o]))

/-- **the layout hypotheses of the phase loop at base o.** -/
theorem lpo_layout (prog : List Ins) (o Tsrc T1 T2 s S T C Tc U Tb m m2 K ex : Nat) (F F2 : List Ins)
    (h : Sub prog o (loopProgO o Tsrc T1 T2 s S T C Tc U Tb m m2 K ex F F2)) :
    Sub prog (o + 1) (roundBlk (o + 1) Tsrc T1 T2 s S T C Tc U Tb m F) /\
    Sub prog (exA (o + 1 + 17) s m F) (callAt (exA (o + 1 + 17) s m F) s S T C Tc U m2 F2) /\
    nthI prog o = some (.pop K ex (o + 1) (o + 1)) /\
    nthI prog (eB (exA (o + 1 + 17) s m F) m2 s F2 + 11) = some (.jmp o) := by
  have t1 := sub_app_r prog o [.pop K ex (o + 1) (o + 1)] _ h
  have t2 := sub_app_r prog _ _ _ t1
  have e1 : o + [Ins.pop K ex (o + 1) (o + 1)].length + (roundBlk (o + 1) Tsrc T1 T2 s S T C Tc U Tb m F).length =
      exA (o + 1 + 17) s m F := Found.Sl3457.len_roundBlk (o + 1) Tsrc T1 T2 s S T C Tc U Tb m F
  rw [e1] at t2
  have t3 := sub_app_r prog _ _ _ t2
  rw [Found.Sl3457.len_callAt] at t3
  exact ⟨sub_app_l prog _ _ _ t1, sub_app_l prog _ _ _ t2, h 0 _ rfl, t3 0 _ rfl⟩

/-- **the decider round loop at base o inside a host program.** -/
theorem loop_decO (n Lq l M hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (k : Nat)
    (P0 : List (Prod (List Bool) Bool)) (h0 : forall p, List.Mem p P0 -> p.1.length <= k)
    (F : List Ins) (e : PE) (hF : CompRMD StIn6 F e stepH6)
    (F2 : List Ins) (e2 : PE) (hF2 : CompRMD (fun _ => True) F2 e2 h2)
    (prog : List Ins) (o m m2 ex N : Nat) (hL : Sub prog o (loopProgO o 7 8 9 11 1 2 3 4 5 6 m m2 10 ex F F2))
    (hm : pe e (LmF n Lq l M hh g k P0.length N + 1) <= m) (hm2 : pe e2 (LmF n Lq l M hh g k P0.length N + 1) <= m2)
    (x0 x : Nat -> List Bool)
    (hq : QL 11 1 2 3 4 5 6 7 8 9 10 stepH6 h2 (srcF k f) (v0F n Lq l M hh g k P0) x0 0 x)
    (hxK : x 10 = List.replicate N false) :
    Exists fun nn => Exists fun y => nn <= N * (cB (srcF k f).length (LmF n Lq l M hh g k P0.length N) (LmF n Lq l M hh g k P0.length N) F F2 m (LmF n Lq l M hh g k P0.length N) m2 + 2) + 1 /\
      Runs prog nn o x ex y /\
      QL 11 1 2 3 4 5 6 7 8 9 10 stepH6 h2 (srcF k f) (v0F n Lq l M hh g k P0) x0 N y :=
  match lpo_layout prog o 7 8 9 11 1 2 3 4 5 6 m m2 10 ex F F2 hL with
  | ⟨hs1, hs2, hp, hj⟩ =>
  Found.Sl3455.loop_dec n Lq l M hh g f k P0 h0 F e hF F2 e2 hF2 prog o 7 8 9 11 1 2 3 4 5 6 m m2 10 ex hs1 hs2 (Nat.le_add_left 2 9 : 1 < 11) (Nat.le_add_left 3 8 : 2 < 11) (Nat.le_add_left 4 7 : 3 < 11) (Nat.le_add_left 5 6 : 4 < 11) (Nat.le_add_left 6 5 : 5 < 11) (Nat.le_add_left 7 4 : 6 < 11) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl Found.Sl3459.msR rfl rfl rfl rfl rfl (Nat.le_add_left 8 3 : 7 < 11) (Nat.le_add_left 9 2 : 8 < 11) (Nat.le_add_left 10 1 : 9 < 11) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp hj Found.Sl3459.oK N hm hm2 x0 x hq hxK

end Found.Sl3482

#print axioms Found.Sl3482.lpo_layout
#print axioms Found.Sl3482.loop_decO
