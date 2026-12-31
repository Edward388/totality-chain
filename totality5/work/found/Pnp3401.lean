/-
  T330 piece 3401. found/Pnp3401 -- H67 route (i), near-linear decider, step (c4g-11): a round that keeps the table.
  The round of Pnp3400 empties the table register. roundBlk o first copies the source table register Tsrc onto the empty
  register Tb (dupP of Pnp2360, 10 |table| + 3 steps, the source kept) and then runs roundAt (o + 17). Inside any program
  that contains it, the block runs from o to exA (o + 17) within 10 |table| + 3 plus the round bound, leaves in S the fold
  of h over the table, keeps the table in Tsrc and keeps every register outside the round's registers and the copy's
  temporaries (blk_run). So rounds can be repeated on one table.
    * len_dup, roundBlk, frag_of, blk_run.
  CIC dependence: none.
-/
import found.Pnp3400
import found.Pnp2360
namespace Found.Pnp3401
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub)
open Found.Pnp3352 (CompRMD)
open Found.Pnp3366 (GoodF foldS bodyB)
open Found.Pnp3400 (roundAt exA)
open Found.Pnp2360 (dupP)
open Found.Pnp2346 (memN)

theorem len_dup (A B T1 T2 : Nat) : (dupP A B T1 T2).length = 17 := rfl

/-- **copy the table, then run the round.** -/
def roundBlk (o Tsrc T1 T2 s S T C Tc U Tb m : Nat) (F : List Ins) : List Ins :=
  (dupP Tsrc Tb T1 T2).map (shift o) ++ roundAt (o + 17) s S T C Tc U Tb m F

theorem frag_of (prog : List Ins) (o : Nat) (P Q : List Ins) (h : Sub prog o (P.map (shift o) ++ Q)) : Frag prog o P :=
  Found.Owf129.sub_frag prog o P (Found.Owf129.sub_app_l prog o _ _ h)

/-- **the block runs the round on a copy of the table and keeps the table.** -/
theorem blk_run (P : List Bool -> Prop) (F : List Ins) (e : PE) (h : List Bool -> List Bool) (hF : CompRMD P F e h)
    (prog : List Ins) (o Tsrc T1 T2 s S T C Tc U Tb m L : Nat)
    (hsub : Sub prog o (roundBlk o Tsrc T1 T2 s S T C Tc U Tb m F))
    (hSs : S < s) (hTs : T < s) (hCs : C < s) (hTcs : Tc < s) (hUs : U < s) (hTbs : Tb < s)
    (hST : Nat.beq S T = false) (hSC : Nat.beq S C = false) (hSTc : Nat.beq S Tc = false) (hSU : Nat.beq S U = false)
    (hTC : Nat.beq T C = false) (hTTc : Nat.beq T Tc = false) (hTU : Nat.beq T U = false)
    (hCTc : Nat.beq C Tc = false) (hCU : Nat.beq C U = false) (hTcU : Nat.beq Tc U = false)
    (bTbS : Nat.beq Tb S = false) (bTbT : Nat.beq Tb T = false) (bTbC : Nat.beq Tb C = false)
    (bTbTc : Nat.beq Tb Tc = false) (bTbU : Nat.beq Tb U = false)
    (d1 : Nat.beq Tsrc Tb = false) (d2 : Nat.beq Tsrc T1 = false) (d3 : Nat.beq Tsrc T2 = false)
    (d4 : Nat.beq Tb T1 = false) (d5 : Nat.beq Tb T2 = false) (d6 : Nat.beq T1 T2 = false)
    (mS : memN S [Tsrc, Tb, T1, T2] = false) (mT : memN T [Tsrc, Tb, T1, T2] = false)
    (mC : memN C [Tsrc, Tb, T1, T2] = false) (mTc : memN Tc [Tsrc, Tb, T1, T2] = false)
    (mU : memN U [Tsrc, Tb, T1, T2] = false) (ms : forall d, memN (d + s) [Tsrc, Tb, T1, T2] = false)
    (rS : Nat.beq Tsrc S = false) (rT : Nat.beq Tsrc T = false) (rC : Nat.beq Tsrc C = false)
    (rTc : Nat.beq Tsrc Tc = false) (rU : Nat.beq Tsrc U = false) (hsrc : Tsrc < s)
    (v0 : List Bool) (x : Nat -> List Bool) (hG : GoodF P e h m L v0 (x Tsrc))
    (xS : x S = v0) (xTb : x Tb = []) (xT1 : x T1 = []) (xT2 : x T2 = []) (xT : x T = []) (xC : x C = [])
    (xTc : x Tc = []) (xU : x U = []) (xs : forall d, x (d + s) = []) :
    Exists fun n => Exists fun y =>
      n <= 10 * (x Tsrc).length + 3 + ((bodyB L m L (maxR F + 17) + 2) * (x Tsrc).length + 1) /\
      Runs prog n o x (exA (o + 17) s m F) y /\ y S = foldS h v0 (x Tsrc) /\ y Tsrc = x Tsrc /\ y Tb = [] /\
      y T = [] /\ y C = [] /\ y Tc = [] /\ y U = [] /\ (forall d, y (d + s) = []) := by
  have ⟨y1, R1, a1, b1, t1, t2, k1⟩ := Found.Pnp2360.dup_run prog o Tsrc Tb T1 T2
    (frag_of prog o _ _ hsub) d1 d2 d3 d4 d5 d6 x xT1 xT2
  have hsub2 : Sub prog (o + 17) (roundAt (o + 17) s S T C Tc U Tb m F) := by
    have := Found.Owf129.sub_app_r prog o _ _ hsub
    rw [Found.Pnp3088.map_len, len_dup] at this
    exact this
  have b1' : y1 Tb = x Tsrc := by rw [b1, xTb, Found.Pnp2360.app_nil2]
  have ⟨n, y, hn, R2, yS, yTb, yT, yC, yTc, yU, ys, yk⟩ := Found.Pnp3400.round_at P F e h hF prog (o + 17) s S T C Tc U Tb
    m L hsub2 hSs hTs hCs hTcs hUs hTbs hST hSC hSTc hSU hTC hTTc hTU hCTc hCU hTcU bTbS bTbT bTbC bTbTc bTbU v0 (x Tsrc)
    hG y1 ((k1 S mS).trans xS) b1' ((k1 T mT).trans xT) ((k1 C mC).trans xC) ((k1 Tc mTc).trans xTc)
    ((k1 U mU).trans xU) (fun d => (k1 (d + s) (ms d)).trans (xs d))
  refine ⟨10 * (x Tsrc).length + 3 + n, y, Nat.add_le_add_left hn _, runs_seq prog _ _ o (o + 17) _ x y1 y R1 R2, yS,
    ?_, yTb, yT, yC, yTc, yU, ys⟩
  rw [yk Tsrc hsrc rS rT rC rTc rU d1, a1]

end Found.Pnp3401

#print axioms Found.Pnp3401.len_dup
#print axioms Found.Pnp3401.frag_of
#print axioms Found.Pnp3401.blk_run
