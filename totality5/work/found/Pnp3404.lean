/-
  T330 piece 3404. found/Pnp3404 -- chain 3, step 18t-11h-20x(b1): the value bound of the negation operation.
  The components of a pair and the entries of a list have codes at most the code of the whole (cl, cr, memc). The
  negation operation opNeg of crOps negates every output wire of its input value v (the slots and the depth are kept). If
  the code of v and the code of the result are at most W, the wire indices of v are at most B and wB B <= W, 8 <= W, then
  every value met while evaluating opNeg at v is at most W (vb_neg). Wire negation keeps the index, so the caps of
  Pnp3402 are kept (neg_cap) and the code of the result is bounded by cap_code.
    * cl, cr, memc, wire_neg, vb_negW, negw, den_neg0, den_neg, vb_neg, neg_cap.
  CIC dependence: none.
-/
import found.Pnp3402
import found.Pnp3154
import found.Pnp3220
namespace Found.Pnp3404
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3332 (WR SR)
open Found.Pnp3334 (wrTy srTy negWT)
open Found.Pnp3336 (crTy encC crOps)
open Found.Pnp3383 (wB)
open Found.Pnp3402 (CapV CapW)

theorem cl {a b : Ty} (p : Ty.D (.prod a b)) : (cV (vc a p.1)).length <= (cV (vc (.prod a b) p)).length :=
  Found.Pnp3001.enc_l' _ _

theorem cr {a b : Ty} (p : Ty.D (.prod a b)) : (cV (vc b p.2)).length <= (cV (vc (.prod a b) p)).length :=
  Found.Pnp3001.enc_r' _ _

theorem memc {t : Ty} (x : Ty.D t) : forall l : List (Ty.D t), List.Mem x l -> (cV (vc t x)).length <= (cV (vc (.list t) l)).length
  | [], h => by cases h
  | y :: l, h => by
    cases h with
    | head => exact Found.Pnp3001.enc_l' _ _
    | tail _ h' => exact Nat.le_trans (memc x l h') (Found.Pnp3154.code_tail t y l)

/-- the negated wire. -/
theorem wire_neg (B : Nat) (w : WR) (h : w.1.1 <= B) :
    (cV (vc wrTy (((w.1.1, !w.1.2), w.2) : WR))).length <= wB B :=
  Found.Pnp3383.wire_le B ((w.1.1, !w.1.2), w.2) h

variable {G : List Ty}

/-- the value bound of the wire negation term. -/
theorem vb_negW (W B : Nat) (h8 : 8 <= W) (hWB : wB B <= W) (w : WR) (r : Env (crTy :: G)) (hw : w.1.1 <= B) :
    VB W (negWT (.var .z)) (Env.cons (t := wrTy) w r) := by
  have hw1 : (cV (vc wrTy w)).length <= W := Nat.le_trans (Found.Pnp3383.wire_le B w hw) hWB
  have hn1 : (cV (vc wrTy (((w.1.1, !w.1.2), w.2) : WR))).length <= W := Nat.le_trans (wire_neg B w hw) hWB
  have hn0 : (cV (vc wrTy (den (negWT (.var .z)) (Env.cons (t := wrTy) w r)))).length <= W := by
    rw [Found.Pnp3334.den_negWT]; exact hn1
  have a1 : (cV (vc (.prod .nat .bool) w.1)).length <= W := Nat.le_trans (cl (a := .prod .nat .bool) (b := .bool) w) hw1
  refine ⟨?_, ⟨?_, ⟨?_, ⟨?_, hw1⟩⟩, Found.Pnp3002.vb_not W h8 _ _ ⟨?_, ⟨a1, hw1⟩⟩⟩, ⟨?_, hw1⟩⟩
  · show (cV (vc wrTy (den (negWT (.var .z)) (Env.cons (t := wrTy) w r)))).length <= W
    rw [Found.Pnp3334.den_negWT]
    exact hn1
  · exact Nat.le_trans (cl (a := .prod .nat .bool) (b := .bool) (den (negWT (.var .z)) (Env.cons (t := wrTy) w r))) hn0
  · exact Nat.le_trans (cl (a := .nat) (b := .bool) w.1) a1
  · exact a1
  · exact Nat.le_trans (Found.Pnp2999.cvB_le _) h8
  · exact Nat.le_trans (cr (a := .prod .nat .bool) (b := .bool) w) hw1

/-- the wire negation as a function. -/
def negw (w : WR) : WR := ((w.1.1, !w.1.2), w.2)

theorem den_neg0 (R : Tm G .nat) (psL : Tm G (.list .nat)) (tab : Tm G (.list (.list (.prod .nat .nat)))) (r : Env G)
    (v : Ty.D crTy) :
    den (crOps R psL tab).opNeg (Env.cons v r) =
      (v.1, (LibAccFqRounds.mapL (fun x => den (negWT (.var .z)) (Env.cons (t := wrTy) x (Env.cons v r))) v.2.1, v.2.2)) := by
  show (v.1, (den (Found.Pnp3150.mapGT (negWT (.var .z)) (.fst (.snd (.var .z)))) (Env.cons v r), v.2.2)) = _
  rw [Found.Pnp3150.den_mapGT]
  rfl

/-- **the negation operation negates the output wires.** -/
theorem den_neg (R : Tm G .nat) (psL : Tm G (.list .nat)) (tab : Tm G (.list (.list (.prod .nat .nat)))) (r : Env G)
    (v : Ty.D crTy) : den (crOps R psL tab).opNeg (Env.cons v r) = (v.1, (LibAccFqRounds.mapL negw v.2.1, v.2.2)) := by
  rw [den_neg0, Found.Pnp3146.map_congr (fun x => den (negWT (.var .z)) (Env.cons (t := wrTy) x (Env.cons v r))) negw
    (fun w => Found.Pnp3334.den_negWT (.var .z) (Env.cons (t := wrTy) w (Env.cons v r))) v.2.1]
  rfl

/-- **the value bound of the negation operation.** -/
theorem vb_neg (W B : Nat) (h8 : 8 <= W) (hWB : wB B <= W) (R : Tm G .nat) (psL : Tm G (.list .nat))
    (tab : Tm G (.list (.list (.prod .nat .nat)))) (r : Env G) (v : Ty.D crTy) (hv : (cV (vc crTy v)).length <= W)
    (hw : forall w : WR, List.Mem w v.2.1 -> w.1.1 <= B)
    (hout : (cV (vc crTy (den (crOps R psL tab).opNeg (Env.cons v r)))).length <= W) :
    VB W (crOps R psL tab).opNeg (Env.cons v r) := by
  have hout' := hout
  rw [den_neg0] at hout'
  have o2 := Nat.le_trans (cr (a := .list srTy) (b := .prod (.list wrTy) .nat) _) hout'
  have o3 := Nat.le_trans (cl (a := .list wrTy) (b := .nat) _) o2
  have a2 : (cV (vc (.prod (.list wrTy) .nat) v.2)).length <= W := Nat.le_trans (cr (a := .list srTy) (b := .prod (.list wrTy) .nat) v) hv
  refine ⟨hout, ⟨Nat.le_trans (cl (a := .list srTy) (b := .prod (.list wrTy) .nat) v) hv, hv⟩, ⟨?_, ?_,
    ⟨Nat.le_trans (cr (a := .list wrTy) (b := .nat) v.2) a2, ⟨a2, hv⟩⟩⟩⟩
  · show (cV (vc (.prod (.list wrTy) .nat) (den (Found.Pnp3150.mapGT (negWT (.var .z)) (.fst (.snd (.var .z)))) (Env.cons v r),
      v.2.2))).length <= W
    rw [Found.Pnp3150.den_mapGT]
    exact o2
  · exact Found.Pnp3154.vb_mapGT W (negWT (.var .z)) (Env.cons v r) (.fst (.snd (.var .z)))
      ⟨Nat.le_trans (cl (a := .list wrTy) (b := .nat) v.2) a2, ⟨a2, hv⟩⟩ (Nat.le_trans (Found.Pnp2999.cvB_le false) h8)
      (fun x hx => vb_negW W B h8 hWB x _ (hw x hx)) o3

/-- **negation keeps the caps.** -/
theorem neg_cap (T G1 B K Sc Kw D : Nat) (R : Tm G .nat) (psL : Tm G (.list .nat))
    (tab : Tm G (.list (.list (.prod .nat .nat)))) (r : Env G) (v : Ty.D crTy) (h : CapV T G1 B K Sc Kw D v) :
    CapV T G1 B K Sc Kw D (den (crOps R psL tab).opNeg (Env.cons v r)) := by
  have ⟨S, W, d, e, hS, hW, hd⟩ := h
  rw [den_neg, e]
  refine ⟨S, LibAccFqRounds.mapL negw W, d, rfl, hS, ⟨fun w hw => ?_, ?_⟩, hd⟩
  · have ⟨u, hu, eu⟩ := Found.Pnp3220.mem_mapL negw w W hw
    rw [<- eu]
    exact hW.1 u hu
  · rw [Found.Pnp3334.mapL_lm, Found.Pnp3088.map_len]
    exact hW.2

end Found.Pnp3404

#print axioms Found.Pnp3404.cl
#print axioms Found.Pnp3404.cr
#print axioms Found.Pnp3404.memc
#print axioms Found.Pnp3404.wire_neg
#print axioms Found.Pnp3404.vb_negW
#print axioms Found.Pnp3404.den_neg0
#print axioms Found.Pnp3404.den_neg
#print axioms Found.Pnp3404.vb_neg
#print axioms Found.Pnp3404.neg_cap
