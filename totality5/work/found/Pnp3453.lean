/-
  T330 piece 3453. found/Pnp3453 -- chain 3, step 18t-11h-20x(c5d-4a): the value bound of the wire shift.
  The wire shift instWT off of the slot compiler adds off to the index of a relative wire. If off has value bound V,
  the wire w has code at most V, off + w.1.1 <= M, 6M + 2 <= V and 2(6M + 2) + 10 <= V, then every value met while
  evaluating instWT off at w is at most V (vb_instWT).
    * vb_instWT.
  CIC dependence: none.
-/
import found.Pnp3452
import found.Pnp3011
namespace Found.Pnp3453
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2987 (ren wk1 agree_wk1 den_wk1)
open Found.Pnp2986 (addT den_add)
open Found.Pnp3001 (VB)
open Found.Pnp3334 (wrTy)
open Found.Pnp3338 (instWT)
open Found.Owf140 (enc_len)

variable {G : List Ty}

/-- **the value bound of the wire shift.** -/
theorem vb_instWT (V M : Nat) (hM : 6 * M + 2 <= V) (hP : (6 * M + 2) + (6 * M + 2) + 2 + 8 <= V)
    (off : Tm G .nat) (r : Env G) (hoff : VB V off r) (w : Ty.D wrTy) (hw : (cV (vc wrTy w)).length <= V)
    (hs : Nat.add (den off r) w.1.1 <= M) : VB V (instWT off) (Env.cons (t := wrTy) w r) := by
  have h1 : (cV (vc (.prod .nat .bool) w.1)).length <= V :=
    Nat.le_trans (Found.Pnp3404.cl (a := .prod .nat .bool) (b := .bool) w) hw
  have vz : VB V (Tm.var .z : Tm (wrTy :: G) wrTy) (Env.cons (t := wrTy) w r) := hw
  have vf : VB V (Tm.fst (Tm.var .z : Tm (wrTy :: G) wrTy)) (Env.cons (t := wrTy) w r) := ⟨h1, vz⟩
  have vff : VB V (Tm.fst (Tm.fst (Tm.var .z : Tm (wrTy :: G) wrTy))) (Env.cons (t := wrTy) w r) :=
    ⟨Nat.le_trans (Found.Pnp3404.cl (a := .nat) (b := .bool) w.1) h1, vf⟩
  have vsf : VB V (Tm.snd (Tm.fst (Tm.var .z : Tm (wrTy :: G) wrTy))) (Env.cons (t := wrTy) w r) :=
    ⟨Nat.le_trans (Found.Pnp3404.cr (a := .nat) (b := .bool) w.1) h1, vf⟩
  have vsn : VB V (Tm.snd (Tm.var .z : Tm (wrTy :: G) wrTy)) (Env.cons (t := wrTy) w r) :=
    ⟨Nat.le_trans (Found.Pnp3404.cr (a := .prod .nat .bool) (b := .bool) w) hw, vz⟩
  have vren : VB V (ren off (wk1 wrTy)) (Env.cons (t := wrTy) w r) :=
    Found.Pnp3011.vb_ren V off (wk1 wrTy) r _ (agree_wk1 wrTy r w) hoff
  have ed : den (ren off (wk1 wrTy)) (Env.cons (t := wrTy) w r) = den off r := den_wk1 wrTy off r w
  have hs' : Nat.le (Nat.add (den (ren off (wk1 wrTy)) (Env.cons (t := wrTy) w r))
      (den (Tm.fst (Tm.fst (Tm.var .z : Tm (wrTy :: G) wrTy))) (Env.cons (t := wrTy) w r))) M := by
    show Nat.add (den (ren off (wk1 wrTy)) (Env.cons (t := wrTy) w r)) w.1.1 <= M
    rw [ed]
    exact hs
  have vadd := Found.Pnp3002.vb_add M V hM _ _ _ vren vff hs'
  have hc : (cV (vc (.prod .nat .bool) (den (Tm.pair (addT (ren off (wk1 wrTy)) (Tm.fst (Tm.fst (Tm.var .z))))
      (Tm.snd (Tm.fst (Tm.var .z : Tm (wrTy :: G) wrTy)))) (Env.cons (t := wrTy) w r)))).length <= V := by
    show (enc (cV (vcN (den (addT (ren off (wk1 wrTy)) (Tm.fst (Tm.fst (Tm.var .z : Tm (wrTy :: G) wrTy))))
      (Env.cons (t := wrTy) w r)))) (cV (vcB w.1.2))).length <= V
    rw [enc_len, den_add]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add
      (Found.Pnp2999.cvN_le _ M hs') (Found.Pnp2999.cvN_le _ M hs')) 2) (Found.Pnp2999.cvB_le w.1.2)) hP
  exact Found.Pnp3448.vb_ite V _ _ _ _ vsn ⟨hc, vadd, vsf⟩ vf

end Found.Pnp3453

#print axioms Found.Pnp3453.vb_instWT
