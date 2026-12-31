/-
  T330 piece 3406. found/Pnp3406 -- chain 3, step 18t-11h-20x(b3a): value bounds of the wire shift, the slot shift and
  the maximum.
  The wire shift shWT k w evaluates both branches of its test: the shifted wire with index k + i and the wire itself.
  If k + i is at most M, 6M + 2 and wB M are at most W and 8 is at most W, every value met is at most W (vb_shWT). The
  slot shift shST k s maps the wire shift over the wires of the slot; if every wire index i of the slot has k + i at
  most M and the codes of the slot and of the shifted slot are at most W, every value met is at most W (vb_shST). The
  maximum maxT a b has value bound W when a and b are at most M (vb_maxT).
    * vb_shWT, vb_maxT, vb_shST.
  CIC dependence: none.
-/
import found.Pnp3405
import found.Pnp379
namespace Found.Pnp3406
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2986 (addT)
open Found.Pnp2987 (ren wk1 agree_wk1 den_wk1)
open Found.Pnp3001 (VB)
open Found.Pnp3042 (maxT)
open Found.Pnp3332 (WR SR)
open Found.Pnp3334 (wrTy srTy shWT shST)
open Found.Pnp3383 (wB)
open Found.Pnp3404 (cl cr memc)

variable {G : List Ty}

/-- **the value bound of the wire shift.** -/
theorem vb_shWT (W M : Nat) (h8 : 8 <= W) (hM : 6 * M + 2 <= W) (hWB : wB M <= W) (k : Tm G .nat) (w : Tm G wrTy)
    (r : Env G) (hk : VB W k r) (hw : VB W w r) (hkM : Nat.le (Nat.add (den k r) (den w r).1.1) M) :
    VB W (shWT k w) r := by
  have cw : (cV (vc wrTy (den w r))).length <= W := Found.Pnp3001.vb_res W w r hw
  have cw1 := Nat.le_trans (cl (a := .prod .nat .bool) (b := .bool) (den w r)) cw
  have cS : (cV (vc wrTy (((Nat.add (den k r) (den w r).1.1, (den w r).1.2), true) : WR))).length <= W :=
    Nat.le_trans (Found.Pnp3383.wire_le M _ hkM) hWB
  have cS1 := Nat.le_trans (cl (a := .prod .nat .bool) (b := .bool) _) cS
  have hb8 : forall b : Bool, (cV (vc .bool b)).length <= W := fun b => Nat.le_trans (Found.Pnp2999.cvB_le b) h8
  have hfw : VB W (.fst w) r := ⟨cw1, hw⟩
  refine ⟨?_, ⟨hb8 _, hw⟩, ⟨?_, ⟨?_, Found.Pnp3002.vb_add M W hM k (.fst (.fst w)) r hk
      ⟨Nat.le_trans (cl (a := .nat) (b := .bool) _) cw1, hfw⟩ hkM, ⟨hb8 _, hfw⟩⟩, hb8 true⟩, hw⟩
  · show (cV (vc wrTy (den (shWT k w) r))).length <= W
    rw [Found.Pnp3334.den_shWT]
    show (cV (vc wrTy (bif (den w r).2 then (((Nat.add (den k r) (den w r).1.1, (den w r).1.2), true) : WR) else den w r))).length <= W
    cases (den w r).2
    · exact cw
    · exact cS
  · show (cV (vc wrTy (((den (addT k (.fst (.fst w))) r, (den w r).1.2), true) : WR))).length <= W
    rw [Found.Pnp2986.den_add]
    exact cS
  · show (cV (vc (.prod .nat .bool) ((den (addT k (.fst (.fst w))) r, (den w r).1.2) : Nat × Bool))).length <= W
    rw [Found.Pnp2986.den_add]
    exact cS1

/-- **the value bound of the maximum.** -/
theorem vb_maxT (W M : Nat) (h8 : 8 <= W) (hM : 6 * M + 2 <= W) (a b : Tm G .nat) (r : Env G) (ha : VB W a r)
    (hb : VB W b r) (haM : Nat.le (den a r) M) (hbM : Nat.le (den b r) M) : VB W (maxT a b) r := by
  refine ⟨?_, Found.Pnp3002.vb_ble M W h8 hM a b r ha hb haM, hb, ha⟩
  show (cV (vc .nat (den (maxT a b) r))).length <= W
  rw [Found.Pnp3042.den_maxT]
  exact Nat.le_trans (Found.Pnp2999.cvN_le _ M (Found.Pnp379.max_le' _ _ M haM hbM)) hM

/-- **the value bound of the slot shift.** -/
theorem vb_shST (W M : Nat) (h8 : 8 <= W) (hM : 6 * M + 2 <= W) (hWB : wB M <= W) (k : Tm G .nat) (s : Tm G srTy)
    (r : Env G) (hk : VB W k r) (hs : VB W s r)
    (hall : forall x : WR, List.Mem x (den s r).2.2 -> Nat.le (Nat.add (den k r) x.1.1) M)
    (hout : (cV (vc srTy (den (shST k s) r))).length <= W) : VB W (shST k s) r := by
  have cs : (cV (vc srTy (den s r))).length <= W := Found.Pnp3001.vb_res W s r hs
  have cs2 := Nat.le_trans (cr (a := .nat) (b := .prod (.prod .nat (.prod .nat .nat)) (.list wrTy)) _) cs
  have cs22 := Nat.le_trans (cr (a := .prod .nat (.prod .nat .nat)) (b := .list wrTy) _) cs2
  have o2 := Nat.le_trans (cr (a := .nat) (b := .prod (.prod .nat (.prod .nat .nat)) (.list wrTy)) _) hout
  have o22 := Nat.le_trans (cr (a := .prod .nat (.prod .nat .nat)) (b := .list wrTy) _) o2
  have e : (cV (vc (.list wrTy) (den (Found.Pnp3150.mapGT (shWT (ren k (wk1 wrTy)) (.var .z)) (.snd (.snd s))) r))).length <= W := o22
  rw [Found.Pnp3150.den_mapGT] at e
  have hs2 : VB W (.snd s) r := ⟨cs2, hs⟩
  refine ⟨hout, ⟨Nat.le_trans (cl (a := .nat) (b := .prod (.prod .nat (.prod .nat .nat)) (.list wrTy)) _) cs, hs⟩,
    ⟨o2, ⟨Nat.le_trans (cl (a := .prod .nat (.prod .nat .nat)) (b := .list wrTy) _) cs2, hs2⟩,
      Found.Pnp3154.vb_mapGT W (shWT (ren k (wk1 wrTy)) (.var .z)) r (.snd (.snd s)) ⟨cs22, hs2⟩
        (Nat.le_trans (Found.Pnp2999.cvB_le false) h8) (fun x hx => ?_) e⟩⟩
  refine vb_shWT W M h8 hM hWB _ _ _ (Found.Pnp3011.vb_ren W k (wk1 wrTy) r _ (agree_wk1 wrTy r x) hk)
    (Nat.le_trans (memc (t := wrTy) x _ hx) cs22) ?_
  show Nat.le (Nat.add (den (ren k (wk1 wrTy)) (Env.cons x r)) x.1.1) M
  rw [den_wk1]
  exact hall x hx

end Found.Pnp3406

#print axioms Found.Pnp3406.vb_shWT
#print axioms Found.Pnp3406.vb_maxT
#print axioms Found.Pnp3406.vb_shST
