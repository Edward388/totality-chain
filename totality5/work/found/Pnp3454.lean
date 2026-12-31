/-
  T330 piece 3454. found/Pnp3454 -- chain 3, step 18t-11h-20x(c5d-4b): the value bound of the slot shift.
  The slot shift instST off keeps the time and the gate kind of a relative slot and shifts its wires (mapGT of
  instWT). If off has value bound V, the slot x and the shifted slot have code at most V, off + w.1.1 <= M for every
  wire w of x, 8 <= V, 6M + 2 <= V and 2(6M + 2) + 10 <= V, then every value met while evaluating instST off at x is
  at most V (vb_instST).
    * vb_instST.
  CIC dependence: none.
-/
import found.Pnp3453
import found.Pnp3155
namespace Found.Pnp3454
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2987 (ren wk1 agree_wk1 den_wk1)
open Found.Pnp3001 (VB)
open Found.Pnp3150 (mapGT den_mapGT)
open Found.Pnp3304 (slTy lgTy gkTy)
open Found.Pnp3334 (wrTy srTy)
open Found.Pnp3338 (instWT instST)

variable {G : List Ty}

/-- **the value bound of the slot shift.** -/
theorem vb_instST (V M : Nat) (h8 : 8 <= V) (hM : 6 * M + 2 <= V) (hP : (6 * M + 2) + (6 * M + 2) + 2 + 8 <= V)
    (off : Tm G .nat) (r : Env G) (hoff : VB V off r) (x : Ty.D srTy) (hx : (cV (vc srTy x)).length <= V)
    (hres : (cV (vc slTy (den (instST off) (Env.cons (t := srTy) x r)))).length <= V)
    (hs : forall w, List.Mem w x.2.2 -> Nat.add (den off r) w.1.1 <= M) :
    VB V (instST off) (Env.cons (t := srTy) x r) := by
  have vz : VB V (Tm.var .z : Tm (srTy :: G) srTy) (Env.cons (t := srTy) x r) := hx
  have h2 : (cV (vc (.prod gkTy (.list wrTy)) x.2)).length <= V :=
    Nat.le_trans (Found.Pnp3404.cr (a := .nat) (b := .prod gkTy (.list wrTy)) x) hx
  have vs : VB V (Tm.snd (Tm.var .z : Tm (srTy :: G) srTy)) (Env.cons (t := srTy) x r) := ⟨h2, vz⟩
  have vfv : VB V (Tm.fst (Tm.var .z : Tm (srTy :: G) srTy)) (Env.cons (t := srTy) x r) :=
    ⟨Nat.le_trans (Found.Pnp3404.cl (a := .nat) (b := .prod gkTy (.list wrTy)) x) hx, vz⟩
  have vfs : VB V (Tm.fst (Tm.snd (Tm.var .z : Tm (srTy :: G) srTy))) (Env.cons (t := srTy) x r) :=
    ⟨Nat.le_trans (Found.Pnp3404.cl (a := gkTy) (b := .list wrTy) x.2) h2, vs⟩
  have hl : (cV (vc (.list wrTy) x.2.2)).length <= V :=
    Nat.le_trans (Found.Pnp3404.cr (a := gkTy) (b := .list wrTy) x.2) h2
  have vss : VB V (Tm.snd (Tm.snd (Tm.var .z : Tm (srTy :: G) srTy))) (Env.cons (t := srTy) x r) := ⟨hl, vs⟩
  have hoff' : VB V (ren off (wk1 srTy)) (Env.cons (t := srTy) x r) :=
    Found.Pnp3011.vb_ren V off (wk1 srTy) r _ (agree_wk1 srTy r x) hoff
  have hf : forall w, List.Mem w (den (Tm.snd (Tm.snd (Tm.var .z : Tm (srTy :: G) srTy))) (Env.cons (t := srTy) x r)) ->
      VB V (instWT (ren off (wk1 srTy))) (Env.cons w (Env.cons (t := srTy) x r)) := fun w hw => by
    refine Found.Pnp3453.vb_instWT V M hM hP (ren off (wk1 srTy)) _ hoff' w
      (Nat.le_trans (Found.Pnp3155.code_mem wrTy hw) hl) ?_
    show Nat.add (den (ren off (wk1 srTy)) (Env.cons (t := srTy) x r)) w.1.1 <= M
    rw [den_wk1]
    exact hs w hw
  have hr2 := Nat.le_trans (Found.Pnp3404.cr (a := .nat) (b := lgTy) (den (instST off) (Env.cons (t := srTy) x r))) hres
  have hr3 : (cV (vc (.list (.prod .nat .bool)) (den (mapGT (instWT (ren off (wk1 srTy))) (Tm.snd (Tm.snd (Tm.var .z))))
      (Env.cons (t := srTy) x r)))).length <= V :=
    Nat.le_trans (Found.Pnp3404.cr (a := gkTy) (b := .list (.prod .nat .bool))
      (den (instST off) (Env.cons (t := srTy) x r)).2) hr2
  have hc := hr3
  rw [den_mapGT] at hc
  have vmap := Found.Pnp3154.vb_mapGT V (instWT (ren off (wk1 srTy))) _ (Tm.snd (Tm.snd (Tm.var .z))) vss
    (Nat.le_trans (Nat.le_of_eq Found.Pnp2999.nil_len) (Nat.le_trans (Nat.le_add_left 2 6) h8)) hf hc
  exact ⟨hres, vfv, hr2, vfs, vmap⟩

end Found.Pnp3454

#print axioms Found.Pnp3454.vb_instST
