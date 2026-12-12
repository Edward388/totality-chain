/-
  T330 piece 249. found/Pnp249 -- one step of the interpreted register machine is computed on
  its code (route W, W3 step U2 (d5)).

  The two tag bits of the code at pc select one of the four candidates of Pnp247 and Pnp248
  (00 push, 01 pop, 10 jump, 11 the terminator, i.e. no instruction). The result is the coded
  next state of Pnp239.stepD; stepS puts the program code back in between.
    * stepE, cf_stepE, step_val: stepE (SE pc P rs) = outS (stepD P (pc, rs));
    * stepS, cf_stepS, stepS_val: stepS (SE pc P rs) = SE pc' P rs' for (pc', rs') = stepD P (pc, rs).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp248

namespace Found.Pnp249

open Found.Pnp20 (Ins nthI)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf308 (lead)
open Found.Owf219 (CompF IsE fE sE fE_enc sE_enc cf_fst cf_drop cf_comp)
open Found.Owf222 (cf_nil)
open Found.Owf274 (cf_cons2 cf_one)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf283 (cf_selS)
open Found.Pnp238 (encI encP)
open Found.Pnp239 (St stepD)
open Found.Pnp241 (tk0 selE sel_le sel_gt bitA bitB)
open Found.Pnp242 (dropI)
open Found.Pnp243 (encR)
open Found.Pnp245 (nth_split nth_end)
open Found.Pnp246 (SE SR pE codeE se_vals cf_codeE cf_pE)
open Found.Pnp247 (cf_lf pushO jmpO haltO cf_pushO cf_jmpO cf_haltO push_val jmp_val halt_val outS)
open Found.Pnp248 (popO cf_popO pop_val)

def stepE (z : List Bool) : List Bool :=
  selE (selE (pushO z) (popO z) (bitB (codeE z)) 0) (selE (jmpO z) (haltO z) (bitB (codeE z)) 0) (bitA (codeE z)) 0

theorem cf_stepE : CompF SR stepE := by
  have t1 : CompF SR (fun z => tk 1 (codeE z)) :=
    cf_tk2 SR (fun _ => tr 1) codeE (cf_one SR) cf_codeE (fun _ => 1) (fun _ _ => rfl)
  have d1 : CompF SR (fun z => dp 1 (codeE z)) :=
    cf_dp2 SR (fun _ => tr 1) codeE (cf_one SR) cf_codeE (fun _ => 1) (fun _ _ => rfl)
  have t2 : CompF SR (fun z => tk 1 (dp 1 (codeE z))) :=
    cf_tk2 SR (fun _ => tr 1) _ (cf_one SR) d1 (fun _ => 1) (fun _ _ => rfl)
  have cA : CompF SR (fun z => tr (bitA (codeE z))) := cf_lf _ t1
  have cB : CompF SR (fun z => tr (bitB (codeE z))) := cf_lf _ t2
  have c0 : CompF SR (fun _ => tr 0) := cf_nil SR
  have i1 : CompF SR (fun z => selE (pushO z) (popO z) (bitB (codeE z)) 0) :=
    cf_selS SR pushO popO (fun z => bitB (codeE z)) (fun _ => 0) cf_pushO cf_popO cB c0
  have i2 : CompF SR (fun z => selE (jmpO z) (haltO z) (bitB (codeE z)) 0) :=
    cf_selS SR jmpO haltO (fun z => bitB (codeE z)) (fun _ => 0) cf_jmpO cf_haltO cB c0
  exact cf_selS SR _ _ (fun z => bitA (codeE z)) (fun _ => 0) i1 i2 cA c0

theorem one_tk (l : List Bool) : lead (true :: tk 0 l) = 1 := by rw [tk0]; rfl

theorem step_val (pc : Nat) (P : List Ins) (rs : List (List Bool)) (h : pc <= P.length)
    (hl : (encP P).length < rs.length) : stepE (SE pc P rs) = outS (stepD P (pc, rs)) := by
  have hcode := (se_vals pc P rs h).2.2.2
  cases Nat.lt_or_ge pc P.length with
  | inl hlt =>
    have ⟨i, hi, hc⟩ := nth_split pc P hlt
    have hst : stepD P (pc, rs) = Found.Pnp239.execD (pc, rs) (some i) := by
      show Found.Pnp239.execD (pc, rs) (nthI P pc) = _
      rw [hi]
    rw [hst]
    cases i with
    | push r b =>
      have hA : bitA (codeE (SE pc P rs)) = 0 := by rw [hcode, hc]; rfl
      have hB : bitB (codeE (SE pc P rs)) = 0 := by rw [hcode, hc]; rfl
      show selE (selE _ _ (bitB (codeE (SE pc P rs))) 0) _ (bitA (codeE (SE pc P rs))) 0 = _
      rw [hA, hB, sel_le _ _ 0 0 (Nat.le_refl 0), sel_le _ _ 0 0 (Nat.le_refl 0)]
      exact push_val pc P rs h hl r b hi
    | pop r e zz o =>
      have hA : bitA (codeE (SE pc P rs)) = 0 := by rw [hcode, hc]; rfl
      have hB : bitB (codeE (SE pc P rs)) = 1 := by
        rw [hcode, hc]; exact one_tk _
      show selE (selE _ _ (bitB (codeE (SE pc P rs))) 0) _ (bitA (codeE (SE pc P rs))) 0 = _
      rw [hA, hB, sel_le _ _ 0 0 (Nat.le_refl 0), sel_gt _ _ 1 0 (Nat.lt_succ_self 0)]
      exact pop_val pc P rs h hl r e zz o hi
    | jmp l =>
      have hA : bitA (codeE (SE pc P rs)) = 1 := by
        rw [hcode, hc]; exact one_tk _
      have hB : bitB (codeE (SE pc P rs)) = 0 := by rw [hcode, hc]; rfl
      show selE _ (selE _ _ (bitB (codeE (SE pc P rs))) 0) (bitA (codeE (SE pc P rs))) 0 = _
      rw [hA, hB, sel_gt _ _ 1 0 (Nat.lt_succ_self 0), sel_le _ _ 0 0 (Nat.le_refl 0)]
      exact jmp_val pc P rs h l hi
  | inr hge =>
    have he : pc = P.length := Nat.le_antisymm h hge
    have hc : encP (dropI pc P) = [true, true] := by rw [he]; exact (nth_end P).2
    have hst : stepD P (pc, rs) = (pc, rs) := by
      show Found.Pnp239.execD (pc, rs) (nthI P pc) = _
      rw [he, (nth_end P).1]
      rfl
    rw [hst]
    have hA : bitA (codeE (SE pc P rs)) = 1 := by rw [hcode, hc]; rfl
    have hB : bitB (codeE (SE pc P rs)) = 1 := by rw [hcode, hc]; rfl
    show selE _ (selE _ _ (bitB (codeE (SE pc P rs))) 0) (bitA (codeE (SE pc P rs))) 0 = _
    rw [hA, hB, sel_gt _ _ 1 0 (Nat.lt_succ_self 0), sel_gt _ _ 1 0 (Nat.lt_succ_self 0)]
    exact halt_val pc P rs h

def stepS (z : List Bool) : List Bool := enc (fE (stepE z)) (enc (pE z) (sE (stepE z)))

theorem stepS_val (pc : Nat) (P : List Ins) (rs : List (List Bool)) (h : pc <= P.length)
    (hl : (encP P).length < rs.length) :
    stepS (SE pc P rs) = SE (stepD P (pc, rs)).1 P (stepD P (pc, rs)).2 := by
  show enc (fE (stepE (SE pc P rs))) (enc (pE (SE pc P rs)) (sE (stepE (SE pc P rs)))) = _
  rw [step_val pc P rs h hl, (se_vals pc P rs h).2.1]
  show enc (fE (enc _ _)) (enc (encP P) (sE (enc _ _))) = _
  rw [fE_enc, sE_enc]
  rfl

theorem step_isE (z : List Bool) (hz : SR z) : IsE (stepE z) :=
  match hz with
  | Exists.intro pc (Exists.intro P (Exists.intro rs hr)) => by
    rw [hr.2.2, step_val pc P rs hr.1 hr.2.1]
    exact Exists.intro _ (Exists.intro _ rfl)

theorem cf_stepS : CompF SR stepS := by
  have c1 : CompF SR (fun z => fE (stepE z)) := cf_comp SR IsE stepE fE cf_stepE cf_fst step_isE
  have c2 : CompF SR (fun z => sE (stepE z)) := cf_comp SR IsE stepE sE cf_stepE cf_drop step_isE
  exact cf_cons2 SR _ _ c1 (cf_cons2 SR pE _ cf_pE c2)

end Found.Pnp249

#print axioms Found.Pnp249.cf_stepE
#print axioms Found.Pnp249.one_tk
#print axioms Found.Pnp249.step_val
#print axioms Found.Pnp249.stepS_val
#print axioms Found.Pnp249.step_isE
#print axioms Found.Pnp249.cf_stepS
