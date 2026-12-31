/-
  T330 piece 3407. found/Pnp3407 -- chain 3, step 18t-11h-20x(b3b): the value bound of the cons operation.
  The cons operation consT of crOps puts the slots of the head value v1 in front of the slots of the tail value v2
  shifted by the slot count |v1.1|, does the same with the wires, and takes the larger depth. If the codes of v1, v2 and
  of the result are at most W, 6|v1.1| + 2, 6M + 2, wB M and 8 are at most W, every shifted wire index |v1.1| + i of the
  tail (inside its slots and among its wires) and both depths are at most M, then every value met while evaluating
  consT is at most W (vb_cons). The general membership fact for mapped lists is mem_mapF.
    * mem_mapF, vb_cons.
  CIC dependence: none.
-/
import found.Pnp3406
namespace Found.Pnp3407
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2987 (ren wk1 agree_wk1 den_wk1)
open Found.Pnp2989 (appT lenT)
open Found.Pnp3001 (VB)
open Found.Pnp3150 (mapGT)
open Found.Pnp3332 (WR SR)
open Found.Pnp3334 (wrTy srTy shWT shST)
open Found.Pnp3336 (crTy consT)
open Found.Pnp3383 (wB)
open Found.Pnp3404 (cl cr memc)
open Found.Pnp3405 (code_suf)

theorem mem_mapF {A B : Type} (f : A -> B) (x : A) : forall l : List A, List.Mem x l -> List.Mem (f x) (LibAccFqRounds.mapL f l)
  | [], h => by cases h
  | y :: l, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail (f y) (mem_mapF f x l h')

variable {G : List Ty}

/-- **the value bound of the cons operation.** -/
theorem vb_cons (W M : Nat) (h8 : 8 <= W) (hM : 6 * M + 2 <= W) (hWB : wB M <= W) (r : Env G) (v1 v2 : Ty.D crTy)
    (hv1 : (cV (vc crTy v1)).length <= W) (hv2 : (cV (vc crTy v2)).length <= W)
    (hS1 : 6 * v1.1.length + 2 <= W)
    (hsl : forall x : Ty.D srTy, List.Mem x v2.1 -> forall w : WR, List.Mem w x.2.2 -> Nat.le (Nat.add v1.1.length w.1.1) M)
    (hwl : forall w : WR, List.Mem w v2.2.1 -> Nat.le (Nat.add v1.1.length w.1.1) M)
    (hd1 : Nat.le v1.2.2 M) (hd2 : Nat.le v2.2.2 M)
    (hout : (cV (vc crTy (den (consT (G := G)) (Env.cons (t := crTy) v1 (Env.cons (t := crTy) v2 r))))).length <= W) :
    VB W (consT (G := G)) (Env.cons (t := crTy) v1 (Env.cons (t := crTy) v2 r)) := by
  have v1a := Nat.le_trans (cl (a := .list srTy) (b := .prod (.list wrTy) .nat) v1) hv1
  have v1b := Nat.le_trans (cr (a := .list srTy) (b := .prod (.list wrTy) .nat) v1) hv1
  have v1b1 := Nat.le_trans (cl (a := .list wrTy) (b := .nat) v1.2) v1b
  have v1b2 := Nat.le_trans (cr (a := .list wrTy) (b := .nat) v1.2) v1b
  have v2a := Nat.le_trans (cl (a := .list srTy) (b := .prod (.list wrTy) .nat) v2) hv2
  have v2b := Nat.le_trans (cr (a := .list srTy) (b := .prod (.list wrTy) .nat) v2) hv2
  have v2b1 := Nat.le_trans (cl (a := .list wrTy) (b := .nat) v2.2) v2b
  have v2b2 := Nat.le_trans (cr (a := .list wrTy) (b := .nat) v2.2) v2b
  have o1 := Nat.le_trans (cl (a := .list srTy) (b := .prod (.list wrTy) .nat) _) hout
  have o2 := Nat.le_trans (cr (a := .list srTy) (b := .prod (.list wrTy) .nat) _) hout
  have o21 := Nat.le_trans (cl (a := .list wrTy) (b := .nat) _) o2
  have o22 := Nat.le_trans (cr (a := .list wrTy) (b := .nat) _) o2
  have h0 : VB W (G := crTy :: crTy :: G) (.var .z) (Env.cons (t := crTy) v1 (Env.cons (t := crTy) v2 r)) := hv1
  have h1 : VB W (G := crTy :: crTy :: G) (.var (.s .z)) (Env.cons (t := crTy) v1 (Env.cons (t := crTy) v2 r)) := hv2
  have hf0 : VB W (G := crTy :: crTy :: G) (.fst (.var .z)) (Env.cons (t := crTy) v1 (Env.cons (t := crTy) v2 r)) := ⟨v1a, h0⟩
  have hf1 : VB W (G := crTy :: crTy :: G) (.fst (.var (.s .z))) (Env.cons (t := crTy) v1 (Env.cons (t := crTy) v2 r)) := ⟨v2a, h1⟩
  have hs0 : VB W (G := crTy :: crTy :: G) (.snd (.var .z)) (Env.cons (t := crTy) v1 (Env.cons (t := crTy) v2 r)) := ⟨v1b, h0⟩
  have hs1 : VB W (G := crTy :: crTy :: G) (.snd (.var (.s .z))) (Env.cons (t := crTy) v1 (Env.cons (t := crTy) v2 r)) := ⟨v2b, h1⟩
  have hL : VB W (G := crTy :: crTy :: G) (lenT (.fst (.var .z))) (Env.cons (t := crTy) v1 (Env.cons (t := crTy) v2 r)) :=
    Found.Pnp3003.vb_len W _ _ hf0 hS1
  have eL : forall {a : Ty} (x : Ty.D a), den (ren (lenT (G := crTy :: crTy :: G) (.fst (.var .z))) (wk1 a))
      (Env.cons x (Env.cons (t := crTy) v1 (Env.cons (t := crTy) v2 r))) = v1.1.length := fun x =>
    (den_wk1 _ _ _ x).trans (Found.Pnp2989.den_len _ _)
  -- slots
  have eA0 : (cV (vc (.list srTy) (List.append v1.1 (den (G := crTy :: crTy :: G) (mapGT (shST (ren (lenT (.fst (.var .z))) (wk1 srTy))
      (.var .z)) (.fst (.var (.s .z)))) (Env.cons (t := crTy) v1 (Env.cons (t := crTy) v2 r)))))).length <= W := by
    have e : (cV (vc (.list srTy) (den (G := crTy :: crTy :: G) (appT (.fst (.var .z)) (mapGT (shST (ren (lenT (.fst (.var .z))) (wk1 srTy))
      (.var .z)) (.fst (.var (.s .z))))) (Env.cons (t := crTy) v1 (Env.cons (t := crTy) v2 r))))).length <= W := o1
    rw [Found.Pnp2989.den_app] at e
    exact e
  have eA : (cV (vc (.list srTy) (List.append v1.1 (LibAccFqRounds.mapL (fun x => den (shST (ren (lenT (G := crTy :: crTy :: G)
      (.fst (.var .z))) (wk1 srTy)) (.var .z)) (Env.cons x (Env.cons (t := crTy) v1 (Env.cons (t := crTy) v2 r)))) v2.1)))).length <= W := by
    have e : (cV (vc (.list srTy) (den (G := crTy :: crTy :: G) (appT (.fst (.var .z)) (mapGT (shST (ren (lenT (.fst (.var .z))) (wk1 srTy))
      (.var .z)) (.fst (.var (.s .z))))) (Env.cons (t := crTy) v1 (Env.cons (t := crTy) v2 r))))).length <= W := o1
    rw [Found.Pnp2989.den_app, Found.Pnp3150.den_mapGT] at e
    exact e
  have eAm := Nat.le_trans (code_suf (t := srTy) _ v1.1) eA
  have hMapS := Found.Pnp3154.vb_mapGT W (shST (ren (lenT (G := crTy :: crTy :: G) (.fst (.var .z))) (wk1 srTy)) (.var .z))
    (Env.cons (t := crTy) v1 (Env.cons (t := crTy) v2 r)) (.fst (.var (.s .z))) hf1 (Nat.le_trans (Found.Pnp2999.cvB_le false) h8)
    (fun x hx => Found.Pnp3406.vb_shST W M h8 hM hWB _ _ _
      (Found.Pnp3011.vb_ren W _ (wk1 srTy) _ _ (agree_wk1 srTy _ x) hL)
      (Nat.le_trans (memc (t := srTy) x _ hx) v2a)
      (fun w hw => by
        show Nat.le (Nat.add (den (ren (lenT (G := crTy :: crTy :: G) (.fst (.var .z))) (wk1 srTy))
          (Env.cons x (Env.cons (t := crTy) v1 (Env.cons (t := crTy) v2 r)))) w.1.1) M
        rw [eL x]
        exact hsl x hx w hw)
      (Nat.le_trans (memc (t := srTy) _ _ (mem_mapF (fun y => den (shST (ren (lenT (G := crTy :: crTy :: G) (.fst (.var .z))) (wk1 srTy)) (.var .z))
        (Env.cons y (Env.cons (t := crTy) v1 (Env.cons (t := crTy) v2 r)))) x v2.1 hx)) eAm)) eAm
  have hA := Found.Pnp3003.vb_app W _ _ _ hf0 hMapS eA0
  -- wires
  have eB0 : (cV (vc (.list wrTy) (List.append v1.2.1 (den (G := crTy :: crTy :: G) (mapGT (shWT (ren (lenT (.fst (.var .z))) (wk1 wrTy))
      (.var .z)) (.fst (.snd (.var (.s .z))))) (Env.cons (t := crTy) v1 (Env.cons (t := crTy) v2 r)))))).length <= W := by
    have e : (cV (vc (.list wrTy) (den (G := crTy :: crTy :: G) (appT (.fst (.snd (.var .z))) (mapGT (shWT (ren (lenT (.fst (.var .z))) (wk1 wrTy))
      (.var .z)) (.fst (.snd (.var (.s .z)))))) (Env.cons (t := crTy) v1 (Env.cons (t := crTy) v2 r))))).length <= W := o21
    rw [Found.Pnp2989.den_app] at e
    exact e
  have eB : (cV (vc (.list wrTy) (List.append v1.2.1 (LibAccFqRounds.mapL (fun x => den (shWT (ren (lenT (G := crTy :: crTy :: G)
      (.fst (.var .z))) (wk1 wrTy)) (.var .z)) (Env.cons x (Env.cons (t := crTy) v1 (Env.cons (t := crTy) v2 r)))) v2.2.1)))).length <= W := by
    have e : (cV (vc (.list wrTy) (den (G := crTy :: crTy :: G) (appT (.fst (.snd (.var .z))) (mapGT (shWT (ren (lenT (.fst (.var .z))) (wk1 wrTy))
      (.var .z)) (.fst (.snd (.var (.s .z)))))) (Env.cons (t := crTy) v1 (Env.cons (t := crTy) v2 r))))).length <= W := o21
    rw [Found.Pnp2989.den_app, Found.Pnp3150.den_mapGT] at e
    exact e
  have eBm := Nat.le_trans (code_suf (t := wrTy) _ v1.2.1) eB
  have hMapW := Found.Pnp3154.vb_mapGT W (shWT (ren (lenT (G := crTy :: crTy :: G) (.fst (.var .z))) (wk1 wrTy)) (.var .z))
    (Env.cons (t := crTy) v1 (Env.cons (t := crTy) v2 r)) (.fst (.snd (.var (.s .z)))) ⟨v2b1, hs1⟩
    (Nat.le_trans (Found.Pnp2999.cvB_le false) h8)
    (fun x hx => Found.Pnp3406.vb_shWT W M h8 hM hWB _ _ _
      (Found.Pnp3011.vb_ren W _ (wk1 wrTy) _ _ (agree_wk1 wrTy _ x) hL)
      (Nat.le_trans (memc (t := wrTy) x _ hx) v2b1)
      (by
        show Nat.le (Nat.add (den (ren (lenT (G := crTy :: crTy :: G) (.fst (.var .z))) (wk1 wrTy))
          (Env.cons x (Env.cons (t := crTy) v1 (Env.cons (t := crTy) v2 r)))) x.1.1) M
        rw [eL x]
        exact hwl x hx)) eBm
  have hfs0 : VB W (G := crTy :: crTy :: G) (.fst (.snd (.var .z))) (Env.cons (t := crTy) v1 (Env.cons (t := crTy) v2 r)) := ⟨v1b1, hs0⟩
  have hB := Found.Pnp3003.vb_app W _ _ _ hfs0 hMapW eB0
  have hMx := Found.Pnp3406.vb_maxT W M h8 hM (G := crTy :: crTy :: G) (.snd (.snd (.var .z))) (.snd (.snd (.var (.s .z))))
    (Env.cons (t := crTy) v1 (Env.cons (t := crTy) v2 r)) ⟨v1b2, hs0⟩ ⟨v2b2, hs1⟩ hd1 hd2
  exact ⟨hout, hA, ⟨o2, hB, hMx⟩⟩

end Found.Pnp3407

#print axioms Found.Pnp3407.mem_mapF
#print axioms Found.Pnp3407.vb_cons
