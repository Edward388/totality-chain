/-
  T330 piece 3405. found/Pnp3405 -- chain 3, step 18t-11h-20x(b2): the value bound of the AND and OR gate operations.
  A list code is at most the code of any list that ends with it (code_suf), and the numeral term numT k has value bound
  6k + 2 (vb_numT). The gate operation gateT R k of crOps appends one main slot at time (R + 1)(d + 1) to the slots of
  its input encC S W d and outputs the single wire of that slot. If the codes of the input and of the result are at
  most W, 6|S| + 2, 6k + 2 and 3(6M + 2) + 2 are at most W, the formula number R has value bound W, and R + 1 and
  (R + 1)(d + 1) are at most M, then every value met while evaluating gateT R k is at most W (vb_gate).
    * code_suf, vb_numT, vb_gate.
  CIC dependence: none.
-/
import found.Pnp3404
namespace Found.Pnp3405
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2987 (ren wk1 agree_wk1 den_wk1)
open Found.Pnp2989 (appT lenT)
open Found.Pnp3001 (VB)
open Found.Pnp3046 (numT)
open Found.Pnp3048 (mulT)
open Found.Pnp3332 (WR SR)
open LibAccLayerC (GK)
open LibAccToLC (tMain)
open Found.Pnp3334 (wrTy srTy encSR)
open Found.Pnp3304 (encGK)
open Found.Pnp3336 (crTy encC gateT slotT)
open Found.Pnp3404 (cl cr memc)

theorem code_suf {t : Ty} (b : List (Ty.D t)) : forall u : List (Ty.D t),
    (cV (vc (.list t) b)).length <= (cV (vc (.list t) (u ++ b))).length
  | [] => Nat.le_refl _
  | x :: u => Nat.le_trans (code_suf b u) (Found.Pnp3154.code_tail t x (u ++ b))

variable {G : List Ty}

theorem vb_numT (W : Nat) (r : Env G) : forall k : Nat, 6 * k + 2 <= W -> VB W (numT (H := G) k) r
  | 0, h => Nat.le_trans (Found.Pnp2999.cvN_le 0 0 (Nat.le_refl 0)) h
  | k + 1, h => by
    have h' : 6 * k + 2 <= W := Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.le_succ k)) 2) h
    refine ⟨?_, vb_numT W r k h'⟩
    show (cV (vc .nat (den (numT (H := G) (k + 1)) r))).length <= W
    rw [Found.Pnp3046.den_numT]
    exact Nat.le_trans (Found.Pnp2999.cvN_le (k + 1) (k + 1) (Nat.le_refl _)) h

/-- **the value bound of the gate operation.** -/
theorem vb_gate (W M : Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W) (R : Tm G .nat) (k : Nat) (g : GK)
    (hg : encGK g = (k, ((0 : Nat), (0 : Nat)))) (r : Env G) (S : List SR) (Wl : List WR) (d : Nat)
    (hR : VB W R r) (hRM : Nat.succ (den R r) <= M) (hm : Nat.succ (den R r) * (d + 1) <= M)
    (hS : 6 * S.length + 2 <= W) (hk : 6 * k + 2 <= W)
    (hv : (cV (vc crTy (encC S Wl d))).length <= W)
    (hout : (cV (vc crTy (encC (S ++ [(tMain (den R r) (d + 1), (g, Wl))]) [((S.length, false), true)] (d + 1)))).length <= W) :
    VB W (gateT R k) (Env.cons (encC S Wl d) r) := by
  have hM : 6 * M + 2 <= W := Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left (6 * M + 2) (Nat.succ_pos 2)) (Nat.le_add_right _ 2)) h3
  have hb8 : forall b : Bool, (cV (vc .bool b)).length <= W := fun b => Nat.le_trans (Found.Pnp2999.cvB_le b) h8
  have hz : (cV (vc .nat (0 : Nat))).length <= W := Nat.le_trans (Found.Pnp2999.cvN_le 0 0 (Nat.le_refl 0)) (Nat.le_trans (Nat.le_add_left 2 6) h8)
  have hO : (cV (vc crTy (den (gateT R k) (Env.cons (encC S Wl d) r)))).length <= W := by
    rw [Found.Pnp3336.den_gateT R k g hg r S Wl d]; exact hout
  have v2 := Nat.le_trans (cr (a := .list srTy) (b := .prod (.list wrTy) .nat) (encC S Wl d)) hv
  have v1 := Nat.le_trans (cl (a := .list srTy) (b := .prod (.list wrTy) .nat) (encC S Wl d)) hv
  have v21 := Nat.le_trans (cl (a := .list wrTy) (b := .nat) (encC S Wl d).2) v2
  have v22 := Nat.le_trans (cr (a := .list wrTy) (b := .nat) (encC S Wl d).2) v2
  have o1 := Nat.le_trans (cl (a := .list srTy) (b := .prod (.list wrTy) .nat) _) hO
  have o2 := Nat.le_trans (cr (a := .list srTy) (b := .prod (.list wrTy) .nat) _) hO
  have o21 := Nat.le_trans (cl (a := .list wrTy) (b := .nat) _) o2
  have o22 := Nat.le_trans (cr (a := .list wrTy) (b := .nat) _) o2
  have hfst : VB W (G := crTy :: G) (.fst (.var .z)) (Env.cons (encC S Wl d) r) := ⟨v1, hv⟩
  have oA : (cV (vc (.list srTy) (List.append (encC S Wl d).1 [den (slotT R k) (Env.cons (encC S Wl d) r)]))).length <= W := by
    have e : (cV (vc (.list srTy) (den (G := crTy :: G) (appT (.fst (.var .z)) (.cons (slotT R k) .nil)) (Env.cons (encC S Wl d) r)))).length <= W := o1
    rw [Found.Pnp2989.den_app] at e
    exact e
  have oL := Nat.le_trans (code_suf (t := srTy) [den (slotT R k) (Env.cons (encC S Wl d) r)] (encC S Wl d).1) oA
  have oS := Nat.le_trans (memc (t := srTy) _ _ (List.Mem.head [])) oL
  have s2 := Nat.le_trans (cr (a := .nat) (b := .prod (.prod .nat (.prod .nat .nat)) (.list wrTy)) _) oS
  have s21 := Nat.le_trans (cl (a := .prod .nat (.prod .nat .nat)) (b := .list wrTy) _) s2
  have s211 := Nat.le_trans (cr (a := .nat) (b := .prod .nat .nat) _) s21
  have hX : VB W (G := crTy :: G) (.succ (ren R (wk1 crTy))) (Env.cons (encC S Wl d) r) := by
    refine ⟨?_, Found.Pnp3011.vb_ren W R (wk1 crTy) r _ (agree_wk1 crTy r _) hR⟩
    show (cV (vc .nat (Nat.succ (den (ren R (wk1 crTy)) (Env.cons (encC S Wl d) r))))).length <= W
    rw [den_wk1]
    exact Nat.le_trans (Found.Pnp2999.cvN_le _ M hRM) hM
  have hd1 : d + 1 <= M := Nat.le_trans (Nat.le_mul_of_pos_left (d + 1) (Nat.succ_pos (den R r))) hm
  have hY : VB W (G := crTy :: G) (.succ (.snd (.snd (.var .z)))) (Env.cons (encC S Wl d) r) :=
    ⟨Nat.le_trans (Found.Pnp2999.cvN_le (d + 1) M hd1) hM, ⟨v22, ⟨v2, hv⟩⟩⟩
  have hMul : VB W (G := crTy :: G) (mulT (.succ (ren R (wk1 crTy))) (.succ (.snd (.snd (.var .z))))) (Env.cons (encC S Wl d) r) := by
    refine Found.Pnp3163.vb_mulT M W h3 _ _ _ hX hY ?_ ?_
    · show Nat.le (Nat.succ (den (ren R (wk1 crTy)) (Env.cons (encC S Wl d) r))) M
      rw [den_wk1]; exact hRM
    · show Nat.le (Nat.mul (Nat.succ (den (ren R (wk1 crTy)) (Env.cons (encC S Wl d) r))) (Nat.succ d)) M
      rw [den_wk1]; exact hm
  have hSlot : VB W (slotT R k) (Env.cons (encC S Wl d) r) :=
    ⟨oS, hMul, ⟨s2, ⟨s21, vb_numT W _ k hk, ⟨s211, hz, hz⟩⟩, ⟨v21, ⟨v2, hv⟩⟩⟩⟩
  have hCons : VB W (G := crTy :: G) (.cons (slotT R k) .nil) (Env.cons (encC S Wl d) r) :=
    ⟨oL, hSlot, Nat.le_trans (Found.Pnp2999.cvB_le false) h8⟩
  have hApp := Found.Pnp3003.vb_app W _ _ _ hfst hCons oA
  have hS' : 6 * (den (G := crTy :: G) (.fst (.var .z)) (Env.cons (encC S Wl d) r)).length + 2 <= W := by
    show 6 * (LibAccFqRounds.mapL encSR S).length + 2 <= W
    rw [Found.Pnp3336.mapL_len]; exact hS
  have c1 := Nat.le_trans (memc (t := wrTy) _ _ (List.Mem.head [])) o21
  have c11 := Nat.le_trans (cl (a := .prod .nat .bool) (b := .bool) _) c1
  exact ⟨hO, hApp, ⟨o2, ⟨o21, ⟨c1, ⟨c11, Found.Pnp3003.vb_len W _ _ hfst hS', hb8 false⟩, hb8 true⟩,
    Nat.le_trans (Found.Pnp2999.cvB_le false) h8⟩, ⟨o22, ⟨v22, ⟨v2, hv⟩⟩⟩⟩⟩

end Found.Pnp3405

#print axioms Found.Pnp3405.code_suf
#print axioms Found.Pnp3405.vb_numT
#print axioms Found.Pnp3405.vb_gate
