/-
  T330 piece 3448. found/Pnp3448 -- chain 3, step 18t-11h-20x(c5d-2a): the value bound of one tokenizer bit step.
  An ite has value bound V when its test and both branches do (vb_ite). The numerals of the tokenizer have value
  bound 6k + 2 (den_num, vb_num). If the state (q, c, o) has q <= M, c + 1 <= M, 6 <= M, and every state (q', c', o')
  and (q', c', (t, a) :: o) with q', c', t, a <= M has code at most V (OkS), then every value met while evaluating the
  bit step stepBT of Pnp3029 at that state is at most V (vb_stepBT).
    * vb_ite, den_num, vb_num, OkS, vb_stepBT.
  CIC dependence: none.
-/
import found.Pnp3029
import found.Pnp3002
import found.Pnp3404
import found.Pnp3445
namespace Found.Pnp3448
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB vb_res)
open Found.Pnp3025 (TokT)
open Found.Pnp3029 (StT numT BC accB bitB qB cB oB mkS tokT stepBT envB)

variable {G : List Ty}

theorem vb_ite (V : Nat) {t : Ty} (c : Tm G .bool) (x y : Tm G t) (e : Env G) (hc : VB V c e) (hx : VB V x e)
    (hy : VB V y e) : VB V (Tm.ite c x y) e := by
  refine ⟨?_, hc, hx, hy⟩
  show (cV (vc t (bite (den x e) (den y e) (den c e)))).length <= V
  cases den c e with
  | true => exact vb_res V x e hx
  | false => exact vb_res V y e hy

theorem den_num (e : Env G) : forall k : Nat, den (numT (G := G) k) e = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (den_num e k)

theorem vb_num (V : Nat) (e : Env G) : forall k : Nat, 6 * k + 2 <= V -> VB V (numT (G := G) k) e
  | 0, h => Nat.le_trans (Found.Pnp2999.cvN_le 0 0 (Nat.le_refl 0)) h
  | k + 1, h => by
    have h' : 6 * k + 2 <= V := Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.le_succ k)) 2) h
    refine ⟨?_, vb_num V e k h'⟩
    show (cV (vcN (Nat.succ (den (numT (G := G) k) e)))).length <= V
    rw [den_num e k]
    exact Nat.le_trans (Found.Pnp2999.cvN_le (k + 1) (k + 1) (Nat.le_refl _)) h

/-- the states one step can reach have code at most V. -/
def OkS (V M : Nat) (o : List (Nat × Nat)) : Prop :=
  forall q c : Nat, q <= M -> c <= M ->
    (cV (vc StT (q, (c, o)))).length <= V /\
    forall t a : Nat, t <= M -> a <= M -> (cV (vc StT (q, (c, (t, a) :: o)))).length <= V

/-- **the value bound of one bit step.** -/
theorem vb_stepBT (V M : Nat) (h8 : 8 <= V) (hM : 6 * M + 2 <= V) (h6 : 6 <= M) (r : Env G) (tl : List Bool)
    (q c : Nat) (o : List (Nat × Nat)) (b : Bool) (hq : q <= M) (hc : c + 1 <= M) (hok : OkS V M o) :
    VB V (stepBT (G := G)) (envB r (q, (c, o)) b tl) := by
  have hcM : c <= M := Nat.le_trans (Nat.le_succ c) hc
  have h0M : 0 <= M := Nat.zero_le M
  have hS : (cV (vc StT (q, (c, o)))).length <= V := (hok q c hq hcM).1
  have hS2 : (cV (vc (.prod .nat (.list TokT)) (c, o))).length <= V :=
    Nat.le_trans (Found.Pnp3404.cr (a := .nat) (b := .prod .nat (.list TokT)) (q, (c, o))) hS
  have vA : VB V (accB (G := G)) (envB r (q, (c, o)) b tl) := hS
  have vq : VB V (qB (G := G)) (envB r (q, (c, o)) b tl) :=
    ⟨Nat.le_trans (Found.Pnp3404.cl (a := .nat) (b := .prod .nat (.list TokT)) (q, (c, o))) hS, vA⟩
  have vS : VB V (Tm.snd (accB (G := G))) (envB r (q, (c, o)) b tl) := ⟨hS2, vA⟩
  have vCB : VB V (cB (G := G)) (envB r (q, (c, o)) b tl) :=
    ⟨Nat.le_trans (Found.Pnp3404.cl (a := .nat) (b := .list TokT) (c, o)) hS2, vS⟩
  have vo : VB V (oB (G := G)) (envB r (q, (c, o)) b tl) :=
    ⟨Nat.le_trans (Found.Pnp3404.cr (a := .nat) (b := .list TokT) (c, o)) hS2, vS⟩
  have vsc : VB V (Tm.succ (cB (G := G))) (envB r (q, (c, o)) b tl) :=
    ⟨Nat.le_trans (Found.Pnp2999.cvN_le (c + 1) M hc) hM, vCB⟩
  have vb : VB V (bitB (G := G)) (envB r (q, (c, o)) b tl) := Found.Pnp3002.bb V h8 b
  have vN : forall i, i <= M -> VB V (numT (G := BC G) i) (envB r (q, (c, o)) b tl) := fun i hi =>
    vb_num V _ i (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hi) 2) hM)
  have le6 : forall i, i <= 6 -> i <= M := fun i hi => Nat.le_trans hi h6
  have vT : forall i, i <= 6 -> VB V (Found.Pnp2986.beqT (qB (G := G)) (numT i)) (envB r (q, (c, o)) b tl) := fun i hi =>
    Found.Pnp3002.vb_beq M V h8 hM _ _ _ vq (vN i (le6 i hi)) hq (Nat.le_trans (Nat.le_of_eq (den_num _ i)) (le6 i hi))
  -- a state with the old output
  have mk0 : forall i c' (cX : Tm (BC G) .nat), i <= 6 -> c' <= M -> den cX (envB r (q, (c, o)) b tl) = c' ->
      VB V cX (envB r (q, (c, o)) b tl) -> VB V (mkS (numT i) cX oB) (envB r (q, (c, o)) b tl) := by
    intro i c' cX hi hc' hd hX
    have hs := (hok i c' (le6 i hi) hc').1
    have hs' : (cV (vc StT (den (mkS (G := G) (numT i) cX oB) (envB r (q, (c, o)) b tl)))).length <= V := by
      show (cV (vc StT (den (numT (G := BC G) i) (envB r (q, (c, o)) b tl), (den cX (envB r (q, (c, o)) b tl), o)))).length <= V
      rw [den_num, hd]
      exact hs
    exact ⟨hs', vN i (le6 i hi), Nat.le_trans (Found.Pnp3404.cr (a := .nat) (b := .prod .nat (.list TokT))
      (den (mkS (G := G) (numT i) cX oB) (envB r (q, (c, o)) b tl))) hs', hX, vo⟩
  -- a state with one new token
  have mk1 : forall i c' t a (cX aX : Tm (BC G) .nat), i <= 6 -> c' <= M -> t <= 6 -> a <= M ->
      den cX (envB r (q, (c, o)) b tl) = c' -> den aX (envB r (q, (c, o)) b tl) = a ->
      VB V cX (envB r (q, (c, o)) b tl) -> VB V aX (envB r (q, (c, o)) b tl) ->
      VB V (mkS (numT i) cX (.cons (tokT t aX) oB)) (envB r (q, (c, o)) b tl) := by
    intro i c' t a cX aX hi hc' ht ha hd hda hX haX
    have hs := (hok i c' (le6 i hi) hc').2 t a (le6 t ht) ha
    have hs' : (cV (vc StT (den (mkS (G := G) (numT i) cX (.cons (tokT t aX) oB)) (envB r (q, (c, o)) b tl)))).length <= V := by
      show (cV (vc StT (den (numT (G := BC G) i) (envB r (q, (c, o)) b tl), (den cX (envB r (q, (c, o)) b tl),
        (den (numT (G := BC G) t) (envB r (q, (c, o)) b tl), den aX (envB r (q, (c, o)) b tl)) :: o)))).length <= V
      rw [den_num, den_num, hd, hda]
      exact hs
    have h2 := Nat.le_trans (Found.Pnp3404.cr (a := .nat) (b := .prod .nat (.list TokT))
      (den (mkS (G := G) (numT i) cX (.cons (tokT t aX) oB)) (envB r (q, (c, o)) b tl))) hs'
    have h3 := Nat.le_trans (Found.Pnp3404.cr (a := .nat) (b := .list TokT)
      (den (Tm.pair cX (.cons (tokT (G := G) t aX) oB)) (envB r (q, (c, o)) b tl))) h2
    have h4 := Nat.le_trans (Found.Pnp3445.code_head TokT (den (tokT (G := G) t aX) (envB r (q, (c, o)) b tl))
      (den (oB (G := G)) (envB r (q, (c, o)) b tl))) h3
    exact ⟨hs', vN i (le6 i hi), h2, hX, h3, ⟨h4, vN t (le6 t ht), haX⟩, vo⟩
  have v00 : VB V (numT (G := BC G) 0) (envB r (q, (c, o)) b tl) := vN 0 h0M
  have d0 : den (numT (G := BC G) 0) (envB r (q, (c, o)) b tl) = (0 : Nat) := rfl
  have dc : den (cB (G := G)) (envB r (q, (c, o)) b tl) = (c : Nat) := rfl
  have dsc : den (Tm.succ (cB (G := G))) (envB r (q, (c, o)) b tl) = (c + 1 : Nat) := rfl
  have q0 : 0 <= 6 := Nat.zero_le 6
  have q1 : 1 <= 6 := Nat.le_add_left 1 5
  have q2 : 2 <= 6 := Nat.le_add_left 2 4
  have q3 : 3 <= 6 := Nat.le_add_left 3 3
  have q4 : 4 <= 6 := Nat.le_add_left 4 2
  have q5 : 5 <= 6 := Nat.le_add_left 5 1
  have q6 : 6 <= 6 := Nat.le_refl 6
  exact vb_ite V _ _ _ _ (vT 0 q0)
    (vb_ite V _ _ _ _ vb (mk0 2 c _ q2 hcM dc vCB) (mk0 1 c _ q1 hcM dc vCB))
    (vb_ite V _ _ _ _ (vT 1 q1)
      (vb_ite V _ _ _ _ vb (mk1 0 0 1 0 _ _ q0 h0M q1 h0M d0 d0 v00 v00) (mk0 4 0 _ q4 h0M d0 v00))
    (vb_ite V _ _ _ _ (vT 2 q2)
      (vb_ite V _ _ _ _ vb (mk0 5 0 _ q5 h0M d0 v00) (mk0 3 0 _ q3 h0M d0 v00))
    (vb_ite V _ _ _ _ (vT 3 q3)
      (vb_ite V _ _ _ _ vb (mk1 6 0 3 0 _ _ q6 h0M q3 h0M d0 d0 v00 v00) (mk1 6 0 2 0 _ _ q6 h0M q2 h0M d0 d0 v00 v00))
    (vb_ite V _ _ _ _ (vT 4 q4)
      (vb_ite V _ _ _ _ vb (mk0 4 (c + 1) _ q4 hc dsc vsc) (mk1 6 0 0 c _ _ q6 h0M q0 hcM d0 dc v00 vCB))
    (vb_ite V _ _ _ _ (vT 5 q5)
      (vb_ite V _ _ _ _ vb (mk0 5 (c + 1) _ q5 hc dsc vsc) (mk1 6 0 4 c _ _ q6 h0M q4 hcM d0 dc v00 vCB))
    (vb_ite V _ _ _ _ (vT 6 q6)
      (vb_ite V _ _ _ _ vb (mk1 0 0 6 0 _ _ q0 h0M q6 h0M d0 d0 v00 v00) (mk1 6 0 5 0 _ _ q6 h0M q5 h0M d0 d0 v00 v00))
      vA))))))

end Found.Pnp3448

#print axioms Found.Pnp3448.vb_ite
#print axioms Found.Pnp3448.den_num
#print axioms Found.Pnp3448.vb_num
#print axioms Found.Pnp3448.vb_stepBT
