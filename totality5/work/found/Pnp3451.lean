/-
  T330 piece 3451. found/Pnp3451 -- chain 3, step 18t-11h-20x(c5d-2c): the value bound of the tokenizer.
  Along the scan the state after the tail tl satisfies Inv |tl| (acc_inv). So, with 6 <= M, B <= M, 6M + 2 <= V,
  8 <= V and SB M B <= V, every bit step met while scanning a bit list of at most B bits is within V (obl), and the
  whole scan scanT bits s0T (vb_scanT), the token list toksT bits (vb_toksT) and its reverse (vb_revToks) have value
  bound V. This is the hypothesis hrt of the token run cr_runP (Pnp3443).
    * inv0, acc_inv, obl, vb_s0T, vb_scanT, vb_toksT, vb_revToks.
  CIC dependence: none.
-/
import found.Pnp3450
import found.Pnp3031
import found.Pnp3004
namespace Found.Pnp3451
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2989 (revT)
open Found.Pnp3001 (VB vb_res)
open Found.Pnp3025 (TokT)
open Found.Pnp3027 (St stB)
open Found.Pnp3029 (StT scanT stepBT envB den_stepBT)
open Found.Pnp3031 (s0T toksT)
open Found.Pnp3450 (Inv inv_step SB SB_mono code_st okS_inv)

variable {G : List Ty}

theorem inv0 : Inv 0 ((0 : Nat), (0 : Nat), ([] : List (Nat × Nat))) :=
  ⟨Nat.zero_le 6, Nat.le_refl 0, Nat.le_refl 0, fun _ hp => nomatch hp⟩

/-- **the state after a tail satisfies the invariant.** -/
theorem acc_inv (r : Env G) (s0 : St) (h0 : Inv 0 s0) : forall tl : List Bool,
    Inv tl.length (lrec s0 (fun b tl acc => den (stepBT (G := G)) (envB r acc b tl)) tl)
  | [] => h0
  | b :: tl => by
    show Inv (tl.length + 1) (den (stepBT (G := G)) (envB r (lrec s0 (fun b tl acc => den (stepBT (G := G)) (envB r acc b tl)) tl) b tl))
    rw [den_stepBT r tl]
    exact inv_step _ _ b (acc_inv r s0 h0 tl)

/-- **every bit step of the scan is within V.** -/
theorem obl (V M B : Nat) (h8 : 8 <= V) (hM : 6 * M + 2 <= V) (h6 : 6 <= M) (hBM : B <= M) (hV : SB M B <= V)
    (r : Env G) (s0 : St) (h0 : Inv 0 s0) : forall L : List Bool, L.length <= B ->
    lrec True (fun x tl q => q /\ VB V (stepBT (G := G))
      (Env.cons (lrec s0 (fun b tl acc => den (stepBT (G := G)) (envB r acc b tl)) tl) (Env.cons x (Env.cons tl r)))) L
  | [], _ => True.intro
  | x :: tl, h => by
    have hj : tl.length + 1 <= B := h
    have hi := acc_inv r s0 h0 tl
    refine ⟨obl V M B h8 hM h6 hBM hV r s0 h0 tl (Nat.le_trans (Nat.le_succ _) h), ?_⟩
    exact Found.Pnp3448.vb_stepBT V M h8 hM h6 r tl _ _ _ x (Nat.le_trans hi.1 h6)
      (Nat.le_trans (Nat.succ_le_succ hi.2.1) (Nat.le_trans hj hBM))
      (okS_inv V M tl.length _ hi (Nat.le_trans hj hBM) h6 (Nat.le_trans (SB_mono M _ _ hj) hV))

theorem vb_s0T (V M B : Nat) (hV : SB M B <= V) (r : Env G) : VB V (s0T (G := G)) r := by
  have hs : (cV (vc StT ((0 : Nat), ((0 : Nat), ([] : List (Nat × Nat)))))).length <= V :=
    Nat.le_trans (code_st M 0 0 [] (Nat.zero_le M) (Nat.zero_le M) (fun _ hp => nomatch hp))
      (Nat.le_trans (SB_mono M 0 B (Nat.zero_le B)) hV)
  have h2 := Nat.le_trans (Found.Pnp3404.cr (a := .nat) (b := .prod .nat (.list TokT))
    ((0 : Nat), ((0 : Nat), ([] : List (Nat × Nat))))) hs
  exact ⟨hs, Nat.le_trans (Found.Pnp3404.cl (a := .nat) (b := .prod .nat (.list TokT))
      ((0 : Nat), ((0 : Nat), ([] : List (Nat × Nat))))) hs,
    h2, Nat.le_trans (Found.Pnp3404.cl (a := .nat) (b := .list TokT) ((0 : Nat), ([] : List (Nat × Nat)))) h2,
    Nat.le_trans (Found.Pnp3404.cr (a := .nat) (b := .list TokT) ((0 : Nat), ([] : List (Nat × Nat)))) h2⟩

/-- **the value bound of the scan.** -/
theorem vb_scanT (V M B : Nat) (h8 : 8 <= V) (hM : 6 * M + 2 <= V) (h6 : 6 <= M) (hBM : B <= M) (hV : SB M B <= V)
    (bits : Tm G (.list .bool)) (r : Env G) (hb : VB V bits r) (hlen : (den (revT bits) r).length <= B) :
    VB V (scanT bits s0T) r := by
  have hi := acc_inv r _ inv0 (den (revT bits) r)
  have hL : (den (revT bits) r).length <= M := Nat.le_trans hlen hBM
  have ho : forall p, List.Mem p (lrec ((0 : Nat), (0 : Nat), ([] : List (Nat × Nat)))
      (fun b tl acc => den (stepBT (G := G)) (envB r acc b tl)) (den (revT bits) r)).2.2 -> p.1 <= M /\ p.2 <= M :=
    fun p hp => ⟨Nat.le_trans (hi.2.2.2 p hp).1 h6, Nat.le_trans (hi.2.2.2 p hp).2 hL⟩
  refine ⟨?_, Found.Pnp3004.vb_rev V bits r hb, vb_s0T V M B hV r, obl V M B h8 hM h6 hBM hV r _ inv0 _ hlen⟩
  exact Nat.le_trans (code_st M _ _ _ (Nat.le_trans hi.1 h6) (Nat.le_trans hi.2.1 hL) ho)
    (Nat.le_trans (SB_mono M _ _ (Nat.le_trans hi.2.2.1 hlen)) hV)

/-- **the value bound of the token list.** -/
theorem vb_toksT (V M B : Nat) (h8 : 8 <= V) (hM : 6 * M + 2 <= V) (h6 : 6 <= M) (hBM : B <= M) (hV : SB M B <= V)
    (bits : Tm G (.list .bool)) (r : Env G) (hb : VB V bits r) (hlen : (den (revT bits) r).length <= B) :
    VB V (toksT bits) r := by
  have hs := vb_scanT V M B h8 hM h6 hBM hV bits r hb hlen
  have hc := vb_res V _ r hs
  have h2 := Nat.le_trans (Found.Pnp3404.cr (a := .nat) (b := .prod .nat (.list TokT)) (den (scanT bits s0T) r)) hc
  exact ⟨Nat.le_trans (Found.Pnp3404.cr (a := .nat) (b := .list TokT) (den (scanT bits s0T) r).2) h2, h2, hs⟩

/-- **the value bound of the reversed token list.** -/
theorem vb_revToks (V M B : Nat) (h8 : 8 <= V) (hM : 6 * M + 2 <= V) (h6 : 6 <= M) (hBM : B <= M) (hV : SB M B <= V)
    (bits : Tm G (.list .bool)) (r : Env G) (hb : VB V bits r) (hlen : (den (revT bits) r).length <= B) :
    VB V (revT (toksT bits)) r :=
  Found.Pnp3004.vb_rev V _ r (vb_toksT V M B h8 hM h6 hBM hV bits r hb hlen)

end Found.Pnp3451

#print axioms Found.Pnp3451.inv0
#print axioms Found.Pnp3451.acc_inv
#print axioms Found.Pnp3451.obl
#print axioms Found.Pnp3451.vb_s0T
#print axioms Found.Pnp3451.vb_scanT
#print axioms Found.Pnp3451.vb_toksT
#print axioms Found.Pnp3451.vb_revToks
