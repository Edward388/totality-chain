/-
  T330 piece 3414. found/Pnp3414 -- chain 3, step 18t-11h-20x(b4c-2): the value bound of one piece slot.
  The piece slot pieceT R h psL Wt at an entry ke = (j, e) of the certificate is the slot with time
  (R + 1)(h - 1) + (idx + 1), kind (3, (j + 1, e)) and the wires Wt, where idx is the index of j in psL. If R + 1, h,
  (R + 1)(h - 1), that time, j + 1, e, the entries of psL and its length plus one are at most M,
  3(6M + 2) + 2 and 8 are at most W, R, h, psL and Wt have value bound W and the slot has code at most W, every value
  met is at most W (vb_pieceT).
    * vb_pieceT.
  CIC dependence: none.
-/
import found.Pnp3412
namespace Found.Pnp3414
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2986 (addT subT)
open Found.Pnp2987 (ren wk1 agree_wk1 den_wk1)
open Found.Pnp3001 (VB)
open Found.Pnp3046 (numT)
open Found.Pnp3048 (mulT)
open Found.Pnp3334 (wrTy srTy idxT pieceT)
open Found.Pnp3404 (cl cr)
open LibAccPrimeList (idxOf)

variable {G : List Ty}

/-- **the value bound of one piece slot.** -/
theorem vb_pieceT (W M : Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W) (R h : Tm G .nat) (psL : Tm G (.list .nat))
    (Wt : Tm G (.list wrTy)) (r : Env G) (ke : Ty.D (.prod .nat .nat))
    (hR : VB W R r) (hh : VB W h r) (hps : VB W psL r) (hWt : VB W Wt r)
    (bR : Nat.le (Nat.succ (den R r)) M) (bh : Nat.le (den h r) M)
    (bm : Nat.le (Nat.mul (Nat.succ (den R r)) (Nat.sub (den h r) 1)) M)
    (bs : Nat.le (Nat.add (Nat.mul (Nat.succ (den R r)) (Nat.sub (den h r) 1)) (Nat.succ (idxOf ke.1 (den psL r)))) M)
    (bk : Nat.le (Nat.succ ke.1) M) (bk2 : Nat.le ke.2 M)
    (bps : forall y : Nat, List.Mem y (den psL r) -> Nat.le y M) (bl : Nat.le (Nat.succ (den psL r).length) M)
    (hout : (cV (vc srTy (den (pieceT R h psL Wt) (Env.cons (t := .prod .nat .nat) ke r)))).length <= W) :
    VB W (pieceT R h psL Wt) (Env.cons (t := .prod .nat .nat) ke r) := by
  have hM : 6 * M + 2 <= W := Found.Pnp3159.le3 (6 * M + 2) W h3
  have bk1 : Nat.le ke.1 M := Nat.le_trans (Nat.le_succ _) bk
  have cke : (cV (vc (.prod .nat .nat) ke)).length <= W := Found.Pnp3159.pairN M W h3 ke.1 ke.2 bk1 bk2
  have hv : VB W (G := .prod .nat .nat :: G) (.var .z) (Env.cons (t := .prod .nat .nat) ke r) := cke
  have hf : VB W (G := .prod .nat .nat :: G) (.fst (.var .z)) (Env.cons (t := .prod .nat .nat) ke r) := ⟨Found.Pnp3002.nb M W hM ke.1 bk1, hv⟩
  have hs : VB W (G := .prod .nat .nat :: G) (.snd (.var .z)) (Env.cons (t := .prod .nat .nat) ke r) := ⟨Found.Pnp3002.nb M W hM ke.2 bk2, hv⟩
  have aR := Found.Pnp3011.vb_ren W R (wk1 (.prod .nat .nat)) r _ (agree_wk1 _ r ke) hR
  have ah := Found.Pnp3011.vb_ren W h (wk1 (.prod .nat .nat)) r _ (agree_wk1 _ r ke) hh
  have aps := Found.Pnp3011.vb_ren W psL (wk1 (.prod .nat .nat)) r _ (agree_wk1 _ r ke) hps
  have aW := Found.Pnp3011.vb_ren W Wt (wk1 (.prod .nat .nat)) r _ (agree_wk1 _ r ke) hWt
  -- the time
  have hS1 : VB W (G := .prod .nat .nat :: G) (.succ (ren R (wk1 _))) (Env.cons (t := .prod .nat .nat) ke r) := by
    refine ⟨?_, aR⟩
    show (cV (vc .nat (Nat.succ (den (ren R (wk1 (.prod .nat .nat))) (Env.cons (t := .prod .nat .nat) ke r))))).length <= W
    rw [den_wk1]; exact Found.Pnp3002.nb M W hM _ bR
  have hSub : VB W (G := .prod .nat .nat :: G) (subT (ren h (wk1 _)) (numT 1)) (Env.cons (t := .prod .nat .nat) ke r) := by
    refine Found.Pnp3002.vb_sub M W hM _ _ _ ah (Found.Pnp3405.vb_numT W _ 1 h8) ?_
    show Nat.le (den (ren h (wk1 (.prod .nat .nat))) (Env.cons (t := .prod .nat .nat) ke r)) M
    rw [den_wk1]; exact bh
  have hX : VB W (G := .prod .nat .nat :: G) (mulT (.succ (ren R (wk1 _))) (subT (ren h (wk1 _)) (numT 1))) (Env.cons (t := .prod .nat .nat) ke r) := by
    refine Found.Pnp3163.vb_mulT M W h3 _ _ _ hS1 hSub ?_ ?_
    · show Nat.le (Nat.succ (den (ren R (wk1 (.prod .nat .nat))) (Env.cons (t := .prod .nat .nat) ke r))) M
      rw [den_wk1]; exact bR
    · show Nat.le (Nat.mul (Nat.succ (den (ren R (wk1 (.prod .nat .nat))) (Env.cons (t := .prod .nat .nat) ke r)))
        (den (subT (ren h (wk1 (.prod .nat .nat))) (numT 1)) (Env.cons (t := .prod .nat .nat) ke r))) M
      rw [den_wk1, Found.Pnp2986.den_sub, Found.Pnp3046.den_numT, den_wk1]; exact bm
  have hI : VB W (G := .prod .nat .nat :: G) (idxT (.fst (.var .z)) (ren psL (wk1 _))) (Env.cons (t := .prod .nat .nat) ke r) := by
    refine Found.Pnp3412.vb_idxT0 W M h8 hM _ _ _ hf aps bk1 ?_ ?_
    · show forall y : Nat, List.Mem y (den (ren psL (wk1 (.prod .nat .nat))) (Env.cons (t := .prod .nat .nat) ke r)) -> Nat.le y M
      rw [den_wk1]; exact bps
    · show (den (ren psL (wk1 (.prod .nat .nat))) (Env.cons (t := .prod .nat .nat) ke r)).length <= M
      rw [den_wk1]; exact Nat.le_trans (Nat.le_succ _) bl
  have hY : VB W (G := .prod .nat .nat :: G) (.succ (idxT (.fst (.var .z)) (ren psL (wk1 _)))) (Env.cons (t := .prod .nat .nat) ke r) := by
    refine ⟨?_, hI⟩
    show (cV (vc .nat (Nat.succ (den (idxT (.fst (.var .z)) (ren psL (wk1 (.prod .nat .nat)))) (Env.cons (t := .prod .nat .nat) ke r))))).length <= W
    rw [Found.Pnp3334.den_idxT, den_wk1]
    exact Found.Pnp3002.nb M W hM _ (Nat.le_trans (Nat.succ_le_succ (Found.Pnp3388.idx_le _ _)) bl)
  have hA : VB W (G := .prod .nat .nat :: G) (addT (mulT (.succ (ren R (wk1 _))) (subT (ren h (wk1 _)) (numT 1)))
      (.succ (idxT (.fst (.var .z)) (ren psL (wk1 _))))) (Env.cons (t := .prod .nat .nat) ke r) := by
    refine Found.Pnp3002.vb_add M W hM _ _ _ hX hY ?_
    show Nat.le (Nat.add (den (mulT (.succ (ren R (wk1 (.prod .nat .nat)))) (subT (ren h (wk1 (.prod .nat .nat))) (numT 1))) (Env.cons (t := .prod .nat .nat) ke r))
      (Nat.succ (den (idxT (.fst (.var .z)) (ren psL (wk1 (.prod .nat .nat)))) (Env.cons (t := .prod .nat .nat) ke r)))) M
    have eR := den_wk1 (.prod .nat .nat) R r ke
    have eh := den_wk1 (.prod .nat .nat) h r ke
    have eI : den (idxT (.fst (.var .z)) (ren psL (wk1 (.prod .nat .nat)))) (Env.cons (t := .prod .nat .nat) ke r) = idxOf ke.1 (den psL r) :=
      (Found.Pnp3334.den_idxT _ _ _).trans (congrArg (idxOf ke.1) (den_wk1 _ psL r ke))
    have eX : den (mulT (.succ (ren R (wk1 (.prod .nat .nat)))) (subT (ren h (wk1 (.prod .nat .nat))) (numT 1))) (Env.cons (t := .prod .nat .nat) ke r) =
        Nat.mul (Nat.succ (den R r)) (Nat.sub (den h r) 1) :=
      (Found.Pnp3048.den_mulT _ _ _).trans (congr (congrArg Nat.mul (congrArg Nat.succ eR))
        ((Found.Pnp2986.den_sub _ _ _).trans (congr (congrArg Nat.sub eh) (Found.Pnp3046.den_numT (H := .prod .nat .nat :: G) _ 1))))
    exact Nat.le_trans (Nat.le_of_eq (congr (congrArg Nat.add eX) (congrArg Nat.succ eI))) bs
  -- the kind and the wires
  have o2 := Nat.le_trans (cr (a := .nat) (b := .prod (.prod .nat (.prod .nat .nat)) (.list wrTy)) _) hout
  have o21 := Nat.le_trans (cl (a := .prod .nat (.prod .nat .nat)) (b := .list wrTy) _) o2
  have o211 := Nat.le_trans (cl (a := .nat) (b := .prod .nat .nat) _) o21
  have o212 := Nat.le_trans (cr (a := .nat) (b := .prod .nat .nat) _) o21
  have c3 : 6 * 3 + 2 <= W := by
    have e : (cV (vc .nat (den (numT (H := .prod .nat .nat :: G) 3) (Env.cons (t := .prod .nat .nat) ke r)))).length <= W := o211
    rw [Found.Pnp3046.den_numT] at e
    exact Nat.le_trans (Nat.le_of_eq (Found.Pnp2999.cvN_len 3).symm) e
  exact ⟨hout, hA, ⟨o2, ⟨o21, Found.Pnp3405.vb_numT W _ 3 c3, ⟨o212, ⟨Found.Pnp3002.nb M W hM _ bk, hf⟩, hs⟩⟩, aW⟩⟩

end Found.Pnp3414

#print axioms Found.Pnp3414.vb_pieceT
