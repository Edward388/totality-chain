/-
  T330 piece 3411. found/Pnp3411 -- chain 3, step 18t-11h-20x(b4b): the value bound of the piece wire list.
  The term pwiresRT s c builds the wires (s, false, true), ..., (s + c - 1, false, true) by c appends; after j steps
  the accumulator is pwiresR s j (acc_pw), a prefix of the final list, so its code is at most the final code (pw_mono).
  If s + c is at most M, 6M + 2 and 8 are at most W, s and c have value bound W and the final list has code at most W,
  every value met is at most W (vb_pwiresRT).
    * pw_mono, acc_pw, vb_pwiresRT.
  CIC dependence: none.
-/
import found.Pnp3407
import found.Pnp1449
namespace Found.Pnp3411
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2986 (addT)
open Found.Pnp2987 (ren)
open Found.Pnp2989 (appT)
open Found.Pnp3001 (VB)
open Found.Pnp3306 (wk2 agree_wk2)
open Found.Pnp3332 (WR pwiresR)
open Found.Pnp3334 (wrTy pwiresRT)
open Found.Pnp3404 (cl cr)
open Found.Pnp3405 (code_suf)

/-- the prefixes of the piece wire list have shorter codes. -/
theorem pw_mono (s j : Nat) : forall d : Nat, (cV (vc (.list wrTy) (pwiresR s j))).length <= (cV (vc (.list wrTy) (pwiresR s (j + d)))).length
  | 0 => Nat.le_refl _
  | d + 1 => by
    refine Nat.le_trans (pw_mono s j d) ?_
    show _ <= (cV (vc (.list wrTy) (pwiresR s ((j + d) + 1)))).length
    rw [Found.Pnp3334.pw_snoc]
    exact Found.Pnp3155.code_app_l wrTy _ _

variable {G : List Ty}

theorem acc_pw (s c : Tm G .nat) (r : Env G) : forall n : Nat,
    nrec ([] : Ty.D (.list wrTy)) (fun i acc => den (G := .list wrTy :: .nat :: G)
      (appT (.var .z) (.cons (.pair (.pair (addT (ren s (wk2 (a := .list wrTy) (b := .nat))) (.var (.s .z))) .ff) .tt) .nil))
        (Env.cons acc (Env.cons i r))) n = (pwiresR (den s r) n : Ty.D (.list wrTy))
  | 0 => rfl
  | n + 1 => by
    refine (Found.Pnp2989.den_app _ _ _).trans ?_
    refine (congr (congrArg List.append (acc_pw s c r n)) (congrArg (fun a : Nat => ([((a, false), true)] : List WR))
      ((Found.Pnp2986.den_add _ _ _).trans (congrArg (fun a => Nat.add a n)
        (Found.Pnp2987.den_ren s _ r _ (agree_wk2 (a := .list wrTy) (b := .nat) r _ n)))))).trans ?_
    exact (Found.Pnp3334.pw_snoc n (den s r)).symm

/-- **the value bound of the piece wire list.** -/
theorem vb_pwiresRT (W M : Nat) (h8 : 8 <= W) (hM : 6 * M + 2 <= W) (s c : Tm G .nat) (r : Env G)
    (hs : VB W s r) (hc : VB W c r) (hsc : Nat.le (Nat.add (den s r) (den c r)) M)
    (hout : (cV (vc (.list wrTy) (pwiresR (den s r) (den c r)))).length <= W) : VB W (pwiresRT s c) r := by
  have hb8 : forall b : Bool, (cV (vc .bool b)).length <= W := fun b => Nat.le_trans (Found.Pnp2999.cvB_le b) h8
  refine ⟨?_, hc, Nat.le_trans (Found.Pnp2999.cvB_le false) h8, fun j hj => ?_⟩
  · show (cV (vc (.list wrTy) (den (pwiresRT s c) r))).length <= W
    rw [Found.Pnp3334.den_pwiresRT]; exact hout
  have ⟨d, ed⟩ := Found.Pnp1449.le_ex (Nat.succ_le_of_lt hj)
  have h1 : (cV (vc (.list wrTy) (pwiresR (den s r) (j + 1)))).length <= W := by
    have e := pw_mono (den s r) (j + 1) d
    rw [<- ed] at e
    exact Nat.le_trans e hout
  have h0 := Nat.le_trans (pw_mono (den s r) j 1) h1
  have hjM : j <= M := Nat.le_trans (Nat.le_of_lt hj) (Nat.le_trans (Nat.le_add_left _ _) hsc)
  have hsjM : Nat.le (Nat.add (den s r) j) M := Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hj) _) hsc
  have cz : (cV (vc (.list wrTy) (nrec ([] : Ty.D (.list wrTy)) (fun i acc => den (G := .list wrTy :: .nat :: G)
      (appT (.var .z) (.cons (.pair (.pair (addT (ren s (wk2 (a := .list wrTy) (b := .nat))) (.var (.s .z))) .ff) .tt) .nil))
        (Env.cons acc (Env.cons i r))) j))).length <= W := by
    exact Nat.le_trans (Nat.le_of_eq (congrArg (fun l : Ty.D (.list wrTy) => (cV (vc (.list wrTy) l)).length) (acc_pw s c r j))) h0
  have e0 : (cV (vc (.list wrTy) (nrec ([] : Ty.D (.list wrTy)) (fun i acc => den (G := .list wrTy :: .nat :: G)
      (appT (.var .z) (.cons (.pair (.pair (addT (ren s (wk2 (a := .list wrTy) (b := .nat))) (.var (.s .z))) .ff) .tt) .nil))
        (Env.cons acc (Env.cons i r))) (j + 1)))).length <= W := by
    exact Nat.le_trans (Nat.le_of_eq (congrArg (fun l : Ty.D (.list wrTy) => (cV (vc (.list wrTy) l)).length) (acc_pw s c r (j + 1)))) h1
  have e1 : (cV (vc (.list wrTy) (den (G := .list wrTy :: .nat :: G)
      (appT (.var .z) (.cons (.pair (.pair (addT (ren s (wk2 (a := .list wrTy) (b := .nat))) (.var (.s .z))) .ff) .tt) .nil))
      (Env.cons (nrec ([] : Ty.D (.list wrTy)) (fun i acc => den (G := .list wrTy :: .nat :: G)
      (appT (.var .z) (.cons (.pair (.pair (addT (ren s (wk2 (a := .list wrTy) (b := .nat))) (.var (.s .z))) .ff) .tt) .nil))
        (Env.cons acc (Env.cons i r))) j) (Env.cons j r))))).length <= W := e0
  rw [Found.Pnp2989.den_app] at e1
  have eL := Nat.le_trans (code_suf (t := wrTy) _ _) e1
  have eW := Nat.le_trans (Found.Pnp3404.memc (t := wrTy) _ _ (List.Mem.head [])) eL
  have eW1 := Nat.le_trans (cl (a := .prod .nat .bool) (b := .bool) _) eW
  have hrs := Found.Pnp3011.vb_ren W s (wk2 (a := .list wrTy) (b := .nat)) r (Env.cons (t := .list wrTy) (nrec ([] : Ty.D (.list wrTy)) (fun i acc => den (G := .list wrTy :: .nat :: G)
      (appT (.var .z) (.cons (.pair (.pair (addT (ren s (wk2 (a := .list wrTy) (b := .nat))) (.var (.s .z))) .ff) .tt) .nil))
        (Env.cons acc (Env.cons i r))) j) (Env.cons (t := .nat) j r))
    (agree_wk2 (a := .list wrTy) (b := .nat) r (nrec ([] : Ty.D (.list wrTy)) (fun i acc => den (G := .list wrTy :: .nat :: G)
      (appT (.var .z) (.cons (.pair (.pair (addT (ren s (wk2 (a := .list wrTy) (b := .nat))) (.var (.s .z))) .ff) .tt) .nil))
        (Env.cons acc (Env.cons i r))) j) j) hs
  have hvj : VB W (G := .list wrTy :: .nat :: G) (.var (.s .z)) (Env.cons (nrec ([] : Ty.D (.list wrTy)) (fun i acc => den (G := .list wrTy :: .nat :: G)
      (appT (.var .z) (.cons (.pair (.pair (addT (ren s (wk2 (a := .list wrTy) (b := .nat))) (.var (.s .z))) .ff) .tt) .nil))
        (Env.cons acc (Env.cons i r))) j) (Env.cons j r)) := Nat.le_trans (Found.Pnp2999.cvN_le j M hjM) hM
  have hsum : Nat.le (Nat.add (den (ren s (wk2 (a := .list wrTy) (b := .nat))) (Env.cons (nrec ([] : Ty.D (.list wrTy)) (fun i acc => den (G := .list wrTy :: .nat :: G)
      (appT (.var .z) (.cons (.pair (.pair (addT (ren s (wk2 (a := .list wrTy) (b := .nat))) (.var (.s .z))) .ff) .tt) .nil))
        (Env.cons acc (Env.cons i r))) j) (Env.cons j r))) j) M := by
    rw [Found.Pnp2987.den_ren s _ r _ (agree_wk2 (a := .list wrTy) (b := .nat) r (nrec ([] : Ty.D (.list wrTy)) (fun i acc => den (G := .list wrTy :: .nat :: G)
      (appT (.var .z) (.cons (.pair (.pair (addT (ren s (wk2 (a := .list wrTy) (b := .nat))) (.var (.s .z))) .ff) .tt) .nil))
        (Env.cons acc (Env.cons i r))) j) j)]; exact hsjM
  exact Found.Pnp3003.vb_app W _ _ _ cz ⟨eL, ⟨eW, ⟨eW1, Found.Pnp3002.vb_add M W hM _ _ _ hrs hvj hsum, hb8 false⟩, hb8 true⟩,
    Nat.le_trans (Found.Pnp2999.cvB_le false) h8⟩ e1

end Found.Pnp3411

#print axioms Found.Pnp3411.pw_mono
#print axioms Found.Pnp3411.acc_pw
#print axioms Found.Pnp3411.vb_pwiresRT
