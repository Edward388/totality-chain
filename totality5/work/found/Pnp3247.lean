/-
  T330 piece 3247. found/Pnp3247 -- chain 3, step C3-7 s4 (TLA9f-18s-6): value bounds for the first-match search
  findT (Pnp3070) and the seed search seedI (Pnp3130). For a predicate Good on candidates bounding their entries and
  lengths, the state (ok, y) of the search keeps a good y (findS_ok) and codes in at most cSF M N bits, so findT has
  bounded values when its test does (vb_findT); with the irreducibility test of Pnp3246 this bounds seedI (vb_seedI).
    * AllG, cSF, codeSF, findS_ok, vb_findT, GoodC, vb_T1, vb_seedI.
  CIC dependence: none.
-/
import found.Pnp3246
import found.Pnp3130
namespace Found.Pnp3247
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Owf140 (enc_len)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2987 (ren wk1 agree_wk1 den_wk1)
open Found.Pnp2999 (cvB_le)
open Found.Pnp3001 (VB)
open Found.Pnp3004 (rec_inv)
open Found.Pnp3005 (allB cL codeL allB_mono)
open Found.Pnp3006 (cP)
open Found.Pnp3007 (cLL)
open Found.Pnp3011 (vb_ren)
open Found.Pnp3070 (findS SFd GFd stepFd findT find_run)
open Found.Pnp3074 (fS agree_fS)
open Found.Pnp3128 (LN)
open Found.Pnp3130 (T1 seedI)
open Found.Pnp3159 (le3)
open Found.Pnp3171 (cS)
open Found.Pnp3200 (cPN)
open Found.Pnp3201 (cQQ)
open Found.Pnp3202 (cQL)
open Found.Pnp3243 (bB)
open Found.Pnp3244 (cSN)
open Found.Pnp3245 (cSU)
open Found.Pnp3246 (vb_irrBT)

variable {G : List Ty}

def AllG (Good : List Nat -> Prop) : List (List Nat) -> Prop
  | [] => True
  | x :: l => Good x /\ AllG Good l

def cSF (M N : Nat) : Nat := 8 + 8 + 2 + cL M N

theorem codeSF (M N : Nat) (b : Bool) (y : List Nat) (hy : allB M y) (hn : y.length <= N) :
    (cV (vc SFd ((b, y) : Ty.D SFd))).length <= cSF M N := by
  show (enc (cV (vcB b)) (cV (vcL (vc .nat) y))).length <= _
  rw [enc_len]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (cvB_le b) (cvB_le b)) (Nat.le_refl 2)) (codeL M N y hy hn)

theorem findS_ok (Good : List Nat -> Prop) (P : List Nat -> Bool) (d : List Nat) (hd : Good d) :
    forall l : List (List Nat), AllG Good l -> Good (findS P d l).2
  | [], _ => hd
  | x :: l, hl => by
    show Good (match P x with | true => ((true, x) : Bool × List Nat) | false => findS P d l).2
    cases P x with
    | true => exact hl.1
    | false => exact findS_ok Good P d hd l hl.2

/-- **the first-match search has bounded values when its test does.** -/
theorem vb_findT (M N V : Nat) (h8 : 8 <= V) (hcL : cL M N <= V) (hSF : cSF M N <= V)
    (Good : List Nat -> Prop) (hG : forall y, Good y -> allB M y /\ y.length <= N)
    (l : Tm G (.list (.list .nat))) (d : Tm G (.list .nat)) (t : Tm (GFd G) .bool) (r : Env G)
    (vl : VB V l r) (vd : VB V d r) (hd : Good (den d r)) (hl : AllG Good (den l r)) (P : List Nat -> Bool)
    (ht : forall (s : Ty.D SFd) (x : List Nat) (tl : List (List Nat)),
      den t (.cons (t := SFd) s (.cons (t := .list .nat) x (.cons (t := .list (.list .nat)) tl r))) = P x)
    (vt : forall (s : Ty.D SFd) (x : List Nat) (tl : List (List Nat)), Good x ->
      VB V t (.cons (t := SFd) s (.cons (t := .list .nat) x (.cons (t := .list (.list .nat)) tl r)))) :
    VB V (findT l d t) r := by
  have hst : forall tl : List (List Nat),
      lrec (den (G := G) (.pair .ff d) r) (fun x tl s => den (G := GFd G) (stepFd t)
        (.cons (t := SFd) s (.cons (t := .list .nat) x (.cons (t := .list (.list .nat)) tl r)))) tl = findS P (den d r) tl :=
    fun tl => find_run r P t ht (den d r) tl
  have hS : forall (b : Bool) (y : List Nat), Good y -> (cV (vc SFd ((b, y) : Ty.D SFd))).length <= V :=
    fun b y hy => Nat.le_trans (codeSF M N b y (hG y hy).1 (hG y hy).2) hSF
  refine ⟨?_, vl, ⟨hS false (den d r) hd, bB V h8 _, vd⟩, ?_⟩
  · exact Eq.mpr (congrArg (fun s : Ty.D SFd => (cV (vc SFd s)).length <= V) (hst (den l r))) <| hS _ _ (findS_ok Good P (den d r) hd (den l r) hl)
  · refine rec_inv _ (AllG Good) (fun x tl hq => ?_) (fun _ _ hq => hq.2) (den l r) hl
    rw [hst tl]
    have hf := findS_ok Good P (den d r) hd tl hq.2
    have hvx : (cV (vc (.list .nat) x)).length <= V := Nat.le_trans (codeL M N x (hG x hq.1).1 (hG x hq.1).2) hcL
    refine ⟨?_, vt _ x tl hq.1, ⟨hS true x hq.1, bB V h8 _, hvx⟩, hS _ _ hf⟩
    show (cV (vc SFd (bite ((true, x) : Ty.D SFd) (findS P (den d r) tl)
      (den t (.cons (t := SFd) (findS P (den d r) tl) (.cons (t := .list .nat) x (.cons (t := .list (.list .nat)) tl r))))))).length <= V
    generalize den t (.cons (t := SFd) (findS P (den d r) tl) (.cons (t := .list .nat) x (.cons (t := .list (.list .nat)) tl r))) = bv
    cases bv with
    | true => exact hS true x hq.1
    | false => exact hS _ _ hf

/-- a good seed candidate: entries <= q, length + 1 <= N, e ^ length <= K. -/
def GoodC (q N e K : Nat) (y : List Nat) : Prop := allB q y /\ y.length + 1 <= N /\ Nat.le (Nat.pow e y.length) K

section
variable (q M N K V : Nat) (h8 : 8 <= V) (h3 : 3 * (6 * M + 2) + 2 <= V)
  (hW : cL M N + cL M N + 2 + (6 * M + 2) <= V) (hP : cP M N <= V) (hS : cS M N <= V) (hSN : cSN M N <= V)
  (hSU : cSU M N <= V) (hAA : q + q * q <= M) (hA2 : q + q <= M) (hA1 : Nat.lt (q + 1) M) (hNV : 6 * N + 2 <= V)
  (hLL : cLL M N K <= V) (hPN : cPN M N K <= V) (hQQ : cQQ M N K <= V) (hQL : cQL M N K <= V)

include h8 h3 hW hP hS hSN hSU hAA hA2 hA1 hNV hLL hPN hQQ hQL in
/-- the irreducibility test with the candidate as variable 0 is bounded at a good candidate. -/
theorem vb_T1 (E : Tm G LN) (p : Tm G .nat) (r : Env G) (vE : VB V E r) (vp : VB V p r) (hp : den p r = q + 1)
    (hE : allB q (den E r)) (hE1 : 1 <= (den E r).length) (hEn : (den E r).length <= N) (x : List Nat)
    (hx : GoodC q N (den E r).length K x) :
    VB V (T1 E p) (Env.cons (t := LN) x r) := by
  have hqM : q <= M := Nat.le_trans (Nat.le_succ q) (Nat.le_of_lt hA1)
  have hcL : cL M N <= V := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) hW))
  have eE : den (ren E (wk1 LN)) (Env.cons (t := LN) x r) = den E r := den_wk1 LN E r x
  have vx : VB V (G := LN :: G) (.var .z) (Env.cons (t := LN) x r) :=
    Nat.le_trans (codeL M N x (allB_mono q M hqM x hx.1) (Nat.le_trans (Nat.le_succ _) hx.2.1)) hcL
  exact vb_irrBT q M N K V h8 h3 hW hP hS hSN hSU hAA hA2 hA1 hNV hLL hPN hQQ hQL (ren E (wk1 LN)) (.var .z) (ren p (wk1 LN))
    (Env.cons (t := LN) x r) (vb_ren V E (wk1 LN) r _ (agree_wk1 LN r x) vE) vx (vb_ren V p (wk1 LN) r _ (agree_wk1 LN r x) vp)
    ((den_wk1 LN p r x).trans hp) (Eq.mpr (congrArg (allB q) eE) hE)
    (Eq.mpr (congrArg (fun l : List Nat => 1 <= l.length) eE) hE1)
    (Eq.mpr (congrArg (fun l : List Nat => l.length <= N) eE) hEn) hx.1 hx.2.1
    (Eq.mpr (congrArg (fun l : List Nat => Nat.le (Nat.pow l.length x.length) K) eE) hx.2.2)

include h8 h3 hW hP hS hSN hSU hAA hA2 hA1 hNV hLL hPN hQQ hQL in
/-- **the seed search has bounded values.** -/
theorem vb_seedI (hSF : cSF M N <= V) (E : Tm G LN) (p : Tm G .nat) (l : Tm G (.list LN)) (d : Tm G LN) (r : Env G)
    (vE : VB V E r) (vp : VB V p r) (vl : VB V l r) (vd : VB V d r) (hp : den p r = q + 1)
    (hE : allB q (den E r)) (hE1 : 1 <= (den E r).length) (hEn : (den E r).length <= N)
    (hd : GoodC q N (den E r).length K (den d r)) (hl : AllG (GoodC q N (den E r).length K) (den l r)) :
    VB V (seedI E p l d) r := by
  have hqM : q <= M := Nat.le_trans (Nat.le_succ q) (Nat.le_of_lt hA1)
  have hcL : cL M N <= V := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) hW))
  exact vb_findT M N V h8 hcL hSF (GoodC q N (den E r).length K)
    (fun y hy => ⟨allB_mono q M hqM y hy.1, Nat.le_trans (Nat.le_succ _) hy.2.1⟩) l d (ren (T1 E p) fS) r vl vd hd hl
    (fun c => Found.Pnp3118.irrBN q (den E r) c)
    (fun s c tl => (Found.Pnp2987.den_ren (T1 E p) fS (Env.cons (t := LN) c r) _ (agree_fS r c s tl)).trans
      (Found.Pnp3130.T1_val q E p r hp c))
    (fun s x tl hx => vb_ren V (T1 E p) fS (Env.cons (t := LN) x r) _ (agree_fS r x s tl)
      (vb_T1 q M N K V h8 h3 hW hP hS hSN hSU hAA hA2 hA1 hNV hLL hPN hQQ hQL E p r vE vp hp hE hE1 hEn x hx))
end

end Found.Pnp3247

#print axioms Found.Pnp3247.codeSF
#print axioms Found.Pnp3247.findS_ok
#print axioms Found.Pnp3247.vb_findT
#print axioms Found.Pnp3247.vb_T1
#print axioms Found.Pnp3247.vb_seedI
