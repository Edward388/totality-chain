/-
  T330 piece 3425. found/Pnp3425 -- chain 3, step 18t-11h-20x(c1): the value bound of the dispatch term from its branches.
  The dispatch term chainT o of Pnp3025 is a chain of seven cases on the tag of the token. A value bound of a case on a
  natural number asks for its zero branch always and for its successor branch only at the actual predecessor (vb_nc;
  the value of the successor branch is then the value of the whole case). So chainT o has value bound W at a step
  environment when its value and the tag code in at most W bits, the variable branch c0 has value bound W, and the
  branch of tag k has value bound W whenever the tag is at least k (vb_chain).
    * vb_sh, vb_nc, vb_chain.
  CIC dependence: none.
-/
import found.Pnp3025
import found.Pnp3011
import found.Pnp3002
namespace Found.Pnp3425
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2987 (ren wk1 agree_wk1)
open Found.Pnp3001 (VB)
open Found.Pnp3025 (TokT Ops cS chainT c0 c1 c4 c5 c6 sh accT tagT)

/-- a value bound passes to the shifted term. -/
theorem vb_sh {H : List Ty} {t : Ty} (W : Nat) (tm : Tm H t) (e : Env H) (x : Nat) (h : VB W tm e) :
    VB W (sh tm) (Env.cons (t := .nat) x e) :=
  Found.Pnp3011.vb_ren W tm (wk1 .nat) e (Env.cons (t := .nat) x e) (agree_wk1 .nat e x) h

/-- **the value bound of a case on a natural number.** -/
theorem vb_nc {H : List Ty} {t : Ty} (W : Nat) (n : Tm H .nat) (z : Tm H t) (s : Tm (.nat :: H) t) (e : Env H)
    (hout : (cV (vc t (den (.natcase n z s) e))).length <= W) (hn : VB W n e) (hz : VB W z e)
    (hs : forall i : Nat, Nat.succ i = den n e -> (cV (vc t (den s (Env.cons (t := .nat) i e)))).length <= W ->
      VB W s (Env.cons (t := .nat) i e)) : VB W (.natcase n z s) e :=
  ⟨hout, hn, hz, fun i hi => hs i hi (Nat.le_trans (Nat.le_of_eq (congrArg (fun x => (cV (vc t x)).length)
    (congrArg (ncase (den z e) (fun j => den s (Env.cons (t := .nat) j e))) hi))) hout)⟩

variable {G : List Ty} {V : Ty}

/-- **the value bound of the dispatch term from its branches.** -/
theorem vb_chain (W : Nat) (o : Ops G V) (e : Env (cS G V))
    (hout : (cV (vc (.list V) (den (chainT o) e))).length <= W)
    (tg : Nat) (etg : den (tagT (G := G) (V := V)) e = tg)
    (ht : VB W (tagT (G := G) (V := V)) e) (htag : 6 * tg + 2 <= W)
    (h0 : VB W (c0 o) e)
    (h1 : 0 + 1 <= tg -> VB W (c1 o.opNeg o) e)
    (h2 : 0 + 2 <= tg -> VB W (c1 o.opAnd o) e)
    (h3 : 0 + 3 <= tg -> VB W (c1 o.opOr o) e)
    (h4 : 0 + 4 <= tg -> VB W (c4 o) e)
    (h5 : 0 + 5 <= tg -> VB W (c5 o) e)
    (h6 : 0 + 6 <= tg -> VB W (c6 o) e)
    (h7 : 0 + 7 <= tg -> VB W (accT (G := G) (V := V)) e) :
    VB W (chainT o) e := by
  refine vb_nc W _ _ _ e hout ht h0 (fun i1 e1 o1 => ?_)
  have up1 : forall x : Nat, x <= i1 -> x + 1 <= tg := fun x hx => Nat.le_trans (Nat.succ_le_succ hx) (Nat.le_of_eq (e1.trans etg))
  refine vb_nc W _ _ _ (Env.cons (t := .nat) i1 e) o1 (Found.Pnp3002.nb tg W htag i1 (Nat.le_trans (Nat.le_add_right i1 1) (up1 i1 (Nat.le_refl i1))))
    (vb_sh W _ e i1 (h1 (up1 0 (Nat.zero_le i1)))) (fun i2 e2 o2 => ?_)
  have up2 : forall x : Nat, x <= i2 -> x + 2 <= tg := fun x hx => up1 (x + 1) (Nat.le_trans (Nat.succ_le_succ hx) (Nat.le_of_eq e2))
  refine vb_nc W _ _ _ (Env.cons (t := .nat) i2 (Env.cons (t := .nat) i1 e)) o2 (Found.Pnp3002.nb tg W htag i2 (Nat.le_trans (Nat.le_add_right i2 2) (up2 i2 (Nat.le_refl i2))))
    (vb_sh W _ (Env.cons (t := .nat) i1 e) i2 (vb_sh W _ e i1 (h2 (up2 0 (Nat.zero_le i2))))) (fun i3 e3 o3 => ?_)
  have up3 : forall x : Nat, x <= i3 -> x + 3 <= tg := fun x hx => up2 (x + 1) (Nat.le_trans (Nat.succ_le_succ hx) (Nat.le_of_eq e3))
  refine vb_nc W _ _ _ (Env.cons (t := .nat) i3 (Env.cons (t := .nat) i2 (Env.cons (t := .nat) i1 e))) o3 (Found.Pnp3002.nb tg W htag i3 (Nat.le_trans (Nat.le_add_right i3 3) (up3 i3 (Nat.le_refl i3))))
    (vb_sh W _ (Env.cons (t := .nat) i2 (Env.cons (t := .nat) i1 e)) i3 (vb_sh W _ (Env.cons (t := .nat) i1 e) i2 (vb_sh W _ e i1 (h3 (up3 0 (Nat.zero_le i3)))))) (fun i4 e4 o4 => ?_)
  have up4 : forall x : Nat, x <= i4 -> x + 4 <= tg := fun x hx => up3 (x + 1) (Nat.le_trans (Nat.succ_le_succ hx) (Nat.le_of_eq e4))
  refine vb_nc W _ _ _ (Env.cons (t := .nat) i4 (Env.cons (t := .nat) i3 (Env.cons (t := .nat) i2 (Env.cons (t := .nat) i1 e)))) o4 (Found.Pnp3002.nb tg W htag i4 (Nat.le_trans (Nat.le_add_right i4 4) (up4 i4 (Nat.le_refl i4))))
    (vb_sh W _ (Env.cons (t := .nat) i3 (Env.cons (t := .nat) i2 (Env.cons (t := .nat) i1 e))) i4 (vb_sh W _ (Env.cons (t := .nat) i2 (Env.cons (t := .nat) i1 e)) i3 (vb_sh W _ (Env.cons (t := .nat) i1 e) i2 (vb_sh W _ e i1 (h4 (up4 0 (Nat.zero_le i4))))))) (fun i5 e5 o5 => ?_)
  have up5 : forall x : Nat, x <= i5 -> x + 5 <= tg := fun x hx => up4 (x + 1) (Nat.le_trans (Nat.succ_le_succ hx) (Nat.le_of_eq e5))
  refine vb_nc W _ _ _ (Env.cons (t := .nat) i5 (Env.cons (t := .nat) i4 (Env.cons (t := .nat) i3 (Env.cons (t := .nat) i2 (Env.cons (t := .nat) i1 e))))) o5 (Found.Pnp3002.nb tg W htag i5 (Nat.le_trans (Nat.le_add_right i5 5) (up5 i5 (Nat.le_refl i5))))
    (vb_sh W _ (Env.cons (t := .nat) i4 (Env.cons (t := .nat) i3 (Env.cons (t := .nat) i2 (Env.cons (t := .nat) i1 e)))) i5 (vb_sh W _ (Env.cons (t := .nat) i3 (Env.cons (t := .nat) i2 (Env.cons (t := .nat) i1 e))) i4 (vb_sh W _ (Env.cons (t := .nat) i2 (Env.cons (t := .nat) i1 e)) i3 (vb_sh W _ (Env.cons (t := .nat) i1 e) i2 (vb_sh W _ e i1 (h5 (up5 0 (Nat.zero_le i5)))))))) (fun i6 e6 o6 => ?_)
  have up6 : forall x : Nat, x <= i6 -> x + 6 <= tg := fun x hx => up5 (x + 1) (Nat.le_trans (Nat.succ_le_succ hx) (Nat.le_of_eq e6))
  refine vb_nc W _ _ _ (Env.cons (t := .nat) i6 (Env.cons (t := .nat) i5 (Env.cons (t := .nat) i4 (Env.cons (t := .nat) i3 (Env.cons (t := .nat) i2 (Env.cons (t := .nat) i1 e)))))) o6 (Found.Pnp3002.nb tg W htag i6 (Nat.le_trans (Nat.le_add_right i6 6) (up6 i6 (Nat.le_refl i6))))
    (vb_sh W _ (Env.cons (t := .nat) i5 (Env.cons (t := .nat) i4 (Env.cons (t := .nat) i3 (Env.cons (t := .nat) i2 (Env.cons (t := .nat) i1 e))))) i6 (vb_sh W _ (Env.cons (t := .nat) i4 (Env.cons (t := .nat) i3 (Env.cons (t := .nat) i2 (Env.cons (t := .nat) i1 e)))) i5 (vb_sh W _ (Env.cons (t := .nat) i3 (Env.cons (t := .nat) i2 (Env.cons (t := .nat) i1 e))) i4 (vb_sh W _ (Env.cons (t := .nat) i2 (Env.cons (t := .nat) i1 e)) i3 (vb_sh W _ (Env.cons (t := .nat) i1 e) i2 (vb_sh W _ e i1 (h6 (up6 0 (Nat.zero_le i6))))))))) (fun i7 e7 o7 => ?_)
  have up7 : forall x : Nat, x <= i7 -> x + 7 <= tg := fun x hx => up6 (x + 1) (Nat.le_trans (Nat.succ_le_succ hx) (Nat.le_of_eq e7))
  exact (vb_sh W _ (Env.cons (t := .nat) i6 (Env.cons (t := .nat) i5 (Env.cons (t := .nat) i4 (Env.cons (t := .nat) i3 (Env.cons (t := .nat) i2 (Env.cons (t := .nat) i1 e)))))) i7 (vb_sh W _ (Env.cons (t := .nat) i5 (Env.cons (t := .nat) i4 (Env.cons (t := .nat) i3 (Env.cons (t := .nat) i2 (Env.cons (t := .nat) i1 e))))) i6 (vb_sh W _ (Env.cons (t := .nat) i4 (Env.cons (t := .nat) i3 (Env.cons (t := .nat) i2 (Env.cons (t := .nat) i1 e)))) i5 (vb_sh W _ (Env.cons (t := .nat) i3 (Env.cons (t := .nat) i2 (Env.cons (t := .nat) i1 e))) i4 (vb_sh W _ (Env.cons (t := .nat) i2 (Env.cons (t := .nat) i1 e)) i3 (vb_sh W _ (Env.cons (t := .nat) i1 e) i2 (vb_sh W _ e i1 (h7 (up7 0 (Nat.zero_le i7))))))))))

end Found.Pnp3425

#print axioms Found.Pnp3425.vb_sh
#print axioms Found.Pnp3425.vb_nc
#print axioms Found.Pnp3425.vb_chain
