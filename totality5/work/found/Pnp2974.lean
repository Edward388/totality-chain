/-
  T330 piece 2974. found/Pnp2974 -- cell 3, step C3-7 (s3, TL3e): the compiler is correct on every TL term.
  comp_ok assembles the case lemmas of Pnp2971-2973 by structural recursion on the term. A program made of the bodies
  of comp t 0 holds them from index 0 on (inP_self), so the compiled expression evaluates the environment code to the
  value code of den t rho in cst t rho steps (tl_ev). With the interpreter theorem (Pnp2967) this gives tl_comp: a TL
  term is computed by a register program from its environment code, given a polynomial bound on cst and on the
  lengths of the machine states.
    * comp_ok, nth_app, app_cons, len_app1, inP_gen, inP_self, tl_ev, vl_compE, tl_comp.
  CIC dependence: none.
-/
import found.Pnp2973
import found.Pnp2967
namespace Found.Pnp2974
set_option autoImplicit false
open Found.Pnp2963
open Found.Pnp2964 (St run)
open Found.Pnp2965 (cV cS)
open Found.Pnp2968
open Found.Pnp2969
open Found.Pnp2970
open Found.Pnp2971
open Found.Pnp2972
open Found.Pnp2973
open Found.Owf219 (CompF)
open Found.Pnp3 (PE pe)

/-- **The compiler is correct on every term.** -/
theorem comp_ok (P : List E) : forall {G : List Ty} {t : Ty} (tm : Tm G t), CompOK P tm
  | _, _, .var v => ok_var P v
  | _, _, .zero => ok_zero P
  | _, _, .succ n => ok_succ P n (comp_ok P n)
  | _, _, .tt => ok_tt P
  | _, _, .ff => ok_ff P
  | _, _, .ite c x y => ok_ite P c x y (comp_ok P c) (comp_ok P x) (comp_ok P y)
  | _, _, .nil => ok_nil P
  | _, _, .cons a l => ok_cons P a l (comp_ok P a) (comp_ok P l)
  | _, _, .pair a l => ok_pair P a l (comp_ok P a) (comp_ok P l)
  | _, _, .fst p => ok_fst P p (comp_ok P p)
  | _, _, .snd p => ok_snd P p (comp_ok P p)
  | _, _, .lett a tm => ok_lett P a tm (comp_ok P a) (comp_ok P tm)
  | _, _, .natcase n z s => ok_natcase P n z s (comp_ok P n) (comp_ok P z) (comp_ok P s)
  | _, _, .listcase l z s => ok_listcase P l z s (comp_ok P l) (comp_ok P z) (comp_ok P s)
  | _, _, .natrec n z s => ok_natrec P n z s (comp_ok P n) (comp_ok P z) (comp_ok P s)
  | _, _, .listrec l z s => ok_listrec P l z s (comp_ok P l) (comp_ok P z) (comp_ok P s)

theorem nth_app : forall (A L : List E) (e : E), nthE (A ++ e :: L) A.length = e
  | [], _, _ => rfl
  | _ :: A, L, e => nth_app A L e

theorem app_cons : forall (A L : List E) (e : E), A ++ e :: L = (A ++ [e]) ++ L
  | [], _, _ => rfl
  | a :: A, L, e => by
    show a :: (A ++ e :: L) = a :: ((A ++ [e]) ++ L)
    rw [app_cons A L e]

theorem len_app1 : forall (A : List E) (e : E), (A ++ [e]).length = A.length + 1
  | [], _ => rfl
  | _ :: A, e => by
    show (A ++ [e]).length + 1 = A.length + 1 + 1
    rw [len_app1 A e]

theorem inP_gen : forall (L A : List E), InP (A ++ L) A.length L
  | [], _ => True.intro
  | e :: L, A => by
    refine ⟨nth_app A L e, ?_⟩
    have h := inP_gen L (A ++ [e])
    rw [← app_cons, len_app1] at h
    exact h

theorem inP_self (L : List E) : InP L 0 L := inP_gen L []

/-- **A compiled term evaluates to the code of its meaning.** -/
theorem tl_ev {G : List Ty} {t : Ty} (tm : Tm G t) (r : Env G) :
    Exists fun n : Nat => ev (comp tm 0).2 n (envCode r) (comp tm 0).1 = some (vc t (den tm r), cst tm r) := by
  have ⟨N, h⟩ := comp_ok (comp tm 0).2 tm 0 r (inP_self _)
  exact ⟨N + 0, h 0⟩

/-- the interpreter theorem with the budget only known to exist. -/
theorem vl_compE (P : List E) (e : E) (R : List Bool -> Prop) (X : List Bool -> List Bool) (xin wout : List Bool -> V)
    (dz : List Bool -> Nat) (Q B : PE) (cX : CompF R X) (hX : forall z, R z -> X z = cV (xin z))
    (hev : forall z, R z -> Exists fun n : Nat => ev P n (xin z) e = some (wout z, dz z)) (hd : forall z, R z -> dz z <= pe Q z.length)
    (hb : forall z, R z -> forall i, i <= dz z -> (cS (run P i ([.ev e (xin z)], []))).length <= pe B z.length) :
    CompF R (fun z => cV (wout z)) := by
  have hrun : forall z, R z -> run P (dz z) ([.ev e (xin z)], []) = ([], [wout z]) := by
    intro z hz
    have ⟨n, h⟩ := hev z hz
    exact Found.Pnp2964.ad_top P n (xin z) e (wout z) (dz z) h
  have cx0 : CompF R (fun z => Found.Pnp4.enc (Found.Pnp4.enc (Found.Pnp2965.evK (Found.Pnp2965.cE e) (X z)) Found.Pnp2965.NIL) Found.Pnp2965.NIL) :=
    Found.Owf274.cf_cons2 R _ _ (Found.Owf274.cf_cons2 R _ _ (Found.Owf274.cf_cons2 R _ _ (Found.Pnp271.cf_const R (Found.Pnp23.tr 0))
      (Found.Owf274.cf_cons2 R _ _ (Found.Pnp271.cf_const R (Found.Pnp2965.cE e)) cX)) (Found.Pnp271.cf_const R Found.Pnp2965.NIL))
      (Found.Pnp271.cf_const R Found.Pnp2965.NIL)
  have hx0 : forall z, R z -> Found.Pnp4.enc (Found.Pnp4.enc (Found.Pnp2965.evK (Found.Pnp2965.cE e) (X z)) Found.Pnp2965.NIL) Found.Pnp2965.NIL
      = cS ([.ev e (xin z)], []) := by
    intro z hz
    rw [hX z hz]
    rfl
  have cJ : CompF R (fun z => Found.Pnp23.tr (pe Q (Found.Pnp23.tr z.length).length)) :=
    Found.Owf219.cf_comp R Found.Owf220.IsU (fun z => Found.Pnp23.tr z.length) _ (Found.Owf222.cf_len R) (Found.Owf220.cf_poly Q)
      (fun z _ => Exists.intro _ rfl)
  have hfin : forall z, R z -> run P (pe Q (Found.Pnp23.tr z.length).length) ([.ev e (xin z)], []) = ([], [wout z]) := by
    intro z hz
    rw [Found.Owf147.tr_len]
    exact Found.Pnp2967.run_ge P _ (dz z) _ (wout z) (hrun z hz) (hd z hz)
  have cI := Found.Owf229.cf_iterG R Found.Pnp2966.T (Found.Pnp2965.stepC P)
    (fun z => Found.Pnp4.enc (Found.Pnp4.enc (Found.Pnp2965.evK (Found.Pnp2965.cE e) (X z)) Found.Pnp2965.NIL) Found.Pnp2965.NIL)
    (fun z => Found.Pnp23.tr (pe Q (Found.Pnp23.tr z.length).length)) (fun z => pe Q (Found.Pnp23.tr z.length).length)
    (Found.Pnp2966.cf_stepC P) cx0 cJ (fun _ _ => rfl) B
    (by
      intro z hz i _
      refine And.intro True.intro ?_
      rw [hx0 z hz, Found.Pnp2967.iter_cS]
      cases Found.Pnp2967.run_after P ([.ev e (xin z)], []) (dz z) i (wout z) (hrun z hz) with
      | inl hle => exact hb z hz i hle
      | inr heq =>
        rw [heq]
        exact hb z hz (dz z) (Nat.le_refl _))
  have cR := Found.Owf219.cf_comp R Found.Pnp2966.T _ (fun y => Found.Owf219.fE (Found.Owf219.sE y)) cI
    (Found.Pnp2966.cF _ (Found.Pnp2966.cS2 _ (Found.Owf219.cf_id Found.Pnp2966.T))) (fun _ _ => True.intro)
  refine Found.Owf219.cf_ext R _ _ cR ?_
  intro z hz
  show cV (wout z) = Found.Owf219.fE (Found.Owf219.sE (Found.Owf215.iterL (Found.Pnp2965.stepC P) (pe Q (Found.Pnp23.tr z.length).length)
    (Found.Pnp4.enc (Found.Pnp4.enc (Found.Pnp2965.evK (Found.Pnp2965.cE e) (X z)) Found.Pnp2965.NIL) Found.Pnp2965.NIL)))
  rw [hx0 z hz, Found.Pnp2967.iter_cS, hfin z hz]
  show cV (wout z) = Found.Owf219.fE (Found.Owf219.sE (Found.Pnp4.enc Found.Pnp2965.NIL (Found.Pnp4.enc (cV (wout z)) Found.Pnp2965.NIL)))
  rw [Found.Owf219.sE_enc, Found.Owf219.fE_enc]

/-- **A TL term is computed by a register program.** -/
theorem tl_comp {G : List Ty} {t : Ty} (tm : Tm G t) (R : List Bool -> Prop) (X : List Bool -> List Bool)
    (rho : List Bool -> Env G) (Q B : PE) (cX : CompF R X) (hX : forall z, R z -> X z = cV (envCode (rho z)))
    (hd : forall z, R z -> cst tm (rho z) <= pe Q z.length)
    (hb : forall z, R z -> forall i, i <= cst tm (rho z) ->
      (cS (run (comp tm 0).2 i ([.ev (comp tm 0).1 (envCode (rho z))], []))).length <= pe B z.length) :
    CompF R (fun z => cV (vc t (den tm (rho z)))) := by
  exact vl_compE (comp tm 0).2 (comp tm 0).1 R X (fun z => envCode (rho z)) (fun z => vc t (den tm (rho z)))
    (fun z => cst tm (rho z)) Q B cX hX (fun z _ => tl_ev tm (rho z)) hd hb

end Found.Pnp2974

#print axioms Found.Pnp2974.comp_ok
#print axioms Found.Pnp2974.nth_app
#print axioms Found.Pnp2974.app_cons
#print axioms Found.Pnp2974.len_app1
#print axioms Found.Pnp2974.inP_gen
#print axioms Found.Pnp2974.inP_self
#print axioms Found.Pnp2974.tl_ev
#print axioms Found.Pnp2974.vl_compE
#print axioms Found.Pnp2974.tl_comp
