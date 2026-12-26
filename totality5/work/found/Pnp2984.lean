/-
  T330 piece 2984. found/Pnp2984 -- cell 3, step C3-7 (s3, TL4j): TL terms are computed in polynomial time when their
  step count and sizes are polynomial.
  comp_okB assembles the size-bounded case lemmas of Pnp2981-2983 by structural recursion on the term. The program of
  a term is the list of bodies of comp t 0; mxl bounds the code of every body (mxl_nth), so the expression and the
  bodies have codes of length at most a constant EM. With vl_compS (Pnp2978) this gives tl_compS: if cst t rho and the
  sizes of the evaluation (SzOK) are at most pe Q |z|, the value code of den t rho is computed by a register program
  from the environment code, with no hypothesis on the machine states.
    * comp_okB, mxl, mxl_nth, tl_compS.
  CIC dependence: none.
-/
import found.Pnp2983
import found.Pnp2978
import found.Pnp2974
namespace Found.Pnp2984
set_option autoImplicit false
open Found.Pnp2963
open Found.Pnp2965 (cV cE)
open Found.Pnp2968
open Found.Pnp2969
open Found.Pnp2971 (cst)
open Found.Pnp2975 (mx le_mxl le_mxr)
open Found.Pnp2979
open Found.Pnp2980
open Found.Pnp2981
open Found.Pnp2982
open Found.Pnp2983
open Found.Owf219 (CompF)
open Found.Pnp3 (PE pe)

/-- **The compiler is correct with sizes on every term.** -/
theorem comp_okB (P : List E) : forall {G : List Ty} {t : Ty} (tm : Tm G t), CompOKB P tm
  | _, _, .var v => okB_var P v
  | _, _, .zero => okB_zero P
  | _, _, .succ n => okB_succ P n (comp_okB P n)
  | _, _, .tt => okB_tt P
  | _, _, .ff => okB_ff P
  | _, _, .ite c x y => okB_ite P c x y (comp_okB P c) (comp_okB P x) (comp_okB P y)
  | _, _, .nil => okB_nil P
  | _, _, .cons a l => okB_cons P a l (comp_okB P a) (comp_okB P l)
  | _, _, .pair a l => okB_pair P a l (comp_okB P a) (comp_okB P l)
  | _, _, .fst p => okB_fst P p (comp_okB P p)
  | _, _, .snd p => okB_snd P p (comp_okB P p)
  | _, _, .lett a tm => okB_lett P a tm (comp_okB P a) (comp_okB P tm)
  | _, _, .natcase n z s => okB_natcase P n z s (comp_okB P n) (comp_okB P z) (comp_okB P s)
  | _, _, .listcase l z s => okB_listcase P l z s (comp_okB P l) (comp_okB P z) (comp_okB P s)
  | _, _, .natrec n z s => okB_natrec P n z s (comp_okB P n) (comp_okB P z) (comp_okB P s)
  | _, _, .listrec l z s => okB_listrec P l z s (comp_okB P l) (comp_okB P z) (comp_okB P s)

/-- a bound on the codes of all bodies of a program. -/
def mxl : List E -> Nat
  | [] => (cE .nl).length
  | e :: l => mx (cE e).length (mxl l)

theorem mxl_nth : forall (P : List E) (i : Nat), (cE (nthE P i)).length <= mxl P
  | [], _ => Nat.le_refl _
  | _ :: _, 0 => le_mxl _ _
  | _ :: l, i + 1 => Nat.le_trans (mxl_nth l i) (le_mxr _ _)

/-- **A TL term with polynomial step count and sizes is computed by a register program.** -/
theorem tl_compS {G : List Ty} {t : Ty} (tm : Tm G t) (R : List Bool -> Prop) (X : List Bool -> List Bool)
    (rho : List Bool -> Env G) (Q : PE) (cX : CompF R X) (hX : forall z, R z -> X z = cV (envCode (rho z)))
    (hd : forall z, R z -> cst tm (rho z) <= pe Q z.length)
    (hsz : forall z, R z -> SzOK (pe Q z.length) tm (rho z)) :
    CompF R (fun z => cV (vc t (den tm (rho z)))) := by
  refine Found.Pnp2978.vl_compS (comp tm 0).2 (comp tm 0).1 R X (fun z => envCode (rho z)) (fun z => vc t (den tm (rho z)))
    (fun z => cst tm (rho z)) Q (mx (cE (comp tm 0).1).length (mxl (comp tm 0).2))
    (fun i => Nat.le_trans (mxl_nth _ i) (le_mxr _ _)) (le_mxl _ _) cX hX ?_ hd
  intro z hz
  have ⟨N, hN⟩ := comp_okB (comp tm 0).2 tm 0 (rho z) (pe Q z.length) (Found.Pnp2974.inP_self _) (hsz z hz)
  have ⟨m, hm, e⟩ := hN 0
  exact ⟨N + 0, m, e, hm⟩

end Found.Pnp2984

#print axioms Found.Pnp2984.comp_okB
#print axioms Found.Pnp2984.mxl_nth
#print axioms Found.Pnp2984.tl_compS
