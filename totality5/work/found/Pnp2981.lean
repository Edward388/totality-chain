/-
  T330 piece 2981. found/Pnp2981 -- cell 3, step C3-7 (s3, TL4g): the size-bounded correctness of the compiler on the
  forms that bind nothing.
  CompOKB P t says: whenever the program holds the bodies of comp t b from index b on and the evaluation of t in rho has
  sizes at most M (SzOK), the compiled expression evaluates on the environment code to the value code of den t rho in
  cst t rho steps with all values seen of code length at most M. The lemmas okB_var ... okB_ite give it for each form
  from that of its parts, as in Pnp2971.
    * CompOKB, okB_var, okB_zero, okB_ff, okB_tt, okB_nil, okB_succ, okB_cons, okB_pair, okB_fst, okB_snd, okB_ite.
  CIC dependence: none.
-/
import found.Pnp2980
namespace Found.Pnp2981
set_option autoImplicit false
open Found.Pnp2963 (V E nthE hdV tlV)
open Found.Pnp2968
open Found.Pnp2969
open Found.Pnp2971 (cst tlVk get_code)
open Found.Pnp2979
open Found.Pnp2980

def CompOKB (P : List E) {G : List Ty} {t : Ty} (tm : Tm G t) : Prop :=
  forall (b : Nat) (r : Env G) (M : Nat), InP P b (comp tm b).2 -> SzOK M tm r ->
    EvB P (envCode r) (comp tm b).1 (vc t (den tm r)) (cst tm r) M

section
variable (P : List E) {G : List Ty}

theorem okB_var {t : Ty} (v : Var G t) : CompOKB P (.var v) := by
  intro b r M _ hs
  have hb := szok_bd M (.var v) r hs
  have h := EvB_hd P (envCode r) M _ _ _ (EvB_tlk P (envCode r) M hb.1 (Var.idx v))
  rw [get_code v r] at h
  exact h

theorem okB_zero : CompOKB P (G := G) .zero := fun _ r M _ hs => EvB_nl P (envCode r) M (szok_bd M _ r hs).1
theorem okB_ff : CompOKB P (G := G) .ff := fun _ r M _ hs => EvB_nl P (envCode r) M (szok_bd M _ r hs).1
theorem okB_nil {t : Ty} : CompOKB P (G := G) (.nil (t := t)) := fun _ r M _ hs => EvB_nl P (envCode r) M (szok_bd M _ r hs).1
theorem okB_tt : CompOKB P (G := G) .tt := fun _ r M _ hs =>
  EvB_cn P (envCode r) M _ _ _ _ _ _ (EvB_nl P _ M (szok_bd M _ r hs).1) (EvB_nl P _ M (szok_bd M _ r hs).1) (szok_bd M _ r hs).2

theorem okB_succ (n : Tm G .nat) (hn : CompOKB P n) : CompOKB P (.succ n) :=
  fun b r M h hs => EvB_cn P (envCode r) M _ _ _ _ _ _ (EvB_nl P _ M hs.1.1) (hn b r M h hs.2) hs.1.2

theorem okB_cons {t : Ty} (a : Tm G t) (l : Tm G (.list t)) (ha : CompOKB P a) (hl : CompOKB P l) :
    CompOKB P (.cons a l) := by
  intro b r M h hs
  have ⟨h1, h2⟩ := inP_app P _ _ b h
  exact EvB_cn P (envCode r) M _ _ _ _ _ _ (ha b r M h1 hs.2.1) (hl _ r M h2 hs.2.2) hs.1.2

theorem okB_pair {a0 b0 : Ty} (a : Tm G a0) (l : Tm G b0) (ha : CompOKB P a) (hl : CompOKB P l) :
    CompOKB P (.pair a l) := by
  intro b r M h hs
  have ⟨h1, h2⟩ := inP_app P _ _ b h
  exact EvB_cn P (envCode r) M _ _ _ _ _ _ (ha b r M h1 hs.2.1) (hl _ r M h2 hs.2.2) hs.1.2

theorem okB_fst {a0 b0 : Ty} (p : Tm G (.prod a0 b0)) (hp : CompOKB P p) : CompOKB P (.fst p) :=
  fun b r M h hs => EvB_hd P (envCode r) M _ _ _ (hp b r M h hs.2)

theorem okB_snd {a0 b0 : Ty} (p : Tm G (.prod a0 b0)) (hp : CompOKB P p) : CompOKB P (.snd p) :=
  fun b r M h hs => EvB_tl P (envCode r) M _ _ _ (hp b r M h hs.2)

theorem okB_ite {t : Ty} (c : Tm G .bool) (x y : Tm G t) (hc : CompOKB P c) (hx : CompOKB P x) (hy : CompOKB P y) :
    CompOKB P (.ite c x y) := by
  intro b r M h hs
  have ⟨h1, h23⟩ := inP_app P _ _ b h
  have ⟨h2, h3⟩ := inP_app P _ _ _ h23
  have ec := hc b r M h1 hs.2.1
  have hsel := hs.2.2
  show EvB P (envCode r) (.ifn (comp c b).1 (comp y ((b + (comp c b).2.length) + (comp x (b + (comp c b).2.length)).2.length)).1
      (comp x (b + (comp c b).2.length)).1) (vc t (bite (den x r) (den y r) (den c r)))
    (cst c r + 2 + bite (cst x r) (cst y r) (den c r)) M
  revert ec hsel
  cases den c r with
  | false => exact fun ec hsy => EvB_ifn0 P (envCode r) M _ _ _ _ _ _ ec (hy _ r M h3 hsy)
  | true => exact fun ec hsx => EvB_ifn1 P (envCode r) M _ _ _ _ _ _ .nil .nil ec (hx _ r M h2 hsx)

end

end Found.Pnp2981

#print axioms Found.Pnp2981.okB_var
#print axioms Found.Pnp2981.okB_zero
#print axioms Found.Pnp2981.okB_ff
#print axioms Found.Pnp2981.okB_nil
#print axioms Found.Pnp2981.okB_tt
#print axioms Found.Pnp2981.okB_succ
#print axioms Found.Pnp2981.okB_cons
#print axioms Found.Pnp2981.okB_pair
#print axioms Found.Pnp2981.okB_fst
#print axioms Found.Pnp2981.okB_snd
#print axioms Found.Pnp2981.okB_ite
