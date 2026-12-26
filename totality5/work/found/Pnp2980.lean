/-
  T330 piece 2980. found/Pnp2980 -- cell 3, step C3-7 (s3, TL4f): a size predicate for TL evaluations.
  SzOK M t rho says that along the evaluation of t in rho every environment code and every result code has length at
  most M: Bd M e v bounds an environment code e and a result code v at a node, and the predicate asks it at every node
  of the evaluation tree (only the branch taken by ite and the cases, and every round of the two recursions). The bound
  at the root is szok_bd. Number codes grow with each successor (vcN_sz) and list codes with each cons (vcL_sz).
  EvB_tlk is the size-bounded walk along an environment code.
    * Bd, SzOK, szok_bd, cV_hd, cV_tl, tlVk_sz, vcN_sz, vcL_sz, EvB_tlk.
  CIC dependence: none.
-/
import found.Pnp2979
import found.Pnp2977
import found.Pnp2971
namespace Found.Pnp2980
set_option autoImplicit false
open Found.Pnp2963 (V E nthE hdV tlV)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2969
open Found.Pnp2971 (cst tlVk tlVk_succ get_code)
open Found.Pnp2979

/-- an environment code and a result code of length at most M. -/
def Bd (M : Nat) (e v : V) : Prop := (cV e).length <= M /\ (cV v).length <= M

/-- every environment and every result along the evaluation has code length at most M. -/
def SzOK (M : Nat) : {G : List Ty} -> {t : Ty} -> Tm G t -> Env G -> Prop
  | _, t, .var v, r => Bd M (envCode r) (vc t (den (.var v) r))
  | _, _, .zero, r => Bd M (envCode r) (vc .nat (den (G := _) .zero r))
  | _, _, .succ n, r => Bd M (envCode r) (vc .nat (den (.succ n) r)) /\ SzOK M n r
  | _, _, .tt, r => Bd M (envCode r) (vc .bool (den (G := _) .tt r))
  | _, _, .ff, r => Bd M (envCode r) (vc .bool (den (G := _) .ff r))
  | _, t, .ite c x y, r => Bd M (envCode r) (vc t (den (.ite c x y) r)) /\ SzOK M c r /\ bite (SzOK M x r) (SzOK M y r) (den c r)
  | _, .list a, .nil, r => Bd M (envCode r) (vc (.list a) (den (G := _) (Tm.nil (t := a)) r))
  | _, .list t, .cons a l, r => Bd M (envCode r) (vc (.list t) (den (.cons a l) r)) /\ SzOK M a r /\ SzOK M l r
  | _, .prod t1 t2, .pair a l, r => Bd M (envCode r) (vc (.prod t1 t2) (den (.pair a l) r)) /\ SzOK M a r /\ SzOK M l r
  | _, t, .fst p, r => Bd M (envCode r) (vc t (den (.fst p) r)) /\ SzOK M p r
  | _, t, .snd p, r => Bd M (envCode r) (vc t (den (.snd p) r)) /\ SzOK M p r
  | _, t, .lett a tm, r => Bd M (envCode r) (vc t (den (.lett a tm) r)) /\ SzOK M a r /\ SzOK M tm (.cons (den a r) r)
  | _, t, .natcase n z s, r => Bd M (envCode r) (vc t (den (.natcase n z s) r)) /\ SzOK M n r /\
      (cV (envCode (Env.cons (t := Ty.nat) (den n r) r))).length <= M /\
      ncase (SzOK M z r) (fun i => SzOK M s (.cons i r)) (den n r)
  | _, t, .listcase l z s, r => Bd M (envCode r) (vc t (den (.listcase l z s) r)) /\ SzOK M l r /\
      (cV (envCode (Env.cons (den l r) r))).length <= M /\
      lcase (SzOK M z r) (fun a tl => SzOK M s (.cons a (.cons tl r))) (den l r)
  | _, t, .natrec n z s, r => Bd M (envCode r) (vc t (den (.natrec n z s) r)) /\ SzOK M n r /\
      (cV (envCode (Env.cons (t := Ty.nat) (den n r) r))).length <= M /\ SzOK M z r /\
      nrec True (fun j q => q /\ SzOK M s (.cons (nrec (den z r) (fun i acc => den s (.cons acc (.cons i r))) j) (.cons j r)))
        (den n r)
  | _, t, .listrec l z s, r => Bd M (envCode r) (vc t (den (.listrec l z s) r)) /\ SzOK M l r /\
      (cV (envCode (Env.cons (den l r) r))).length <= M /\ SzOK M z r /\
      lrec True (fun a tl q => q /\ SzOK M s (.cons (lrec (den z r) (fun a tl acc => den s (.cons acc (.cons a (.cons tl r)))) tl)
        (.cons a (.cons tl r)))) (den l r)

theorem szok_bd (M : Nat) : forall {G : List Ty} {t : Ty} (tm : Tm G t) (r : Env G), SzOK M tm r ->
    Bd M (envCode r) (vc t (den tm r))
  | _, _, .var _, _, h => ⟨h.1, h.2⟩
  | _, _, .zero, _, h => ⟨h.1, h.2⟩
  | _, _, .succ _, _, h => h.1
  | _, _, .tt, _, h => ⟨h.1, h.2⟩
  | _, _, .ff, _, h => ⟨h.1, h.2⟩
  | _, _, .ite _ _ _, _, h => h.1
  | _, _, .nil, _, h => ⟨h.1, h.2⟩
  | _, _, .cons _ _, _, h => h.1
  | _, _, .pair _ _, _, h => h.1
  | _, _, .fst _, _, h => h.1
  | _, _, .snd _, _, h => h.1
  | _, _, .lett _ _, _, h => h.1
  | _, _, .natcase _ _ _, _, h => h.1
  | _, _, .listcase _ _ _, _, h => h.1
  | _, _, .natrec _ _ _, _, h => h.1
  | _, _, .listrec _ _ _, _, h => h.1

theorem cV_hd (v : V) : (cV (hdV v)).length <= (cV v).length := Found.Pnp2977.hd_sz v
theorem cV_tl (v : V) : (cV (tlV v)).length <= (cV v).length := Found.Pnp2977.tl_sz v

theorem tlVk_sz : forall (k : Nat) (v : V), (cV (tlVk k v)).length <= (cV v).length
  | 0, _ => Nat.le_refl _
  | k + 1, v => Nat.le_trans (cV_tl _) (tlVk_sz k v)

theorem EvB_tlk (P : List E) (x : V) (M : Nat) (hx : (cV x).length <= M) :
    forall k : Nat, EvB P x (tlk k .x) (tlVk k x) (cst.ctl0 k) M
  | 0 => EvB_x P x M hx
  | k + 1 => EvB_tl P x M _ _ _ (EvB_tlk P x M hx k)

theorem vcN_sz (e : V) (j : Nat) : (cV (V.cons (vcN j) e)).length <= (cV (V.cons (vcN (j + 1)) e)).length := by
  show (Found.Pnp4.enc (cV (vcN j)) (cV e)).length <= (Found.Pnp4.enc (Found.Pnp4.enc (cV V.nil) (cV (vcN j))) (cV e)).length
  rw [Found.Owf140.enc_len, Found.Owf140.enc_len]
  have h := Found.Pnp2977.enc_r (cV V.nil) (cV (vcN j))
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add h h) 2) _

theorem vcL_sz {A : Type} (f : A -> V) (e : V) (a : A) (l : List A) :
    (cV (V.cons (vcL f l) e)).length <= (cV (V.cons (vcL f (a :: l)) e)).length := by
  show (Found.Pnp4.enc (cV (vcL f l)) (cV e)).length <= (Found.Pnp4.enc (Found.Pnp4.enc (cV (f a)) (cV (vcL f l))) (cV e)).length
  rw [Found.Owf140.enc_len, Found.Owf140.enc_len]
  have h := Found.Pnp2977.enc_r (cV (f a)) (cV (vcL f l))
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add h h) 2) _

end Found.Pnp2980

#print axioms Found.Pnp2980.szok_bd
#print axioms Found.Pnp2980.cV_hd
#print axioms Found.Pnp2980.cV_tl
#print axioms Found.Pnp2980.tlVk_sz
#print axioms Found.Pnp2980.EvB_tlk
#print axioms Found.Pnp2980.vcN_sz
#print axioms Found.Pnp2980.vcL_sz
