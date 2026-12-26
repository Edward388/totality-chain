/-
  T330 piece 2985. found/Pnp2985 -- cell 3, step C3-7 (s3, TL4k): a computed size for TL evaluations.
  tsz t rho is the largest environment or result code length along the evaluation of t in rho, computed by structural
  recursion like cst (only the branch taken, every round of the recursions). Any M above it satisfies SzOK
  (szok_of_tsz), so tl_compT needs only two computed numbers, cst and tsz, below pe Q |z|.
    * bdz, tsz, mx_l, mx_r, bd_of, nrec_mxP, lrec_mxP, ncase_le, lcase_le, bite_le, szok_of_tsz, tl_compT.
  CIC dependence: none.
-/
import found.Pnp2984
namespace Found.Pnp2985
set_option autoImplicit false
open Found.Pnp2963 (V E)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2971 (cst)
open Found.Pnp2975 (mx le_mxl le_mxr)
open Found.Pnp2980
open Found.Owf219 (CompF)
open Found.Pnp3 (PE pe)

def bdz (e v : V) : Nat := mx (cV e).length (cV v).length

/-- the largest environment or result code length along the evaluation. -/
def tsz : {G : List Ty} -> {t : Ty} -> Tm G t -> Env G -> Nat
  | _, t, .var v, r => bdz (envCode r) (vc t (den (.var v) r))
  | _, _, .zero, r => bdz (envCode r) (vc .nat (den (G := _) .zero r))
  | _, _, .succ n, r => mx (bdz (envCode r) (vc .nat (den (.succ n) r))) (tsz n r)
  | _, _, .tt, r => bdz (envCode r) (vc .bool (den (G := _) .tt r))
  | _, _, .ff, r => bdz (envCode r) (vc .bool (den (G := _) .ff r))
  | _, t, .ite c x y, r => mx (bdz (envCode r) (vc t (den (.ite c x y) r))) (mx (tsz c r) (bite (tsz x r) (tsz y r) (den c r)))
  | _, .list a, .nil, r => bdz (envCode r) (vc (.list a) (den (G := _) (Tm.nil (t := a)) r))
  | _, .list t, .cons a l, r => mx (bdz (envCode r) (vc (.list t) (den (.cons a l) r))) (mx (tsz a r) (tsz l r))
  | _, .prod t1 t2, .pair a l, r => mx (bdz (envCode r) (vc (.prod t1 t2) (den (.pair a l) r))) (mx (tsz a r) (tsz l r))
  | _, t, .fst p, r => mx (bdz (envCode r) (vc t (den (.fst p) r))) (tsz p r)
  | _, t, .snd p, r => mx (bdz (envCode r) (vc t (den (.snd p) r))) (tsz p r)
  | _, t, .lett a tm, r => mx (bdz (envCode r) (vc t (den (.lett a tm) r))) (mx (tsz a r) (tsz tm (.cons (den a r) r)))
  | _, t, .natcase n z s, r => mx (bdz (envCode r) (vc t (den (.natcase n z s) r))) (mx (tsz n r)
      (mx (cV (envCode (Env.cons (t := Ty.nat) (den n r) r))).length (ncase (tsz z r) (fun i => tsz s (.cons i r)) (den n r))))
  | _, t, .listcase l z s, r => mx (bdz (envCode r) (vc t (den (.listcase l z s) r))) (mx (tsz l r)
      (mx (cV (envCode (Env.cons (den l r) r))).length (lcase (tsz z r) (fun a tl => tsz s (.cons a (.cons tl r))) (den l r))))
  | _, t, .natrec n z s, r => mx (bdz (envCode r) (vc t (den (.natrec n z s) r))) (mx (tsz n r)
      (mx (cV (envCode (Env.cons (t := Ty.nat) (den n r) r))).length (mx (tsz z r)
        (nrec 0 (fun j q => mx q (tsz s (.cons (nrec (den z r) (fun i acc => den s (.cons acc (.cons i r))) j) (.cons j r))))
          (den n r)))))
  | _, t, .listrec l z s, r => mx (bdz (envCode r) (vc t (den (.listrec l z s) r))) (mx (tsz l r)
      (mx (cV (envCode (Env.cons (den l r) r))).length (mx (tsz z r)
        (lrec 0 (fun a tl q => mx q (tsz s (.cons (lrec (den z r) (fun a tl acc => den s (.cons acc (.cons a (.cons tl r)))) tl)
          (.cons a (.cons tl r))))) (den l r)))))

theorem mx_l {a b M : Nat} (h : mx a b <= M) : a <= M := Nat.le_trans (le_mxl a b) h
theorem mx_r {a b M : Nat} (h : mx a b <= M) : b <= M := Nat.le_trans (le_mxr a b) h
theorem bd_of {M : Nat} {e v : V} (h : bdz e v <= M) : Bd M e v := ⟨mx_l h, mx_r h⟩

theorem nrec_mxP (M : Nat) (A : Nat -> Nat) (Pp : Nat -> Prop) (h : forall j, A j <= M -> Pp j) :
    forall k, nrec 0 (fun j q => mx q (A j)) k <= M -> nrec True (fun j q => q /\ Pp j) k
  | 0, _ => True.intro
  | k + 1, hk => ⟨nrec_mxP M A Pp h k (mx_l hk), h k (mx_r hk)⟩

theorem lrec_mxP {X : Type} (M : Nat) (A : X -> List X -> Nat) (Pp : X -> List X -> Prop) (h : forall x tl, A x tl <= M -> Pp x tl) :
    forall l, lrec 0 (fun x tl q => mx q (A x tl)) l <= M -> lrec True (fun x tl q => q /\ Pp x tl) l
  | [], _ => True.intro
  | x :: l, hk => ⟨lrec_mxP M A Pp h l (mx_l hk), h x l (mx_r hk)⟩

theorem ncase_le {z : Nat} {f : Nat -> Nat} {Pz : Prop} {Pf : Nat -> Prop} (M : Nat)
    (hz : z <= M -> Pz) (hf : forall i, f i <= M -> Pf i) : forall k, ncase z f k <= M -> ncase Pz Pf k
  | 0, h => hz h
  | i + 1, h => hf i h

theorem lcase_le {X : Type} {z : Nat} {f : X -> List X -> Nat} {Pz : Prop} {Pf : X -> List X -> Prop} (M : Nat)
    (hz : z <= M -> Pz) (hf : forall x tl, f x tl <= M -> Pf x tl) : forall l, lcase z f l <= M -> lcase Pz Pf l
  | [], h => hz h
  | x :: l, h => hf x l h

theorem bite_le {x y : Nat} {Px Py : Prop} (M : Nat) (hx : x <= M -> Px) (hy : y <= M -> Py) :
    forall c, bite x y c <= M -> bite Px Py c
  | true, h => hx h
  | false, h => hy h

/-- **any bound above tsz satisfies the size predicate.** -/
theorem szok_of_tsz (M : Nat) : forall {G : List Ty} {t : Ty} (tm : Tm G t) (r : Env G), tsz tm r <= M -> SzOK M tm r
  | _, _, .var _, _, h => bd_of h
  | _, _, .zero, _, h => bd_of h
  | _, _, .succ n, r, h => ⟨bd_of (mx_l h), szok_of_tsz M n r (mx_r h)⟩
  | _, _, .tt, _, h => bd_of h
  | _, _, .ff, _, h => bd_of h
  | _, _, .ite c x y, r, h => ⟨bd_of (mx_l h), szok_of_tsz M c r (mx_l (mx_r h)),
      bite_le M (szok_of_tsz M x r) (szok_of_tsz M y r) (den c r) (mx_r (mx_r h))⟩
  | _, _, .nil, _, h => bd_of h
  | _, _, .cons a l, r, h => ⟨bd_of (mx_l h), szok_of_tsz M a r (mx_l (mx_r h)), szok_of_tsz M l r (mx_r (mx_r h))⟩
  | _, _, .pair a l, r, h => ⟨bd_of (mx_l h), szok_of_tsz M a r (mx_l (mx_r h)), szok_of_tsz M l r (mx_r (mx_r h))⟩
  | _, _, .fst p, r, h => ⟨bd_of (mx_l h), szok_of_tsz M p r (mx_r h)⟩
  | _, _, .snd p, r, h => ⟨bd_of (mx_l h), szok_of_tsz M p r (mx_r h)⟩
  | _, _, .lett a tm, r, h => ⟨bd_of (mx_l h), szok_of_tsz M a r (mx_l (mx_r h)), szok_of_tsz M tm _ (mx_r (mx_r h))⟩
  | _, _, .natcase n z s, r, h => ⟨bd_of (mx_l h), szok_of_tsz M n r (mx_l (mx_r h)), mx_l (mx_r (mx_r h)),
      ncase_le M (szok_of_tsz M z r) (fun _i => szok_of_tsz M s _) (den n r) (mx_r (mx_r (mx_r h)))⟩
  | _, _, .listcase l z s, r, h => ⟨bd_of (mx_l h), szok_of_tsz M l r (mx_l (mx_r h)), mx_l (mx_r (mx_r h)),
      lcase_le M (szok_of_tsz M z r) (fun _x _tl => szok_of_tsz M s _) (den l r) (mx_r (mx_r (mx_r h)))⟩
  | _, _, .natrec n z s, r, h => ⟨bd_of (mx_l h), szok_of_tsz M n r (mx_l (mx_r h)), mx_l (mx_r (mx_r h)),
      szok_of_tsz M z r (mx_l (mx_r (mx_r (mx_r h)))),
      nrec_mxP M _ _ (fun _j => szok_of_tsz M s _) (den n r) (mx_r (mx_r (mx_r (mx_r h))))⟩
  | _, _, .listrec l z s, r, h => ⟨bd_of (mx_l h), szok_of_tsz M l r (mx_l (mx_r h)), mx_l (mx_r (mx_r h)),
      szok_of_tsz M z r (mx_l (mx_r (mx_r (mx_r h)))),
      lrec_mxP M _ _ (fun _x _tl => szok_of_tsz M s _) (den l r) (mx_r (mx_r (mx_r (mx_r h))))⟩

/-- **A TL term whose step count and size are polynomial is computed by a register program.** -/
theorem tl_compT {G : List Ty} {t : Ty} (tm : Tm G t) (R : List Bool -> Prop) (X : List Bool -> List Bool)
    (rho : List Bool -> Env G) (Q : PE) (cX : CompF R X) (hX : forall z, R z -> X z = cV (envCode (rho z)))
    (hd : forall z, R z -> cst tm (rho z) <= pe Q z.length) (hs : forall z, R z -> tsz tm (rho z) <= pe Q z.length) :
    CompF R (fun z => cV (vc t (den tm (rho z)))) :=
  Found.Pnp2984.tl_compS tm R X rho Q cX hX hd (fun z hz => szok_of_tsz _ tm (rho z) (hs z hz))

end Found.Pnp2985

#print axioms Found.Pnp2985.mx_l
#print axioms Found.Pnp2985.mx_r
#print axioms Found.Pnp2985.bd_of
#print axioms Found.Pnp2985.nrec_mxP
#print axioms Found.Pnp2985.lrec_mxP
#print axioms Found.Pnp2985.ncase_le
#print axioms Found.Pnp2985.lcase_le
#print axioms Found.Pnp2985.bite_le
#print axioms Found.Pnp2985.szok_of_tsz
#print axioms Found.Pnp2985.tl_compT
