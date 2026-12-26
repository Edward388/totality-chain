/-
  T330 piece 3043. found/Pnp3043 -- H67 route (i), MagU piece MU2c3: value bounds (VB) for the selection term aminT.
  Bd W M p says the code of the candidate p is at most W and its count at most M. The selection step returns one of its
  two arguments (sel_bd), so every state of the fold, and the result, satisfy Bd when the start value and all entries do
  (lrecS_bd, aminA_bd, amin_bd); reversal keeps the entries (allB_revS). With the comparison bound vb_ble (Pnp3002)
  every step satisfies VB (sel_vb), so aminT y0 l satisfies VB W (vb_aminT) once 8 <= W, 6M + 2 <= W, the code of the
  list is at most W, and y0 and all entries satisfy Bd.
    * Bd, AllB, allB_app, allB_revS, sel_bd, lrecS_bd, aminA_bd, amin_bd, sel_vb, lrec_selE, vb_aminAT, vb_aminT.
  CIC dependence: none.
-/
import found.Pnp3041
namespace Found.Pnp3043
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2965 (cV)
open Found.Pnp2987 (lrec_congr)
open Found.Pnp2989 (revT revS den_rev)
open Found.Pnp3001 (VB vb_res)
open Found.Pnp3028 (CT selT aminAT aminT den_sel den_aminT)
open Found.Pnp2636 (aminA amin)
open Found.Pnp3041 (cons_l)

variable {G : List Ty} {T : Ty} (W M : Nat)

def Bd (p : Nat × Ty.D T) : Prop := (cV (vc (CT T) p)).length <= W /\ p.1 <= M

def AllB : List (Nat × Ty.D T) -> Prop
  | [] => True
  | p :: l => Bd W M p /\ AllB l

theorem allB_app : forall (a b : List (Nat × Ty.D T)), AllB W M a -> AllB W M b -> AllB W M (a ++ b)
  | [], _, _, hb => hb
  | _ :: a, b, ha, hb => ⟨ha.1, allB_app a b ha.2 hb⟩

theorem allB_revS : forall l : List (Nat × Ty.D T), AllB W M l -> AllB W M (revS l)
  | [], _ => True.intro
  | x :: l, h => allB_app W M (revS l) [x] (allB_revS l h.2) ⟨h.1, True.intro⟩

theorem sel_bd (acc y : Nat × Ty.D T) (ha : Bd W M acc) (hy : Bd W M y) : Bd W M (cond (Nat.ble acc.1 y.1) acc y) := by
  cases Nat.ble acc.1 y.1 with
  | true => exact ha
  | false => exact hy

theorem lrecS_bd (b : Nat × Ty.D T) (hb : Bd W M b) : forall L : List (Nat × Ty.D T), AllB W M L ->
    Bd W M (lrec b (fun y _ acc => cond (Nat.ble acc.1 y.1) acc y) L)
  | [], _ => hb
  | y :: L, h => sel_bd W M _ y (lrecS_bd b hb L h.2) h.1

theorem aminA_bd : forall (L : List (Nat × Ty.D T)) (b : Nat × Ty.D T), Bd W M b -> AllB W M L ->
    Bd W M (aminA (fun p : Nat × Ty.D T => p.1) b L)
  | [], _, hb, _ => hb
  | y :: L, b, hb, h => aminA_bd L _ (sel_bd W M b y hb h.1) h.2

theorem amin_bd (y0 : Nat × Ty.D T) (hy : Bd W M y0) : forall L : List (Nat × Ty.D T), AllB W M L ->
    Bd W M (amin (fun p : Nat × Ty.D T => p.1) y0 L)
  | [], _ => hy
  | y :: L, h => aminA_bd W M L y h.1 h.2

/-- **one selection step stays below W.** -/
theorem sel_vb (r : Env G) (acc y : Nat × Ty.D T) (tl : List (Nat × Ty.D T)) (ha : Bd W M acc) (hy : Bd W M y)
    (h8 : 8 <= W) (hM : 6 * M + 2 <= W) :
    VB W (selT (G := G) (T := T)) (Env.cons (t := CT T) acc (Env.cons (t := CT T) y (Env.cons (t := .list (CT T)) tl r))) := by
  refine ⟨?_, ?_, ha.1, hy.1⟩
  · exact Nat.le_trans (Nat.le_of_eq (congrArg (fun p : Nat × Ty.D T => (cV (vc (CT T) p)).length)
      (den_sel r acc y tl))) (sel_bd W M acc y ha hy).1
  · exact Found.Pnp3002.vb_ble M W h8 hM _ _ _ ⟨Nat.le_trans (cons_l _ _) ha.1, ha.1⟩
      ⟨Nat.le_trans (cons_l _ _) hy.1, hy.1⟩ ha.2

theorem lrec_selE (r : Env G) (x : Nat × Ty.D T) : forall L : List (Nat × Ty.D T),
    lrec x (fun y tl acc => den (selT (G := G) (T := T)) (Env.cons (t := CT T) acc (Env.cons (t := CT T) y
      (Env.cons (t := .list (CT T)) tl r)))) L = lrec x (fun y _ acc => cond (Nat.ble acc.1 y.1) acc y) L :=
  fun L => lrec_congr (A := Nat × Ty.D T) (B := Nat × Ty.D T) x _ _ (fun y tl acc => den_sel r acc y tl) L

/-- **the fold of the selection stays below W.** -/
theorem vb_aminAT (r : Env G) (x : Nat × Ty.D T) (tl : List (Nat × Ty.D T)) (hx : Bd W M x) (htl : AllB W M tl)
    (hc : (cV (vc (.list (CT T)) tl)).length <= W) (h8 : 8 <= W) (hM : 6 * M + 2 <= W) :
    VB W (aminAT (G := CT T :: .list (CT T) :: G) (.var .z) (.var (.s .z)))
      (Env.cons (t := CT T) x (Env.cons (t := .list (CT T)) tl r)) := by
  have hrev : AllB W M (revS tl) := allB_revS W M tl htl
  refine ⟨?_, Found.Pnp3004.vb_rev W (.var (.s .z)) _ hc, hx.1, ?_⟩
  · refine Nat.le_trans (Nat.le_of_eq (congrArg (fun p : Nat × Ty.D T => (cV (vc (CT T) p)).length) ?_))
      (lrecS_bd W M x hx _ hrev).1
    exact (congrArg (lrec x (fun y tl' acc => den (selT (G := CT T :: .list (CT T) :: G) (T := T))
      (Env.cons (t := CT T) acc (Env.cons (t := CT T) y (Env.cons (t := .list (CT T)) tl'
      (Env.cons (t := CT T) x (Env.cons (t := .list (CT T)) tl r)))))))
      (den_rev (G := CT T :: .list (CT T) :: G) (.var (.s .z)) (Env.cons (t := CT T) x (Env.cons (t := .list (CT T)) tl r)))).trans
      (lrec_selE (G := CT T :: .list (CT T) :: G) (Env.cons (t := CT T) x (Env.cons (t := .list (CT T)) tl r)) x (revS tl))
  · rw [den_rev]
    refine Found.Pnp3004.rec_inv _ (AllB W M) ?_ (fun _ _ h => h.2) (revS tl) hrev
    intro y tl' hq
    exact sel_vb W M _ _ y tl' (Eq.subst (motive := fun p : Nat × Ty.D T => Bd W M p)
      (lrec_selE (G := CT T :: .list (CT T) :: G) (Env.cons (t := CT T) x (Env.cons (t := .list (CT T)) tl r)) x tl').symm
      (lrecS_bd W M x hx tl' hq.2)) hq.1 h8 hM

/-- **the selection term satisfies the value bound.** -/
theorem vb_aminT (y0 : Tm G (CT T)) (l : Tm G (.list (CT T))) (r : Env G) (hy : VB W y0 r) (hl : VB W l r)
    (hy0 : Bd W M (den y0 r)) (hL : AllB W M (den l r)) (h8 : 8 <= W) (hM : 6 * M + 2 <= W) :
    VB W (aminT y0 l) r := by
  refine ⟨?_, hl, hy, ?_⟩
  · show (cV (vc (CT T) (den (aminT y0 l) r))).length <= W
    rw [den_aminT]
    exact (amin_bd W M _ hy0 _ hL).1
  · intro x tl e
    have hxt : AllB W M (x :: tl) := Eq.subst (motive := fun L : List (Nat × Ty.D T) => AllB W M L) e.symm hL
    have hc : (cV (vc (.list (CT T)) (x :: tl))).length <= W :=
      Eq.subst (motive := fun L : List (Nat × Ty.D T) => (cV (vc (.list (CT T)) L)).length <= W) e.symm (vb_res W l r hl)
    exact vb_aminAT W M r x tl hxt.1 hxt.2 (Nat.le_trans (Found.Pnp3041.cons_r _ _) hc) h8 hM

end Found.Pnp3043

#print axioms Found.Pnp3043.allB_app
#print axioms Found.Pnp3043.allB_revS
#print axioms Found.Pnp3043.sel_bd
#print axioms Found.Pnp3043.lrecS_bd
#print axioms Found.Pnp3043.aminA_bd
#print axioms Found.Pnp3043.amin_bd
#print axioms Found.Pnp3043.sel_vb
#print axioms Found.Pnp3043.lrec_selE
#print axioms Found.Pnp3043.vb_aminAT
#print axioms Found.Pnp3043.vb_aminT
