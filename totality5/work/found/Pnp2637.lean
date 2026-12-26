/-
  T330 piece 2637. found/Pnp2637 -- W53s attack (a), step a4c: the restricted circuit as a BGF circuit.
  Take a depth-2 circuit for AND_N: a top MOD_6 gate accepting {0} with constant c over period-6 gates g (a weight
  vector a and a period-6 function f, Pnp2579). Fix the variables outside fr to true and rename the free ones (Pnp2633).
  Each gate becomes 5 copies of the BGF tests [v != r] for the r with f r (bgS, sum_bgS), and the top constant
  becomes c + sum_g K_g (circ_mod, via gate_id of Pnp2635). The result is a BGF circuit for AND over the fc free
  variables, with fan-in 5 k' when every gate keeps at most k' free variables of its support. With
  ((5k'+2) + (5k'+2)) 2^(5k'+1) < s and (5k'+1) s <= fc, this contradicts Pnp2542.tb_mod6 (w53a_core).
    * rep5, bgS, cond5, sumB_app, sumB_rep5, gv_bt, sum_bgS, allB, KS, HS, cnt_id, circ_mod, fan_allB, vg_allB,
      w53a_core.
  CIC dependence: none.
-/
import found.Pnp2635
namespace Found.Pnp2637
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2497 (BGF gvF sumB)
open Found.Pnp2579 (Gate gval)
open Found.Pnp2633 (xr lits fixS mem6 h6)
open Found.Pnp2635 (bt Kf Hf gate_id gv_md)

def rep5 (b : Bool) (x : BGF) : List BGF := cond b [x, x, x, x, x] []

def bgS (f : Nat -> Bool) (F : Nat) (L : List (Prod Bool Nat)) : List BGF :=
  rep5 (f 0) (L, F + 6) ++ (rep5 (f 1) (L, F + 5) ++ (rep5 (f 2) (L, F + 4) ++ (rep5 (f 3) (L, F + 3) ++
    (rep5 (f 4) (L, F + 2) ++ rep5 (f 5) (L, F + 1)))))

theorem cond5 (b : Bool) (X : Nat) : cond b (5 * X) 0 = 5 * cond b X 0 := by cases b <;> rfl

theorem sumB_app (y : Nat -> Bool) : forall G H : List BGF, sumB y (G ++ H) = sumB y G + sumB y H
  | [], H => (Nat.zero_add _).symm
  | g :: G, H => by
    show cond (gvF g y) (sumB y (G ++ H) + 1) (sumB y (G ++ H)) = cond (gvF g y) (sumB y G + 1) (sumB y G) + sumB y H
    rw [sumB_app y G H]
    cases gvF g y
    · rfl
    · show sumB y G + sumB y H + 1 = sumB y G + 1 + sumB y H; exact Nat.add_right_comm _ _ _

theorem sumB_cons (y : Nat -> Bool) (x : BGF) (G : List BGF) : sumB y (x :: G) = cond (gvF x y) 1 0 + sumB y G := by
  show cond (gvF x y) (sumB y G + 1) (sumB y G) = _
  cases gvF x y
  · exact (Nat.zero_add _).symm
  · exact Nat.add_comm _ _

theorem sumB_rep5 (y : Nat -> Bool) (b : Bool) (x : BGF) : sumB y (rep5 b x) = cond b (5 * cond (gvF x y) 1 0) 0 := by
  cases b
  · rfl
  · show sumB y [x, x, x, x, x] = 5 * cond (gvF x y) 1 0
    rw [sumB_cons, sumB_cons, sumB_cons, sumB_cons, sumB_cons]
    generalize cond (gvF x y) 1 0 = q
    show q + (q + (q + (q + (q + 0)))) = 5 * q
    lib_nat

theorem gv_bt (F C o : Nat) (L : List (Prod Bool Nat)) (y : Nat -> Bool) (hC : Found.Pnp2497.cntF y L = C) :
    cond (gvF (L, F + o) y) 1 0 = bt (md 6 (F + C)) o := by
  rw [gv_md]
  show cond (!(Nat.beq (md 6 (F + o + Found.Pnp2497.cntF y L)) 0)) 1 0 = cond (!(Nat.beq (md 6 (o + md 6 (F + C))) 0)) 1 0
  rw [hC, LibMod.md_add_r h6]
  have e : F + o + C = o + (F + C) := by lib_nat
  rw [e]

theorem sum_bgS (f : Nat -> Bool) (F C : Nat) (L : List (Prod Bool Nat)) (y : Nat -> Bool) (hC : Found.Pnp2497.cntF y L = C) :
    sumB y (bgS f F L) = 5 * Hf f (md 6 (F + C)) := by
  unfold bgS Hf
  rw [sumB_app, sumB_app, sumB_app, sumB_app, sumB_app, sumB_rep5, sumB_rep5, sumB_rep5, sumB_rep5, sumB_rep5, sumB_rep5,
    gv_bt F C 6 L y hC, gv_bt F C 5 L y hC, gv_bt F C 4 L y hC, gv_bt F C 3 L y hC, gv_bt F C 2 L y hC, gv_bt F C 1 L y hC,
    cond5, cond5, cond5, cond5, cond5, cond5]
  lib_nat

def allB (fr : Nat -> Bool) (N : Nat) : List Gate -> List BGF
  | [] => []
  | g :: gs => bgS g.2 (fixS g.1 fr N) (lits g.1 fr N) ++ allB fr N gs

def KS : List Gate -> Nat
  | [] => 0
  | g :: gs => Kf g.2 + KS gs

def HS (fr y : Nat -> Bool) (N : Nat) : List Gate -> Nat
  | [] => 0
  | g :: gs => Hf g.2 (md 6 (fixS g.1 fr N + Found.Pnp2497.cntF y (lits g.1 fr N))) + HS fr y N gs

theorem cnt_id (fr y : Nat -> Bool) (N : Nat) : forall gs : List Gate, (forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v) ->
    Found.Pnp2589.cnt N (xr fr y) gs + 6 * HS fr y N gs = KS gs + sumB y (allB fr N gs)
  | [], _ => rfl
  | g :: gs, hp => by
    have ih := cnt_id fr y N gs (fun h hh => hp h (.tail _ hh))
    show cond (gval N g (xr fr y)) 1 0 + Found.Pnp2589.cnt N (xr fr y) gs +
        6 * (Hf g.2 (md 6 (fixS g.1 fr N + Found.Pnp2497.cntF y (lits g.1 fr N))) + HS fr y N gs) =
      Kf g.2 + KS gs + sumB y (bgS g.2 (fixS g.1 fr N) (lits g.1 fr N) ++ allB fr N gs)
    rw [sumB_app, sum_bgS g.2 (fixS g.1 fr N) _ (lits g.1 fr N) y rfl]
    have ev : gval N g (xr fr y) = g.2 (md 6 (fixS g.1 fr N + Found.Pnp2497.cntF y (lits g.1 fr N))) := by
      show g.2 (Found.Pnp2578.lsum g.1 (xr fr y) N) = _
      rw [Found.Pnp2635.per6 g.2 (hp g (.head _)), Found.Pnp2633.lsum_mod]
    rw [ev]
    have hv : md 6 (fixS g.1 fr N + Found.Pnp2497.cntF y (lits g.1 fr N)) < 6 := LibMod.md_lt h6 _
    generalize md 6 (fixS g.1 fr N + Found.Pnp2497.cntF y (lits g.1 fr N)) = v at hv ⊢
    have gi := gate_id g.2 v hv
    have e1 : cond (g.2 v) 1 0 + Found.Pnp2589.cnt N (xr fr y) gs + 6 * (Hf g.2 v + HS fr y N gs) =
        (cond (g.2 v) 1 0 + 6 * Hf g.2 v) + (Found.Pnp2589.cnt N (xr fr y) gs + 6 * HS fr y N gs) := by lib_nat
    rw [e1, gi, ih]
    lib_nat

/-- **The top value mod 6 is that of the BGF circuit with constant c + sum K.** -/
theorem circ_mod (fr y : Nat -> Bool) (N c : Nat) (gs : List Gate) (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v) :
    md 6 (c + Found.Pnp2589.cnt N (xr fr y) gs) = md 6 (c + KS gs + sumB y (allB fr N gs)) := by
  rw [<- LibMod.md_add_mul h6 (c + Found.Pnp2589.cnt N (xr fr y) gs) (HS fr y N gs)]
  have e : c + Found.Pnp2589.cnt N (xr fr y) gs + 6 * HS fr y N gs = c + (Found.Pnp2589.cnt N (xr fr y) gs + 6 * HS fr y N gs) := by
    lib_nat
  rw [e, cnt_id fr y N gs hp]
  have e2 : c + (KS gs + sumB y (allB fr N gs)) = c + KS gs + sumB y (allB fr N gs) := by lib_nat
  rw [e2]

theorem fan_app (d : Nat) : forall G H : List BGF, Found.Pnp2542.FanL d G -> Found.Pnp2542.FanL d H -> Found.Pnp2542.FanL d (G ++ H)
  | [], _, _, hH => hH
  | _ :: G, H, hG, hH => ⟨hG.1, fan_app d G H hG.2 hH⟩

theorem fan_rep5 (d : Nat) (b : Bool) (x : BGF) (h : x.1.length ≤ d) : Found.Pnp2542.FanL d (rep5 b x) := by
  cases b
  · exact True.intro
  · exact ⟨h, h, h, h, h, True.intro⟩

theorem vg_app (n : Nat) : forall G H : List BGF, Found.Pnp2497.VG3 n G -> Found.Pnp2497.VG3 n H -> Found.Pnp2497.VG3 n (G ++ H)
  | [], _, _, hH => hH
  | _ :: G, H, hG, hH => ⟨hG.1, vg_app n G H hG.2 hH⟩

theorem vg_rep5 (n : Nat) (b : Bool) (x : BGF) (h : Found.Pnp2468.VL n x.1) : Found.Pnp2497.VG3 n (rep5 b x) := by
  cases b
  · exact True.intro
  · exact ⟨h, h, h, h, h, True.intro⟩

theorem fan_bgS (d : Nat) (f : Nat -> Bool) (F : Nat) (L : List (Prod Bool Nat)) (h : L.length ≤ d) : Found.Pnp2542.FanL d (bgS f F L) :=
  fan_app d _ _ (fan_rep5 d _ _ h) (fan_app d _ _ (fan_rep5 d _ _ h) (fan_app d _ _ (fan_rep5 d _ _ h)
    (fan_app d _ _ (fan_rep5 d _ _ h) (fan_app d _ _ (fan_rep5 d _ _ h) (fan_rep5 d _ _ h)))))

theorem vg_bgS (n : Nat) (f : Nat -> Bool) (F : Nat) (L : List (Prod Bool Nat)) (h : Found.Pnp2468.VL n L) : Found.Pnp2497.VG3 n (bgS f F L) :=
  vg_app n _ _ (vg_rep5 n _ _ h) (vg_app n _ _ (vg_rep5 n _ _ h) (vg_app n _ _ (vg_rep5 n _ _ h)
    (vg_app n _ _ (vg_rep5 n _ _ h) (vg_app n _ _ (vg_rep5 n _ _ h) (vg_rep5 n _ _ h)))))

theorem fan_allB (fr : Nat -> Bool) (N k : Nat) : forall gs : List Gate,
    (forall g, List.Mem g gs -> Found.Pnp2625.sc fr (mem6 g.1) N ≤ k) -> Found.Pnp2542.FanL (5 * k) (allB fr N gs)
  | [], _ => True.intro
  | g :: gs, h => fan_app _ _ _
      (fan_bgS _ _ _ _ (Nat.le_trans (Found.Pnp2633.len_lits g.1 fr N) (Nat.mul_le_mul_left 5 (h g (.head _)))))
      (fan_allB fr N k gs (fun g' hg => h g' (.tail _ hg)))

theorem vg_allB (fr : Nat -> Bool) (N : Nat) : forall gs : List Gate, Found.Pnp2497.VG3 (Found.Pnp2625.fc fr N) (allB fr N gs)
  | [] => True.intro
  | g :: gs => vg_app _ _ _ (vg_bgS _ _ _ _ (Found.Pnp2633.vl_lits g.1 fr N _ (Nat.le_refl _))) (vg_allB fr N gs)

/-- **The restricted circuit cannot compute AND when every gate keeps at most k free variables of its support.** -/
theorem w53a_core (N c k s : Nat) (gs : List Gate) (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (hC : forall x, Nat.beq (md 6 (c + Found.Pnp2589.cnt N x gs)) 0 = LibAccDagAnd.andB x N)
    (fr : Nat -> Bool) (hsm : forall g, List.Mem g gs -> Found.Pnp2625.sc fr (mem6 g.1) N ≤ k)
    (hs : ((5 * k + 2) + (5 * k + 2)) * 2 ^ (5 * k + 1) < s) (hn : (5 * k + 1) * s ≤ Found.Pnp2625.fc fr N) : False :=
  Found.Pnp2542.tb_mod6 (Found.Pnp2625.fc fr N) (5 * k) s (c + KS gs) (allB fr N gs) (fan_allB fr N k gs hsm)
    (vg_allB fr N gs) hs hn
    (fun y => by
      rw [Found.Pnp2635.top6_md, <- circ_mod fr y N c gs hp, hC (xr fr y), Found.Pnp2633.and_xr])

end Found.Pnp2637

#print axioms Found.Pnp2637.cond5
#print axioms Found.Pnp2637.sumB_app
#print axioms Found.Pnp2637.sumB_cons
#print axioms Found.Pnp2637.sumB_rep5
#print axioms Found.Pnp2637.gv_bt
#print axioms Found.Pnp2637.sum_bgS
#print axioms Found.Pnp2637.cnt_id
#print axioms Found.Pnp2637.circ_mod
#print axioms Found.Pnp2637.fan_app
#print axioms Found.Pnp2637.fan_rep5
#print axioms Found.Pnp2637.vg_app
#print axioms Found.Pnp2637.vg_rep5
#print axioms Found.Pnp2637.fan_bgS
#print axioms Found.Pnp2637.vg_bgS
#print axioms Found.Pnp2637.fan_allB
#print axioms Found.Pnp2637.vg_allB
#print axioms Found.Pnp2637.w53a_core
