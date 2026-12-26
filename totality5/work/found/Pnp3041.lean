/-
  T330 piece 3041. found/Pnp3041 -- H67 route (i), MagU piece MU2c2: value bounds (VB) for the candidate term candT.
  candT maps each candidate (answers, point) to (count, point). Every state of the recursion on a tail tl is mapC tl,
  a suffix of the result, so its code is no longer than the code of the whole result; every candidate met is an entry of
  the input, so its code and the codes of its two parts are no longer than the code of the input (cons_l, cons_r). With
  the count bound vb_cnt (Pnp3039) for each answer list this gives VB W (candT l) (vb_cand), once the input and the
  result have codes at most W, every answer list a satisfies 6 |a| + 2 <= W, and 8 <= W.
    * cons_l, cons_r, CQ, cq_tail, stk_vb, vb_cand.
  CIC dependence: none.
-/
import found.Pnp3039
namespace Found.Pnp3041
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2963 (V)
open Found.Pnp2965 (cV)
open Found.Pnp2987 (lrec_congr)
open Found.Pnp3001 (VB enc_l' enc_r')
open Found.Pnp3028 (CT)
open Found.Pnp3030 (cntL cntT mapC stK candT den_stK lrec_mapC den_candT)
open Found.Pnp3039 (vb_cnt)

theorem cons_l (a b : V) : (cV a).length <= (cV (.cons a b)).length := enc_l' _ _
theorem cons_r (a b : V) : (cV b).length <= (cV (.cons a b)).length := enc_r' _ _

variable {G : List Ty} {T : Ty} (W : Nat)

/-- what every tail of the input keeps. -/
def CQ (u : List (List Bool × Ty.D T)) : Prop :=
  (cV (vc (.list (.prod (.list .bool) T)) u)).length <= W /\ (cV (vc (.list (CT T)) (mapC u))).length <= W /\
    (forall p, List.Mem p u -> 6 * p.1.length + 2 <= W)

theorem cq_tail (x : List Bool × Ty.D T) (tl : List (List Bool × Ty.D T)) (h : CQ W (x :: tl)) : CQ W tl :=
  ⟨Nat.le_trans (cons_r _ _) h.1, Nat.le_trans (cons_r _ _) h.2.1, fun p hp => h.2.2 p (.tail _ hp)⟩

/-- **one candidate step stays below W.** -/
theorem stk_vb (r : Env G) (x : List Bool × Ty.D T) (tl : List (List Bool × Ty.D T)) (h : CQ W (x :: tl)) (h8 : 8 <= W) :
    VB W (stK (G := G) (T := T)) (Env.cons (t := .list (CT T)) (mapC tl) (Env.cons (t := .prod (.list .bool) T) x
      (Env.cons (t := .list (.prod (.list .bool) T)) tl r))) := by
  have hx : (cV (vc (.prod (.list .bool) T) x)).length <= W := Nat.le_trans (cons_l _ _) h.1
  have hres : (cV (vc (.list (CT T)) ((cntL x.1, x.2) :: mapC tl))).length <= W := h.2.1
  refine ⟨?_, ⟨?_, ?_, ?_⟩, Nat.le_trans (cons_r _ _) hres⟩
  · show (cV (vc (.list (CT T)) (den (stK (G := G) (T := T)) _))).length <= W
    rw [den_stK]
    exact hres
  · show (cV (vc (CT T) (den (cntT (G := Found.Pnp3030.CC G T) (.fst (.var (.s .z)))) _, x.2))).length <= W
    rw [Found.Pnp3030.den_cntT]
    exact Nat.le_trans (cons_l _ _) hres
  · exact vb_cnt W (.fst (.var (.s .z))) _ ⟨Nat.le_trans (cons_l _ _) hx, hx⟩ (h.2.2 x (.head _)) h8
  · exact ⟨Nat.le_trans (cons_r _ _) hx, hx⟩

/-- **the candidate term satisfies the value bound.** -/
theorem vb_cand (l : Tm G (.list (.prod (.list .bool) T))) (r : Env G) (hl : VB W l r) (h : CQ W (den l r)) (h8 : 8 <= W) :
    VB W (candT l) r := by
  refine ⟨?_, hl, ?_, ?_⟩
  · show (cV (vc (.list (CT T)) (den (candT l) r))).length <= W
    rw [den_candT]
    exact h.2.1
  · exact Nat.le_trans (Nat.le_of_eq Found.Pnp2999.nil_len) (Nat.le_trans (Nat.le_of_ble_eq_true rfl) h8)
  · refine Found.Pnp3004.rec_inv _ (CQ W) ?_ (cq_tail W) (den l r) h
    intro x tl hq
    have hv : lrec (den (G := G) (Tm.nil (t := CT T)) r) (fun p tl acc => den (stK (G := G) (T := T))
        (Env.cons (t := .list (CT T)) acc (Env.cons (t := .prod (.list .bool) T) p
        (Env.cons (t := .list (.prod (.list .bool) T)) tl r)))) tl = mapC tl :=
      (lrec_congr (A := List (Nat × Ty.D T)) (B := List Bool × Ty.D T) ([] : List (Nat × Ty.D T)) _
        (fun p _ acc => (cntL p.1, p.2) :: acc) (fun p tl acc => den_stK r tl p acc) _).trans (lrec_mapC tl)
    rw [hv]
    exact stk_vb W r x tl hq h8

end Found.Pnp3041

#print axioms Found.Pnp3041.cons_l
#print axioms Found.Pnp3041.cons_r
#print axioms Found.Pnp3041.cq_tail
#print axioms Found.Pnp3041.stk_vb
#print axioms Found.Pnp3041.vb_cand
