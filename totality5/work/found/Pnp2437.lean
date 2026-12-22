/-
  T330 piece 2437. found/Pnp2437 -- bottom-up evaluation of the composed function (item (iv), step (c)).

  layR f t m l applies f to the m consecutive t-bit blocks of l, and evL f t k l does this k times. fam_peel: the
  composition can be peeled from the bottom, Fam (k+1) x = Fam k (j |-> f (block j of x)). fam_ev: for |l| = t^k,
  Fam f t k (asg l) is the single bit asg (evL f t k l) 0, so the language LF is computed by k layers of table look-ups.
    * lt_succ_cases, list_ext, len_vals, asg_vals, vals_eq2, xsF_shift, xsF_cons, vals_xsF, ar1, fam_peel, layR, evL,
      dp0, dp_dp, asg_dp, len_dp, tk_xsF0, tk_xsF, len_layR, asg_layR, fam_ev.
  CIC dependence: none.
-/
import found.Pnp2436

namespace Found.Pnp2437

set_option autoImplicit false

open Found.Pnp191 (asg)
open Found.Owf37 (tk dp)
open Found.Pnp2435 (Fam valsN blk fam_congr)
open Found.Pnp2436 (xsF xsF_len xsF_asg asg_app_lt asg_app_ge)

theorem lt_succ_cases : forall i m : Nat, i < m + 1 -> i < m \/ i = m
  | 0, 0, _ => Or.inr rfl
  | 0, m + 1, _ => Or.inl (Nat.succ_pos m)
  | i + 1, 0, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero i)
  | i + 1, m + 1, h => match lt_succ_cases i m (Nat.lt_of_succ_lt_succ h) with
    | Or.inl a => Or.inl (Nat.succ_lt_succ a)
    | Or.inr e => Or.inr (congrArg (· + 1) e)

theorem list_ext : forall (a b : List Bool), a.length = b.length -> (forall i, i < a.length -> asg a i = asg b i) -> a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => Nat.noConfusion h
  | _ :: _, [], h, _ => Nat.noConfusion h
  | x :: a, y :: b, h, hv => by
    have e0 : x = y := hv 0 (Nat.succ_pos _)
    have e1 : a = b := list_ext a b (Nat.succ.inj h) (fun i hi => hv (i + 1) (Nat.succ_lt_succ hi))
    rw [e0, e1]

theorem len_vals (F : (Nat -> Bool) -> Bool) (x : Nat -> Bool) (sz : Nat) : forall m, (valsN F x sz m).length = m
  | 0 => rfl
  | m + 1 => by
    show (valsN F x sz m ++ [F (blk x (m * sz))]).length = m + 1
    rw [Found.Pnp2398.len_appG, len_vals F x sz m]
    rfl

theorem asg_vals (F : (Nat -> Bool) -> Bool) (x : Nat -> Bool) (sz : Nat) : forall m i, i < m ->
    asg (valsN F x sz m) i = F (blk x (i * sz))
  | 0, i, h => absurd h (Nat.not_lt_zero i)
  | m + 1, i, h => by
    show asg (valsN F x sz m ++ [F (blk x (m * sz))]) i = _
    cases lt_succ_cases i m h with
    | inl a =>
      rw [asg_app_lt _ _ i (by rw [len_vals]; exact a)]
      exact asg_vals F x sz m i a
    | inr e =>
      have e2 : i = 0 + (valsN F x sz m).length := by rw [len_vals, Nat.zero_add]; exact e
      rw [e2, asg_app_ge, len_vals, Nat.zero_add]
      rfl

theorem vals_eq2 (F G : (Nat -> Bool) -> Bool) (x y : Nat -> Bool) (sz sz' : Nat) : forall m : Nat,
    (forall i, i < m -> F (blk x (i * sz)) = G (blk y (i * sz'))) -> valsN F x sz m = valsN G y sz' m
  | 0, _ => rfl
  | m + 1, h => by
    show valsN F x sz m ++ [F (blk x (m * sz))] = valsN G y sz' m ++ [G (blk y (m * sz'))]
    rw [vals_eq2 F G x y sz sz' m (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem xsF_shift (x : Nat -> Bool) (s : Nat) : forall m u, xsF (fun i => x (s + i)) u m = xsF x (s + u) m
  | 0, _ => rfl
  | m + 1, u => congrArg (List.cons (x (s + u))) (xsF_shift x s m (u + 1))

theorem xsF_ext (x y : Nat -> Bool) (h : forall i, x i = y i) : forall u m, xsF x u m = xsF y u m
  | _, 0 => rfl
  | u, m + 1 => by
    show x u :: xsF x (u + 1) m = y u :: xsF y (u + 1) m
    rw [h u, xsF_ext x y h (u + 1) m]

theorem xsF_cons (b : Bool) (l : List Bool) : forall m u, xsF (asg (b :: l)) (u + 1) m = xsF (asg l) u m
  | 0, _ => rfl
  | m + 1, u => congrArg (List.cons (asg l u)) (xsF_cons b l m (u + 1))

theorem vals_xsF (x : Nat -> Bool) (m : Nat) : valsN (fun y => y 0) x 1 m = xsF x 0 m := by
  refine list_ext _ _ (by rw [len_vals, xsF_len]) (fun i hi => ?_)
  rw [len_vals] at hi
  rw [asg_vals _ x 1 m i hi, xsF_asg x 0 m i hi, Nat.zero_add]
  show x (i * 1 + 0) = x i
  rw [Nat.mul_one]
  rfl

theorem ar1 (i P j t : Nat) : i * (P * t) + j * t = (i * P + j) * t := by lib_nat

theorem fam_peel (f : List Bool -> Bool) (t : Nat) : forall (k : Nat) (x : Nat -> Bool),
    Fam f t (k + 1) x = Fam f t k (fun j => f (xsF x (j * t) t))
  | 0, x => by
    show f (valsN (Fam f t 0) x 1 t) = f (xsF x (0 * t) t)
    rw [Nat.zero_mul]
    exact congrArg f (vals_xsF x t)
  | k + 1, x => by
    show f (valsN (Fam f t (k + 1)) x (t ^ (k + 1)) t) =
      f (valsN (Fam f t k) (fun j => f (xsF x (j * t) t)) (t ^ k) t)
    refine congrArg f (vals_eq2 _ _ _ _ _ _ t (fun i _ => ?_))
    rw [fam_peel f t k]
    refine fam_congr f t k _ _ (fun j _ => ?_)
    show f (xsF (fun l => x (i * t ^ (k + 1) + l)) (j * t) t) = f (xsF x ((i * t ^ k + j) * t) t)
    rw [xsF_shift]
    show f (xsF x (i * (t ^ k * t) + j * t) t) = _
    rw [ar1]

def layR (f : List Bool -> Bool) (t : Nat) : Nat -> List Bool -> List Bool
  | 0, _ => []
  | m + 1, l => f (tk t l) :: layR f t m (dp t l)

def evL (f : List Bool -> Bool) (t : Nat) : Nat -> List Bool -> List Bool
  | 0, l => l
  | k + 1, l => evL f t k (layR f t (t ^ k) l)

theorem dp0 : forall l : List Bool, dp 0 l = l
  | [] => rfl
  | _ :: _ => rfl

theorem dp_dp : forall (a b : Nat) (l : List Bool), dp a (dp b l) = dp (b + a) l
  | a, 0, l => by rw [dp0, Nat.zero_add]
  | a, b + 1, [] => by
    show dp a [] = dp (b + 1 + a) []
    cases a with
    | zero => rfl
    | succ a => rw [Nat.add_succ]; rfl
  | a, b + 1, _ :: l => by
    rw [Nat.succ_add]
    exact dp_dp a b l

theorem asg_dp : forall (s : Nat) (l : List Bool) (i : Nat), asg (dp s l) i = asg l (s + i)
  | 0, l, i => by rw [dp0, Nat.zero_add]
  | _ + 1, [], _ => rfl
  | s + 1, _ :: l, i => by
    rw [Nat.succ_add]
    exact asg_dp s l i

theorem len_dp : forall (s : Nat) (l : List Bool), s <= l.length -> s + (dp s l).length = l.length
  | 0, l, _ => by rw [dp0, Nat.zero_add]
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | s + 1, _ :: l, h => by
    rw [Nat.succ_add]
    exact congrArg (· + 1) (len_dp s l (Nat.le_of_succ_le_succ h))

theorem tk_xsF0 : forall (t : Nat) (l : List Bool), t <= l.length -> tk t l = xsF (asg l) 0 t
  | 0, [], _ => rfl
  | 0, _ :: _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | t + 1, b :: l, h => by
    show b :: tk t l = b :: xsF (asg (b :: l)) 1 t
    rw [xsF_cons, tk_xsF0 t l (Nat.le_of_succ_le_succ h)]

theorem add_le_cancel : forall a b c : Nat, a + b <= a + c -> b <= c
  | 0, b, c, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, b, c, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact add_le_cancel a b c (Nat.le_of_succ_le_succ h)

theorem tk_xsF (t s : Nat) (l : List Bool) (h : s + t <= l.length) : tk t (dp s l) = xsF (asg l) s t := by
  have hs : s <= l.length := Nat.le_trans (Nat.le_add_right s t) h
  have hl : t <= (dp s l).length := by
    have e := len_dp s l hs
    rw [← e] at h
    exact add_le_cancel s t _ h
  rw [tk_xsF0 t (dp s l) hl]
  have e := xsF_shift (asg l) s t 0
  rw [Nat.add_zero] at e
  rw [← e]
  exact xsF_ext _ _ (fun i => asg_dp s l i) 0 t

theorem len_layR (f : List Bool -> Bool) (t : Nat) : forall (m : Nat) (l : List Bool), (layR f t m l).length = m
  | 0, _ => rfl
  | m + 1, l => congrArg (· + 1) (len_layR f t m (dp t l))

theorem ar2 (j t : Nat) : t + j * t = (j + 1) * t := by lib_nat

theorem asg_layR (f : List Bool -> Bool) (t : Nat) : forall (m : Nat) (l : List Bool) (j : Nat), j < m ->
    asg (layR f t m l) j = f (tk t (dp (j * t) l))
  | 0, _, j, h => absurd h (Nat.not_lt_zero j)
  | _ + 1, l, 0, _ => by
    show f (tk t l) = f (tk t (dp (0 * t) l))
    rw [Nat.zero_mul, dp0]
  | m + 1, l, j + 1, h => by
    show asg (layR f t m (dp t l)) j = _
    rw [asg_layR f t m (dp t l) j (Nat.lt_of_succ_lt_succ h), dp_dp, ar2]

theorem ar3 (j t P : Nat) (h : j < P) : j * t + t <= P * t := by
  rw [Nat.add_comm, ar2]
  exact Nat.mul_le_mul_right t h

theorem fam_ev (f : List Bool -> Bool) (t : Nat) : forall (k : Nat) (l : List Bool), l.length = t ^ k ->
    Fam f t k (asg l) = asg (evL f t k l) 0
  | 0, _, _ => rfl
  | k + 1, l, hl => by
    rw [fam_peel]
    show _ = asg (evL f t k (layR f t (t ^ k) l)) 0
    rw [← fam_ev f t k (layR f t (t ^ k) l) (len_layR f t (t ^ k) l)]
    refine fam_congr f t k _ _ (fun j hj => ?_)
    rw [asg_layR f t (t ^ k) l j hj, tk_xsF t (j * t) l (by rw [hl]; exact ar3 j t (t ^ k) hj)]

end Found.Pnp2437

#print axioms Found.Pnp2437.lt_succ_cases
#print axioms Found.Pnp2437.list_ext
#print axioms Found.Pnp2437.len_vals
#print axioms Found.Pnp2437.asg_vals
#print axioms Found.Pnp2437.vals_eq2
#print axioms Found.Pnp2437.xsF_shift
#print axioms Found.Pnp2437.xsF_ext
#print axioms Found.Pnp2437.xsF_cons
#print axioms Found.Pnp2437.vals_xsF
#print axioms Found.Pnp2437.ar1
#print axioms Found.Pnp2437.fam_peel
#print axioms Found.Pnp2437.dp0
#print axioms Found.Pnp2437.dp_dp
#print axioms Found.Pnp2437.asg_dp
#print axioms Found.Pnp2437.len_dp
#print axioms Found.Pnp2437.tk_xsF0
#print axioms Found.Pnp2437.add_le_cancel
#print axioms Found.Pnp2437.tk_xsF
#print axioms Found.Pnp2437.len_layR
#print axioms Found.Pnp2437.ar2
#print axioms Found.Pnp2437.asg_layR
#print axioms Found.Pnp2437.ar3
#print axioms Found.Pnp2437.fam_ev
