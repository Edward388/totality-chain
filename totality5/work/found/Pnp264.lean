/-
  T330 piece 264. found/Pnp264 -- the capped power test (route V2b: material for the
  nondeterministic time hierarchy).

  The chain of the lazy diagonalization runs over inputs (c, 1^m, 1^n) and ends at the first n
  with 2^K <= n, where K is computed from (c, m). On the state enc (tr N) (tr d) the step dbS
  replaces d by min(N, d + d) (a take of tr (d + d)); K steps from d = 1 give min(N, 2^K). With
  N = n + 1 the selector pwB n K is tr 1 when n < 2^K and [] when 2^K <= n, and it is computed
  (CompF) whenever n and K are, with the trajectory bounded by the length of tr (n + 1).
    * stepN, dK, dK_a, dK_b, dK_le, iter_succ, dbS, dbS_val, iter_val, SD, cf_dbS, cf_pwI;
    * pwB, cf_pwB, pw_small, pw_big.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp263

namespace Found.Pnp264

open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF IsE fE sE fE_enc sE_enc cf_fst cf_drop cf_mono cf_comp cf_ext)
open Found.Owf222 (cf_nil)
open Found.Owf274 (cf_one cf_cons2 cf_app2)
open Found.Owf275 (cf_tk2)
open Found.Owf283 (cf_selS)
open Found.Owf282 (tk_trU)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp258 (tr_add)

theorem tkA : forall (a b : Nat), a <= b -> tk a (tr b) = tr a
  | 0, 0, _ => rfl
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => congrArg (List.cons true) (tkA a b (Nat.le_of_succ_le_succ h))

theorem tkB : forall (a b : Nat), b <= a -> tk a (tr b) = tr b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => congrArg (List.cons true) (tkB a b (Nat.le_of_succ_le_succ h))

theorem lt_or_le2 : forall (k m : Nat), k < m \/ m <= k
  | _, 0 => Or.inr (Nat.zero_le _)
  | 0, _ + 1 => Or.inl (Nat.succ_le_succ (Nat.zero_le _))
  | k + 1, m + 1 =>
    Or.elim (lt_or_le2 k m) (fun h => Or.inl (Nat.succ_le_succ h)) (fun h => Or.inr (Nat.succ_le_succ h))

/-- One capped doubling: min(N, d + d). -/
def stepN (N d : Nat) : Nat := (tk N (tr (d + d))).length

def dK (N : Nat) : Nat -> Nat
  | 0 => 1
  | K + 1 => stepN N (dK N K)

theorem dK_a : forall (N K : Nat), pow2 K <= N -> dK N K = pow2 K
  | _, 0, _ => rfl
  | N, K + 1, h => by
    have h1 : pow2 K <= N := Nat.le_trans (Nat.le_add_right _ _) h
    show (tk N (tr (dK N K + dK N K))).length = pow2 K + pow2 K
    rw [dK_a N K h1, tkB N (pow2 K + pow2 K) h, tr_len]

theorem dK_b : forall (N K : Nat), 1 <= N -> N <= pow2 K -> dK N K = N
  | _, 0, h1, h => Nat.le_antisymm h1 h
  | N, K + 1, h1, h =>
    match lt_or_le2 (pow2 K) N with
    | Or.inl hlt => by
      show (tk N (tr (dK N K + dK N K))).length = N
      rw [dK_a N K (Nat.le_of_lt hlt), tkA N (pow2 K + pow2 K) h, tr_len]
    | Or.inr hle => by
      show (tk N (tr (dK N K + dK N K))).length = N
      rw [dK_b N K h1 hle, tkA N (N + N) (Nat.le_add_right N N), tr_len]

theorem tk_le : forall (k : Nat) (l : List Bool), (tk k l).length <= k
  | 0, [] => Nat.le_refl 0
  | 0, _ :: _ => Nat.le_refl 0
  | _ + 1, [] => Nat.zero_le _
  | k + 1, _ :: l => Nat.succ_le_succ (tk_le k l)

theorem dK_le : forall (N K : Nat), 1 <= N -> dK N K <= N
  | _, 0, h1 => h1
  | N, _ + 1, _ => tk_le N _

theorem iter_succ (g : List Bool -> List Bool) : forall (K : Nat) (x : List Bool),
    iterL g K (g x) = g (iterL g K x)
  | 0, _ => rfl
  | K + 1, x => iter_succ g K (g x)

/-- The capped doubling step on states enc (tr N) (tr d). -/
def dbS (s : List Bool) : List Bool := enc (fE s) (tk (fE s).length (sE s ++ sE s))

theorem dbS_val (N d : Nat) : dbS (enc (tr N) (tr d)) = enc (tr N) (tr (stepN N d)) := by
  show enc (fE (enc (tr N) (tr d))) (tk (fE (enc (tr N) (tr d))).length
    (sE (enc (tr N) (tr d)) ++ sE (enc (tr N) (tr d)))) = _
  rw [fE_enc, sE_enc, tr_len, tr_add]
  exact congrArg (enc (tr N)) (tk_trU N (d + d))

theorem iter_val (N : Nat) : forall K : Nat, iterL dbS K (enc (tr N) (tr 1)) = enc (tr N) (tr (dK N K))
  | 0 => rfl
  | K + 1 => by
    show iterL dbS K (dbS (enc (tr N) (tr 1))) = _
    rw [iter_succ, iter_val N K, dbS_val]
    rfl

def SD (s : List Bool) : Prop := Exists fun N : Nat => Exists fun d : Nat => s = enc (tr N) (tr d)

theorem cf_dbS : CompF SD dbS := by
  have hE : forall s, SD s -> IsE s := fun s h =>
    match h with
    | Exists.intro N (Exists.intro d hs) => Exists.intro (tr N) (Exists.intro (tr d) hs)
  have cF : CompF SD fE := cf_mono IsE SD fE cf_fst hE
  have cS : CompF SD sE := cf_mono IsE SD sE cf_drop hE
  have cT : CompF SD (fun s => tk (fE s).length (sE s ++ sE s)) :=
    cf_tk2 SD fE (fun s => sE s ++ sE s) cF (cf_app2 SD sE sE cS cS) (fun s => (fE s).length)
      (fun s h => match h with
        | Exists.intro N (Exists.intro d hs) => by rw [hs, fE_enc, tr_len])
  exact cf_cons2 SD fE _ cF cT

section
variable (R : List Bool -> Prop) (nf Kf : List Bool -> Nat)
  (cN : CompF R (fun z => tr (nf z))) (cK : CompF R (fun z => tr (Kf z))) (B : PE)
  (hB : forall z, R z -> (nf z + 1) + (nf z + 1) + 2 + (nf z + 1) <= pe B z.length)

include cN in
theorem cf_n1 : CompF R (fun z => tr (nf z + 1)) :=
  cf_ext R _ _ (cf_app2 R _ _ cN (cf_one R)) (fun z _ => (tr_add (nf z) 1).symm)

include cN cK hB in
theorem cf_pwI : CompF R (fun z => iterL dbS (Kf z) (enc (tr (nf z + 1)) (tr 1))) :=
  Found.Owf229.cf_iterG R SD dbS (fun z => enc (tr (nf z + 1)) (tr 1)) (fun z => tr (Kf z)) Kf cf_dbS
    (cf_cons2 R _ _ (cf_n1 R nf cN) (cf_one R)) cK (fun _ _ => rfl) B
    (fun z hz i _ => by
      rw [iter_val]
      refine And.intro (Exists.intro _ (Exists.intro _ rfl)) ?_
      rw [Found.Owf140.enc_len, tr_len, tr_len]
      exact Nat.le_trans (Nat.add_le_add_left (dK_le (nf z + 1) i (Nat.succ_le_succ (Nat.zero_le _))) _)
        (hB z hz))

end

/-- tr 1 when n < 2^K, [] when 2^K <= n. -/
def pwB (n K : Nat) : List Bool := selE (tr 1) [] (n + 1) (dK (n + 1) K)

theorem cf_pwB (R : List Bool -> Prop) (nf Kf : List Bool -> Nat)
    (cN : CompF R (fun z => tr (nf z))) (cK : CompF R (fun z => tr (Kf z))) (B : PE)
    (hB : forall z, R z -> (nf z + 1) + (nf z + 1) + 2 + (nf z + 1) <= pe B z.length) :
    CompF R (fun z => pwB (nf z) (Kf z)) := by
  have cI := cf_pwI R nf Kf cN cK B hB
  have ck : CompF R (fun z => tr (dK (nf z + 1) (Kf z))) :=
    cf_ext R _ _ (cf_comp R IsE _ sE cI cf_drop (fun z _ => by
        rw [iter_val]; exact Exists.intro _ (Exists.intro _ rfl)))
      (fun z _ => by rw [iter_val, sE_enc])
  exact cf_selS R (fun _ => tr 1) (fun _ => []) (fun z => nf z + 1) (fun z => dK (nf z + 1) (Kf z))
    (cf_one R) (cf_nil R) (cf_n1 R nf cN) ck

theorem pw_small (n K : Nat) (h : n < pow2 K) : pwB n K = tr 1 := by
  show selE (tr 1) [] (n + 1) (dK (n + 1) K) = tr 1
  rw [dK_b (n + 1) K (Nat.succ_le_succ (Nat.zero_le n)) h]
  exact sel_le _ _ _ _ (Nat.le_refl _)

theorem pw_big (n K : Nat) (h : pow2 K <= n) : pwB n K = [] := by
  show selE (tr 1) [] (n + 1) (dK (n + 1) K) = []
  rw [dK_a (n + 1) K (Nat.le_trans h (Nat.le_succ n))]
  exact sel_gt _ _ _ _ (Nat.lt_succ_of_le h)

end Found.Pnp264

#print axioms Found.Pnp264.tkA
#print axioms Found.Pnp264.tkB
#print axioms Found.Pnp264.dK_a
#print axioms Found.Pnp264.dK_b
#print axioms Found.Pnp264.dK_le
#print axioms Found.Pnp264.iter_val
#print axioms Found.Pnp264.cf_dbS
#print axioms Found.Pnp264.cf_pwI
#print axioms Found.Pnp264.cf_pwB
#print axioms Found.Pnp264.pw_small
#print axioms Found.Pnp264.pw_big
#print axioms Found.Pnp264.lt_or_le2
#print axioms Found.Pnp264.tk_le
#print axioms Found.Pnp264.iter_succ
#print axioms Found.Pnp264.dbS_val
#print axioms Found.Pnp264.cf_n1
