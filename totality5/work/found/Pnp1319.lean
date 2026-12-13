/-
  T330 piece 1319. found/Pnp1319 -- decoded cells are a window register (route (a)-2, step (viii),
  PNP_MAP note 91 progress 44, part (c5): the window register of winCfg (Pnp746) is mkL f len for
  the cell function f. Skipping k stored cells and decoding n (Pnp1318) leaves
  rA (decL n (dropC k l)) acc on the register, and this is mkL (fun e => nthC l (k + e)) n ++ acc
  (dec_mkL). A window spanning two segments is loaded by two such runs, and mkL of n1 + n2 cells
  splits the same way (mkL_add), so two decodes give mkL of the joined cell function (dec2_mkL)).

  app_assoc', rA_nil, rA_snoc, decL_snoc, nthC_drop, rev_dec, mkLb_congr, dec_mkL, mkL_add, dec2_mkL.
    * dec_mkL, mkL_add, dec2_mkL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1318

namespace Found.Pnp1319

open Found.Pnp1294 (rA rA_rA app_nil2)
open Found.Pnp738 (oB mkL)
open Found.Pnp731 (nthC)
open Found.Pnp1318 (dropC decL)

theorem app_assoc' : forall (a b c : List Bool), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (List.cons x) (app_assoc' a b c)

/-- rA onto acc is rA onto [] followed by acc. -/
theorem rA_nil : forall (L acc : List Bool), rA L acc = rA L [] ++ acc
  | [], _ => rfl
  | z :: L, acc => by
    show rA L (z :: acc) = rA L [z] ++ acc
    rw [rA_nil L (z :: acc), rA_nil L [z], app_assoc']
    rfl

theorem rA_snoc : forall (L : List Bool) (z : Bool) (acc : List Bool), rA (L ++ [z]) acc = z :: rA L acc
  | [], _, _ => rfl
  | a :: L, z, acc => rA_snoc L z (a :: acc)

theorem decL_snoc : forall (n : Nat) (l : List (Option Bool)), decL (n + 1) l = decL n l ++ [oB (nthC l n)]
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | n + 1, [] => by
    show false :: decL (n + 1) [] = false :: decL n [] ++ _
    rw [decL_snoc n []]
    show false :: (decL n [] ++ [oB (nthC [] n)]) = false :: decL n [] ++ [oB none]
    cases n <;> rfl
  | n + 1, c :: l => by
    show oB c :: decL (n + 1) l = oB c :: decL n l ++ _
    rw [decL_snoc n l]
    rfl

theorem nthC_drop : forall (k : Nat) (l : List (Option Bool)) (e : Nat), nthC (dropC k l) e = nthC l (k + e)
  | 0, l, e => by rw [Nat.zero_add]; rfl
  | k + 1, [], e => by
    show nthC [] e = nthC [] (k + 1 + e)
    cases e <;> rfl
  | k + 1, _ :: l, e => by
    rw [Nat.add_right_comm k 1 e]
    exact nthC_drop k l e

theorem rev_dec (l : List (Option Bool)) : forall n : Nat, rA (decL n l) [] = mkL (fun e => nthC l e) n
  | 0 => rfl
  | n + 1 => by
    rw [decL_snoc, rA_snoc, rev_dec l n]
    rfl

theorem mkLb_congr : forall (f g : Nat -> Option Bool) (n : Nat), (forall e, e < n -> f e = g e) -> mkL f n = mkL g n
  | _, _, 0, _ => rfl
  | f, g, n + 1, h => by
    show oB (f n) :: mkL f n = oB (g n) :: mkL g n
    rw [h n (Nat.lt_succ_self n), mkLb_congr f g n (fun e he => h e (Nat.lt_succ_of_lt he))]

/-- k cells skipped and n decoded onto acc: the window register of those cells. -/
theorem dec_mkL (l : List (Option Bool)) (k n : Nat) (acc : List Bool) :
    rA (decL n (dropC k l)) acc = mkL (fun e => nthC l (k + e)) n ++ acc := by
  rw [rA_nil, rev_dec]
  exact congrArg (fun t => t ++ acc) (mkLb_congr _ _ n (fun e _ => nthC_drop k l e))

/-- mkL of n1 + n2 cells: the top n2 cells over the bottom n1. -/
theorem mkL_add (f : Nat -> Option Bool) (n1 : Nat) : forall n2 : Nat,
    mkL f (n1 + n2) = mkL (fun e => f (n1 + e)) n2 ++ mkL f n1
  | 0 => rfl
  | n2 + 1 => by
    show oB (f (n1 + n2)) :: mkL f (n1 + n2) = oB (f (n1 + n2)) :: mkL (fun e => f (n1 + e)) n2 ++ mkL f n1
    rw [mkL_add f n1 n2]
    rfl

/-- Two decodes give the window register of the joined cell function. -/
theorem dec2_mkL (f : Nat -> Option Bool) (l1 l2 : List (Option Bool)) (k1 k2 n1 n2 : Nat)
    (h1 : forall e, e < n1 -> f e = nthC l1 (k1 + e)) (h2 : forall e, e < n2 -> f (n1 + e) = nthC l2 (k2 + e)) :
    rA (decL n2 (dropC k2 l2)) (rA (decL n1 (dropC k1 l1)) []) = mkL f (n1 + n2) := by
  rw [dec_mkL, dec_mkL, mkL_add, app_nil2]
  rw [mkLb_congr _ _ n1 (fun e he => (h1 e he).symm), mkLb_congr _ _ n2 (fun e he => (h2 e he).symm)]

end Found.Pnp1319

#print axioms Found.Pnp1319.app_assoc'
#print axioms Found.Pnp1319.rA_nil
#print axioms Found.Pnp1319.rA_snoc
#print axioms Found.Pnp1319.decL_snoc
#print axioms Found.Pnp1319.nthC_drop
#print axioms Found.Pnp1319.rev_dec
#print axioms Found.Pnp1319.mkLb_congr
#print axioms Found.Pnp1319.dec_mkL
#print axioms Found.Pnp1319.mkL_add
#print axioms Found.Pnp1319.dec2_mkL
