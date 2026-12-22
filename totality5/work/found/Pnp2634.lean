/-
  T330 piece 2634. found/Pnp2634 -- H67 path (i), piece K5a: the Gap-MCSP decision on a point set, with its size.
  For a point set ys of inputs of length n + 1, the short instance is smIn L (pairsOf f ys), of length
  2L + 2|ys| + 4 + |ys| (4(n+1) + 8) (len_inst). On it SMg separates the two sides of the gap (gap_dec):
  (yes) a gate list C with output wire o, right on f at every point of ys and with |1^o 0 encG C| <= L, makes SMg true;
  (no) if every well-formed circuit of size s on n + 1 inputs is wrong on f at some point of ys (good ys) and
  L + 3 <= s, SMg is false. The selection of a good ys is the remaining step (Lemma 17 of OPS, Pnp2607 shrink).
    * len_pchain, pairs_len, len_inst, sm_false, mem_pairs_inv, gap_dec.
  CIC dependence: none.
-/
import found.Pnp2632
namespace Found.Pnp2634
set_option autoImplicit false
open Found.Pnp2512 (NG WFC runN)
open Found.Pnp679 (rdW)
open Found.Pnp2600 (votes)
open Found.Pnp2603 (GoodR)
open Found.Pnp2630 (SMg smIn sm_gates sm_of_ev)
open Found.Pnp2632 (pairsOf len_pairsOf mem_pairsOf)

theorem len_pchain (n : Nat) : forall ps : List (Prod (List Bool) Bool), (forall p, List.Mem p ps -> p.1.length = n) ->
    (Found.Pnp2629.pchain ps).length = ps.length * (4 * n + 8)
  | [], _ => (Nat.zero_mul _).symm
  | p :: ps, h => by
    show (Found.Pnp4.enc (Found.Pnp4.enc p.1 [p.2]) (Found.Pnp2629.pchain ps)).length = (ps.length + 1) * (4 * n + 8)
    rw [Found.Owf140.enc_len, Found.Owf140.enc_len, len_pchain n ps (fun q hq => h q (.tail _ hq)), h p (.head _)]
    show n + n + 2 + 1 + (n + n + 2 + 1) + 2 + ps.length * (4 * n + 8) = (ps.length + 1) * (4 * n + 8)
    lib_nat

theorem pairs_len (f : List Bool -> Bool) (n : Nat) : forall ys : List (List Bool), (forall y, List.Mem y ys -> y.length = n) ->
    forall p, List.Mem p (pairsOf f ys) -> p.1.length = n
  | _ :: _, h, _, .head _ => h _ (.head _)
  | _ :: ys, h, p, .tail _ hp => pairs_len f n ys (fun y hy => h y (.tail _ hy)) p hp

/-- **Size of the short instance.** -/
theorem len_inst (f : List Bool -> Bool) (n L : Nat) (ys : List (List Bool)) (h : forall y, List.Mem y ys -> y.length = n + 1) :
    (smIn L (pairsOf f ys)).length = L + L + 2 + (ys.length + ys.length + 2 + ys.length * (4 * (n + 1) + 8)) := by
  show (Found.Pnp4.enc (Found.Pnp23.tr L) (Found.Pnp4.enc (Found.Pnp23.tr (pairsOf f ys).length)
    (Found.Pnp2629.pchain (pairsOf f ys)))).length = _
  rw [Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf147.tr_len, Found.Owf147.tr_len, len_pairsOf,
    len_pchain (n + 1) _ (pairs_len f (n + 1) ys h), len_pairsOf]

/-- **On a good point set SMg is false.** -/
theorem sm_false (n s L : Nat) (f : List Bool -> Bool) (ys : List (List Bool))
    (hys : forall y, List.Mem y ys -> y.length = n + 1)
    (hg : forall V, GoodR (n + 1) s V -> Exists fun y => List.Mem y ys /\ votes y V ≠ f y) (hL : L + 3 ≤ s) :
    SMg (smIn L (pairsOf f ys)) = false := by
  cases hs : SMg (smIn L (pairsOf f ys)) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨w, hwl, hok⟩ := sm_gates L _ hs
    let C := Found.Pnp2623.gl L (Found.Pnp238.readUn w).2
    obtain ⟨C', o', hwf, ho', hlen, hsame⟩ := Found.Pnp2627.wfc_fix (n + 1) (Nat.succ_pos n) C (Found.Pnp238.readUn w).1
    have hCl : C'.length ≤ s := by rw [hlen, Found.Pnp2623.len_gl]; exact hL
    obtain ⟨y, hy, hne⟩ := hg (C', o') ⟨hwf, ho', hCl⟩
    apply hne
    show rdW (runN y C') o' = f y
    rw [hsame y (hys y hy)]
    exact hok (y, f y) (mem_pairsOf f ys y hy)

theorem mem_pairs_inv (f : List Bool -> Bool) : forall (ys : List (List Bool)) (p : Prod (List Bool) Bool),
    List.Mem p (pairsOf f ys) -> Exists fun y => List.Mem y ys /\ p = (y, f y)
  | _ :: _, _, .head _ => ⟨_, .head _, rfl⟩
  | _ :: ys, p, .tail _ hp => by
    obtain ⟨y, hy, e⟩ := mem_pairs_inv f ys p hp
    exact ⟨y, .tail _ hy, e⟩

/-- **The gap decision on a point set.** -/
theorem gap_dec (n s L : Nat) (f : List Bool -> Bool) (ys : List (List Bool))
    (hys : forall y, List.Mem y ys -> y.length = n + 1) :
    (forall (C : List NG) (o : Nat), o < n + 1 + C.length -> (Found.Pnp238.unC o ++ Found.Pnp2624.encG C).length ≤ L ->
      (forall y, List.Mem y ys -> rdW (runN y C) o = f y) -> SMg (smIn L (pairsOf f ys)) = true) /\
    ((forall V, GoodR (n + 1) s V -> Exists fun y => List.Mem y ys /\ votes y V ≠ f y) -> L + 3 ≤ s ->
      SMg (smIn L (pairsOf f ys)) = false) :=
  ⟨fun C o ho hL hok => sm_of_ev (n + 1) L o C _ (pairs_len f (n + 1) ys hys)
      (fun p hp => by
        obtain ⟨y, hy, e⟩ := mem_pairs_inv f ys p hp
        rw [e]; exact hok y hy) ho hL,
   fun hg hL => sm_false n s L f ys hys hg hL⟩

end Found.Pnp2634

#print axioms Found.Pnp2634.len_pchain
#print axioms Found.Pnp2634.pairs_len
#print axioms Found.Pnp2634.len_inst
#print axioms Found.Pnp2634.sm_false
#print axioms Found.Pnp2634.mem_pairs_inv
#print axioms Found.Pnp2634.gap_dec
