/-
  T330 piece 2842. found/Pnp2842 -- H67 path (i), piece K6f-23f6e6: the deciding circuit with the size of the whole
  circuit.
  decide_allS (Pnp2831) bounded the rounds; here the size bounds of decide_pp (Pnp2820) for the PrefL circuits Ch, Cd
  and the evaluator circuit Ce are rewritten with the lengths of the context (Pnp2834.ctx_len), the point questions
  (Pnp2836.len_ptE, len_srC) and the final query (Pnp2840.final_len), and put into full_le (Pnp2841). So the P/poly
  exponents e (HitL), eP (PrefL), eB (evB) are chosen first, and then one circuit, chosen before the table, outputs 1
  on yes-tables and 0 on no-tables and has size at most an explicit expression in n, L, t0, M, kk, hh, |ys|, QB, SC
  and pe eP, pe eB at lengths pLen n L (qlen n t0), pLen n L (qlen n (t0+1)), 2(n+1) + L + 2 (decide_allF). The P/poly
  families are hypotheses of the theorem only.
    * decide_allF.
  CIC dependence: none.
-/
import found.Pnp2841
namespace Found.Pnp2842
set_option autoImplicit false
open Found.Pnp8 (InL allBits)
open Found.Pnp9 (pow2)
open Found.Pnp679 (rdW)
open Found.Owf1 (count beqL)
open Found.Owf8 (sumL)
open Found.Pnp2591 (wcnt)
open Found.Pnp2512 (NG runN WFC)
open Found.Pnp2600 (votes)
open Found.Pnp2603 (GoodR)
open Found.Pnp2607 (filt rightAll)
open Found.Pnp2641 (Ec good_round)
open Found.Pnp2644 (hitZ thr_word)
open Found.Pnp2646 (cntB)
open Found.Pnp2654 (dumL counter_bounds)
open Found.Pnp2655 (DomW pairsW)
open Found.Pnp2658 (seeds_fn round_stepB)
open Found.Pnp2660 (small_of)
open Found.Pnp2662 (len_iterP len_fill rightAll_of mem_filt)
open Found.Pnp2640 (fill)
open Found.Pnp2663 (SxG)
open Found.Pnp2665 (CdW RW)
open Found.Pnp2806 (QP qbL)
open Found.Pnp2807 (CdB)
open Found.Pnp2641 (Ec)
open Found.Pnp2644 (hitZ)
open Found.Pnp2655 (pairsW)
open Found.Pnp2753 (selG)
open Found.Pnp2806 (qbL)
open Found.Pnp679 (Circ InPpoly)
open Found.Pnp2676 (HitL)

/-- **One circuit decides the gap, and the whole circuit is small.** -/
theorem decide_allF (hHit : InPpoly HitL) (hPf : InPpoly Found.Pnp2761.PrefL) (hBf : InPpoly Found.Pnp2629.evB) :
    Exists fun e : Found.Pnp3.PE => Exists fun eP : Found.Pnp3.PE => Exists fun eB : Found.Pnp3.PE => forall (n k h E s0 L : Nat) (y1 : List Bool) (ys : List (List Bool)) (_ : forall y, List.Mem y (y1 :: ys) -> y.length = n + 1)
    (_ : k + 1 = (h + 1) + (h + 1)) (_ : (y1 :: ys).length * 2 ^ k < (E + 1) ^ (h + 1))
    (l c M kk hh t0 : Nat) (_ : 1 ≤ c) (_ : kk + 1 = hh + hh) (_ : (qbL (pairsW (y1 :: ys) t0)).length * 2 ^ kk < pow2 c ^ hh)
    (_ : ((2 ^ L) ^ l + 1) * pow2 c ≤ pow2 M)
    (_ : 2 * (pow2 c * pow2 c * 2) * E ^ l ≤ (E + 1) ^ l) (y0 d : List Bool)
    (_ : (2 ^ L) ^ l ≤ 2 ^ t0) (_ : 2 * (pow2 c * pow2 c * 2) + 1 ≤ 2 ^ l)
    (_ : y0.length = n + 1) (_ : (2 * s0 + 1) * (n + 1 + s0) ≤ L) 
    (base : Nat) (C0 : Circ) (_ : d.length = n + 1)
    (QB SC : Nat) (_ : 1 ≤ SC)
    (_ : forall m qd, m < M -> qd < (Found.Pnp2823.qlenF (n + 1) t0 + 1) -> Found.Pnp3.pe e (Found.Pnp2677.hInLen l L n m qd (l * L + 1) (m * (l * L + 1)) m) + 1 ≤ SC)
    (_ : forall m w, m < M -> w ≤ t0 -> Found.Pnp2677.hInLen l L n m (Found.Pnp2684.qlen n w) (l * L + 1) (m * (l * L + 1)) m ≤ QB),
    Exists fun Cf : Nat -> Nat -> Prod Circ Nat => Exists fun g : Nat -> List (List Bool) =>
    Exists fun Ch : Circ => Exists fun o : Nat => Exists fun Ce : Circ => Exists fun oe : Nat =>
    Exists fun Cd : Circ => Exists fun od : Nat =>
      (forall (f : List Bool -> Bool) (x : Nat -> Bool) (y0' : List Bool),
        (forall z : List Bool, z.length = n + 1 -> x (base + Found.Pnp2694.idx z) = f z) -> y0'.length = n + 1 ->
        forall (s0' : Nat), (2 * s0' + 1) * (n + 1 + s0') ≤ L -> forall (V : Prod (List Found.Pnp2512.NG) Nat), GoodR (n + 1) s0' V ->
        (forall y : List Bool, y.length = n + 1 -> votes y V = f y) ->
        Found.Pnp2820.outD n L l (fun _ => false) Cf base g hh M y1 ys t0 C0 d Ch o Ce oe Cd od x = true) /\
      (forall (f : List Bool -> Bool), (forall (C : List NG) (o : Nat), WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length ≤ 3 + k * L + 3 * (h + 1) * k ->
        Exists fun y => List.Mem y (y1 :: ys) /\ rdW (runN y C) o ≠ f y) -> (forall V, GoodR (n + 1) L V -> Exists fun y => List.Mem y (y1 :: ys) /\ votes y V ≠ f y) ->
        forall (x : Nat -> Bool), (forall z : List Bool, z.length = n + 1 -> x (base + Found.Pnp2694.idx z) = f z) ->
        Found.Pnp2820.outD n L l (fun _ => false) Cf base g hh M y1 ys t0 C0 d Ch o Ce oe Cd od x = false) /\
      Found.Pnp679.sizeC (Found.Pnp2797.fullR n L base (Found.Pnp2743.iterC n L l (fun _ => false) Cf base g hh M y1 ys t0 C0 []).1 (Found.Pnp2743.iterC n L l (fun _ => false) Cf base g hh M y1 ys t0 C0 []).2 (y1 :: ys) d Ch o Ce oe Cd) ≤
      (Found.Pnp679.sizeC C0 + t0 * ((ys.length + 1) * (n + 2 + (M * (kk * (QB + 1 + SC) + (kk + 1) * (3 * (hh + 1))) +
          (M + 1) * (3 * (M + 1)))) + ys.length * (3 * M + 1 + (4 * (M + 1) + 4 * (n + 1))) + (n + 1) + 3 * 2 ^ (n + 1)) +
        L * (Found.Pnp2763.pLen n L (Found.Pnp2684.qlen n t0) + 1 + Found.Pnp3.pe eP (Found.Pnp2763.pLen n L (Found.Pnp2684.qlen n t0)) + 1) +
        (y1 :: ys).length * ((n + 1) + (n + 1) + (L + 2) + 1 + Found.Pnp3.pe eB ((n + 1) + (n + 1) + (L + 2)) + 4)) +
      (((y1 :: ys).length * (n + 1) + (n + 1)) + (3 * (y1 :: ys).length + 1)) +
      (Found.Pnp2763.pLen n L (Found.Pnp2684.qlen n (t0 + 1)) + 1) + Found.Pnp3.pe eP (Found.Pnp2763.pLen n L (Found.Pnp2684.qlen n (t0 + 1)))
 :=
  match Found.Pnp2814.cf_fun hHit with
  | ⟨e, hcf⟩ =>
    match hPf with
    | ⟨eP, hP'⟩ =>
      match hBf with
      | ⟨eB, hB'⟩ => ⟨e, eP, eB, fun n k h E s0 L y1 ys hpts hkh hN l c M kk hh t0 hc hkk hNN hM hb y0 d hRl hl hy0 hL base C0 hd QB SC h1 hSC hQB =>
    match hcf n L l M (Found.Pnp2823.qlenF (n + 1) t0 + 1) with
    | ⟨Cf0, hCf⟩ =>
      match Found.Pnp2829.gap_noUAL n k h E s0 L (y1 :: ys) hpts hkh hN l c M kk hh t0 hc hkk hNN hM hb y0 d hRl hl hy0 hL with
      | ⟨g, hTb, hT, hg⟩ =>
            match Found.Pnp2820.decide_pp n L l (fun _ => false) (fun m qd => Found.Pnp2822.fixO (Found.Pnp2830.clipC Cf0 M (Found.Pnp2823.qlenF (n + 1) t0 + 1) m qd)) base g hh M y1 ys t0 C0 d
                eP eB hP' hB' hT hpts hd with
            | ⟨Ch, o, Ce, oe, Cd, od, hsH, hsE, hsD, hyes, hnoD⟩ =>
              ⟨(fun m qd => Found.Pnp2822.fixO (Found.Pnp2830.clipC Cf0 M (Found.Pnp2823.qlenF (n + 1) t0 + 1) m qd)), g, Ch, o, Ce, oe, Cd, od,
                fun f x y0' hx hy0' s0' hL' V hV hf =>
                  hyes f (Found.Pnp2823.cf_hC e n L l M t0 (Found.Pnp2830.clipC Cf0 M (Found.Pnp2823.qlenF (n + 1) t0 + 1)) (Found.Pnp2830.clipC_csp e n L l M _ Cf0 hCf) f)
                    (fun _ _ _ _ _ m _ => Found.Pnp2823.cf_ho (Found.Pnp2830.clipC Cf0 M (Found.Pnp2823.qlenF (n + 1) t0 + 1)) m _)
                    x y0' hx hy0' s0' hL' V hV hf,
                fun f hno hno2 x hx =>
                  hnoD f (Found.Pnp2823.cf_hC e n L l M t0 (Found.Pnp2830.clipC Cf0 M (Found.Pnp2823.qlenF (n + 1) t0 + 1)) (Found.Pnp2830.clipC_csp e n L l M _ Cf0 hCf) f)
                    (fun _ _ _ _ _ m _ => Found.Pnp2823.cf_ho (Found.Pnp2830.clipC Cf0 M (Found.Pnp2823.qlenF (n + 1) t0 + 1)) m _)
                    x c y0 hx (hg f hno hno2),
                by
                  have recs := Found.Pnp2834.iter_recs n L l (fun _ => false) (fun m qd => Found.Pnp2822.fixO (Found.Pnp2830.clipC Cf0 M (Found.Pnp2823.qlenF (n + 1) t0 + 1) m qd)) base g hh M y1 ys t0 C0 [] (fun _ h => nomatch h)
                  have hlen : (Found.Pnp2743.iterC n L l (fun _ => false) (fun m qd => Found.Pnp2822.fixO (Found.Pnp2830.clipC Cf0 M (Found.Pnp2823.qlenF (n + 1) t0 + 1) m qd)) base g hh M y1 ys t0 C0 []).2.length = t0 := recs.1.trans (Nat.zero_add t0)
                  have hz : ([] : List Nat).length + L = L := Nat.zero_add L
                  have hH := hsH
                  rw [Found.Pnp2834.ctx_len] at hH
                  have hE := hsE
                  rw [Found.Pnp2836.len_ptE, Found.Pnp2836.len_srC, hz, hpts y1 (.head _)] at hE
                  have hD := hsD
                  unfold Found.Pnp2820.Eof at hD
                  rw [Found.Pnp2840.final_len n L base _ _ recs.2 (y1 :: ys) d hd hpts Ch o Ce oe, hlen] at hD
                  exact Found.Pnp2841.full_le n L base t0 _ _ recs.2 hlen (y1 :: ys) d hd hpts Ch o Ce oe Cd _ _ _ _
                    (Found.Pnp2830.rounds_sizeF e n L l M (Found.Pnp2823.qlenF (n + 1) t0 + 1) t0 hh base (fun _ => false) g Cf0 hCf hT y1 ys hpts kk QB SC h1 hSC hTb hQB C0)
                    hH hE hD⟩⟩

end Found.Pnp2842

#print axioms Found.Pnp2842.decide_allF
