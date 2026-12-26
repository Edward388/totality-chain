/-
  T330 piece 3180. found/Pnp3180 -- H67 route (i), MagU piece MU3c-28b-6r6: the domain hypothesis of the wider loop at
  loop states. hR_of0 is Pnp3168.hR_of for the wider domain: with the candidate-map context in CcP, every answer-map
  context in Cc2P, every query element in D00 and the candidate output lengths bounded, the loop state satisfies the
  list-map condition of cf_loopG0; the answer length condition is met by kb_le when pe Bh2 >= 18. hR_state discharges
  everything but the candidate output bound at a loop state whose seeds are seedL tr M with M <= |gs|, whose points have
  the padded length and whose candidates are empty or of the padded length (d00_state for the query elements).
    * len0_all, d00_state, hR_of0, hR_state.
  CIC dependence: none.
-/
import found.Pnp3178
import found.Pnp3170
namespace Found.Pnp3180
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp614 (cList)
open Found.Pnp1001 (RM)
open Found.Pnp3028 (CT)
open Found.Pnp3056 (KB)
open Found.Pnp3060 (inner inner_val)
open Found.Pnp3101 (candP2)
open Found.Pnp3108 (revL)
open Found.Pnp3112 (seedL)
open Found.Pnp3160 (ctxG selS)
open Found.Pnp3173 (LenT0)
open Found.Pnp3176 (D00 QF0 DG0)
open Found.Pnp3178 (d00_of Dat Cc2P CcP kb_le)
open Found.Pnp3170 (mem_seedL)

theorem len0_all (k : Nat) : forall ps : List (List Bool), (forall q, List.Mem q ps -> pow2 q.length = k) -> LenT0 k ps
  | [], _ => True.intro
  | q :: ps, h => ⟨Or.inr (h q (List.Mem.head ps)), len0_all k ps (fun q' hq => h q' (List.Mem.tail q hq))⟩

/-- **every query element of a loop state with empty or padded candidate lies in D00.** -/
theorem d00_state (yst : Ty.D (CT (.list (.list .bool)))) (ps : List (List Bool)) (hy : yst.2 = revL ps)
    (T : List Bool) (n L l hh M : Nat) (gs : List (List Bool)) (rest : List Bool)
    (hMg : M <= gs.length) (hsel : forall m, m < gs.length -> Exists fun ws : List (List Bool) => selS gs m = cList (fun x => x) ws)
    (hps : forall q, List.Mem q ps -> pow2 q.length = T.length)
    (y' x : List Bool) (hy' : y'.length = 0 \/ pow2 y'.length = T.length) (hx : List.Mem x (seedL tr M)) :
    D00 (enc (enc (enc (cV (vc (CT (.list (.list .bool))) yst)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))))) y')
      (enc x [])) := by
  have ⟨m, hm, e⟩ := mem_seedL M x hx
  rw [e]
  have hmg : m < gs.length := Nat.lt_of_lt_of_le hm hMg
  have ⟨ws, hs⟩ := hsel m hmg
  exact d00_of yst ps hy T y' m n L l hh gs rest ws hmg hs
    (Found.Pnp3174.len0_app T.length ps y' (len0_all T.length ps hps) hy')

/-- **the list-map condition of the wider loop from its parts.** -/
theorem hR_of0 (Pt : List Bool -> List Bool) (Bh Bh2 : PE) (hB2 : forall k, 18 <= pe Bh2 k)
    (xs ys : List (List Bool)) (c0 : List Bool) (hc : CcP (enc (cList (fun x => x) xs) c0))
    (hc2 : forall y, y ∈ ys -> Cc2P (enc c0 y))
    (hd : forall y, y ∈ ys -> forall x, x ∈ xs -> D00 (enc (enc c0 y) (enc x [])))
    (hl : forall y, y ∈ ys -> (candP2 QF0 Pt (enc (enc (cList (fun x => x) xs) c0) (enc y []))).length <=
      pe Bh (enc (enc (cList (fun x => x) xs) c0) (enc (cList (fun x => x) ys) [])).length) :
    RM (fun w => DG0 Cc2P Bh2 (inner w)) CcP (candP2 QF0 Pt) Bh
      (enc (enc (cList (fun x => x) xs) c0) (enc (cList (fun x => x) ys) [])) :=
  ⟨enc (cList (fun x => x) xs) c0, ys, rfl, hc, fun y hy => by
    show DG0 Cc2P Bh2 (inner (enc (enc (cList (fun x => x) xs) c0) (enc y [])))
    rw [inner_val]
    exact ⟨enc c0 y, xs, rfl, hc2 y hy, hd y hy, fun _ _ => Nat.le_trans (kb_le _) (hB2 _)⟩, hl⟩

/-- **the list-map condition at a loop state.** -/
theorem hR_state (yst : Ty.D (CT (.list (.list .bool)))) (ps : List (List Bool)) (hy : yst.2 = revL ps)
    (T : List Bool) (n L l hh M : Nat) (gs : List (List Bool)) (rest : List Bool)
    (hMg : M <= gs.length) (hg0 : 0 < gs.length)
    (hsel : forall m, m < gs.length -> Exists fun ws : List (List Bool) => selS gs m = cList (fun x => x) ws)
    (hps : forall q, List.Mem q ps -> pow2 q.length = T.length)
    (ys : List (List Bool)) (hys : forall y, y ∈ ys -> y.length = 0 \/ pow2 y.length = T.length)
    (Pt : List Bool -> List Bool) (Bh Bh2 : PE) (hB2 : forall k, 18 <= pe Bh2 k)
    (hl : forall y, y ∈ ys -> (candP2 QF0 Pt (enc (enc (cList (fun x => x) (seedL tr M))
      (enc (cV (vc (CT (.list (.list .bool))) yst)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest))))))) (enc y []))).length <=
      pe Bh (enc (enc (cList (fun x => x) (seedL tr M))
        (enc (cV (vc (CT (.list (.list .bool))) yst)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))))))
        (enc (cList (fun x => x) ys) [])).length) :
    RM (fun w => DG0 Cc2P Bh2 (inner w)) CcP (candP2 QF0 Pt) Bh
      (enc (enc (cList (fun x => x) (seedL tr M))
        (enc (cV (vc (CT (.list (.list .bool))) yst)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))))))
        (enc (cList (fun x => x) ys) [])) := by
  have hD : Dat (enc (cV (vc (CT (.list (.list .bool))) yst)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest))))))
      T ps gs := ⟨yst, n, L, l, hh, rest, rfl, hy, len0_all T.length ps hps, hg0, hsel⟩
  refine hR_of0 Pt Bh Bh2 hB2 (seedL tr M) ys _ ⟨_, seedL tr M, T, ps, gs, rfl, hD, fun x hx => ?_⟩
    (fun y hy' => ⟨_, y, T, ps, gs, rfl, hD, hys y hy'⟩)
    (fun y hy' x hx => d00_state yst ps hy T n L l hh M gs rest hMg hsel hps y x (hys y hy') hx) hl
  have ⟨m, hm, e⟩ := mem_seedL M x hx
  exact ⟨m, Nat.lt_of_lt_of_le hm hMg, e⟩

end Found.Pnp3180

#print axioms Found.Pnp3180.len0_all
#print axioms Found.Pnp3180.d00_state
#print axioms Found.Pnp3180.hR_of0
#print axioms Found.Pnp3180.hR_state
