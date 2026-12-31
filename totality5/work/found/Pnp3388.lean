/-
  T330 piece 3388. found/Pnp3388 -- chain 3, step 18t-11h-20q: time, kind and wire-count bounds of compiled slots.
  Every slot of the relative compiler compRF f has time at most T f = (R + 1) dpA f + |ps| + 1, a gate kind whose numbers
  are at most G when every certificate entry (p, e) of the formula has p + 1 <= G and e <= G, and at most K wires when K
  is at least the fan-in fanA f of window 4 and the length of every certificate (slotsQ). Together with the wire indices
  of Pnp3380 this gives the hypotheses of slots_le of Pnp3383 for the whole slot list (slots_code).
    * idx_le, allQ, len_pwR, tm_le, tm_main, allW_mem, allQ_app, allQ_mono, allQ_sh, allQ_pieces, wires_len, CertB, CertBL, slotsQ, slotsQL, allQ_mem,
      allS_mem, slots_code.
  CIC dependence: none.
-/
import found.Pnp3383
import lib.acc.AccToLCShape
namespace Found.Pnp3388
set_option autoImplicit false
open Found.Pnp815 (AF AFL dpA dpL szA)
open Found.Pnp3332 (WR SR shW shS compRF compRL piecesR pwiresR)
open Found.Pnp2467 (len_app)
open Found.Pnp3380 (allW allS WB npl)
open Found.Pnp3383 (GKle)
open LibAccToLC (VarsOK VarsOKL)
open LibAccPrimeList (ModsOK ModsOKL idxOf)
open LibAccToLCShape (lenL fanA fanL)

theorem idx_le (a : Nat) : forall ps : List Nat, idxOf a ps <= ps.length
  | [] => Nat.le_refl 0
  | b :: l => by
    show (match Nat.beq a b with | true => 0 | false => idxOf a l + 1) <= l.length + 1
    cases Nat.beq a b with
    | true => exact Nat.zero_le _
    | false => exact Nat.succ_le_succ (idx_le a l)

/-- every slot has time at most T, kind bounded by G and at most K wires. -/
def allQ (T G K : Nat) : List SR -> Prop
  | [] => True
  | s :: ss => (s.1 <= T /\ GKle G s.2.1 /\ s.2.2.length <= K) /\ allQ T G K ss

theorem allQ_app (T G K : Nat) : forall a b : List SR, allQ T G K a -> allQ T G K b -> allQ T G K (a ++ b)
  | [], _, _, hb => hb
  | _ :: a, b, ha, hb => ⟨ha.1, allQ_app T G K a b ha.2 hb⟩

theorem allQ_mono (T T' G K : Nat) (hT : T <= T') : forall a : List SR, allQ T G K a -> allQ T' G K a
  | [], _ => True.intro
  | _ :: a, h => ⟨⟨Nat.le_trans h.1.1 hT, h.1.2⟩, allQ_mono T T' G K hT a h.2⟩

theorem allQ_sh (T G K j : Nat) : forall a : List SR, allQ T G K a -> allQ T G K (a.map (shS j))
  | [], _ => True.intro
  | s :: a, h => ⟨⟨h.1.1, h.1.2.1, Nat.le_trans (Nat.le_of_eq (Found.Pnp3088.map_len (shW j) s.2.2)) h.1.2.2⟩,
      allQ_sh T G K j a h.2⟩

section
variable (R : Nat) (ps : List Nat) (fac : Nat -> List (Nat × Nat))

theorem allQ_pieces (T G K d : Nat) (ws : List WR) (hT : (R + 1) * d + ps.length + 1 <= T) (hw : ws.length <= K) :
    forall ks : List (Nat × Nat), (forall ke, List.Mem ke ks -> ke.1 + 1 <= G /\ ke.2 <= G) ->
      allQ T G K (piecesR R ps (d + 1) ws ks)
  | [], _ => True.intro
  | ke :: ks, hk => by
    refine ⟨⟨?_, hk ke (List.Mem.head _), hw⟩, allQ_pieces T G K d ws hT hw ks (fun k hm => hk k (List.Mem.tail _ hm))⟩
    show (R + 1) * (d + 1 - 1) + idxOf ke.1 ps + 1 <= T
    exact Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add_left (idx_le ke.1 ps) _)) hT

theorem len_pwR : forall (s c : Nat), (pwiresR s c).length = c
  | _, 0 => rfl
  | s, c + 1 => congrArg Nat.succ (len_pwR (s + 1) c)

mutual
theorem wires_len : forall l : AFL, (compRL R ps fac l).2.length = lenL l
  | .nil => rfl
  | .cons f l => by
    show ((compRL R ps fac l).2.map (shW (compRF R ps fac f).1.length)).length + 1 = lenL l + 1
    rw [Found.Pnp3088.map_len, wires_len l]
end

/-- the certificate entries are bounded by G and their number by K. -/
def CertB (G K : Nat) (m : Nat) : Prop := (fac m).length <= K /\ forall ke, List.Mem ke (fac m) -> ke.1 + 1 <= G /\ ke.2 <= G

theorem tm_le (d d' : Nat) (h : d <= d') : (R + 1) * d + ps.length + 1 <= (R + 1) * d' + ps.length + 1 :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _) _

theorem tm_main (d : Nat) : (R + 1) * (d + 1) <= (R + 1) * (d + 1) + ps.length + 1 :=
  Nat.le_trans (Nat.le_add_right _ ps.length) (Nat.le_succ _)

mutual
/-- **time, kind and wire count of every slot.** -/
theorem slotsQ (G K : Nat) : forall f : AF, fanA f <= K -> ModsOK (CertB fac G K) f ->
    allQ ((R + 1) * dpA f + ps.length + 1) G K (compRF R ps fac f).1
  | .var _, _, _ => True.intro
  | .neg f, hf, hc => slotsQ G K f hf hc
  | .andG l, hf, hc => by
    show allQ _ G K ((compRL R ps fac l).1 ++ _)
    exact allQ_app _ G K _ _ (allQ_mono _ _ G K (tm_le R ps _ _ (Nat.le_succ _)) _
      (slotsQL G K l (Nat.le_trans (LibAccToLC.max_le_r _ _) hf) hc))
      ⟨⟨tm_main R ps _, True.intro, Nat.le_trans (Nat.le_of_eq (wires_len R ps fac l)) (Nat.le_trans (LibAccToLC.max_le_l _ _) hf)⟩,
        True.intro⟩
  | .orG l, hf, hc => by
    show allQ _ G K ((compRL R ps fac l).1 ++ _)
    exact allQ_app _ G K _ _ (allQ_mono _ _ G K (tm_le R ps _ _ (Nat.le_succ _)) _
      (slotsQL G K l (Nat.le_trans (LibAccToLC.max_le_r _ _) hf) hc))
      ⟨⟨tm_main R ps _, True.intro, Nat.le_trans (Nat.le_of_eq (wires_len R ps fac l)) (Nat.le_trans (LibAccToLC.max_le_l _ _) hf)⟩,
        True.intro⟩
  | .modG m l, hf, hc => by
    show allQ _ G K ((compRL R ps fac l).1 ++ (piecesR R ps (dpL l + 1) (compRL R ps fac l).2 (fac m) ++
      [(LibAccToLC.tMain R (dpL l + 1), (LibAccLayerC.GK.orK, pwiresR (compRL R ps fac l).1.length (LibAccToLC.nPieces (fac m))))]))
    have hw : (compRL R ps fac l).2.length <= K :=
      Nat.le_trans (Nat.le_of_eq (wires_len R ps fac l)) (Nat.le_trans (LibAccToLC.max_le_l _ _) hf)
    refine allQ_app _ G K _ _ (allQ_mono _ _ G K (tm_le R ps _ _ (Nat.le_succ _)) _
      (slotsQL G K l (Nat.le_trans (LibAccToLC.max_le_r _ _) hf) hc.2))
      (allQ_app _ G K _ _ (allQ_pieces R ps _ G K (dpL l) _ (tm_le R ps _ _ (Nat.le_succ _)) hw _ hc.1.2)
        ⟨⟨tm_main R ps _, True.intro, ?_⟩, True.intro⟩)
    show (pwiresR (compRL R ps fac l).1.length (LibAccToLC.nPieces (fac m))).length <= K
    rw [len_pwR, npl]
    exact hc.1.1
theorem slotsQL (G K : Nat) : forall l : AFL, fanL l <= K -> ModsOKL (CertB fac G K) l ->
    allQ ((R + 1) * dpL l + ps.length + 1) G K (compRL R ps fac l).1
  | .nil, _, _ => True.intro
  | .cons f l, hf, hc => by
    show allQ _ G K ((compRF R ps fac f).1 ++ (compRL R ps fac l).1.map (shS (compRF R ps fac f).1.length))
    exact allQ_app _ G K _ _
      (allQ_mono _ _ G K (tm_le R ps _ _ (LibAccToLC.max_le_l _ _)) _ (slotsQ G K f (Nat.le_trans (LibAccToLC.max_le_l _ _) hf) hc.1))
      (allQ_sh _ G K _ _ (allQ_mono _ _ G K (tm_le R ps _ _ (LibAccToLC.max_le_r _ _)) _
        (slotsQL G K l (Nat.le_trans (LibAccToLC.max_le_r _ _) hf) hc.2)))
end
end

theorem allQ_mem (T G K : Nat) : forall a : List SR, allQ T G K a -> forall s, List.Mem s a ->
    s.1 <= T /\ GKle G s.2.1 /\ s.2.2.length <= K
  | [], _, _, h => by cases h
  | _ :: a, h, s, hm => by
    cases hm with
    | head => exact h.1
    | tail _ h' => exact allQ_mem T G K a h.2 s h'

theorem allW_mem (n k : Nat) : forall ws : List WR, allW n k ws -> forall w, List.Mem w ws -> w.1.1 <= k + n
  | [], _, _, h => by cases h
  | w :: ws, h, v, hm => by
    cases hm with
    | head =>
      have hb := h.1
      cases w with
      | mk a r =>
        cases r with
        | true => exact Nat.le_trans (Nat.le_of_lt hb) (Nat.le_add_right _ _)
        | false => exact Nat.le_trans (Nat.le_of_lt hb) (Nat.le_add_left _ _)
    | tail _ h' => exact allW_mem n k ws h.2 v h'

theorem allS_mem (n k : Nat) : forall a : List SR, allS n k a -> forall s, List.Mem s a ->
    forall w, List.Mem w s.2.2 -> w.1.1 <= k + n
  | [], _, _, h => by cases h
  | t :: a, h, s, hm => by
    cases hm with
    | head => exact allW_mem n k t.2.2 h.1
    | tail _ h' => exact allS_mem n k a h.2 s h'

/-- **the code length of the compiled slots of a formula.** -/
theorem slots_code (R : Nat) (ps : List Nat) (fac : Nat -> List (Nat × Nat)) (n G K A : Nat) (f : AF) (hG : 3 <= G)
    (hv : VarsOK n f) (hf : fanA f <= K) (hc : ModsOK (CertB fac G K) f) (hA : ModsOK (fun m => (fac m).length <= A) f) :
    (Found.Pnp2965.cV (Found.Pnp2968.vcL (Found.Pnp2968.vc Found.Pnp3334.srTy)
      ((compRF R ps fac f).1.map Found.Pnp3334.encSR))).length <=
    szA f * (A + 1) * (2 * Found.Pnp3383.sB ((R + 1) * dpA f + ps.length + 1) G (szA f * (A + 1) + n) K + 2) + 2 := by
  have hQ := slotsQ R ps fac G K f hf hc
  have hS := Found.Pnp3380.slots_wires R ps fac n f hv
  have hL := Found.Pnp3378.len_compRF R ps fac A f hA
  exact Found.Pnp3383.slots_le _ G _ K _ hG _ (fun s hm =>
    ⟨(allQ_mem _ G K _ hQ s hm).1, (allQ_mem _ G K _ hQ s hm).2.1,
     fun w hw => Nat.le_trans (allS_mem n _ _ hS s hm w hw) (Nat.add_le_add_right hL n),
     (allQ_mem _ G K _ hQ s hm).2.2⟩) hL

end Found.Pnp3388

#print axioms Found.Pnp3388.idx_le
#print axioms Found.Pnp3388.allQ_app
#print axioms Found.Pnp3388.allQ_mono
#print axioms Found.Pnp3388.allQ_sh
#print axioms Found.Pnp3388.allQ_pieces
#print axioms Found.Pnp3388.len_pwR
#print axioms Found.Pnp3388.wires_len
#print axioms Found.Pnp3388.tm_le
#print axioms Found.Pnp3388.tm_main
#print axioms Found.Pnp3388.slotsQ
#print axioms Found.Pnp3388.slotsQL
#print axioms Found.Pnp3388.allQ_mem
#print axioms Found.Pnp3388.allW_mem
#print axioms Found.Pnp3388.allS_mem
#print axioms Found.Pnp3388.slots_code
